import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus
import Canon.Lemmas.StatementNotions.ModuliSpace.SEquivalence
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The points of a scheme in a subscheme

Every scheme `X` represents the stack of all schemes over `X`. The points that lie in a subscheme
`U` have `U` as moduli space. The line bundles on the stack are those on `X`.

## Main results

* `StatementNotions.pointsIn`, `StatementNotions.isModuliSpace_pointsInCocone`: the points in `U`.
* `StatementNotions.universalClass`: the class of a line bundle on the stack.
* `StatementNotions.schemeModule`: the line bundle on the stack given by one on `X`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

variable {k : Type u} [Field k] {U X : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)

/-- The points of `X` that lie in `U`. -/
def pointsIn : ObjectProperty (Over X) := fun y => Nonempty (y ⟶ Over.mk j)

/-- The inclusion of `U`, as a point of `X` in `U`. -/
def inclusionPoint : (pointsIn j).FullSubcategory := ⟨Over.mk j, ⟨𝟙 _⟩⟩

section ModuliSpace

variable [Mono j]

/-- The inclusion is the universal point of `X` in `U`. -/
def isTerminalInclusionPoint : IsTerminal (inclusionPoint j) :=
  IsTerminal.ofUniqueHom (fun y => ObjectProperty.homMk y.property.some) fun y m =>
    ObjectProperty.hom_ext _ <| Over.OverMorphism.ext <| (cancel_mono j).1 <|
      (Over.w m.hom).trans (Over.w y.property.some).symm

/-- The points of `X` in `U` map to `U`. -/
def pointsInCocone : Cocone ((pointsIn j).ι ⋙ Over.forget X) :=
  coconeOfDiagramTerminal (isTerminalInclusionPoint j) _

/-- **The subscheme `U` is the moduli space of the points of `X` in `U`.** -/
theorem isModuliSpace_pointsInCocone : IsModuliSpace (pointsInCocone j) where
  nonempty_isColimit := ⟨colimitOfDiagramTerminal _ _⟩
  exists_lift K _ _ b p := by
    let y : (pointsIn j).FullSubcategory := ⟨Over.mk (p ≫ j), ⟨Over.homMk p⟩⟩
    exact ⟨y, Iso.refl _, (Category.id_comp p).trans ((cancel_mono j).1
      (Over.w ((isTerminalInclusionPoint j).from y).hom).symm)⟩
  eq_iff K _ _ b x y _ _ := by
    have h {z z' : (pointsIn j).FullSubcategory} (f : z ⟶ z') :
        ((pointsIn j).ι ⋙ Over.forget X).IsStronglyCartesian
          (((pointsIn j).ι ⋙ Over.forget X).map f) f :=
      have := isStronglyCartesian_forget f.hom
      isStronglyCartesian_ι_comp f
    exact ⟨isSEquivalent_of_eq _ _, eq_of_isSEquivalent _⟩

end ModuliSpace

section LineBundles

open Scheme (LineClass)
open Scheme.Modules hiding pullback

variable {L L' : StackModule (Over.forget X)} (hL : L.IsLineBundle) (hL' : L'.IsLineBundle)

/-- The class of the value of a line bundle at the universal point of `X`. -/
def universalClass : X.left.LineClass :=
  LineClass.mk (L.obj (Over.mk (𝟙 X))) (isInvertible_of_rank_one (hL.isLocallyFree _))

/-- The class determines the line bundle. -/
theorem universalClass_eq_iff : universalClass hL = universalClass hL' ↔ Nonempty (L ≅ L') :=
  LineClass.mk_eq_mk_iff.trans (nonempty_iso_iff_of_isTerminal Over.mkIdTerminal).symm

/-- The class of a tensor product is the product of the classes. -/
theorem universalClass_tensor :
    universalClass (hL.tensor hL') = universalClass hL * universalClass hL' :=
  rfl

/-- The class of a tensor power is the power of the class. -/
theorem universalClass_tensorPow : ∀ m, universalClass (hL.tensorPow m) = universalClass hL ^ m
  | 0 => (LineClass.mk_eq_one_iff.2 ⟨pullbackUnitIso _⟩).trans (pow_zero _).symm
  | m + 1 => (congrArg (· * _) (universalClass_tensorPow m)).trans (pow_succ _ _).symm

variable (X) in
/-- The module on the stack of points of `X` given by a module on `X`. -/
def schemeModule (N : X.left.Modules) : StackModule (Over.forget X) :=
  ofScheme (fun y => y.hom) (fun f => Over.w f) N

/-- A line bundle on `X` gives one on the stack. -/
theorem isLineBundle_schemeModule {N : X.left.Modules} (hN : N.IsInvertible) :
    (schemeModule X N).IsLineBundle :=
  isLineBundle_ofScheme (fun f => Over.w f) (isLocallyFreeOfRank_one hN)

/-- The value of the line bundle given by one on `X` at the universal point of `X`. -/
def schemeModuleObjIso {N : X.left.Modules} (hN : N.IsInvertible) :
    (schemeModule X N).obj (Over.mk (𝟙 X)) ≅ N :=
  have := hN.isQuasicoherent
  (pullbackId _).app N.orZero ≪≫ eqToIso N.orZero_eq

/-- The class of the line bundle given by one on `X`. -/
theorem universalClass_schemeModule {N : X.left.Modules} (hN : N.IsInvertible) :
    universalClass (isLineBundle_schemeModule hN) = LineClass.mk N hN :=
  LineClass.mk_eq_mk_iff.2 ⟨schemeModuleObjIso hN⟩

/-- All line bundles on the stack are powers of one or inverse to them exactly if its class
generates the group of classes. -/
theorem forall_exists_iso_tensorPow_iff :
    (∀ L' : StackModule (Over.forget X), L'.IsLineBundle → ∃ m : ℕ, Nonempty (L' ≅ L.tensorPow m) ∨
      Nonempty (L'.tensor (L.tensorPow m) ≅ L.tensorPow 0)) ↔
      Subgroup.zpowers (universalClass hL) = ⊤ := by
  have key : ∀ (L' : StackModule (Over.forget X)) (hL' : L'.IsLineBundle) (m : ℕ),
      (Nonempty (L' ≅ L.tensorPow m) ↔ universalClass hL' = universalClass hL ^ m) ∧
      (Nonempty (L'.tensor (L.tensorPow m) ≅ L.tensorPow 0) ↔
        universalClass hL' * universalClass hL ^ m = 1) := fun L' hL' m => by
    rw [← universalClass_tensorPow, ← universalClass_tensor, ← pow_zero (universalClass hL),
      ← universalClass_tensorPow hL 0, universalClass_eq_iff, universalClass_eq_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨fun h => top_unique fun c _ => ?_, fun h L' hL' => ?_⟩
  · obtain ⟨N, hN, rfl⟩ := LineClass.mk_surjective c
    obtain ⟨m, hm | hm⟩ := h _ (isLineBundle_schemeModule hN)
    · exact ⟨m, by
        rw [← universalClass_schemeModule hN, ((key _ (isLineBundle_schemeModule hN) m).1).1 hm]
        exact zpow_natCast _ m⟩
    · exact ⟨-m, by
        rw [← universalClass_schemeModule hN, eq_inv_of_mul_eq_one_left
          (((key _ (isLineBundle_schemeModule hN) m).2).1 hm)]
        exact (zpow_neg _ _).trans (congrArg _ (zpow_natCast _ m))⟩
  · obtain ⟨n, hn⟩ : universalClass hL' ∈ Subgroup.zpowers (universalClass hL) := h ▸ trivial
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨m, Or.inl (((key L' hL' m).1).2 (hn.symm.trans (zpow_natCast _ m)))⟩
    · refine ⟨m, Or.inr (((key L' hL' m).2).2 ?_)⟩
      rw [← hn]
      exact (congrArg (· * _) (zpow_neg _ _)).trans (by rw [zpow_natCast, inv_mul_cancel])

/-- A module on `U` becomes the restriction of one on the stack if the values agree. -/
theorem nonempty_ofScheme_iso_iff [Mono j] {N : U.left.Modules} [N.IsQuasicoherent] :
    Nonempty (ofScheme (pointsInCocone j).ι.app (pointsInCocone j).w N ≅
      L.pullback (pointsIn j).ι) ↔ Nonempty (N ≅ L.obj (Over.mk j)) := by
  have hj : ((pointsInCocone j).ι.app (inclusionPoint j)).left = 𝟙 U.left :=
    congrArg (fun f => f.hom.left.left)
      ((isTerminalInclusionPoint j).hom_ext ((isTerminalInclusionPoint j).from _) (𝟙 _))
  let e : (ofScheme (pointsInCocone j).ι.app (pointsInCocone j).w N).obj (inclusionPoint j) ≅ N :=
    (pullbackCongr hj).app N.orZero ≪≫ (pullbackId _).app N.orZero ≪≫ eqToIso N.orZero_eq
  refine (nonempty_iso_iff_of_isTerminal (isTerminalInclusionPoint j)).trans ?_
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end LineBundles

end StatementNotions

end
