import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PlacedImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadPositions

/-!
# The module of an operator, read on bundles with points

Let nothing act on the module of some operators of Hecke actions, and let its labels be among `m`
labels.  Then the sheaves on automorphic spaces at the module of these operators are read as
crystals on bundles with roots and `m` points, naturally in the labels.  Other colours may stand
beside the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ModuleSlots`: operators with the labels of their modules.
* `SatakeTheory.MainEquivalence.ModuleSlots.read`: the readings.
* `SatakeTheory.MainEquivalence.ModuleSlots.relabel_read`: they are natural in the labels.
* `SatakeTheory.MainEquivalence.ModuleSlots.isIso_read`: universal arrows are read as isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke
open InfinityCat.Operators SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre Simplicial
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad (positionsMap toFinPtd)
open ModuleOperation (modulePosition positionsMap_modulePosition)

namespace SatakeTheory.MainEquivalence

/-- The points over some of the operations. -/
theorem IdleLabels.along_points {I I' : Type (u + 1)} [Category.{0} I] [Category.{0} I'] {m : ℕ}
    (Λ : IdleLabels.{u} I m) {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (T : I' ⥤ I) : nerveMap T ▷ _ ≫ Λ.points χ hχ = (Λ.along T).points χ hχ :=
  map_chainPoints _ _ T (BasedFunctor.id _) _ rfl rfl

/-- An operator of Hecke actions with the labels of its module in `ι`. -/
structure ModuleSlots (ι : Type) : Type (u + 1) where
  /-- The operator. -/
  operator : HeckeActionOperad.{u + 1}
  /-- The labels. -/
  mark : Fin operator.size → ι

namespace ModuleSlots

variable {ι κ : Type}

/-- The arrows keep the labels, and nothing acts on the module. -/
instance : Category.{0} (ModuleSlots.{u} ι) where
  Hom x y := { f : x.operator ⟶ y.operator //
    (∀ p, positionsMap f p = some (modulePosition y.operator) → p = modulePosition x.operator) ∧
      ∀ i, y.mark (f.label i) = x.mark i }
  id x := ⟨𝟙 x.operator, fun p hp => Option.some_injective _
    ((HeckeActionOperad.positionsMap_id x.operator p).symm.trans hp), fun _ => rfl⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, fun p hp => by
    have h : (positionsMap f.1 p).bind (positionsMap g.1) = some (modulePosition z.operator) :=
      (congrFun (toFinPtd.map_comp f.1 g.1) p).symm.trans hp
    obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.1 h
    exact f.2.1 p (hq.trans (congrArg some (g.2.1 q hq'))), fun i => (g.2.2 _).trans (f.2.2 i)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (ι) in
/-- The operator. -/
@[simps]
def forget : ModuleSlots.{u} ι ⥤ HeckeActionOperad.{u + 1} where
  obj x := x.operator
  map f := f.1

/-- The functor of a map of labels. -/
@[simps obj]
def relabel (φ : ι → κ) : ModuleSlots.{u} ι ⥤ ModuleSlots.{u} κ where
  obj x := ⟨x.operator, fun i => φ (x.mark i)⟩
  map f := ⟨f.1, f.2.1, fun i => congrArg φ (f.2.2 i)⟩

variable (ι) in
/-- The position of the module. -/
def position : PositionEmbedding ((Functor.const _).obj (FinPtd.of 1)) (forget.{u} ι ⋙ toFinPtd)
    (𝟭 FinPtd.{u + 1}) where
  toFun x _ := modulePosition x.operator
  strictMono _ := Subsingleton.strictMono (α := Fin 1) _
  map_eq_some {x y} f p b := by
    constructor
    · exact fun h => ⟨(0 : Fin 1), (f.2.1 p h).symm,
        congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
    · rintro ⟨_, rfl, -⟩
      exact positionsMap_modulePosition f.1

theorem isIdle {x y : ModuleSlots.{u} ι} (f : x ⟶ y) : IsIdle (mapOperation f.1) :=
  Set.eq_empty_of_forall_notMem fun a ha => by
    have h : positionsMap f.1 (Fin.castAdd _ a) = some (modulePosition y.operator) :=
      (Fin.addCases_left _).trans (if_pos ha.1)
    have h' := congrArg Fin.val (f.2.1 _ h)
    exact absurd h' (Nat.ne_of_lt (a.2.trans_le (Nat.le_add_right _ _)))

/-- The operations at the module with their labels. -/
def labels (m : ℕ) : IdleLabels.{u} (KeptOperation (position.{u} (Fin m))) m where
  operation := (KeptOperation.toWhole _ ⋙ Operation.along (forget (Fin m)) toFinPtd) ⋙ moduleOf
  isIdle ρ := isIdle ρ.hom
  label ρ := ρ.tgt.mark
  label_map f a := (f.post.2.2 a).symm

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {m n : ℕ}

/-- **The points are natural in the labels.** -/
theorem relabel_points (q : Fin m → Fin n) :
    nerveMap (KeptOperation.along (position.{u} (Fin n)) (relabel q)) ▷ _ ≫
        (labels n).points χ hχ = _ ◁ relabelPoints L q ≫ (labels m).points χ hχ := by
  let T := KeptOperation.along (position.{u} (Fin n)) (relabel q)
  have e : (labels n).along T = ((labels m).along (𝟭 _)).relabel q := rfl
  exact ((labels n).along_points χ hχ T).trans ((congrArg (fun Λ => Λ.points χ hχ) e).trans
    ((labels m).map_points χ hχ (𝟭 _) q).symm)

end Points

section Reading

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {m n : ℕ} {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

variable (m) in
/-- **The readings at the module.** -/
@[reducible] def read : BaseChange (forget.{u} (Fin m)) (indexFunctor α) ⥤
    ((SSet.truncation 2).obj (valueTensor (rootedTuples L m).deRham).total).HomotopyCategory :=
  readPositions hj (position.{u} (Fin m)) (a := (labels m).points χ hχ)
    (chainPoints_operation _ _) (chainPoints_algebra _ _) hα

/-- **They are natural in the labels.** -/
theorem relabel_read (q : Fin m → Fin n) :
    moveBase (κ := forget (Fin n)) (κ' := forget (Fin m)) (indexFunctor α) (relabel q) rfl ⋙
        read n hj hα = read m hj hα ⋙ mapHo (pullValues (ClassicalPrestack.deRhamMap
          (ModuleFibre.relabel L fun i : ULift.{u} (Fin m) => ULift.up (q i.down)))) :=
  moveBase_readPositions hj (position.{u} (Fin n)) _ _ hα (relabel q)
    (a' := (labels m).points χ hχ) (chainPoints_operation _ _) (chainPoints_algebra _ _)
      (relabel_points χ hχ q)

/-- **Universal arrows are read as isomorphisms.** -/
theorem isIso_read (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hu : ∀ e, IsCoCartesianEdge α e → IsUniversalGlobalEdge χ hχ (j.app _ e))
    {x y : BaseChange (forget.{u} (Fin m)) (indexFunctor α)} {f : x ⟶ y}
    (hf : (indexFunctor α).IsStronglyCocartesian ((forget _).map f.base) f.total) :
    IsIso ((read m hj hα).map f) := by
  have h : IsUniversalArrow (valuePositions _) ((read m hj hα).map f) := by
    refine isUniversalArrow_baseChangeHo hα (C := valueTensor (rootedTuples L m).deRham)
      (fun e he => ?_) hf
    have h₁ := hu _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hα
      (IsPullback.of_hasPullback (nerveMap (forget.{u} (Fin m))) α).flip e).2 he)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      overOperators hj (forget.{u} (Fin m)) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ j) (op ⦋1⦌)) e
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      overOperators hj (forget.{u} (Fin m)) ≫ pullback.fst _ _ = pullback.fst _ _) (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply] at h₂ h₃
    rw [NatTrans.comp_app_apply] at h₂
    exact isCoCartesianEdge_span_of_isIdle hG (position.{u} (Fin m))
      (Prestack.leftFibrations_dgPointsAlgebra _) (partialPoints _ ((labels m).points χ hχ))
      (partialPoints_operation _ _ (chainPoints_operation _ _))
      (partialPoints_base _ _ (chainPoints_algebra _ _)) (e := (overOperators hj _).app _ e)
      (h₂ ▸ h₁) (f := ((pullback.fst (nerveMap (forget.{u} (Fin m))) α).app _ e).hom)
      (h₃.trans (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
        (Category.comp_id _)).symm)) (isIdle _) (fun _ => rfl)
  have e := Functor.congr_hom (readPositions_index hj (position.{u} (Fin m))
    (a := (labels m).points χ hχ) (chainPoints_operation _ _) (chainPoints_algebra _ _) hα) f
  have : IsIso ((valuePositions _).map ((read m hj hα).map f)) := by
    have : (valuePositions _).map ((read m hj hα).map f) = _ := e
    rw [this]
    have : IsIso ((BaseChange.toBase _ _ ⋙ (Functor.const _).obj (FinPtd.of 1)).map f) :=
      inferInstanceAs (IsIso (𝟙 (FinPtd.of 1)))
    infer_instance
  exact h.isIso

end Reading

end ModuleSlots

end SatakeTheory.MainEquivalence

end
