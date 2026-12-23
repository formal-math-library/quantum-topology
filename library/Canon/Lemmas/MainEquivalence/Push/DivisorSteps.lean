import Canon.Lemmas.MainEquivalence.Zeros.DivisorClasses
import Canon.Lemmas.SatakeTheory.TorusTorsors.Unique
import Canon.MainEquivalence.ConstantType

/-!
# Bundles for a torus along the points of a divisor

Let a cocharacter contract a torus trivially. A bundle for the torus on a curve is the push of
another one along a section with one given zero. So a property of such bundles that passes from the
push to the bundle passes along the points of any divisor.

## Main results

* `MainEquivalence.nonempty_constantType_iso`: a bundle over the ground field from its lines.
* `MainEquivalence.lineClassAlong_of_typePush`: the lines of a push.
* `MainEquivalence.exists_of_hasZeros`: **the points of a divisor.**
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.Tori (lineClassAlong mk_characterLine_of_mapOver)

namespace MainEquivalence

section Constant

/-- The spectrum of the ground ring is terminal. -/
def isTerminalAlgSpec {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}
    (hA : Function.Bijective (algebraMap k A)) : IsTerminal ((algSpec (.of k)).obj (op A)) :=
  have : PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of k)) := preservesLimitsOfSize_algSpec
  (CommAlgCat.isInitialSelf.ofIso (CommAlgCat.isoMk
    (AlgEquiv.ofBijective (Algebra.ofId k A) hA))).op.isTerminalObj (algSpec (.of k))

/-- The lines of a constant family of bundles. -/
theorem along_lineClassAlong_pullback_fst {k : Type u} [Field k]
    {X Z T G : Over (Spec (CommRingCat.of k))} [GrpObj G] (F : SchemeTorsor G X) {f : Z ⟶ X ⊗ T}
    {χ : G ⟶ lineUnits k} [IsMonHom χ] :
    LineClass.along f (lineClassAlong χ (F.pullback (fst X T))) =
      LineClass.along (f ≫ fst X T) (lineClassAlong χ F) :=
  (congrArg _ (mk_characterLine_of_mapOver (inducedMapOver χ
    (.ofPullback F (fst X T))))).trans (LineClass.along_along _ _ _)

end Constant

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}

section Torus

variable {P : BorelTorus k H Λ} {V : BunPoint X P.torusGroup} {F : SchemeTorsor P.torusGroup X}
  {e : X ⟶ X ⊗ (algSpec (.of k)).obj (op V.algebra)} (he : e ≫ fst _ _ = 𝟙 X)

include he

/-- A bundle over the ground field that has the lines of a bundle on the curve is that bundle. -/
theorem nonempty_constantType_iso [IsLocallyNoetherian X.left]
    (hV : Function.Bijective (algebraMap k V.algebra))
    (h : ∀ χ, lineClassAlong (characterMap k χ) F =
      LineClass.along e (lineClassAlong (characterMap k χ) V.torsor)) :
    Nonempty (constantType F ≅ V) := by
  have h' (χ : Λ) := (h χ).trans (mk_characterLine_of_mapOver
    (inducedMapOver (characterMap k χ) (.ofPullback V.torsor e))).symm
  obtain ⟨φ⟩ : Nonempty (F ≅ V.torsor.pullback e) :=
    SplitTorus.nonempty_iso_of_lines (Module.Free.chooseBasis ℤ Λ) fun _ =>
      (nonempty_characterLine_iso F _).some.symm ≪≫
        (LineClass.mk_eq_mk_iff.1 (h' _)).some ≪≫ (nonempty_characterLine_iso _ _).some
  let i : CommAlgCat.of k k ≅ V.algebra :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k V.algebra) hV)
  have w : fst X _ ≫ e = X ◁ (algSpec (.of k)).map i.inv.op := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ((isTerminalAlgSpec hV).hom_ext _ _)
    rw [Category.assoc, he, Category.comp_id, whiskerLeft_fst]
  let m : V ⟶ constantType F := ⟨i.inv, (MapOver.ofPullback F _).compOver
    ((MapOver.ofIso φ).compOver (.ofPullback V.torsor e) (Category.id_comp e)) w⟩
  have := BunPoint.isStronglyCocartesian m
  have : IsIso ((BunPoint.toAlgebra X P.torusGroup).map m) := inferInstanceAs (IsIso i.inv)
  have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (BunPoint.toAlgebra X P.torusGroup) ((BunPoint.toAlgebra X P.torusGroup).map m) m
  exact ⟨(asIso m).symm⟩

variable {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) {l : Λ →+ ℤ}
  (hl : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k l))

include hc' hl in
/-- The lines of a bundle on the curve and of one of which it is the push. -/
theorem lineClassAlong_of_typePush (t : TypePush c' V (constantType F)) (χ : Λ) :
    lineClassAlong (characterMap k χ) F =
      LineClass.along e (lineClassAlong (characterMap k χ) V.torsor) *
        LineClass.along e (LineClass.mk _ t.line.isInvertible_characterLine) ^ l χ := by
  have h := congrArg (LineClass.along e) (along_lineClassAlong_of_pushMap hc' t.map
    (characterMap k χ) ((congrArg (· ≫ _) hl).trans (groupMap_comp_characterMap l χ)))
  refine Eq.trans ?_ (h.trans ((map_mul _ _ _).trans (congrArg (_ * ·) (map_zpow _ _ _))))
  rw [along_lineClassAlong_pullback_fst, whiskerLeft_fst, LineClass.along_along, he]
  exact (LineClass.pullback_id _).symm

variable [IsSmoothProjectiveCurve X.hom]

omit he in
include hc' in
/-- A bundle for the torus is the push of another one along a section with given zeros. -/
theorem exists_typePush_hasZeros (F : SchemeTorsor P.torusGroup X) {n : ℕ}
    (y : Fin n → ((algSpec (.of k)).obj (op (.of k k)) ⟶ X)) : ∃ (F' : SchemeTorsor P.torusGroup X)
      (t : TypePush c' (constantType F') (constantType F)), t.sec.HasZeros y := by
  let T := (algSpec (.of k)).obj (op (.of k k))
  have hT : IsTerminal T := isTerminalAlgSpec (A := .of k k) Function.bijective_id
  obtain ⟨L, s, hs⟩ := SectionOfLine.exists_line_hasZeros y
  obtain ⟨W, h, hW⟩ := exists_typePush (V₀ := constantType F) hc' (𝟙 _) L
  obtain ⟨m, -⟩ := hW s
  let e : X ⟶ X ⊗ T := lift (𝟙 X) (hT.from X)
  have he : fst X T ≫ e = 𝟙 (X ⊗ T) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (hT.hom_ext _ _)
  let φ : MapOver (𝟙 _) ((W.pullback e).pullback (fst X T)) W :=
    (MapOver.ofPullback _ _).compOver (.ofPullback W e) he
  exact ⟨W.pullback e, ⟨L, s, 𝟙 _, pushBaseChange m φ (.idMap L rfl) (Category.id_comp _)
    (Category.id_comp _)⟩, hs⟩

omit he in
include hc' hl in
/-- **The points of a divisor**: a property of bundles for a torus that passes from the push along a
section with one zero to the bundle passes along the zeros of any section. -/
theorem exists_of_hasZeros {Q : SchemeTorsor P.torusGroup X → Prop}
    (hQ : ∀ {F F' : SchemeTorsor P.torusGroup X}
      (t : TypePush c' (constantType F') (constantType F))
      (y : (algSpec (.of k)).obj (op (.of k k)) ⟶ X), t.sec.HasZeros (fun _ : Fin 1 => y) →
        Q F → Q F') {e : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k))} (he : e ≫ fst _ _ = 𝟙 X)
    {n : ℕ} {y : Fin n → ((algSpec (.of k)).obj (op (.of k k)) ⟶ X)}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {s : SectionOfLine L} (hs : s.HasZeros y) {F : SchemeTorsor P.torusGroup X} (hF : Q F) :
    ∃ F', Q F' ∧ ∀ χ, lineClassAlong (characterMap k χ) F =
      lineClassAlong (characterMap k χ) F' *
        LineClass.along e (LineClass.mk _ L.isInvertible_characterLine) ^ l χ := by
  induction n generalizing L F with
  | zero =>
    have h₁ : graphsIdeal y * graphsIdeal y = graphsIdeal y := by
      rw [show graphsIdeal y = 1 from Finset.prod_empty, one_mul]
    have h := SectionOfLine.mk_characterLine_mul (s := s) (s₁ := s) (s₂ := s)
      (h₁.symm ▸ hasRegularEquations_graphsIdeal_family y) (h₁.symm ▸ hs) hs hs
    refine ⟨F, hF, fun χ => ?_⟩
    rw [mul_eq_left.1 h.symm, LineClass.along_one, one_zpow, mul_one]
  | succ n ih =>
    obtain ⟨F₁, t, ht⟩ := exists_typePush_hasZeros hc' F fun _ : Fin 1 => y 0
    obtain ⟨L₁, s₁, hs₁⟩ := SectionOfLine.exists_line_hasZeros fun i : Fin n => y i.succ
    obtain ⟨F₂, h₂, h⟩ := ih hs₁ (hQ t _ ht hF)
    refine ⟨F₂, h₂, fun χ => ?_⟩
    have e₁ : graphsIdeal y = graphsIdeal (fun _ : Fin 1 => y 0) *
        graphsIdeal fun i : Fin n => y i.succ := by
      rw [show graphsIdeal (fun _ : Fin 1 => y 0) = _ from Fintype.prod_unique _]
      exact Fin.prod_univ_succ _
    have e₂ := SectionOfLine.mk_characterLine_mul (s := s)
      (e₁ ▸ hasRegularEquations_graphsIdeal_family y) (e₁ ▸ hs) ht hs₁
    have h₃ := lineClassAlong_of_typePush (V := constantType F₁) he hc' hl t χ
    rw [along_lineClassAlong_pullback_fst, he] at h₃
    rw [h₃, e₂, LineClass.along_mul, mul_zpow, mul_left_comm, mul_comm]
    exact congrArg (_ * ·) ((LineClass.pullback_id _).trans (h χ))

end Torus

end MainEquivalence

end
