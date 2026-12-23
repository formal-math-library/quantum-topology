import Canon.Lemmas.MainEquivalence.CompactValues.BoundedSteps
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepBound
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.ContractingStep
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.HalfTwistedTower
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OverOpenParts
import Canon.MainEquivalence.SplitTower

/-!
# Truncations of half-twisted crystals along a tower of open parts

The gerbe of square roots of a line on the stack of bundles is the union of a tower of open parts.
The extensions by zero of the restrictions of a half-twisted crystal to these parts are its
truncations for a sequence of t-structures.  The loss of degrees in one step has a common bound.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_splitTower`: the t-structures.
* `SatakeTheory.MainEquivalence.ge_of_splitTower`: the degrees of a step.
* `SatakeTheory.MainEquivalence.exists_forall_ge_truncLE`: truncations are left exact up to a shift.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated Triangulated ClassicalLanglands
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Parts

variable {Y : ClassicalPrestack k} {L : StackLine Y} {N r : ℕ}
  {U : ℕ → ObjectProperty (squareRootGerbe L).obj}
  {τ : ℕ → TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (hτ : ∀ m n F, (τ m).ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F))

include hτ

/-- The objects without sections on a part do not depend on the degree. -/
theorem ge_eq_of_splitTower (m : ℕ) (n : ℤ) : (τ m).ge n = (τ m).ge 0 :=
  funext fun F => propext ((hτ m n F).trans (hτ m 0 F).symm)

variable (hU : (squareRootGerbe L).IsSplitTower N r U)

include hU

/-- What vanishes on a part vanishes on the smaller ones. -/
theorem ge_le_of_splitTower (m : ℕ) : (τ (m + 1)).ge 0 ≤ (τ m).ge 0 := fun F hF =>
  (hτ m 0 F).2 fun y hy => (hτ (m + 1) 0 F).1 hF y ((hU.isSplitStep m).le _ hy)

/-- Each smooth chart sees finitely many steps. -/
theorem exists_forall_isZero_chartHomology
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (w : Chart (squareRootGerbe L)) : ∃ m, ∀ F,
      (τ m).ge 0 F → IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj F) := by
  have := w.2.1
  obtain ⟨m, hm⟩ := hU.exists_mem w.1 inferInstance
  refine ⟨m, fun F hF => (isZero_chartHomology_iff w.1 w.2.2 _).2 ?_⟩
  exact (CoarseFunctor.Joint.toComplex w.1 ⋙ DerivedCategory.homologyFunctor _ 0).map_isZero
    (isZero_chartRestriction (hU.isOpenPart m).of_hom ((hτ m 0 F).1 hF) hm)

end Parts

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

omit [CharZero k] in
/-- Smooth charts of the gerbe of square roots have smooth coproducts. -/
theorem haveSmoothCoproduct_chart (a b : Chart (squareRootGerbe L)) :
    HaveSmoothCoproduct a.1 b.1 :=
  have := a.2.1
  have := b.2.1
  CoarseFunctor.haveSmoothCoproduct L a.2.2 b.2.2

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- Each point of the gerbe of square roots has a smooth neighbourhood over a smooth chart. -/
theorem exists_smoothChart (x : (squareRootGerbe L).obj)
    (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)) :
    ∃ (t b : (squareRootGerbe L).obj) (m : x ⟶ b) (_ : t ⟶ b),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
          Algebra.Smooth k ((squareRootGerbe L).p.obj t) ∧
            (squareRootGerbe L).HasInfinitesimalLifting t := by
  obtain ⟨I, a, ha, ha', h⟩ := exists_smooth_gerbeCharts hG X L
  obtain ⟨i, b, m, ⟨n⟩, hm, hp⟩ := h x p
  exact ⟨a i, b, m, n, hm, hp, ha i, ha' i⟩

variable {N r : ℕ} {U : ℕ → ObjectProperty (squareRootGerbe L).obj}
  (hU : (squareRootGerbe L).IsSplitTower N r U)

include hG hU in
/-- **Truncations along a split tower**: the extensions by zero of restrictions to its parts. -/
theorem exists_tStructure_splitTower :
    ∃ τ : ℕ → TStructure (StableHomotopy (isStableCategory_halfTwisted L)),
      ∀ m n F, (τ m).ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F) := by
  choose τ hτ using exists_tStructure_halfTwisted_tower L
    (monotone_nat_of_le_succ fun m => (hU.isSplitStep m).le) hU.isOpenPart
    (fun a _ => exists_finiteType_squareRootGerbe hG L a) hU.exists_mem
    fun m => exists_tStructure_of_isContractingStep L hG (hU.isOpenPart m) (hU.isOpenPart (m + 1))
      (hU.isSplitStep m).isContractingStep
  exact ⟨τ, hτ⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {τ : ℕ → TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (hτ : ∀ m n F, (τ m).ge n F ↔ ZeroOver {a | U m a} ((ofHalfTwisted L).obj F))

include hU hτ

/-- **The degrees of a step** are bounded by those on the larger part. -/
theorem ge_of_splitTower {m : ℕ} {Q : StableHomotopy (isStableCategory_halfTwisted L)}
    (h₀ : (τ m).ge 0 Q) (h₁ : (τ (m + 1)).le 0 Q) {b : ℤ}
    (hb : ∀ w : Chart (squareRootGerbe L), U (m + 1) w.1 → ∀ j < b,
      IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj (Q⟦j⟧))) :
    (halfTwistedTStructure hG L).ge (b + 1 - N) Q :=
  ge_of_isPrincipalStep hG L (hU.isOpenPart m) (hU.isOpenPart (m + 1)) (hU.isPrincipalStep m)
    ((hτ m 0 Q).1 h₀) (fun Z hZ f => (τ (m + 1)).zero' f h₁ ((hτ (m + 1) 1 Z).2 hZ))
    fun w hw j hj => (hb w hw j hj).of_iso
      ((chartHomology w).mapIso (((ofHalfTwisted L).commShiftIso j).app Q)).symm

/-- **Truncations are left exact up to a shift.** -/
theorem exists_forall_ge_truncLE (m : ℕ) (n : ℤ) : ∃ b : ℤ, ∀ F,
    (halfTwistedTStructure hG L).ge n F →
      (halfTwistedTStructure hG L).ge b (((τ m).truncLE 0).obj F) := by
  let t := halfTwistedTStructure hG L
  induction m with
  | zero =>
    refine ⟨0, fun F _ => ((t.isGE_iff_orthogonal (-1) 0 rfl _).2 fun _ f _ => ?_).ge⟩
    have := (τ 0).isLE_truncLE_obj F 0 0 le_rfl
    have : (τ 0).IsGE (((τ 0).truncLE 0).obj F) 1 := ⟨(hτ 0 1 _).2
      (zeroOver_of_forall_isField (hU.isOpenPart 0).of_hom hU.not_mem _)⟩
    exact ((τ 0).isZero (((τ 0).truncLE 0).obj F) 0 1).eq_of_tgt f 0
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨e, he⟩ := exists_forall_isZero_step (hU.isOpenPart m) (hτ m) (exists_smoothChart hG)
      haveSmoothCoproduct_chart (hU.isOpenPart (m + 1)) (hU.isSplitStep m).le (hτ (m + 1))
      (hU.isQuasiCompactPart (m + 1)) (isReadOn_halfTwistedTStructure hG L)
      fun x w _ hw => CoarseFunctor.exists_smooth_coproduct_of_lifting hG L hw x
    refine ⟨min b (n - e + 1 - N), fun F hF => ?_⟩
    obtain ⟨s, Q, g, δ, -, hT, h₁, h₂⟩ := exists_truncLE_step (ge_eq_of_splitTower hτ)
      (ge_le_of_splitTower hτ hU) m F
    exact (t.isGE₂ _ hT _ ⟨t.ge_antitone (min_le_left _ _) _ (hb F hF)⟩
      ⟨t.ge_antitone (min_le_right _ _) _ (ge_of_splitTower hG hU hτ h₁ h₂
        (he n F Q hF h₁ ⟨s, g, δ, hT⟩))⟩).ge

end SatakeTheory.MainEquivalence
