import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ContractedFunctionals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionBounds

/-!
# Deep coefficients have no cohomology in the top degree

A crystal on the gerbe of square roots of a line on the stack of bundles is slender if it has maps
to finitely many members only of families of crystals that leave every family of bundles. Its
coefficients at the characters without part at a simple root vanish in the top degree on the vacuum
charts of bundles that are deep at this root: a functional that is killed by the operators of the
character lives on the bundles with a reduction to the maximal parabolic subgroup of the root, and
every family of bundles meets finitely many of the degrees of these reductions only.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsSlender.finite_setOf_operator_functional`: **families of
  charts**.
* `SatakeTheory.CoarseFunctor.Joint.IsSlender.exists_forall_functional_eq_zero`: **deep charts**.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack Limits
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement Triangulated
open HopfAlgebra (IsReductive Pinning)
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped ModuleCat

namespace SatakeTheory.CoarseFunctor.Joint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (D : TwoChartCover X.hom)
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {t : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (ht : ∀ n F, t.le n F ↔
    ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
      (squareRootGerbe L).HasInfinitesimalLifting w →
        ∀ m > n, IsZero ((chartCohomology w m).obj F))
  {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} {α₀ : Λ}
  (hα₀ : α₀ ∈ P.simpleRoots) {l : Λ →+ ℤ}

include hG ht hα₀

/-- **Coefficients in the top degree** vanish on almost all members of a family of vacuum charts
whose degrees grow at a simple root, if the character has no part at this root. -/
theorem IsSlender.finite_setOf_operator_functional (hF : IsSlender t F) (hF₀ : t.le 0 F)
    (hl₀ : l α₀ ≠ 0) (hl : ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) {J : Type u}
    {U : J → TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k}
    (hU₀ : ∀ N, {j | (characterBundle (U j) α₀).euler ≤ N}.Finite)
    (hU : ∀ α ∈ P.simpleRoots, BddBelow (Set.range fun j ↦ (characterBundle (U j) α).euler))
    {a : J → (squareRootGerbe L).obj} {n : J → ℕ}
    (S : ∀ j, SliceChart (squareRootGerbe L) (a j) (n j))
    (σ : ∀ j, ClassicalPrestack.Scaling (S j).point)
    (A : ∀ j, Restriction (H := H) D (S j).point.point) {χ : ∀ j, Fin (n j) → Λ}
    (hσ : ∀ j i, (S j).coordinates.coord i ∈ (σ j).functionWeight (2 * -l (χ j i)))
    (hA : ∀ j, HasReductionDegrees P.torus l (U j) (w := (A j).obj)
      (Ideal.span ((S j).coordinates.coord '' {i | l (χ j i) ≠ 0}))) :
    {j | ∃ (c : Fin (n j) → k) (hc : ∀ i, (S j).weight i ≠ 1 → c i = 0),
      (∀ i, l (χ j i) ≠ 0 → l (χ j i) < 0 ∧ 0 < (S j).weight i ∧ c i = 0) ∧
        haveI := (S j).smooth
        ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module ℚ Q)
          (φ : (chartCohomology (S j).point 0).obj F →+ Q),
          (∀ i m, φ (((S j).weightedCoordinates hc).operator i • m) = 0) ∧ φ ≠ 0}.Finite := by
  have hS (j) : Algebra.Smooth k ((squareRootGerbe L).p.obj (S j).point) := (S j).smooth
  have hne (j i) : 2 * -l (χ j i) ≠ 0 ↔ l (χ j i) ≠ 0 := by simp
  refine (hF.finite_setOf_functional ht hF₀ (w := fun j ↦ (S j).point)
    (fun j ↦ (S j).hasInfinitesimalLifting)
    (fun j ↦ exists_smooth_coproduct_of_lifting hG L (S j).hasInfinitesimalLifting)
    (fun j ↦ (S j).coordinates) σ hσ fun x ↦ ?_).subset ?_
  · simp only [hne]
    refine (finite_setOf_meets hG D hα₀ hl₀ hl (w := fun j ↦ (S j).point.point) hA
      hU₀ hU x.point).subset ?_
    rintro j ⟨y, p, g, hg⟩
    exact ⟨y.point, p.point, g.point, hg⟩
  · rintro j ⟨c, hc, hχ, Q, _, _, φ, hφ, hφ₀⟩
    refine ⟨(S j).weightedCoordinates hc, Q, inferInstance, inferInstance, φ, rfl,
      fun i hi ↦ ?_, hφ, hφ₀⟩
    have h := hχ i ((hne j i).1 hi)
    exact ⟨mul_pos two_pos (neg_pos.2 h.1), h.2⟩

set_option linter.unusedSectionVars false in
/-- **Deep coefficients have no cohomology in the top degree.** Let the degrees of a bundle of the
torus be bounded below on the simple roots. If the degree at one of them is large, then on the
vacuum charts of the bundle no functional other than zero is killed by the operators of a character
without part at this root. -/
theorem IsSlender.exists_forall_functional_eq_zero (hF : IsSlender t F) (hF₀ : t.le 0 F)
    (hl₀ : l α₀ ≠ 0) (hl : ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) (e : ℤ) :
    ∃ d₀ : ℤ, ∀ {U : TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k},
      d₀ ≤ (characterBundle U α₀).euler → (∀ α ∈ P.simpleRoots, e ≤ (characterBundle U α).euler) →
      ∀ {a : (squareRootGerbe L).obj} {n : ℕ} (S : SliceChart (squareRootGerbe L) a n)
        (σ : ClassicalPrestack.Scaling S.point) (A : Restriction (H := H) D S.point.point)
        {χ : Fin n → Λ}, (∀ j, S.coordinates.coord j ∈ σ.functionWeight (2 * -l (χ j))) →
        HasReductionDegrees P.torus l U (w := A.obj)
          (Ideal.span (S.coordinates.coord '' {j | l (χ j) ≠ 0})) →
        ∀ (c : Fin n → k) (hc : ∀ j, S.weight j ≠ 1 → c j = 0),
          (∀ j, l (χ j) ≠ 0 → l (χ j) < 0 ∧ 0 < S.weight j ∧ c j = 0) →
          haveI := S.smooth
          ∀ (Q : Type u) [AddCommGroup Q] [Module ℚ Q]
            (φ : (chartCohomology S.point 0).obj F →+ Q),
            (∀ j m, φ ((S.weightedCoordinates hc).operator j • m) = 0) → φ = 0 := by
  refine by_contra fun h₀ ↦ ?_
  push Not at h₀
  choose U hU₀ hU a n S σ A χ hσ hA h using fun j : ULift.{u} ℕ ↦ h₀ j.down
  refine Set.infinite_univ ((hF.finite_setOf_operator_functional hG D ht hα₀ hF₀ hl₀ hl
    (fun N ↦ ?_) (fun α hα ↦ ⟨e, ?_⟩) S σ A hσ hA).subset fun j _ ↦ h j)
  · exact ((Set.finite_Iic N.toNat).preimage ULift.down_injective.injOn).subset fun j hj ↦
      (Int.toNat_natCast _).ge.trans (Int.toNat_le_toNat ((hU₀ j).trans hj))
  · rintro _ ⟨j, rfl⟩
    exact hU j α hα

end SatakeTheory.CoarseFunctor.Joint
