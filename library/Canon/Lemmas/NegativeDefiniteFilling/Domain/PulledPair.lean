/-
Pairs `(J, P)` which a map of four-manifolds intertwines.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.Pullback

/-!
# Pulled back pairs

The set `P` of a pair `(J, P)` consists of the zeros of `J`.  So a pair on a domain whose almost
complex structure is that of a pair of the manifold is the pulled back pair.

## Main results

* `FloerAnalysis.AlmostComplexPair.exists_eq_pullback`.
-/

open scoped Manifold ContDiff
open Set Function Module

namespace FloerAnalysis.AlmostComplexPair

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- The set `P` of a pair consists of the zeros of `J`. -/
theorem mem_punctures_iff (S : AlmostComplexPair oX) (x : X) : x ∈ S.punctures ↔ S.J x = 0 := by
  refine ⟨S.eq_zero x, fun h0 => by_contra fun hx => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  have h : S.J x (S.J x v) = -v :=
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx).1 v
  rw [h0, zero_apply] at h
  exact hv (neg_eq_zero.1 h.symm)

/-- A pair is determined by its almost complex structure. -/
theorem eq_of_J_eq {S S' : AlmostComplexPair oX} (h : S.J = S'.J) : S = S' := by
  have hP : S.punctures = S'.punctures := Finset.ext fun x => by
    rw [mem_punctures_iff, mem_punctures_iff, h]
  cases S
  cases S'
  congr

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ Y] {oY : Manifold.Orientation (𝓡∂ 4) Y} {j : Y → X}

/-- **A pair with the structure of a pair of the manifold is the pulled back pair.** -/
theorem exists_eq_pullback (ho : oY.Preserves oX j) (hji : Injective j)
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) {S : AlmostComplexPair oX} {S' : AlmostComplexPair oY}
    (h : ∀ y v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j y (S'.J y v) = S.J (j y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j y v)) :
    ∃ hP, S' = S.pullback ho hji hj hP := by
  have hJ : S'.J = pullbackJ j S.J := funext fun y => ContinuousLinearMap.ext fun v =>
    (isInvertible_mfderiv_of_preserves ho y).injective ((h y v).trans
      (mfderiv_pullbackJ ho S.J y v).symm)
  refine ⟨fun y hy => S'.isInterior y ((S'.mem_punctures_iff y).2 ?_), eq_of_J_eq hJ⟩
  rw [hJ, pullbackJ, (S.mem_punctures_iff _).1 hy, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]

end FloerAnalysis.AlmostComplexPair
