import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpIntegral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle

/-!
# The inverse of the integral of the hump

An inverse `ν` of the integral of the hump starts with the empty circle, and the crossed pair has
coefficient `-k / 24` in `ν ^ k`.
-/

noncomputable section

namespace Canon.FiniteType

open Kontsevich

/-- An inverse of the integral of the hump starts with the empty circle. -/
theorem component_zero_nu {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1) :
    UnframedCircleSeries.component ℂ 0 ν = ChordSpace.circleOne := by
  have h := congrArg (UnframedCircleSeries.component ℂ 0) hν
  rw [UnframedCircleSeries.component_mul', Finset.sum_eq_single ⟨(0, 0), by simp⟩
    (fun p _ hp => absurd (Subtype.ext (by
      have := Finset.mem_antidiagonal.1 p.2
      exact Prod.ext (by simp; omega) (by simp; omega))) hp)
    (fun h => absurd (Finset.mem_attach _ _) h),
    Link.mk_zero_of_isKontsevichIntegral hH, ChordSpace.connectSumAt_circleOne, component_one,
    trivialSeries, ofDiagram_noChords] at h
  exact h

/-- In degree two the crossed pair is additive on series that start with the empty circle. -/
theorem crossedCoeff_component_two_mul {x y : UnframedCircleSeries ℂ}
    (hx : UnframedCircleSeries.component ℂ 0 x = ChordSpace.circleOne)
    (hy : UnframedCircleSeries.component ℂ 0 y = ChordSpace.circleOne) :
    crossedCoeff (UnframedCircleSeries.component ℂ 2 (x * y)) =
      crossedCoeff (UnframedCircleSeries.component ℂ 2 x) +
        crossedCoeff (UnframedCircleSeries.component ℂ 2 y) := by
  have hmem : ∀ z : UnframedCircleSeries ℂ,
      UnframedCircleSeries.component ℂ 0 z = ChordSpace.circleOne →
      z - 1 ∈ GradedCompletion.degreeGE 2 := fun z hz k hk => by
    have hc : UnframedCircleSeries.component ℂ k (z - 1) = 0 := by
      rw [map_sub, component_one]
      interval_cases k
      · rw [hz, trivialSeries, ofDiagram_noChords, sub_self]
      · exact eq_zero_degree_one _
    rw [← UnframedCircleSeries.lof_component, hc, map_zero]
  have h4 : UnframedCircleSeries.component ℂ 2 ((x - 1) * (y - 1)) = 0 := by
    show DirectSum.component ℂ ℕ _ 2 _ = _
    rw [GradedCompletion.mul_mem_degreeGE (hmem x hx) (hmem y hy) 2 (by norm_num), map_zero]
  rw [show x * y = x + y - 1 + (x - 1) * (y - 1) by ring, map_add, h4, add_zero, map_sub,
    map_add, map_sub, map_add, component_one, trivialSeries, map_zero, sub_zero]

/-- In an inverse of the integral of the hump, to the power `k`, the crossed pair has coefficient
`-k / 24`. -/
theorem crossedCoeff_component_two_pow {H : ∀ m, ChordSpace ℂ Skeleton.circle m}
    {ν : UnframedCircleSeries ℂ} (hH : hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) (k : ℕ) :
    crossedCoeff (UnframedCircleSeries.component ℂ 2 (ν ^ k)) = -(k / 24) := by
  have h0 := component_zero_nu hH hν
  have h1 : crossedCoeff (UnframedCircleSeries.component ℂ 2 ν) = -(1 / 24) := by
    have h := crossedCoeff_component_two_mul h0 (Link.mk_zero_of_isKontsevichIntegral hH)
    rw [hν, component_one, trivialSeries, map_zero, UnframedCircleSeries.component_mk,
      crossedCoeff_hump hH] at h
    linear_combination -h
  induction k with
  | zero => simp [component_one, trivialSeries]
  | succ k ih =>
    rw [pow_succ, crossedCoeff_component_two_mul (UnframedCircleSeries.component_zero_pow h0 k) h0,
      ih, h1]
    push_cast
    ring

end Canon.FiniteType

end
