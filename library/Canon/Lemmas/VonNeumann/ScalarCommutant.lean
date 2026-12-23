import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.OrthogonalProjections
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Dualizable modules over a von Neumann algebra

A Hilbert space with a right action that has a dual over the scalars has a finite-dimensional
commutant: the expectation of the triangle equation is a state that is at least `1 / C` on every
nonzero projection.

## Main results

* `VonNeumannAlgebra.Bimodule.IsTriangle.finiteDimensional_rightCommutant`: the statement.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}
  {XY : RelativeTensorProduct T X Y} {YX : RelativeTensorProduct S Y X}
  {r : XY.toBimodule ⟶ S.toBimodule} {s : T.toBimodule ⟶ YX.toBimodule}

/-- Over scalar left algebra a triangle equation bounds the commutant of the right action. -/
theorem IsTriangle.finiteDimensional_rightCommutant (h : IsTriangle XY YX r s)
    (hM : IsScalar M) : FiniteDimensional ℂ X.rightCommutant.toStarSubalgebra := by
  classical
  obtain ⟨E, C, ⟨-, hrange, hadd, -, hpos, -, hfix⟩, -, -, hC, hineq⟩ :=
    h.exists_expectation_leftImage
  refine finiteDimensional_of_card_orthogonal_le _ ⌊C⌋₊ fun t ht ho => Nat.le_floor ?_
  have hscalar : ∀ a ∈ X.rightCommutant, ∃ c : ℂ, E a = c • 1 := fun a ha => by
    obtain ⟨m, hm⟩ := IsNormalMap.mem_range.1 (hrange a ha)
    obtain ⟨c, rfl⟩ := hM m
    exact ⟨c, by rw [← hm, map_smul, map_one]⟩
  let c : (X.space →L[ℂ] X.space) → ℂ := fun a =>
    if ha : a ∈ X.rightCommutant then (hscalar a ha).choose else 0
  have hc : ∀ a ∈ X.rightCommutant, E a = c a • 1 := fun a ha => by
    simp only [c, dif_pos ha]
    exact (hscalar a ha).choose_spec
  rcases t.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [hC.le]
  -- a unit vector in the range of each projection
  have hu : ∀ p : t, ∃ u : X.space, ‖u‖ = 1 ∧ (p : X.space →L[ℂ] X.space) u = u := fun p => by
    obtain ⟨v, hv⟩ : ∃ v, (p : X.space →L[ℂ] X.space) v ≠ 0 := by
      by_contra hne
      push Not at hne
      exact (ht p p.2).2.2 (ContinuousLinearMap.ext fun v => by rw [hne, zero_apply])
    refine ⟨(‖(p : X.space →L[ℂ] X.space) v‖⁻¹ : ℂ) • (p : X.space →L[ℂ] X.space) v,
      by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)], ?_⟩
    rw [map_smul, ← mul_apply_eq_comp, (ht p p.2).2.1.isIdempotentElem.eq]
  choose u hu1 hu using hu
  let e : Fin t.card ≃ t := t.equivFin.symm
  have key := hineq t.card (fun i => (e i : X.space →L[ℂ] X.space))
    (fun i => (ht _ (e i).2).1) (fun i => u (e i))
  -- orthogonality
  have horth : ∀ i j, star (e i : X.space →L[ℂ] X.space) * (e j : X.space →L[ℂ] X.space) =
      if i = j then (e i : X.space →L[ℂ] X.space) else 0 := fun i j => by
    rw [(ht _ (e i).2).2.1.isSelfAdjoint.star_eq]
    split_ifs with hij
    · rw [hij, (ht _ (e j).2).2.1.isIdempotentElem.eq]
    · exact ho _ (e i).2 _ (e j).2 fun he => hij (e.injective (Subtype.ext he))
  have hE0 : E 0 = 0 := by
    have h0 := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero] at h0
    exact add_left_cancel (a := E 0) ((add_zero _).trans h0).symm
  have hlhs : (‖∑ i, (e i : X.space →L[ℂ] X.space) (u (e i))‖ ^ 2 : ℝ) = t.card := by
    have horth' : ∀ i j, i ≠ j → ⟪u (e i), u (e j)⟫_ℂ = 0 := fun i j hij => by
      rw [← hu (e j), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint,
        (ht _ (e j).2).2.1.isSelfAdjoint.star_eq, ← hu (e i), ← mul_apply_eq_comp,
        ho _ (e j).2 _ (e i).2 fun he => hij (e.injective (Subtype.ext he.symm)), zero_apply,
        inner_zero_left]
    simp only [hu]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    simp only [inner_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hji => horth' i j hji.symm)
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [inner_self_eq_norm_sq_to_K, hu1]
  have hrhs : (∑ i, ∑ j, ⟪u (e i), E (star (e i : X.space →L[ℂ] X.space) *
      (e j : X.space →L[ℂ] X.space)) (u (e j))⟫_ℂ) = ∑ i, c (e i : X.space →L[ℂ] X.space) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [horth, if_neg hji.symm, hE0, zero_apply, inner_zero_right])
      (fun hi => absurd (Finset.mem_univ i) hi), horth, if_pos rfl, hc _ (ht _ (e i).2).1,
      smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hu1]
    simp
  -- the state is at most one on the sum
  have hsum : (∑ i, c (e i : X.space →L[ℂ] X.space)).re ≤ 1 := by
    set P := ∑ i, (e i : X.space →L[ℂ] X.space) with hP
    have hPmem : P ∈ X.rightCommutant := sum_mem fun i _ => (ht _ (e i).2).1
    have hEsum : ∀ (w : Finset (Fin t.card)), E (∑ i ∈ w, (e i : X.space →L[ℂ] X.space)) =
        ∑ i ∈ w, c (e i : X.space →L[ℂ] X.space) • 1 := fun w => by
      induction w using Finset.induction_on with
      | empty => simpa using hE0
      | insert i w hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          hadd _ (ht _ (e i).2).1 _ (sum_mem fun j _ => (ht _ (e j).2).1), ih,
          hc _ (ht _ (e i).2).1]
    have hQ : 0 ≤ 1 - P := by
      refine IsStarProjection.nonneg ⟨?_, ?_⟩
      · refine IsIdempotentElem.one_sub ?_
        show P * P = P
        rw [hP, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => ho _ (e i).2 _ (e j).2
          fun he => hji (e.injective (Subtype.ext he.symm)))
          (fun hi => absurd (Finset.mem_univ i) hi), (ht _ (e i).2).2.1.isIdempotentElem.eq]
      · exact (IsSelfAdjoint.one _).sub (isSelfAdjoint_sum _ fun i _ =>
          (ht _ (e i).2).2.1.isSelfAdjoint)
    have h1 : E 1 = 1 := hfix 1 (one_mem _)
    have hsub : E (1 - P) = (1 - ∑ i, c (e i : X.space →L[ℂ] X.space)) • 1 := by
      have h2 := hadd _ (sub_mem (one_mem X.rightCommutant) hPmem) _ hPmem
      rw [sub_add_cancel, h1] at h2
      rw [eq_sub_of_add_eq h2.symm, hEsum, ← Finset.sum_smul, sub_smul, one_smul]
    have hnn := (ContinuousLinearMap.nonneg_iff_isPositive _).1
      (hsub ▸ hpos _ (sub_mem (one_mem X.rightCommutant) hPmem) hQ)
    have h3 := hnn.inner_nonneg_right (u ⟨p₀, hp₀⟩)
    rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, hu1] at h3
    have h4 := (Complex.nonneg_iff.1 h3).1
    simp at h4
    simpa using h4
  rw [hlhs, hrhs] at key
  exact key.trans (mul_le_of_le_one_right hC.le hsum)

end VonNeumannAlgebra.Bimodule
