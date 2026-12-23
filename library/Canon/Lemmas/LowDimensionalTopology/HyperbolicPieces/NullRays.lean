/-
Null rays, their horoballs, and the translations at them.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Translations

/-!
# Null rays

Two future null vectors are orthogonal exactly when they are proportional, a horoball inside
another has the same null ray, and a translation along a vector of negative square fixes only
the null ray that it is based at.  An isometry carries translations to translations.

## Main results

* `LowDimensionalTopology.IsFutureNull.exists_smul_eq`, `LowDimensionalTopology.lorentzProd_eq_zero_of_subset`.
* `LowDimensionalTopology.IsTranslation.lorentzProd_eq_zero_of_fix`, `LowDimensionalTopology.IsTranslation.conj`.
-/

open Real Set Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology

variable {d : ℕ}

theorem IsFutureNull.smul {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))} (hn : IsFutureNull n) {a : ℝ}
    (ha : 0 < a) :
    IsFutureNull (a • n) :=
  ⟨by simp [hn.1], by simpa using mul_pos ha hn.2⟩

/-- Orthogonal future null vectors are proportional. -/
theorem IsFutureNull.exists_smul_eq {n m : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : IsFutureNull n) (hm : IsFutureNull m)
    (h : lorentzProd n m = 0) : ∃ a : ℝ, 0 < a ∧ m = a • n := by
  refine ⟨m.1 / n.1, div_pos hm.2 hn.2, ?_⟩
  have h2 : ⟪n.2, m.2⟫ = n.1 * m.1 := by
    rw [lorentzProd_apply] at h
    linarith
  have h3 : ‖m.2 - (m.1 / n.1) • n.2‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm n.2, h2, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hn.norm_eq, hm.norm_eq]
    field_simp [hn.2.ne']
    ring
  refine Prod.ext ?_ ?_
  · simp [div_mul_cancel₀ _ hn.2.ne']
  · simpa [sub_eq_zero] using h3

/-- The null vectors of nested horoballs are orthogonal. -/
theorem lorentzProd_eq_zero_of_subset {n m : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : IsFutureNull n) (hm : IsFutureNull m)
    (h : horoball m ⊆ horoball n) : lorentzProd n m = 0 := by
  by_contra hne
  have hpos : 0 < lorentzProd n m := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne)
    rw [lorentzProd_apply, sub_nonneg]
    exact (real_inner_le_norm _ _).trans_eq (by rw [hn.norm_eq, hm.norm_eq])
  set P := lorentzProd n m with hP
  -- a point of the geodesic between the two rays, deep at `m`
  set t : ℝ := max 1 P with ht
  have ht0 : 0 < t := one_pos.trans_le (le_max_left _ _)
  set z : (ℝ × EuclideanSpace ℝ (Fin (d + 1))) := (t / P) • m + (1 / (2 * t)) • n with hz
  have hzz : lorentzProd z z = 1 := by
    simp only [hz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hn.1, hm.1, lorentzProd_comm m n, ← hP]
    field_simp
    ring
  obtain ⟨x, hx⟩ := isModel_coord.exists_lift_eq hzz
      (p := (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos)) (by
    rw [show lift (coord (mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos)) = hyperboloid
        ((mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos) : HalfSpaceModel d) from rfl,
        hyperboloid_base,
      lorentzProd_apply]
    simp only [hz, inner_zero_right, sub_zero, mul_one, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_pos (mul_pos (div_pos ht0 hpos) hm.2) (mul_pos (by positivity) hn.2))
  have hxm : level x m = P / (2 * t) := by
    rw [level, show hyperboloid x = z from hx]
    simp only [hz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hm.1, ← hP]
    ring
  have hxn : level x n = t := by
    rw [level, show hyperboloid x = z from hx]
    simp only [hz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hn.1, lorentzProd_comm m n, ← hP]
    field_simp
    ring
  have hmem : level x n < 1 := h (by
    rw [mem_horoball, hxm, div_lt_one (by positivity)]
    linarith [le_max_right 1 P])
  linarith [le_max_left 1 P, hxn ▸ hmem]

/-- Horoballs of proportional null vectors meet. -/
theorem inter_horoball_nonempty_of_eq_smul {n : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : IsFutureNull n) {a : ℝ} (ha : 0 < a) :
    (horoball n ∩ horoball (a • n) : Set (HalfSpaceModel d)).Nonempty := by
  set o : HalfSpaceModel d := mk' (0 : EuclideanSpace ℝ (Fin d)) 1 one_pos
  obtain ⟨x, -, hx⟩ := exists_mem_ball_horoball (hn.smul (show (0 : ℝ) < 1 + a by linarith))
    (x := o) (R := |log (level o ((1 + a) • n))| + 1) (by positivity) (by
      have hpos := (hn.smul (show (0 : ℝ) < 1 + a by linarith)).level_pos o
      calc level o ((1 + a) • n) = exp (log (level o ((1 + a) • n))) := (exp_log hpos).symm
        _ < _ := exp_lt_exp.2 (by linarith [le_abs_self (log (level o ((1 + a) • n)))]))
  have hlev := hn.level_pos x
  simp only [mem_horoball, level, map_smul, smul_eq_mul] at hx hlev
  refine ⟨x, ?_, ?_⟩
  · rw [mem_horoball, level]
    nlinarith [mul_pos ha hlev]
  · rw [mem_horoball, level, map_smul, smul_eq_mul]
    linarith

/-- A translation along a vector of negative square fixes only null vectors on its ray. -/
theorem IsTranslation.lorentzProd_eq_zero_of_fix {n b z : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hb : lorentzProd b n = 0) (hbb : lorentzProd b b < 0)
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    (hg : IsTranslation n b g) (hz : linearRep g z = z) : lorentzProd z n = 0 := by
  rw [hg] at hz
  have := congrArg (fun w => lorentzProd w b) hz
  simp only [translate, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, lorentzProd_comm n b, hb, mul_zero, sub_zero] at this
  have h2 : lorentzProd z n * lorentzProd b b = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_right hbb.ne

/-- An isometry carries translations to translations. -/
theorem IsTranslation.conj {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g)
    (Φ : HalfSpaceModel d ≃ᵢ HalfSpaceModel d) :
    IsTranslation (linearRep Φ n) (linearRep Φ b) (Φ * g * Φ⁻¹) := fun z => by
  obtain ⟨w, rfl⟩ : ∃ w, linearRep Φ w = z := ⟨linearRep Φ⁻¹ z, by
    simpa using linearRep_inv_apply Φ⁻¹ z⟩
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, linearRep_inv_apply, hg]
  simp only [translate, map_add, map_sub, map_smul, lorentzProd_linearRep]

/-- The displacement of a translation is small near its cusp. -/
theorem IsTranslation.exists_pos_forall_cosh_dist_lt {n b : (ℝ × EuclideanSpace ℝ (Fin (d + 1)))}
    (hn : IsFutureNull n)
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation n b g) {c : ℝ} (hc : 1 < c) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ horoball (a • n), cosh (dist (g x) x) < c := by
  refine ⟨√((|lorentzProd b b| + 1) / (2 * (c - 1))), ?_, fun x hx => ?_⟩
  · have : 0 < c - 1 := sub_pos.2 hc
    positivity
  rw [mem_horoball, level, map_smul, smul_eq_mul] at hx
  have hlev : 0 < level x n := hn.level_pos x
  rw [hg.cosh_dist]
  have hsq : (|lorentzProd b b| + 1) / (2 * (c - 1)) * level x n ^ 2 < 1 := by
    have h0 : 0 ≤ (|lorentzProd b b| + 1) / (2 * (c - 1)) := by
      have : 0 < c - 1 := sub_pos.2 hc
      positivity
    have := pow_lt_one₀ (by positivity) hx two_ne_zero
    rwa [mul_pow, sq_sqrt h0] at this
  rw [div_mul_eq_mul_div, div_lt_one (by linarith)] at hsq
  nlinarith [neg_abs_le (lorentzProd b b), sq_nonneg (level x n), pow_pos hlev 2]

end LowDimensionalTopology
