/-
Quasi-axes of elements of cocompact groups of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.FixedPoint
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse

/-!
# Quasi-axes

In a free, discrete, cobounded group of isometries of hyperbolic 3-space a nontrivial element that
preserves orientation is loxodromic, and the square of every element preserves orientation.  Hence
for every element `g` of infinite order the orbit points of `(g²)ⁿ` and `(g²)⁻ⁿ` make bounded
products at the base point and run off to infinity.

## Main results

* `LowDimensionalTopology.exists_conj_dilation_of_ne_one`
* `LowDimensionalTopology.exists_quasiAxis`
-/

open Metric.FourPoint Matrix Hyperbolic Hyperbolic.UpperHalfSpace

namespace LowDimensionalTopology

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D : ℝ}

/-- A nontrivial orientation-preserving element of a free, discrete, cobounded group is
loxodromic. -/
theorem exists_conj_dilation_of_ne_one (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) {g : G} (hg : g ≠ 1)
    {A : SpecialLinearGroup (Fin 2) ℂ} (hA : φ g = moebius A) :
    ∃ (u : ℂ) (P : SpecialLinearGroup (Fin 2) ℂ), 0 < u.re ∧
      φ g = moebius P * moebius (affineMatrix u 0) * (moebius P)⁻¹ := by
  set tr := (A : Matrix (Fin 2) (Fin 2) ℂ).trace with htr_def
  by_cases htr : tr.im = 0 ∧ |tr.re| ≤ 2
  swap
  · obtain ⟨u, hu, P, hP⟩ := (exists_moebius_eq_conj_dilation_iff A).2 htr
    exact ⟨u, P, hu, hA.trans hP⟩
  exfalso
  rcases htr.2.lt_or_eq with hlt | heq
  · -- an elliptic element fixes a point
    obtain ⟨p, hp⟩ := (exists_smul_eq_self_iff A).2
      (Or.inr (Or.inr (by rw [← Matrix.trace_fin_two]; exact ⟨htr.1, hlt⟩)))
    exact hg (hfree g p (by rw [hA]; exact hp))
  -- a parabolic element moves high points very little
  obtain ⟨ε, hε, hdisp⟩ := exists_pos_le_dist_apply φ hD hfin hfree
  have h2 : tr = 2 ∨ tr = -2 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 heq with h | h
    · exact Or.inl (Complex.ext (by simp [h]) (by simp [htr.1]))
    · exact Or.inr (Complex.ext (by simp [h]) (by simp [htr.1]))
  have hne : moebius A ≠ 1 := fun h => hg (hfree g o (by rw [hA, h]; rfl))
  obtain ⟨P, hP⟩ := (exists_moebius_eq_conj_translation_iff A).2 ⟨hne, h2⟩
  set x := mk 0 (2 / ε) (by positivity) with hx
  have h4 := hdisp g hg (moebius P x)
  rw [hA, hP, ← IsometryEquiv.mul_apply, inv_mul_cancel_right, IsometryEquiv.mul_apply,
    (moebius P).dist_eq, moebius_affineMatrix_zero_one] at h4
  have h5 := sinh_half_dist x (translation 1 x)
  rw [translation_apply_z, translation_apply_t, hx, mk_z, mk_t] at h5
  simp at h5
  have h6 : dist x (translation 1 x) / 2 ≤ Real.sinh (dist x (translation 1 x) / 2) :=
    Real.self_le_sinh_iff.2 (by positivity)
  have h7 : Real.sinh (dist x (translation 1 x) / 2) = ε / 4 := by
    rw [hx, h5, Real.sqrt_mul_self (by positivity)]
    field_simp
    ring
  linarith

/-- The square of an element preserves orientation. -/
theorem exists_moebius_sq (g : G) : ∃ A, φ (g ^ 2) = moebius A := by
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection (φ g)
  · exact ⟨A * A, by rw [pow_two, map_mul, hA, map_mul]⟩
  · refine ⟨A * SpecialLinearGroup.map (starRingEnd ℂ) A, ?_⟩
    rw [pow_two, map_mul, hA, map_mul, ← reflection_mul_moebius_mul_reflection]
    simp only [mul_assoc]

/-- The square of an element of infinite order has a quasi-axis at every base point. -/
theorem exists_quasiAxis (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) {g : G} (hg : g ^ 2 ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, product o (φ ((g ^ 2) ^ n) o) (φ ((g ^ 2) ^ n)⁻¹ o) ≤ C) ∧
      ∀ r : ℝ, ∃ n : ℕ, r ≤ dist o (φ ((g ^ 2) ^ n) o) := by
  obtain ⟨A, hA⟩ := exists_moebius_sq φ g
  obtain ⟨u, P, hu, hP⟩ := exists_conj_dilation_of_ne_one φ hD hfin hfree hg hA
  set a := g ^ 2
  set x₀ := moebius P basePoint with hx₀
  have hpow : ∀ n : ℕ, φ (a ^ n) x₀ = moebius P (mk 0 (Real.exp (n * u.re)) (Real.exp_pos _)) ∧
      φ (a ^ n)⁻¹ x₀ = moebius P (mk 0 (Real.exp (-(n * u.re))) (Real.exp_pos _)) := by
    intro n
    have hval : ∀ v : ℂ, moebius (affineMatrix v 0) basePoint =
        mk 0 (Real.exp v.re) (Real.exp_pos _) := by
      intro v
      rw [moebius_apply]
      refine UpperHalfSpace.ext ?_ ?_ <;>
        simp [affineMatrix_smul_z, affineMatrix_smul_t, basePoint]
    have h1 : φ (a ^ n) = moebius P * moebius (affineMatrix (n * u) 0) * (moebius P)⁻¹ := by
      rw [map_pow, hP, conj_pow, moebius_affineMatrix_pow]
    have hinv : (moebius (affineMatrix (n * u) 0))⁻¹ = moebius (affineMatrix (-(n * u)) 0) := by
      rw [inv_eq_iff_mul_eq_one, ← map_mul, affineMatrix_mul, mul_zero, add_zero, add_neg_cancel,
        affineMatrix_zero_zero, map_one]
    have h2 : φ (a ^ n)⁻¹ = moebius P * moebius (affineMatrix (-(n * u)) 0) * (moebius P)⁻¹ := by
      rw [map_inv, h1, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, hinv, mul_assoc]
    constructor
    · rw [h1, hx₀, ← IsometryEquiv.mul_apply, inv_mul_cancel_right, IsometryEquiv.mul_apply, hval]
      simp
    · rw [h2, hx₀, ← IsometryEquiv.mul_apply, inv_mul_cancel_right, IsometryEquiv.mul_apply, hval]
      simp
  set c := dist o x₀ with hc
  have hbase : x₀ = moebius P (mk 0 1 one_pos) := rfl
  have hd : ∀ n : ℕ, dist x₀ (φ (a ^ n) x₀) = n * u.re ∧
      dist x₀ (φ (a ^ n)⁻¹ x₀) = n * u.re ∧
      dist (φ (a ^ n) x₀) (φ (a ^ n)⁻¹ x₀) = 2 * (n * u.re) := by
    intro n
    have h0 : (0 : ℝ) ≤ n * u.re := by positivity
    rw [(hpow n).1, (hpow n).2, hbase, (moebius P).dist_eq, (moebius P).dist_eq,
      (moebius P).dist_eq, dist_mk_mk_of_z_eq, dist_mk_mk_of_z_eq, dist_mk_mk_of_z_eq,
      div_one, div_one, Real.log_exp, Real.log_exp, abs_neg, abs_of_nonneg h0,
      ← Real.exp_sub, Real.log_exp, abs_of_nonpos (by linarith)]
    exact ⟨rfl, rfl, by ring⟩
  refine ⟨3 * c, by positivity, fun n => ?_, fun r => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hd n
    have e1 := (φ (a ^ n)).dist_eq o x₀
    have e2 := (φ (a ^ n)⁻¹).dist_eq o x₀
    simp only [product]
    linarith [dist_triangle4 o x₀ (φ (a ^ n) x₀) (φ (a ^ n) o),
      dist_triangle4 o x₀ (φ (a ^ n)⁻¹ x₀) (φ (a ^ n)⁻¹ o),
      dist_triangle4 (φ (a ^ n) x₀) (φ (a ^ n) o) (φ (a ^ n)⁻¹ o) (φ (a ^ n)⁻¹ x₀),
      dist_comm (φ (a ^ n) x₀) (φ (a ^ n) o), dist_comm (φ (a ^ n)⁻¹ x₀) (φ (a ^ n)⁻¹ o)]
  · obtain ⟨n, hn⟩ := exists_nat_ge ((r + 2 * c) / u.re)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ hu] at hn
    have e1 := (φ (a ^ n)).dist_eq o x₀
    linarith [(hd n).1, dist_triangle4 x₀ o (φ (a ^ n) o) (φ (a ^ n) x₀), dist_comm x₀ o]

end LowDimensionalTopology
