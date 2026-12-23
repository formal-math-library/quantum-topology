/-
Commutators of cone elements of hyperbolic triangle groups.
-/
import Canon.Lemmas.GroupTheory.TriangleTorsion
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Hyperbolic
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Commutators in hyperbolic triangles

Two rotations about different points of the hyperbolic plane have a commutator of trace more than
two: for `X = x A + y` and `Y = z B + w` of determinant one it is
`2 + (x z)² (tr A² + tr B² + tr (A B)² - tr A tr B tr (A B) - 4)`, and for the two cones of a
triangle with angle sum less than `π` the last factor is positive.  So the commutator of
non-trivial powers of two different cones of a hyperbolic triangle group has infinite order.

## Main results

* `Manifold3.SeifertIsotopy.trace_commutator_smul_add`
* `Manifold3.SeifertIsotopy.not_isOfFinOrder_commutator_cone`
-/

open Matrix Real
open scoped commutatorElement

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.SeifertClass

/-- The trace of a commutator in the algebra of two matrices. -/
theorem trace_commutator_smul_add {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (x y z w : R) :
    ((x • A + y • 1) * (z • B + w • 1) * adjugate (x • A + y • 1) *
        adjugate (z • B + w • 1)).trace =
      2 * (x • A + y • 1).det * (z • B + w • 1).det +
        (x * z) ^ 2 * (A.trace ^ 2 * B.det + B.trace ^ 2 * A.det + (A * B).trace ^ 2 -
          A.trace * B.trace * (A * B).trace - 4 * A.det * B.det) := by
  simp [trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A power of a matrix of determinant one and trace `2 cos θ` is in the span of it and one. -/
theorem exists_pow_eq_smul_add {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) {θ : ℝ}
    (htr : M.trace = ((2 * cos θ : ℝ) : ℂ)) (hθ : sin θ ≠ 0) (k : ℕ) :
    ∃ y : ℂ, M ^ k = ((sin (k * θ) / sin θ : ℝ) : ℂ) • M + y • 1 := by
  suffices h : M ^ k = ((sin (k * θ) / sin θ : ℝ) : ℂ) • M +
      (-(sin ((k - 1) * θ) / sin θ : ℝ) : ℂ) • 1 from ⟨_, h⟩
  induction k with
  | zero => simp [hθ]
  | succ k ih =>
    have hsq : M * M = ((2 * cos θ : ℝ) : ℂ) • M - 1 := by
      rw [← htr]
      rw [det_fin_two] at hM
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.trace] <;>
        first | ring1 | linear_combination hM | linear_combination -hM
    have hrec : sin (((k : ℝ) + 1) * θ) = 2 * cos θ * sin (k * θ) - sin (((k : ℝ) - 1) * θ) := by
      rw [show ((k : ℝ) + 1) * θ = k * θ + θ by ring, show ((k : ℝ) - 1) * θ = k * θ - θ by ring,
        sin_add, sin_sub]
      ring
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hsq]
    push_cast
    rw [add_sub_cancel_right, show (Complex.sin (((k : ℂ) + 1) * (θ : ℂ))) =
      ((sin (((k : ℝ) + 1) * θ) : ℝ) : ℂ) by push_cast; rfl, hrec]
    push_cast
    match_scalars <;> ring

/-- A power with a period is one with an exponent less than the period. -/
theorem exists_lt_pow_eq_zpow {G : Type*} [Group G] {a : G} {p : ℕ} (hp : 0 < p) (ha : a ^ p = 1)
    {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : ∃ k : ℕ, 0 < k ∧ k < p ∧ a ^ k = a ^ m := by
  have h0 : m % (p : ℤ) ≠ 0 := fun h => hm (Int.dvd_of_emod_eq_zero h)
  have h1 := Int.emod_nonneg m (b := (p : ℤ)) (by omega)
  have h2 := Int.emod_lt_of_pos m (b := (p : ℤ)) (by omega)
  refine ⟨(m % (p : ℤ)).toNat, by omega, by omega, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h1, Int.emod_def, zpow_sub, zpow_mul, zpow_natCast, ha,
    _root_.one_zpow, inv_one, mul_one]

/-- **Two rotations of a hyperbolic triangle**: every commutator of non-trivial powers has
infinite order. -/
theorem exists_triangle_commutator {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) :
    ∃ (G : Type) (_ : Group G) (a b : G), a ^ α 0 = 1 ∧ b ^ α 1 = 1 ∧ (a * b) ^ α 2 = 1 ∧
      ∀ m n : ℕ, 0 < m → m < α 0 → 0 < n → n < α 1 → ¬ IsOfFinOrder ⁅a ^ m, b ^ n⁆ := by
  have hlt := angle_sum_lt hα hsum
  obtain ⟨ha0, -, hsa, hca⟩ := angle_mem hα 0
  obtain ⟨hb0, -, hsb, hcb⟩ := angle_mem hα 1
  obtain ⟨hc0, -, -, hcc⟩ := angle_mem hα 2
  have hζ : ∀ i, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 →
      M.trace = ((2 * cos (π / α i) : ℝ) : ℂ) → M ^ α i = -1 := fun i M hM htr => by
    have hn0 : (α i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hα i; omega)
    refine Matrix.pow_eq_neg_one_of_trace_eq M hM (ζ := Complex.exp (π * Complex.I / α i)) ?_
      (fun h2 => ?_) ?_
    · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_pi_mul_I]
    · rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
      obtain ⟨k, hk⟩ := h2
      have h1 : (k : ℂ) * α i = 1 := by
        have hπ : (π : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero) Complex.I_ne_zero
        field_simp at hk
        linear_combination -hk / 2
      have h3 : k * (α i : ℤ) = 1 := by exact_mod_cast h1
      have := hα i
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨-, h4⟩ | ⟨-, h4⟩ <;> omega
    · rw [htr, ← Complex.exp_neg,
        show ((π : ℂ) * Complex.I / α i) = ((π / α i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← neg_mul, Complex.ofReal_mul, Complex.ofReal_cos]
      push_cast
      rw [← Complex.two_cos]
  set u := π / α 0
  set v := π / α 1
  set ca := cos u
  set cb := cos v
  set cr := cos (π / α 2)
  set Q : ℝ := (2 * ca * cb + 2 * cr) / sin u
  have hQ : Q * sin u = 2 * ca * cb + 2 * cr := div_mul_cancel₀ _ hsa.ne'
  have hF : 0 < ca ^ 2 + cb ^ 2 + cr ^ 2 + 2 * ca * cb * cr - 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi hc0.le (by linarith : π - (u + v) ≤ π) (by linarith)
    rw [cos_pi_sub, cos_add] at h
    have h2 : (sin u * sin v) ^ 2 < (cr + ca * cb) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (mul_pos hsa hsb).le two_ne_zero
    rw [mul_pow, sin_sq, sin_sq] at h2
    linarith
  let A : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨TriangleTorsion.rotation u, TriangleTorsion.det_rotation u⟩
  let B : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![(cb : ℂ) + sin v * Complex.I, 0; (Q : ℂ), (cb : ℂ) - sin v * Complex.I], by
      have h1 := congrArg (fun x : ℝ => (x : ℂ)) (sin_sq_add_cos_sq v)
      simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h1
      rw [det_fin_two_of]
      linear_combination h1 - ((sin v : ℝ) : ℂ) ^ 2 * Complex.I_sq⟩
  have htA : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 * ca : ℝ) : ℂ) := by
    simp [A, ca, TriangleTorsion.rotation, trace_fin_two]
    ring
  have htB : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 * cb : ℝ) : ℂ) := by
    simp [B, trace_fin_two]
    ring
  have htAB : ((A * B : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      -((2 * cr : ℝ) : ℂ) := by
    rw [SpecialLinearGroup.coe_mul]
    simp [A, B, TriangleTorsion.rotation, trace_fin_two]
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) hQ
    simp only [ca, cb, cr] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination -h1
  refine ⟨MulAut (SpecialLinearGroup (Fin 2) ℂ), inferInstance, MulAut.conj A, MulAut.conj B,
    ?_, ?_, ?_, fun m n hm hm' hn hn' hfin => ?_⟩
  · rw [← map_pow]
    refine TriangleTorsion.conj_eq_one (c := -1) ?_
    rw [SpecialLinearGroup.coe_pow, hζ 0 _ A.2 htA, neg_one_smul]
  · rw [← map_pow]
    refine TriangleTorsion.conj_eq_one (c := -1) ?_
    rw [SpecialLinearGroup.coe_pow, hζ 1 _ B.2 htB, neg_one_smul]
  · rw [← map_mul, ← map_pow]
    refine TriangleTorsion.conj_eq_one (c := (-1) ^ α 2 * -1) ?_
    have hneg := hζ 2 (-((A * B : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
      (by rw [det_neg, (A * B).2]; simp) (by rw [trace_neg, htAB, neg_neg])
    rw [SpecialLinearGroup.coe_pow, ← neg_neg ((A * B : SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ), neg_pow, hneg]
    rcases Nat.even_or_odd (α 2) with e | e <;> simp [e.neg_one_pow]
  · rw [← map_pow, ← map_pow, commutatorElement_def, ← map_inv, ← map_inv, ← map_mul, ← map_mul,
      ← map_mul] at hfin
    obtain ⟨N, hN, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← map_pow] at hpow
    obtain ⟨y, hy⟩ := exists_pow_eq_smul_add A.2 htA hsa.ne' m
    obtain ⟨w, hw⟩ := exists_pow_eq_smul_add B.2 htB hsb.ne' n
    have hdetA : ((A : Matrix (Fin 2) (Fin 2) ℂ) ^ m).det = 1 := by rw [det_pow, A.2, one_pow]
    have hdetB : ((B : Matrix (Fin 2) (Fin 2) ℂ) ^ n).det = 1 := by rw [det_pow, B.2, one_pow]
    set x := sin (m * u) / sin u
    set z := sin (n * v) / sin v
    have hpos : ∀ (k : ℕ) (i : Fin 3), 0 < k → k < α i → 0 < sin (k * (π / α i)) := by
      intro k i h h'
      have hk : (0 : ℝ) < k := by exact_mod_cast h
      have hk' : (k : ℝ) < α i := by exact_mod_cast h'
      refine sin_pos_of_pos_of_lt_pi (mul_pos hk (angle_mem hα i).1) ?_
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      exact (mul_lt_mul_of_pos_right hk' pi_pos).trans_eq (mul_comm _ _)
    have hx : 0 < x := div_pos (hpos m 0 hm hm') hsa
    have hz : 0 < z := div_pos (hpos n 1 hn hn') hsb
    set T := 2 + (x * z) ^ 2 * (4 * (ca ^ 2 + cb ^ 2 + cr ^ 2 + 2 * ca * cb * cr - 1)) with hT
    have h2 : 2 < T := by
      have : 0 < (x * z) ^ 2 * (4 * (ca ^ 2 + cb ^ 2 + cr ^ 2 + 2 * ca * cb * cr - 1)) := by
        positivity
      linarith
    have htr : ((A ^ m * B ^ n * (A ^ m)⁻¹ * (B ^ n)⁻¹ : SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).trace = (T : ℂ) := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_pow,
        SpecialLinearGroup.coe_pow]
      rw [hy, hw, trace_commutator_smul_add, ← hy, ← hw, hdetA, hdetB, A.2, B.2, htA, htB,
        ← SpecialLinearGroup.coe_mul, htAB, hT]
      push_cast
      ring
    obtain ⟨T', hT', h2'⟩ := TriangleTorsion.two_lt_trace_pow
      (A ^ m * B ^ n * (A ^ m)⁻¹ * (B ^ n)⁻¹).2 htr h2 hN
    rcases TriangleTorsion.trace_of_conj_eq_one hpow with e | e <;>
      rw [SpecialLinearGroup.coe_pow, hT'] at e <;>
      replace e := congrArg Complex.re e <;> simp at e <;> linarith

/-- The commutator of powers of one cone and the next has infinite order. -/
theorem not_isOfFinOrder_commutator_succ {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) (i : Fin 3) {m n : ℤ}
    (hm : ¬ (α i : ℤ) ∣ m) (hn : ¬ (α (i + 1) : ℤ) ∣ n) :
    ¬ IsOfFinOrder ⁅triangleCone α i ^ m, triangleCone α (i + 1) ^ n⁆ := by
  obtain ⟨G, _, a, b, ha, hb, hab, h⟩ := exists_triangle_commutator (α := fun t => α (i + t))
    (fun t => hα _) (by fin_cases i <;> simp <;> linarith)
  simp only [add_zero] at ha hb hab h
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 0) (α := α) (G := G)
    (Sum.elim (fun t => ![a, b, (a * b)⁻¹] (t - i)) fun p : Fin 0 × Bool => p.1.elim0)
    (fun t => by
      obtain ⟨s, rfl⟩ : ∃ s, t = i + s := ⟨t - i, (add_sub_cancel i t).symm⟩
      show ![a, b, (a * b)⁻¹] (i + s - i) ^ α (i + s) = 1
      rw [add_sub_cancel_left]
      fin_cases s
      · simpa using ha
      · simpa using hb
      · show ((a * b)⁻¹) ^ α (i + 2) = 1
        rw [inv_pow, inv_eq_one]
        simpa using hab)
    (by fin_cases i <;> simp [cone, surfaceWord, List.ofFn_succ])
  have h0 : φ (triangleCone α i) = a := by rw [hφ]; simp [cone]
  have h1 : φ (triangleCone α (i + 1)) = b := by rw [hφ]; simp [cone]
  obtain ⟨k, hk, hk', hka⟩ := exists_lt_pow_eq_zpow (by have := hα i; omega) ha hm
  obtain ⟨l, hl, hl', hlb⟩ := exists_lt_pow_eq_zpow (by have := hα (i + 1); omega) hb hn
  intro hfin
  refine h k l hk hk' hl hl' ?_
  have := φ.isOfFinOrder hfin
  rwa [map_commutatorElement, map_zpow, map_zpow, h0, h1, ← hka, ← hlb] at this

/-- **The commutator of non-trivial powers of two cones of a hyperbolic triangle group has
infinite order.** -/
theorem not_isOfFinOrder_commutator_cone {α : Fin 3 → ℕ} (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 < α 0 * α 1 * α 2) {i j : Fin 3} (hij : i ≠ j)
    {m n : ℤ} (hm : ¬ (α i : ℤ) ∣ m) (hn : ¬ (α j : ℤ) ∣ n) :
    ¬ IsOfFinOrder ⁅triangleCone α i ^ m, triangleCone α j ^ n⁆ := by
  have hcases : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  rcases hcases i j hij with rfl | rfl
  · exact not_isOfFinOrder_commutator_succ hα hsum i hm hn
  · rw [← commutatorElement_inv, isOfFinOrder_inv_iff]
    exact not_isOfFinOrder_commutator_succ hα hsum j hn hm

end Manifold3.SeifertIsotopy
