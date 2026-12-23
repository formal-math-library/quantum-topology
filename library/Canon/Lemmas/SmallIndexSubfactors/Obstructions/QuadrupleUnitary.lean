import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The unitary matrix at a quadruple point with two univalent branches

Let `u`, `a`, `x` be positive with `v ^ 2 = x * (a + u + 2 * x) = 1 + u * (a + 2 * x)`, the weights
at a quadruple point with two branches of weight `x` on both sides of a connection. Three
orthogonal rows of squared length `v ^ 2` with the squared moduli `u * a, *, a * x, a * x` and
`u * x, a * x, x * x, x * x` (twice) complete to a multiple of a unitary matrix, and the phases of
this matrix force `a = u` unless `u * a ≤ x ^ 2`.

## Main results

* `SmallIndexSubfactors.eq_of_quadruple_rows`: three such rows exist only if `a = u`.
-/

open Complex
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {u a x : ℝ}

/-- The phases of the matrix when the phases of the row and of the column of the middle branch
agree. -/
private theorem false_of_phases_aligned (hid : 1 + u * a + x * u - x * a = 2 * x ^ 2)
    (hlt : x ^ 2 < u * a) (hx : 0 < x) {q β γ l k : ℂ} (hβ : normSq β = 1) (hγ : normSq γ = 1)
    (hk : normSq k = 1) (hq : normSq q = 1 + 2 * x * (u - a))
    (h1 : 1 + q + x * (β + γ) = 0) (h2 : 1 + a * β + x * (l + k) = 0)
    (h3 : u + q * conj β + x * (β * conj l + γ * conj k) = 0) : False := by
  set w : ℂ := γ * conj β with hwdef
  set R : ℝ := 2 * β.re - (u - a - x) with hR
  have hββ : β * conj β = 1 := by rw [mul_conj, hβ, ofReal_one]
  have h2' := congrArg conj h2
  simp only [map_add, map_mul, map_one, map_zero, conj_ofReal] at h2'
  have hre : β + conj β = ((2 * β.re : ℝ) : ℂ) := Complex.add_conj β
  have hE : (x : ℂ) * conj k * (γ - β) = (R : ℂ) + x * w := by
    rw [hR, hwdef]
    push_cast at hre ⊢
    linear_combination h3 - conj β * h1 - β * h2' + ((x : ℂ) + a) * hββ + hre
  have hw : normSq w = 1 := by rw [hwdef, normSq_mul, normSq_conj, hγ, hβ, one_mul]
  have hE' := congrArg normSq hE
  rw [normSq_mul, normSq_mul, normSq_ofReal, normSq_conj, hk, normSq_sub, hγ, hβ] at hE'
  rw [normSq_apply] at hw hE'
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    zero_add, mul_one] at hE'
  have hsplit : (R + x * w.re - x * (1 - w.re)) * (R + x * w.re + x * (1 - w.re)) = 0 := by
    have hwre : γ.re * (conj β).re - γ.im * (conj β).im = w.re := by rw [hwdef, mul_re]
    rw [hwre] at hE'
    linear_combination -hE' - x ^ 2 * hw
  -- the sum over the column
  have hsum : β.re + γ.re + x * (1 + w.re) = u - a := by
    have hq' : q = -(1 + x * (β + γ)) := by linear_combination h1
    rw [hq', normSq_neg, normSq_apply] at hq
    simp only [normSq_apply] at hβ hγ
    simp only [hwdef, mul_re, mul_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
      conj_re, conj_im, zero_mul, sub_zero, add_zero, zero_add] at hq ⊢
    refine mul_left_cancel₀ hx.ne' ?_
    linear_combination (1 / 2 : ℝ) * hq - x ^ 2 / 2 * hβ - x ^ 2 / 2 * hγ
  -- a phase with real part `(u - a - 2 x) / 2` is impossible
  have key : ∀ z : ℂ, normSq z = 1 → 2 * z.re = u - a - 2 * x → False := by
    intro z hz hzre
    have h := normSq_nonneg (1 + (x : ℂ) * z)
    rw [normSq_apply] at hz h
    simp only [add_re, add_im, mul_re, mul_im, one_re, one_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, zero_add] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_of_eq hzre) hx.le]
  rcases mul_eq_zero.1 hsplit with h | h
  · exact key γ hγ (by rw [hR] at h; linarith)
  · exact key β hβ (by rw [hR] at h; linarith)

/-- **The phases of the matrix.** -/
private theorem eq_of_quadruple_phases (hid : 1 + u * a + x * u - x * a = 2 * x ^ 2)
    (hlt : x ^ 2 < u * a) (hx : 0 < x) {q β γ π₁ π₂ l k : ℂ} (hβ : normSq β = 1)
    (hγ : normSq γ = 1) (hπ₁ : normSq π₁ = 1) (hπ₂ : normSq π₂ = 1) (hl : normSq l = 1)
    (hk : normSq k = 1) (hq : normSq q = 1 + 2 * x * (u - a))
    (h1 : 1 + q + x * (β + γ) = 0) (h1' : 1 + q + x * (π₁ + π₂) = 0)
    (h2 : 1 + a * β + x * (l + k) = 0)
    (h3 : u + q * conj β + x * (π₁ * conj l + π₂ * conj k) = 0) : a = u := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  by_cases hS : β + γ = 0
  · rw [hS, mul_zero, add_zero] at h1
    rw [show q = -1 by linear_combination h1, normSq_neg, map_one] at hq
    nlinarith
  exfalso
  have hsum : π₁ + π₂ = β + γ := mul_left_cancel₀ hxc (by linear_combination h1' - h1)
  have inv : ∀ z : ℂ, normSq z = 1 → conj z * z = 1 := fun z hz => by
    rw [← normSq_eq_conj_mul_self, hz, ofReal_one]
  have e1 : conj (β + γ) * (β * γ) = β + γ := by
    rw [map_add]
    linear_combination γ * inv β hβ + β * inv γ hγ
  have e2 : conj (β + γ) * (π₁ * π₂) = β + γ := by
    rw [← hsum, map_add]
    linear_combination π₂ * inv π₁ hπ₁ + π₁ * inv π₂ hπ₂
  have hprod : π₁ * π₂ = β * γ := by
    refine mul_left_cancel₀ ?_ (e2.trans e1.symm)
    exact fun h => hS (by simpa using congrArg conj h)
  have hcases : (π₁ - β) * (π₁ - γ) = 0 := by linear_combination π₁ * hsum - hprod
  rcases mul_eq_zero.1 hcases with h | h
  · have e : π₁ = β := sub_eq_zero.1 h
    have e' : π₂ = γ := by linear_combination hsum - e
    rw [e, e'] at h3
    exact false_of_phases_aligned hid hlt hx hβ hγ hk hq h1 h2 h3
  · have e : π₁ = γ := sub_eq_zero.1 h
    have e' : π₂ = β := by linear_combination hsum - e
    rw [e, e'] at h3
    exact false_of_phases_aligned (l := k) hid hlt hx hβ hγ hl hq h1 (by linear_combination h2)
      (by linear_combination h3)

/-- Three orthogonal vectors of `ℂ⁴` of the same length extend to a multiple of a unitary
matrix. -/
theorem exists_fourth_row {c : ℝ} (hc : 0 < c) (M : Fin 3 → Fin 4 → ℂ)
    (hM : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then (c : ℂ) else 0) :
    ∃ w : Fin 4 → ℂ, (∀ i, ∑ j, M i j * conj (w j) = 0) ∧
      ∀ j l, conj (w j) * w l + ∑ i, conj (M i j) * M i l = if j = l then (c : ℂ) else 0 := by
  classical
  let f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun i j => conj (M i j))
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ LinearMap.ker f, z ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have hz' : ∀ i, ∑ j, conj (M i j) * z j = 0 := fun i => congrFun (LinearMap.mem_ker.1 hz) i
  have hS : 0 < ∑ j, normSq (z j) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
    exact Finset.sum_pos' (fun i _ => normSq_nonneg _) ⟨j, Finset.mem_univ j, normSq_pos.2 hj⟩
  set t : ℝ := √(c / ∑ j, normSq (z j))
  refine ⟨fun j => t * z j, ?_, ?_⟩
  · intro i
    have := congrArg conj (hz' i)
    simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at this
    simp only [map_mul, conj_ofReal, mul_left_comm (M i _) (t : ℂ), ← Finset.mul_sum, this,
      mul_zero]
  let W : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of (Fin.cons (fun j => (t : ℂ) * z j) M : Fin 4 → Fin 4 → ℂ)
  have hW : W * ((c : ℂ)⁻¹ • W.conjTranspose) = 1 := by
    ext i k
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 hc.ne')]
    simp only [Matrix.conjTranspose_apply, ← starRingEnd_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp only [W, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, map_mul, conj_ofReal,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.succ_inj, if_false, if_true, mul_zero]
    · calc ∑ j, (t : ℂ) * z j * ((t : ℂ) * conj (z j))
          = ((t * t * ∑ j, normSq (z j) : ℝ) : ℂ) := by
            push_cast [normSq_eq_conj_mul_self, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = (c : ℂ) * 1 := by
          rw [mul_one, Real.mul_self_sqrt (div_nonneg hc.le hS.le), div_mul_cancel₀ _ hS.ne']
    · simp only [mul_assoc, ← Finset.mul_sum]
      have := hz' k
      simp only [mul_comm (conj _)] at this
      rw [this, mul_zero]
    · have := congrArg conj (hz' i)
      simp only [map_sum, map_mul, Complex.conj_conj, map_zero] at this
      simp only [mul_left_comm (M i _) (t : ℂ), ← Finset.mul_sum, this, mul_zero]
    · rw [hM i k]
      split_ifs <;> simp
  intro j l
  have hW' : (c : ℂ)⁻¹ • W.conjTranspose * W = 1 := mul_eq_one_comm.1 hW
  have h := congrFun (congrFun hW' j) l
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 hc.ne'), Fin.sum_univ_succ] at h
  simpa [W, ← starRingEnd_apply, mul_ite] using h

/-- **Three rows at a quadruple point with two univalent branches.** -/
theorem eq_of_quadruple_rows {v rᵤ rₐ rₓ : ℝ} (hu : 0 < rᵤ) (ha : 0 < rₐ) (hx : 0 < rₓ)
    (hv : 0 < v) (heu : rᵤ ^ 2 = u) (hea : rₐ ^ 2 = a) (hex : rₓ ^ 2 = x)
    (hv₁ : v ^ 2 = x * (a + u + 2 * x)) (hv₂ : v ^ 2 = 1 + u * (a + 2 * x))
    (hlt : x ^ 2 < u * a) (M : Fin 3 → Fin 4 → ℂ)
    (hM : ∀ i k, ∑ j, M i j * conj (M k j) = if i = k then ((v ^ 2 : ℝ) : ℂ) else 0)
    (h00 : M 0 0 = (rᵤ * rₐ : ℝ)) (h10 : M 1 0 = (rᵤ * rₓ : ℝ)) (h20 : M 2 0 = (rᵤ * rₓ : ℝ))
    (h02 : normSq (M 0 2) = a * x) (h03 : normSq (M 0 3) = a * x)
    (h11 : normSq (M 1 1) = a * x) (h21 : normSq (M 2 1) = a * x)
    (h12 : normSq (M 1 2) = x ^ 2) (h13 : normSq (M 1 3) = x ^ 2)
    (h22 : normSq (M 2 2) = x ^ 2) (h23 : normSq (M 2 3) = x ^ 2) : a = u := by
  have hup : 0 < u := heu ▸ pow_pos hu 2
  have hap : 0 < a := hea ▸ pow_pos ha 2
  have hxp : 0 < x := hex ▸ pow_pos hx 2
  obtain ⟨w, hwM, hcol⟩ := exists_fourth_row (pow_pos hv 2) M hM
  -- the squared moduli of the first row and of the fourth
  have hdiag : ∀ j, normSq (w j) + ∑ i, normSq (M i j) = v ^ 2 := fun j => by
    have := hcol j j
    simp only [if_true, ← normSq_eq_conj_mul_self] at this
    exact_mod_cast this
  have h01 : normSq (M 0 1) = 1 + 2 * x * (u - a) := by
    have h := hM 0 0
    simp only [Fin.sum_univ_four, if_true, mul_conj] at h
    have h' : normSq (M 0 0) + normSq (M 0 1) + normSq (M 0 2) + normSq (M 0 3) = v ^ 2 := by
      exact_mod_cast h
    rw [h00, normSq_ofReal, h02, h03] at h'
    linear_combination h' + hv₂ - rₐ ^ 2 * heu - u * hea
  have w0 : normSq (w 0) = 1 := by
    have h := hdiag 0
    rw [Fin.sum_univ_three, h00, h10, h20, normSq_ofReal, normSq_ofReal] at h
    linear_combination h + hv₂ - (rₐ ^ 2 + 2 * rₓ ^ 2) * heu - u * hea - 2 * u * hex
  have w1 : normSq (w 1) = u * a := by
    have h := hdiag 1
    rw [Fin.sum_univ_three, h01, h11, h21] at h
    linear_combination h + hv₂
  have w2 : normSq (w 2) = u * x := by
    have h := hdiag 2
    rw [Fin.sum_univ_three, h02, h12, h22] at h
    linear_combination h + hv₁
  have w3 : normSq (w 3) = u * x := by
    have h := hdiag 3
    rw [Fin.sum_univ_three, h03, h13, h23] at h
    linear_combination h + hv₁
  -- phases making the fourth row positive
  set c₁ : ℂ := conj (w 1) * w 0 / ((rᵤ * rₐ : ℝ) : ℂ) with hc₁
  set c₂ : ℂ := conj (w 2) * w 0 / ((rᵤ * rₓ : ℝ) : ℂ) with hc₂
  set c₃ : ℂ := conj (w 3) * w 0 / ((rᵤ * rₓ : ℝ) : ℂ) with hc₃
  have cn : ∀ (z : ℂ) (r : ℝ), normSq z = r ^ 2 → 0 < r →
      normSq (conj z * w 0 / (r : ℂ)) = 1 := fun z r hz hr => by
    rw [normSq_div, normSq_mul, normSq_conj, hz, w0, normSq_ofReal]
    field_simp
  have hc₁n : normSq c₁ = 1 := cn _ _ (by rw [w1, mul_pow, heu, hea]) (mul_pos hu ha)
  have hc₂n : normSq c₂ = 1 := cn _ _ (by rw [w2, mul_pow, heu, hex]) (mul_pos hu hx)
  have hc₃n : normSq c₃ = 1 := cn _ _ (by rw [w3, mul_pow, heu, hex]) (mul_pos hu hx)
  have huc : (rᵤ : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  have hac : (rₐ : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hxc : (rₓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have ec₁ : conj (w 1) * w 0 = (rᵤ * rₐ : ℝ) * c₁ := by rw [hc₁]; push_cast; field_simp
  have ec₂ : conj (w 2) * w 0 = (rᵤ * rₓ : ℝ) * c₂ := by rw [hc₂]; push_cast; field_simp
  have ec₃ : conj (w 3) * w 0 = (rᵤ * rₓ : ℝ) * c₃ := by rw [hc₃]; push_cast; field_simp
  have hw00 : conj (w 0) * w 0 = 1 := by rw [← normSq_eq_conj_mul_self, w0, ofReal_one]
  have rowu : ∀ i, M i 0 + M i 1 * ((rᵤ * rₐ : ℝ) * c₁) + M i 2 * ((rᵤ * rₓ : ℝ) * c₂) +
      M i 3 * ((rᵤ * rₓ : ℝ) * c₃) = 0 := fun i => by
    have h := hwM i
    rw [Fin.sum_univ_four] at h
    rw [← ec₁, ← ec₂, ← ec₃]
    linear_combination w 0 * h - M i 0 * hw00
  -- the phases
  set q : ℂ := M 0 1 * c₁ with hqdef
  set β : ℂ := M 1 1 * c₁ / ((rₐ * rₓ : ℝ) : ℂ) with hβdef
  set γ : ℂ := M 2 1 * c₁ / ((rₐ * rₓ : ℝ) : ℂ) with hγdef
  set π₁ : ℂ := M 0 2 * c₂ / ((rₐ * rₓ : ℝ) : ℂ) with hπ₁def
  set π₂ : ℂ := M 0 3 * c₃ / ((rₐ * rₓ : ℝ) : ℂ) with hπ₂def
  set l : ℂ := M 1 2 * c₂ / (x : ℂ) with hldef
  set k : ℂ := M 1 3 * c₃ / (x : ℂ) with hkdef
  have n1 : ∀ (z c : ℂ) (r : ℝ), normSq z = r ^ 2 → normSq c = 1 → 0 < r →
      normSq (z * c / (r : ℂ)) = 1 := fun z c r hz hc hr => by
    rw [normSq_div, normSq_mul, hz, hc, normSq_ofReal]
    field_simp
  have hax : a * x = (rₐ * rₓ) ^ 2 := by rw [mul_pow, hea, hex]
  have hxx : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hxp.ne'
  have hxr : (x : ℂ) = (rₓ : ℂ) * rₓ := by rw [← hex]; push_cast; ring
  have har : (a : ℂ) = (rₐ : ℂ) * rₐ := by rw [← hea]; push_cast; ring
  have hur : (u : ℂ) = (rᵤ : ℂ) * rᵤ := by rw [← heu]; push_cast; ring
  have eβ : M 1 1 * c₁ = (rₐ : ℂ) * rₓ * β := by rw [hβdef]; push_cast; field_simp
  have eγ : M 2 1 * c₁ = (rₐ : ℂ) * rₓ * γ := by rw [hγdef]; push_cast; field_simp
  have eπ₁ : M 0 2 * c₂ = (rₐ : ℂ) * rₓ * π₁ := by rw [hπ₁def]; push_cast; field_simp
  have eπ₂ : M 0 3 * c₃ = (rₐ : ℂ) * rₓ * π₂ := by rw [hπ₂def]; push_cast; field_simp
  have el : M 1 2 * c₂ = (x : ℂ) * l := by rw [hldef]; field_simp
  have ek : M 1 3 * c₃ = (x : ℂ) * k := by rw [hkdef]; field_simp
  have cc : ∀ c : ℂ, normSq c = 1 → c * conj c = 1 := fun c hc => by
    rw [mul_conj, hc, ofReal_one]
  refine eq_of_quadruple_phases (q := q) (β := β) (γ := γ) (π₁ := π₁) (π₂ := π₂) (l := l)
    (k := k) ?_ hlt hxp
    (n1 _ _ _ (h11.trans hax) hc₁n (mul_pos ha hx))
    (n1 _ _ _ (h21.trans hax) hc₁n (mul_pos ha hx))
    (n1 _ _ _ (h02.trans hax) hc₂n (mul_pos ha hx))
    (n1 _ _ _ (h03.trans hax) hc₃n (mul_pos ha hx))
    (n1 _ _ _ h12 hc₂n hxp) (n1 _ _ _ h13 hc₃n hxp) ?_ ?_ ?_ ?_ ?_
  · linear_combination hv₁ - hv₂
  · rw [hqdef, normSq_mul, h01, hc₁n, mul_one]
  · -- the columns of the chain and of the middle branch
    have h := hcol 0 1
    rw [if_neg (by decide), Fin.sum_univ_three, h00, h10, h20] at h
    simp only [conj_ofReal] at h
    push_cast at h
    have h0 : conj (w 0) * w 1 * c₁ = (rᵤ : ℂ) * rₐ := by
      have : conj (w 1) * w 1 = ((u * a : ℝ) : ℂ) := by rw [← normSq_eq_conj_mul_self, w1]
      rw [hc₁]
      push_cast at this ⊢
      field_simp
      linear_combination conj (w 1) * w 1 * hw00 + this + (rₐ : ℂ) ^ 2 * hur + u * har
    refine mul_left_cancel₀ (mul_ne_zero huc hac) ?_
    linear_combination c₁ * h - h0 - (rᵤ : ℂ) * rₓ * eβ - (rᵤ : ℂ) * rₓ * eγ + (rᵤ : ℂ) * rₐ *
      (β + γ) * hxr + ((rᵤ : ℂ) * rₐ) * hqdef
  · have h := rowu 0
    rw [h00] at h
    push_cast at h
    refine mul_left_cancel₀ (mul_ne_zero huc hac) ?_
    linear_combination h - (rᵤ : ℂ) * rₓ * eπ₁ - (rᵤ : ℂ) * rₓ * eπ₂ + (rᵤ : ℂ) * rₐ *
      (π₁ + π₂) * hxr + ((rᵤ : ℂ) * rₐ) * hqdef
  · have h := rowu 1
    rw [h10] at h
    push_cast at h
    refine mul_left_cancel₀ (mul_ne_zero huc hxc) ?_
    linear_combination h - (rᵤ : ℂ) * rₐ * eβ - (rᵤ : ℂ) * rₓ * (el + ek) + (rᵤ : ℂ) * rₓ * β *
      har
  · have h := hM 0 1
    rw [if_neg (by decide), Fin.sum_univ_four, h00, h10] at h
    simp only [conj_ofReal] at h
    push_cast at h
    have eβ' := congrArg conj eβ
    have el' := congrArg conj el
    have ek' := congrArg conj ek
    simp only [map_mul, conj_ofReal] at eβ' el' ek'
    refine mul_left_cancel₀ (mul_ne_zero hac hxc) ?_
    linear_combination h + M 0 1 * conj (M 1 1) * cc c₁ hc₁n + M 0 2 * conj (M 1 2) * cc c₂ hc₂n +
      M 0 3 * conj (M 1 3) * cc c₃ hc₃n - (M 0 1 * c₁) * eβ' - (M 0 2 * c₂) * el' -
      (M 0 3 * c₃) * ek' - (x : ℂ) * conj l * eπ₁ - (x : ℂ) * conj k * eπ₂ +
      (rₐ : ℂ) * rₓ * hur + (rₐ : ℂ) * rₓ * conj β * hqdef

end SmallIndexSubfactors
