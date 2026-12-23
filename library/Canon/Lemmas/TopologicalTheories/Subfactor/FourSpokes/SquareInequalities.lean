import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Two inequalities for the square at a quadruple point

Let a unitary `4 × 4` matrix have the squared moduli `r i * r j / X` off the diagonal and
`s i ^ 2 / X` on it. Complementary principal minors of such a matrix have the same modulus, so
`r i * r j ≤ r k * r l + s i * s j + s k * s l`. When two of the weights agree, `r i = r j = x` and
`s i = s j = s`, the phases of the orthogonality relations give
`(y - z) ^ 2 * x ^ 2 ≤ 4 * s ^ 2 * (x ^ 2 - y * z)` for the other two weights `y ≠ z`.

## Main results

* `FarTopology.Subf.mul_le_of_square`: the inequality of the minors.
* `FarTopology.Subf.sq_sub_le_of_square`: the inequality of a pair of equal weights.
-/

open scoped ComplexConjugate

namespace FarTopology.Subf

/-- The phases at a pair of equal weights, in the normal form of the matrix. -/
private theorem sq_sub_le_of_phases {x y z s sy sz : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hne : y ≠ z) (hyz : 2 * s < y + z) (hs : sy ^ 2 - sz ^ 2 = 2 * x * (z - y))
    {a b b' a' ε η p p' q q' : ℂ} (ha : ‖a‖ = s) (hb : ‖b‖ = x) (hb' : ‖b'‖ = x)
    (ha' : ‖a'‖ = s) (hε : ‖ε‖ = 1) (hη : ‖η‖ = 1) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1)
    (hp : ‖p‖ = sy) (hp' : ‖p'‖ = sz)
    (r02 : a + b + conj p + z * conj q = 0) (r12 : b' + a' + conj p + z * ε * conj q = 0)
    (c02 : a + b' + conj p + z * conj q' = 0) (c12 : b + a' + conj p + z * η * conj q' = 0)
    (r03 : a + conj η * b + y * conj q' + conj p' = 0)
    (r13 : b' + conj η * a' + y * conj q' + ε * conj p' = 0)
    (r23 : x * (1 + conj η) + p * conj q' + q * conj p' = 0)
    (r01 : a * conj b' + b * conj a' + x * (y + z * conj ε) = 0) :
    (y - z) ^ 2 * x ^ 2 ≤ 4 * s ^ 2 * (x ^ 2 - y * z) := by
  have one : ∀ {w : ℂ}, ‖w‖ = 1 → conj w * w = 1 := fun h => by
    rw [Complex.conj_mul', h, Complex.ofReal_one, one_pow]
  have sq : ∀ {w : ℂ} {c : ℝ}, ‖w‖ = c → w.re * w.re + w.im * w.im = c ^ 2 := fun h => by
    rw [← h, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  -- the rows of the pair
  have e1 : ‖(y : ℂ) + z * conj ε‖ ≤ 2 * s := by
    have h : ‖(x : ℂ) * ((y : ℂ) + z * conj ε)‖ ≤ s * x + x * s := by
      rw [show (x : ℂ) * (y + z * conj ε) = -(a * conj b' + b * conj a') by
        linear_combination r01, norm_neg]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, ha, hb, hb', ha']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le] at h
    nlinarith
  -- the two phases of the corner
  have hE : conj q * (1 + ε) = conj q' * (1 + η) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hz.ne') (by linear_combination r02 + r12 - c02 - c12)
  have hεη : η = ε ∨ η = conj ε := by
    have h := congrArg (fun w : ℂ => ‖w‖ ^ 2) hE
    simp only [norm_mul, Complex.norm_conj, hq, hq', one_mul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      zero_add] at h
    have h1 := sq hε
    have h2 := sq hη
    have hre : η.re = ε.re := by linarith
    rcases mul_eq_zero.1 (show (η.im - ε.im) * (η.im + ε.im) = 0 by
      linear_combination h2 - h1 - (η.re + ε.re) * hre) with h | h
    · exact .inl (Complex.ext hre (by linarith))
    · exact .inr (Complex.ext (by rw [Complex.conj_re, hre])
        (by rw [Complex.conj_im]; linarith))
  have hnm : ε ≠ -1 := fun h => by
    have hη' : η = -1 := by rcases hεη with h' | h' <;> simp [h', h]
    rw [hη', map_neg, map_one, add_neg_cancel, mul_zero, zero_add] at r23
    have := congrArg (fun w : ℂ => ‖w‖) (eq_neg_of_add_eq_zero_left r23)
    simp only [norm_neg, norm_mul, Complex.norm_conj, hp, hp', hq, hq', mul_one, one_mul] at this
    rw [this, sub_self, eq_comm, mul_eq_zero] at hs
    exact hne (by linarith [hs.resolve_left (by positivity)])
  have h1ne : (1 : ℂ) + ε ≠ 0 := fun h => hnm (by linear_combination h)
  have hεε := one hε
  have hqq := one hq
  have hyz0 : ‖((y + z : ℝ) : ℂ)‖ = y + z := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    linarith [ha ▸ norm_nonneg a]
  rcases hεη with rfl | rfl
  · -- equal phases: the diagonal is too small
    exfalso
    have hq'q : q' = q := by
      have := congrArg conj (mul_right_cancel₀ h1ne hE)
      rwa [Complex.conj_conj, Complex.conj_conj, eq_comm] at this
    rw [hq'q] at c02 c12 r03 r13 r23
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 - conj η) * a' * q := ⟨_, rfl⟩
    have eZ : Z = y - η * z - x * (1 + η) - η * (p * conj q) - conj p * q := by
      rw [hZ]
      linear_combination q * r12 - q * r13 + (y - η * z) * hqq + η * r23 + (-x : ℂ) * hεε
    have hd : Z - η * conj Z = (((y + z : ℝ) : ℂ)) * (1 - η) := by
      rw [eZ]
      simp only [map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_conj]
      push_cast
      linear_combination (z + x + conj p * q) * hεε
    have h := norm_sub_le Z (η * conj Z)
    rw [hd, norm_mul, norm_mul, Complex.norm_conj, hη, one_mul, hyz0] at h
    have hn : ‖Z‖ = ‖(1 : ℂ) - η‖ * s := by
      rw [hZ, norm_mul, norm_mul, ha', hq, mul_one, ← Complex.norm_conj, map_sub, map_one,
        Complex.conj_conj]
    rw [hn] at h
    have h0 : ‖(1 : ℂ) - η‖ = 0 := by
      by_contra h0
      nlinarith [norm_pos_iff.2 (norm_ne_zero_iff.1 h0)]
    rw [← sub_eq_zero.1 (norm_eq_zero.1 h0), map_one, mul_one,
      show (y : ℂ) + z = ((y + z : ℝ) : ℂ) by push_cast; rfl, hyz0] at e1
    linarith
  · -- opposite phases
    have hq'ε : conj q' = ε * conj q := by
      refine mul_right_cancel₀ (show (1 : ℂ) + conj ε ≠ 0 from fun h => h1ne ?_) ?_
      · have := congrArg conj h
        simpa using this
      · linear_combination -hE - conj q * hεε
    rw [hq'ε] at r03 r23
    simp only [Complex.conj_conj] at r03 r23
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 - ε) * b * q := ⟨_, rfl⟩
    have eZ : Z = y * ε - z - x * (1 + ε) - ε * (p * conj q) - conj p * q := by
      rw [hZ]
      linear_combination q * r02 - q * r03 + (y * ε - z) * hqq + r23
    set T := ε * (p * conj q) + conj p * q with hTdef
    -- the two diagonal entries off the pair
    have hT : T * (1 + conj ε) =
        ((-2 * (z - y) : ℝ) : ℂ) - x * ((1 + ε) * (1 + conj ε)) := by
      have h := congrArg conj r23
      simp only [map_add, map_mul, map_one, map_zero, Complex.conj_ofReal, Complex.conj_conj] at h
      have n2 : ((sz ^ 2 : ℝ) : ℂ) = conj (q * conj p') * (q * conj p') := by
        rw [Complex.conj_mul', norm_mul, Complex.norm_conj, hq, hp', one_mul, Complex.ofReal_pow]
      have n1 : ((sy ^ 2 : ℝ) : ℂ) = (p * conj q) * (conj p * q) := by
        rw [Complex.ofReal_pow, ← hp, ← Complex.mul_conj']
        linear_combination -(p * conj p) * hqq
      have hsC : ((sy ^ 2 : ℝ) : ℂ) - ((sz ^ 2 : ℝ) : ℂ) = 2 * x * (z - y) := by
        rw [← Complex.ofReal_sub, hs]
        push_cast
        rfl
      rw [n1, n2, map_mul, Complex.conj_conj] at hsC
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx.ne') ?_
      push_cast
      rw [hTdef]
      linear_combination -hsC - (q * conj p') * h + ((x : ℂ) * (1 + conj ε) + conj p * q * conj ε) *
        r23 + (-(p * conj q * conj p * q) - x * (conj p * q)) * hεε
    set m := Complex.normSq (1 + ε) with hm
    have hmC : (1 + ε) * (1 + conj ε) = (m : ℂ) := by
      rw [hm, ← Complex.mul_conj, map_add, map_one]
    rw [hmC] at hT
    -- real and imaginary part
    have hW : (1 + conj ε) * Z =
        (((z - y) * (4 - m) / 2 : ℝ) : ℂ) + ((y + z) / 2 : ℝ) * (ε - conj ε) := by
      rw [eZ]
      have hm2 : (m : ℂ) = 2 + ε + conj ε := by rw [← hmC]; linear_combination hεε
      push_cast
      rw [hTdef] at hT
      push_cast at hT
      linear_combination -hT + y * hεε + (z - y) / 2 * hm2 - x * hmC
    have hn := congrArg Complex.normSq hW
    have h1ε := sq hε
    have hbq : Complex.normSq b = x ^ 2 ∧ Complex.normSq q = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hb, hq, one_pow]
      exact ⟨rfl, rfl⟩
    simp only [hZ, Complex.normSq_mul, hbq] at hn
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at hn
    have hm' : m = 2 + 2 * ε.re := by
      rw [hm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      linear_combination h1ε
    have he1 : y ^ 2 + z ^ 2 + y * z * (m - 2) ≤ 4 * s ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) e1 2
      have e : Complex.normSq ((y : ℂ) + z * conj ε) = y ^ 2 + z ^ 2 + y * z * (m - 2) := by
        rw [hm', Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        linear_combination z ^ 2 * h1ε
      rw [← Complex.normSq_eq_norm_sq, e] at h
      linarith
    have hm4 : m ≠ 4 := fun h => by
      rw [h] at he1
      nlinarith [ha ▸ norm_nonneg a]
    have key : (4 - m) * (m * (x ^ 2 - y * z) - (y - z) ^ 2) = 0 := by
      rw [hm'] at hn ⊢
      linear_combination hn -
        ((3 + ε.re * ε.re + ε.im * ε.im) * x ^ 2 - (y + z) ^ 2) * h1ε
    have hkey := (mul_eq_zero.1 key).resolve_left (sub_ne_zero.2 hm4.symm)
    have hm0 : 0 ≤ m := Complex.normSq_nonneg _
    have hd0 : 0 < (y - z) ^ 2 := by positivity
    have hpos : 0 < x ^ 2 - y * z := by
      by_contra h
      linarith [mul_nonpos_of_nonneg_of_nonpos hm0 (not_lt.1 h)]
    have h2 : m * x ^ 2 ≤ 4 * s ^ 2 := by linarith
    linear_combination mul_le_mul_of_nonneg_right h2 hpos.le + (-x ^ 2) * hkey

variable {X : ℝ} {r s : Fin 4 → ℝ} {U : Matrix (Fin 4) (Fin 4) ℂ}

/-- The rows and the columns of a unitary matrix are orthonormal. -/
private theorem orthonormal_of_mem_unitary (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (σ : Equiv.Perm (Fin 4)) (i k : Fin 4) :
    (∑ j, U (σ i) (σ j) * conj (U (σ k) (σ j)) = if i = k then 1 else 0) ∧
      ∑ j, conj (U (σ j) (σ i)) * U (σ j) (σ k) = if i = k then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) (σ i)) (σ k)
  have h' := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 hU) (σ i)) (σ k)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ← starRingEnd_apply,
    σ.injective.eq_iff] at h h'
  rw [← Equiv.sum_comp σ] at h h'
  exact ⟨h, h'⟩

/-- **The inequality of the minors.** -/
theorem mul_le_of_square (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hX : 0 < X)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hoff : ∀ i j, i ≠ j → Complex.normSq (U i j) = r i * r j / X)
    (hdiag : ∀ i, Complex.normSq (U i i) = s i ^ 2 / X) (σ : Equiv.Perm (Fin 4)) :
    r (σ 0) * r (σ 1) ≤ r (σ 2) * r (σ 3) + s (σ 0) * s (σ 1) + s (σ 2) * s (σ 3) := by
  have o := orthonormal_of_mem_unitary hU σ
  have hd : ∀ i, ‖U (σ i) (σ i)‖ = s (σ i) / √X := fun i => by
    rw [Complex.norm_def, hdiag, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hs _)]
  have ho : ∀ i j, i ≠ j → ‖U (σ i) (σ j)‖ * ‖U (σ j) (σ i)‖ = r (σ i) * r (σ j) / X :=
    fun i j hij => by
      rw [Complex.norm_def, Complex.norm_def, hoff _ _ (σ.injective.ne hij),
        hoff _ _ (σ.injective.ne hij.symm), mul_comm (r (σ j)), Real.mul_self_sqrt]
      exact div_nonneg (mul_nonneg (hr _) (hr _)) hX.le
  have hdd : ∀ i j, ‖U (σ i) (σ i)‖ * ‖U (σ j) (σ j)‖ = s (σ i) * s (σ j) / X := fun i j => by
    rw [hd, hd, div_mul_div_comm, Real.mul_self_sqrt hX.le]
  set V := fun i j => U (σ i) (σ j) with hV
  have key : ‖V 0 0 * V 1 1 - V 0 1 * V 1 0‖ = ‖V 2 2 * V 3 3 - V 2 3 * V 3 2‖ := by
    have p00 := (o 0 0).1; have p11 := (o 1 1).1; have p01 := (o 0 1).1; have p10 := (o 1 0).1
    have c22 := (o 2 2).2; have c33 := (o 3 3).2; have c23 := (o 2 3).2; have c32 := (o 3 2).2
    simp [Fin.sum_univ_four] at p00 p11 p01 p10 c22 c33 c23 c32
    have e : (V 0 0 * V 1 1 - V 0 1 * V 1 0) * conj (V 0 0 * V 1 1 - V 0 1 * V 1 0) =
        (V 2 2 * V 3 3 - V 2 3 * V 3 2) * conj (V 2 2 * V 3 3 - V 2 3 * V 3 2) := by
      simp only [hV, map_sub, map_mul]
      linear_combination (U (σ 1) (σ 0) * conj (U (σ 1) (σ 0)) +
          U (σ 1) (σ 1) * conj (U (σ 1) (σ 1))) * p00 +
        (1 - U (σ 0) (σ 2) * conj (U (σ 0) (σ 2)) - U (σ 0) (σ 3) * conj (U (σ 0) (σ 3))) * p11 -
        (U (σ 1) (σ 0) * conj (U (σ 0) (σ 0)) + U (σ 1) (σ 1) * conj (U (σ 0) (σ 1))) * p01 +
        (U (σ 0) (σ 2) * conj (U (σ 1) (σ 2)) + U (σ 0) (σ 3) * conj (U (σ 1) (σ 3))) * p10 -
        (U (σ 2) (σ 3) * conj (U (σ 2) (σ 3)) + U (σ 3) (σ 3) * conj (U (σ 3) (σ 3))) * c22 -
        (1 - U (σ 0) (σ 2) * conj (U (σ 0) (σ 2)) - U (σ 1) (σ 2) * conj (U (σ 1) (σ 2))) * c33 +
        (conj (U (σ 2) (σ 3)) * U (σ 2) (σ 2) + conj (U (σ 3) (σ 3)) * U (σ 3) (σ 2)) * c23 -
        (conj (U (σ 0) (σ 2)) * U (σ 0) (σ 3) + conj (U (σ 1) (σ 2)) * U (σ 1) (σ 3)) * c32
    rw [Complex.mul_conj', Complex.mul_conj'] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast e)
  have h1 := norm_sub_norm_le (V 0 1 * V 1 0) (V 0 0 * V 1 1)
  have h2 := norm_sub_le (V 2 2 * V 3 3) (V 2 3 * V 3 2)
  rw [norm_sub_rev, key, norm_mul, norm_mul] at h1
  rw [norm_mul, norm_mul] at h2
  simp only [hV] at h1 h2
  rw [hdd, ho 0 1 (by decide)] at h1
  rw [hdd, ho 2 3 (by decide)] at h2
  refine le_of_mul_le_mul_right ?_ (inv_pos.2 hX)
  simp only [div_eq_mul_inv] at h1 h2
  linarith

/-- **The inequality of a pair of equal weights.** -/
theorem sq_sub_le_of_square (hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ) (hX : 0 < X)
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 ≤ s i)
    (hoff : ∀ i j, i ≠ j → Complex.normSq (U i j) = r i * r j / X)
    (hdiag : ∀ i, Complex.normSq (U i i) = s i ^ 2 / X)
    (hrow : ∀ i, s i ^ 2 + r i * (X - r i) = X) (hsum : ∑ i, r i = X) (σ : Equiv.Perm (Fin 4))
    (hr01 : r (σ 1) = r (σ 0)) (hs01 : s (σ 1) = s (σ 0)) (hne : r (σ 2) ≠ r (σ 3))
    (hlt : 2 * s (σ 0) < r (σ 2) + r (σ 3)) :
    (r (σ 2) - r (σ 3)) ^ 2 * r (σ 0) ^ 2 ≤
      4 * s (σ 0) ^ 2 * (r (σ 0) ^ 2 - r (σ 2) * r (σ 3)) := by
  have o := orthonormal_of_mem_unitary hU σ
  set V := fun i j => (√X : ℂ) * U (σ i) (σ j) with hV
  have hn : ∀ i j (c : ℝ), 0 ≤ c → Complex.normSq (U (σ i) (σ j)) = c ^ 2 / X → ‖V i j‖ = c :=
    fun i j c hc h => by
      rw [hV, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_def, h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hc,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 hX).ne']
  have hVd : ∀ i, ‖V i i‖ = s (σ i) := fun i => hn i i _ (hs _) (hdiag _)
  have hVo : ∀ i j, i ≠ j → ‖V i j‖ = √(r (σ i)) * √(r (σ j)) := fun i j hij =>
    hn i j _ (by positivity) (by
      rw [mul_pow, Real.sq_sqrt (hr _).le, Real.sq_sqrt (hr _).le, hoff _ _ (σ.injective.ne hij)])
  have hV0 : ∀ i j, i ≠ j → V i j ≠ 0 := fun i j hij h => by
    have := hVo i j hij
    rw [h, norm_zero, eq_comm, mul_eq_zero] at this
    exact this.elim (Real.sqrt_pos.2 (hr _)).ne' (Real.sqrt_pos.2 (hr _)).ne'
  -- the phases
  obtain ⟨ph, hph⟩ : ∃ ph : ℂ → ℂ, ∀ w, ph w = (‖w‖ : ℂ) / w := ⟨_, fun _ => rfl⟩
  have hph1 : ∀ w, w ≠ 0 → ‖ph w‖ = 1 ∧ ph w * w = ‖w‖ := fun w hw => by
    rw [hph, div_mul_cancel₀ _ hw, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hw)]
    exact ⟨rfl, rfl⟩
  have a02 := hph1 _ (hV0 0 2 (by decide))
  have a12 := hph1 _ (hV0 1 2 (by decide))
  have a20 := hph1 _ (hV0 2 0 (by decide))
  have a21 := hph1 _ (hV0 2 1 (by decide))
  have a03 := hph1 (ph (V 0 2) * V 0 3) (mul_ne_zero (by
    rw [← norm_ne_zero_iff, a02.1]; exact one_ne_zero) (hV0 0 3 (by decide)))
  have a30 := hph1 (ph (V 2 0) * V 3 0) (mul_ne_zero (by
    rw [← norm_ne_zero_iff, a20.1]; exact one_ne_zero) (hV0 3 0 (by decide)))
  set u : Fin 4 → ℂ := ![ph (V 0 2), ph (V 1 2), 1, ph (ph (V 2 0) * V 3 0)] with hu
  set w : Fin 4 → ℂ := ![ph (V 2 0), ph (V 2 1), 1, ph (ph (V 0 2) * V 0 3)] with hw
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => by
    fin_cases i <;> simp [hu, a02.1, a12.1, a30.1]
  have hw1 : ∀ i, ‖w i‖ = 1 := fun i => by
    fin_cases i <;> simp [hw, a20.1, a21.1, a03.1]
  set W := fun i j => u i * V i j * w j with hW
  have hWn : ∀ i j, ‖W i j‖ = ‖V i j‖ := fun i j => by
    rw [hW, norm_mul, norm_mul, hu1, hw1, one_mul, mul_one]
  have orow : ∀ i k, i ≠ k → ∑ j, W i j * conj (W k j) = 0 := fun i k hik => by
    calc ∑ j, W i j * conj (W k j)
        = ∑ j, (u i * conj (u k) * (√X * √X)) * (U (σ i) (σ j) * conj (U (σ k) (σ j))) :=
          Finset.sum_congr rfl fun j _ => by
            simp only [hW, hV, map_mul, Complex.conj_ofReal]
            have h1 : conj (w j) * w j = 1 := by
              rw [Complex.conj_mul', hw1, Complex.ofReal_one, one_pow]
            linear_combination u i * conj (u k) * (√X * √X) * U (σ i) (σ j) *
              conj (U (σ k) (σ j)) * h1
      _ = 0 := by rw [← Finset.mul_sum, (o i k).1, if_neg hik, mul_zero]
  have ocol : ∀ i k, i ≠ k → ∑ j, conj (W j i) * W j k = 0 := fun i k hik => by
    calc ∑ j, conj (W j i) * W j k
        = ∑ j, (conj (w i) * w k * (√X * √X)) * (conj (U (σ j) (σ i)) * U (σ j) (σ k)) :=
          Finset.sum_congr rfl fun j _ => by
            simp only [hW, hV, map_mul, Complex.conj_ofReal]
            have h1 : conj (u j) * u j = 1 := by
              rw [Complex.conj_mul', hu1, Complex.ofReal_one, one_pow]
            linear_combination conj (w i) * w k * (√X * √X) * conj (U (σ j) (σ i)) *
              U (σ j) (σ k) * h1
      _ = 0 := by rw [← Finset.mul_sum, (o i k).2, if_neg hik, mul_zero]
  set A := √(r (σ 0)) with hA
  set B := √(r (σ 2)) with hB
  set C := √(r (σ 3)) with hC
  have hA0 : 0 < A := Real.sqrt_pos.2 (hr _)
  have hB0 : 0 < B := Real.sqrt_pos.2 (hr _)
  have hC0 : 0 < C := Real.sqrt_pos.2 (hr _)
  have hA' : √(r (σ 1)) = A := by rw [hr01]
  have f02 : W 0 2 = A * B := by
    show ph (V 0 2) * V 0 2 * 1 = _
    rw [mul_one, a02.2, hVo 0 2 (by decide)]
    push_cast; rfl
  have f12 : W 1 2 = A * B := by
    show ph (V 1 2) * V 1 2 * 1 = _
    rw [mul_one, a12.2, hVo 1 2 (by decide), hA']
    push_cast; rfl
  have f20 : W 2 0 = A * B := by
    show 1 * V 2 0 * ph (V 2 0) = _
    rw [one_mul, mul_comm, a20.2, hVo 2 0 (by decide), mul_comm √(r (σ 2))]
    push_cast; rfl
  have f21 : W 2 1 = A * B := by
    show 1 * V 2 1 * ph (V 2 1) = _
    rw [one_mul, mul_comm, a21.2, hVo 2 1 (by decide), hA', mul_comm √(r (σ 2))]
    push_cast; rfl
  have f03 : W 0 3 = A * C := by
    show ph (V 0 2) * V 0 3 * ph (ph (V 0 2) * V 0 3) = _
    rw [mul_comm (_ * V 0 3), a03.2, norm_mul, a02.1, one_mul, hVo 0 3 (by decide)]
    push_cast; rfl
  have f30 : W 3 0 = A * C := by
    show ph (ph (V 2 0) * V 3 0) * V 3 0 * ph (V 2 0) = _
    rw [mul_assoc, mul_comm (V 3 0) (ph (V 2 0)), a30.2, norm_mul, a20.1, one_mul,
      hVo 3 0 (by decide), mul_comm √(r (σ 3))]
    push_cast; rfl
  have scale : ∀ (z : ℂ) (c : ℝ), 0 < c → ‖z‖ = c → ∃ e : ℂ, ‖e‖ = 1 ∧ z = c * e :=
    fun z c hc h => ⟨z / c, by rw [norm_div, h, Complex.norm_real, Real.norm_of_nonneg hc.le,
      div_self hc.ne'], (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hc.ne')).symm⟩
  obtain ⟨ε, hε, f13⟩ := scale (W 1 3) (A * C) (by positivity)
    (by rw [hWn, hVo 1 3 (by decide), hA'])
  obtain ⟨η, hη, f31⟩ := scale (W 3 1) (A * C) (by positivity)
    (by rw [hWn, hVo 3 1 (by decide), hA', mul_comm])
  obtain ⟨q, hq, f23⟩ := scale (W 2 3) (B * C) (by positivity) (by rw [hWn, hVo 2 3 (by decide)])
  obtain ⟨q', hq', f32⟩ := scale (W 3 2) (B * C) (by positivity)
    (by rw [hWn, hVo 3 2 (by decide), mul_comm])
  have hxx : r (σ 0) = A ^ 2 := (Real.sq_sqrt (hr _).le).symm
  have hyy : r (σ 2) = B ^ 2 := (Real.sq_sqrt (hr _).le).symm
  have hzz : r (σ 3) = C ^ 2 := (Real.sq_sqrt (hr _).le).symm
  have hAB : (A : ℂ) * B ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hA0.ne') (Complex.ofReal_ne_zero.2 hB0.ne')
  have hAC : (A : ℂ) * C ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hA0.ne') (Complex.ofReal_ne_zero.2 hC0.ne')
  have hBC : (B : ℂ) * C ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hB0.ne') (Complex.ofReal_ne_zero.2 hC0.ne')
  have k02 := orow 0 2 (by decide); have k12 := orow 1 2 (by decide)
  have l02 := congrArg conj (ocol 0 2 (by decide)); have l12 := congrArg conj (ocol 1 2 (by decide))
  have k03 := orow 0 3 (by decide); have k13 := orow 1 3 (by decide)
  have k23 := orow 2 3 (by decide); have k01 := orow 0 1 (by decide)
  simp only [Fin.sum_univ_four, f02, f12, f20, f21, f03, f30, f13, f31, f23, f32, map_add,
    map_mul, map_zero, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul]
    at k02 k12 l02 l12 k03 k13 k23 k01
  have hrs := hrow (σ 2)
  have hrs' := hrow (σ 3)
  have hX' : r (σ 0) + r (σ 1) + r (σ 2) + r (σ 3) = X := by
    rw [← hsum, ← Equiv.sum_comp σ, Fin.sum_univ_four]
  refine sq_sub_le_of_phases (a := W 0 0) (b := W 0 1) (b' := W 1 0) (a' := W 1 1) (ε := ε)
    (η := η) (p := W 2 2) (p' := W 3 3) (q := q) (q' := q') (sy := s (σ 2)) (sz := s (σ 3))
    (hr _) (hr _) hne hlt ?_ (by rw [hWn, hVd])
    (by rw [hWn, hVo 0 1 (by decide), hA']; exact Real.mul_self_sqrt (hr _).le)
    (by rw [hWn, hVo 1 0 (by decide), hA']; exact Real.mul_self_sqrt (hr _).le)
    (by rw [hWn, hVd, hs01]) hε hη hq hq' (by rw [hWn, hVd]) (by rw [hWn, hVd])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination hrs - hrs' + (r (σ 2) - r (σ 3)) * (hX' - hr01)
  all_goals rw [hxx, hyy, hzz] at *
  all_goals push_cast
  · exact mul_left_cancel₀ hAB (by linear_combination k02)
  · exact mul_left_cancel₀ hAB (by linear_combination k12)
  · exact mul_left_cancel₀ hAB (by linear_combination l02)
  · exact mul_left_cancel₀ hAB (by linear_combination l12)
  · exact mul_left_cancel₀ hAC (by linear_combination k03)
  · exact mul_left_cancel₀ hAC (by linear_combination k13)
  · exact mul_left_cancel₀ hBC (by linear_combination k23)
  · linear_combination k01

end FarTopology.Subf
