import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Phi
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.ZetaLimit

/-!
# Word coefficients of the tangential solution of the KZ equation

In an algebra with coefficient functionals for words in two nilpotent elements `A` and `B`, the
coefficient of a word ending with `B` in the solution asymptotic to `t ^ A` at zero is a
polylogarithm. So the coefficient of a convergent word in the limit of `(1 - t) ^ (-B) G t` at one
is a signed multiple zeta value.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.FiniteType.KZ

open NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- `φ` reads the coefficients of the words shorter than `N` in the elements `A` and `B`. -/
structure IsWordCoeff (A B : 𝔸) (N : ℕ) (φ : List (Fin 2) → 𝔸 →L[ℂ] ℂ) : Prop where
  cons : ∀ a u X, (a :: u).length < N → φ (a :: u) (![A, B] a * X) = φ u X
  cons_ne : ∀ a b u X, b ≠ a → φ (b :: u) (![A, B] a * X) = 0
  nil : ∀ a X, φ [] (![A, B] a * X) = 0
  one : ∀ u, u.length < N → φ u 1 = if u = [] then 1 else 0

variable {A B : 𝔸} {N : ℕ} {φ : List (Fin 2) → 𝔸 →L[ℂ] ℂ} {I : Submodule ℂ 𝔸} {n : ℕ}

namespace IsWordCoeff

variable (hφ : IsWordCoeff A B N φ)
include hφ

theorem apply_mul_of_head {u : List (Fin 2)} {a : Fin 2} (hu : u.head? ≠ some a) (X : 𝔸) :
    φ u (![A, B] a * X) = 0 := by
  cases u with
  | nil => exact hφ.nil a X
  | cons b u => exact hφ.cons_ne a b u X (by simpa using hu)

theorem apply_pow_zero : ∀ {u : List (Fin 2)}, u.length < N → 1 ∈ u → ∀ k, φ u (A ^ k) = 0
  | [], _, h, _ => by simp at h
  | b :: u, hN, h, 0 => by simp [hφ.one _ hN]
  | b :: u, hN, h, k + 1 => by
    rw [pow_succ']
    rcases eq_or_ne b 0 with rfl | hb
    · have := hφ.cons 0 u (A ^ k) hN
      simp only [Matrix.cons_val_zero] at this
      rw [this]
      exact apply_pow_zero (by simp at hN; omega) (by simpa using h) k
    · simpa using hφ.cons_ne 0 b u (A ^ k) hb

variable [CompleteSpace 𝔸] (hI : IsNilpotentSpace I n)
include hI

/-- The exponential of a multiple of a letter does not change the coefficient of a word that does
not begin with it. -/
theorem apply_exp_mul {u : List (Fin 2)} {a : Fin 2} (ha : ![A, B] a ∈ I)
    (hu : u.head? ≠ some a) (c : ℂ) (X : 𝔸) : φ u (exp (c • ![A, B] a) * X) = φ u X := by
  rw [hI.exp_smul_eq_sum ha, Finset.sum_range_succ', add_mul, map_add, Finset.sum_mul, map_sum,
    Finset.sum_eq_zero fun k _ => by
      rw [smul_mul_assoc, map_smul, pow_succ' (![A, B] a), mul_assoc (![A, B] a),
        hφ.apply_mul_of_head hu, smul_zero]]
  simp

theorem apply_exp_zero {u : List (Fin 2)} (hA : A ∈ I) (hN : u.length < N) (hu : 1 ∈ u) (c : ℂ) :
    φ u (exp (c • A)) = 0 := by
  rw [hI.exp_smul_eq_sum hA, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hφ.apply_pow_zero hN hu, smul_zero]

end IsWordCoeff

variable [CompleteSpace 𝔸] {G : ℝ → 𝔸}

/-- The coefficient of a word ending with `B` tends to zero at zero. -/
theorem IsWordCoeff.tendsto_zero (hφ : IsWordCoeff A B N φ) (hI : IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I)
    (hG : IsTangentialSolution A (kzRegular B) G 1) {u : List (Fin 2)}
    (hN : u.length < N) (hu : 1 ∈ u) :
    Tendsto (fun t => φ u (G t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := IsTangentialSolution.exists_norm_sub_one_le hI hA (2 * ‖B‖)
  set S := ∑ k ∈ Finset.range (n + 1), ‖A ^ k‖
  set L : ℝ := (1 + 2 * (2 * n : ℕ) : ℝ) ^ (2 * n)
  have hg : Tendsto (fun t : ℝ => ‖φ u‖ * S * K * Real.sqrt (L * Real.sqrt t)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ‖φ u‖ * S * K * Real.sqrt (L * Real.sqrt t) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  set H := logExp (-A) t * G t
  have hH : ‖H - 1‖ ≤ K * Real.sqrt t := by
    refine hK _ G 1 t (continuousOn_kzRegular B) (fun s _ => kzRegular_mem hB s) hG
      ⟨ht.1, ht.2.trans (by norm_num)⟩ (by linarith [ht.2]) fun s hs => ?_
    rw [kzRegular, norm_smul, norm_inv]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ two_pos ?_) (norm_nonneg _)
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact le_trans (by linarith [hs.2, ht.2]) (neg_le_abs _)
  have hG' : G t = logExp A t * (H - 1) + exp ((Real.log t : ℂ) • A) := by
    rw [mul_sub, ← mul_assoc, logExp_mul_neg, one_mul, mul_one]
    exact (sub_add_cancel _ _).symm
  rw [hG', map_add, hφ.apply_exp_zero hI hA hN hu, add_zero]
  have hlog : (1 + |Real.log t|) ^ n * Real.sqrt t ≤ Real.sqrt (L * Real.sqrt t) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt ht.1.le, ← pow_mul, mul_comm n 2]
    refine (mul_le_mul_of_nonneg_right (one_add_abs_log_pow_le (2 * n) ht.1 (by linarith [ht.2]))
      ht.1.le).trans_eq ?_
    rw [mul_assoc, Real.sqrt_eq_rpow]
    congr 1
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1]
    norm_num
  refine ((φ u).le_opNorm _).trans ?_
  have hS : ‖logExp A t‖ ≤ S * (1 + |Real.log t|) ^ n := by
    simpa [logExp] using hI.norm_exp_smul_le hA (Real.log t : ℂ)
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hH) (Real.sqrt_pos.mpr ht.1)
  calc ‖φ u‖ * ‖logExp A t * (H - 1)‖
      ≤ ‖φ u‖ * (S * (1 + |Real.log t|) ^ n * (K * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left (norm_mul_le_of_le hS hH) (norm_nonneg _)
    _ = ‖φ u‖ * S * K * ((1 + |Real.log t|) ^ n * Real.sqrt t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- The coefficients of the words ending with `B` in the tangential solution are polylogarithms. -/
theorem IsWordCoeff.apply_eq_polylog (hφ : IsWordCoeff A B N φ) (hI : IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I)
    (hG : IsTangentialSolution A (kzRegular B) G 1) :
    ∀ {u : List (Fin 2)}, u.length < N → u.getLast? ≠ some 0 → ∀ t ∈ Ioo (0 : ℝ) 1,
      φ u (G t) = polylog u t := by
  intro u
  induction u with
  | nil =>
    intro hN _ t ht
    have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => φ [] (G s)) 0 s := fun s hs => by
      have := ((φ []).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hG.1 s hs)
      refine this.congr_deriv ?_
      have h0 := hφ.nil 0 (G s); have h1 := hφ.nil 1 (G s)
      simp_all [poleCoeff, kzRegular, add_mul]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) fun s hs => (hd s hs).deriv
    have hlim : Tendsto (fun s => φ [] (G s)) (𝓝[>] 0) (𝓝 1) := by
      have := ((φ []).continuous.tendsto 1).comp hG.2
      rw [hφ.one [] hN, if_pos rfl] at this
      refine this.congr fun s => ?_
      have h := hφ.apply_exp_mul hI (u := []) (a := 0) (by simpa using hA) (by simp)
        (-(Real.log s : ℂ)) (G s)
      simpa [logExp_neg_eq] using h
    rw [hc t ht, polylog_nil, Complex.ofReal_one]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s hs => (hc s hs).symm)) hlim
  | cons a u ih =>
    intro hN hl t ht
    have hN' : u.length < N := by simp at hN; omega
    have hl' : u.getLast? ≠ some 0 := fun h => hl (by simp [List.getLast?_cons, h])
    have h1 : 1 ∈ a :: u := by
      have hlast : (a :: u).getLast (List.cons_ne_nil a u) = 1 := Fin.eq_one_of_ne_zero _ fun h =>
        hl ((List.getLast?_eq_some_getLast (List.cons_ne_nil a u)).trans (congrArg some h))
      exact hlast ▸ List.getLast_mem _
    have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => φ (a :: u) (G s) - (polylog (a :: u) s : ℂ)) 0 s := fun s hs => by
      have hG' := ((φ (a :: u)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hG.1 s hs)
      rcases eq_or_ne a 0 with rfl | ha
      · have hu : u ≠ [] := by rintro rfl; simp at hl
        refine (hG'.sub (hasDerivAt_polylog_zero_cons hu hs.1 hs.2).ofReal_comp).congr_deriv ?_
        have e0 := hφ.cons 0 u (G s) hN; have e1 := hφ.cons_ne 1 0 u (G s) (by decide)
        simp_all [poleCoeff, kzRegular, add_mul, div_eq_inv_mul]
      · obtain rfl := Fin.eq_one_of_ne_zero a ha
        refine (hG'.sub (hasDerivAt_polylog_one_cons u hs.1 hs.2).ofReal_comp).congr_deriv ?_
        have e0 := hφ.cons_ne 0 1 u (G s) (by decide); have e1 := hφ.cons 1 u (G s) hN
        simp_all [poleCoeff, kzRegular, add_mul, div_eq_inv_mul]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) fun s hs => (hd s hs).deriv
    have hpoly : Tendsto (fun s => (polylog (a :: u) s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => 2 * s) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_polylog_le (List.cons_ne_nil a u) hs.1.le hs.2.le
      · simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim := (hφ.tendsto_zero hI hA hB hG hN h1).sub hpoly
    rw [sub_zero] at hlim
    exact sub_eq_zero.mp ((hc t ht).trans (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s hs => (hc s hs).symm)) hlim))

/-- The coefficient of a convergent word in the limit at one is a signed multiple zeta value. -/
theorem IsWordCoeff.apply_limit (hφ : IsWordCoeff A B N φ) (hI : IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I)
    (hG : IsTangentialSolution A (kzRegular B) G 1) {P : 𝔸}
    (hP : Tendsto (fun t => logExp (-B) (1 - t) * G t) (𝓝[<] 1) (𝓝 P)) {u : List (Fin 2)}
    (hu : IsConvergent u) (hN : u.length < N) :
    φ u P = (-1 : ℂ) ^ u.count 1 * (multipleZeta (zetaArgs u) : ℂ) := by
  refine tendsto_nhds_unique (((φ u).continuous.tendsto P).comp hP)
    ((tendsto_ofReal_polylog hu).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  have h := hφ.apply_exp_mul hI (u := u) (a := 1) (by simpa using hB) hu.1
    (-(Real.log (1 - t) : ℂ)) (G t)
  rw [← hφ.apply_eq_polylog hI hA hB hG hN hu.2 t ht]
  simpa [logExp_neg_eq] using h.symm

/-- The coefficient of a convergent word in the associator is a signed multiple zeta value. -/
theorem IsWordCoeff.apply_phi (hφ : IsWordCoeff A B N φ) (hI : IsNilpotentSpace I n)
    (hA : A ∈ I) (hB : B ∈ I) {u : List (Fin 2)} (hu : IsConvergent u) (hN : u.length < N) :
    φ u (phi A B) = (-1 : ℂ) ^ u.count 1 * (multipleZeta (zetaArgs u) : ℂ) :=
  hφ.apply_limit hI hA hB (isTangentialSolution_kzBase hI hA hB) (tendsto_phi hI hA hB) hu hN

end Canon.FiniteType.KZ
