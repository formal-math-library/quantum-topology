/-
The maximum principle inside an open set of the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Decay

/-!
# The maximum principle inside an open set

Let `P` be a smooth function on an open set of the cylinder `ℝ × Y`, with `Y` closed, that is
bounded above and satisfies `Δ P ≥ r P / 3 - k` where it is positive, for large `r`.  On a compact
subset `P` is at most of the order `1 / r`, up to the bound divided by a high power of `r`.  The
constants are the same for a compact family of frames.

## Main results

* `SeibergWitten.LargeField.exists_cutoff`: cut-off functions on the cylinder.
* `SeibergWitten.LargeField.exists_abs_pathLaplacian_le`: the bounds of their derivatives.
* `SeibergWitten.LargeField.exists_le_exp_of_le_pathLaplacian`,
  `SeibergWitten.LargeField.exists_le_of_le_pathLaplacian`: the maximum principle.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- **Cut-off functions** on the cylinder: they are one on a given compact set and zero off a
compact subset of a given open set. -/
theorem exists_cutoff [CompactSpace Y] [T2Space Y] {O A : Set (ℝ × Y)} (hO : IsOpen O)
    (hA : IsCompact A) (hAO : A ⊆ O) : ∃ ψ : ℝ → Y → ℝ, IsSmoothFunctionFamily ψ ∧
      (∀ t y, ψ t y ∈ Icc 0 1) ∧ (∀ p ∈ A, ψ p.1 p.2 = 1) ∧
      ∃ L, IsCompact L ∧ L ⊆ O ∧ ∀ p ∉ L, ψ p.1 p.2 = 0 := by
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨L, hL, hAL, hLO⟩ := exists_compact_between hA hO hAO
  obtain ⟨ψ, h1, h0, h⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := (⊤ : ℕ∞)) hA.isClosed hAL
  exact ⟨fun t y => ψ (t, y), ψ.contMDiff, fun t y => h (t, y),
    fun p hp => h1.self_of_nhdsSet p hp, L, hL, hLO, fun p hp => h0 p hp⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivatives of a smooth family of paths along a smooth family of frames. -/
theorem IsFrameFamily.pathDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hE : IsFrameFamily e) {f : W → ℝ → Y → V}
    (hf : IsSmoothFunctionFamily fun p : W × ℝ => f p.1 p.2) (i : Option (Fin 3)) :
    IsSmoothFunctionFamily fun p : W × ℝ => pathDeriv (e p.1) i (f p.1) p.2 := by
  cases i with
  | none =>
    obtain ⟨e₀, he₀, -⟩ := hE
    exact (isSmoothFunctionFamily_pathDeriv he₀ (u := f)
      (hf.comp_left (g := Prod.swap) (contDiff_snd.prodMk contDiff_fst)) none).comp_left
        (g := Prod.swap) (contDiff_snd.prodMk contDiff_fst)
  | some i =>
    obtain ⟨e₀, he₀, h⟩ := hE
    exact IsFrameFamily.frameDeriv (e := fun p : W × ℝ => e p.1)
      ⟨e₀, he₀, fun i j => (h i j).comp_left contDiff_fst⟩ hf i

variable {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ} [CompactSpace Y]

/-- **The derivatives of a smooth path** are bounded over compact intervals of the time, for a
compact family of frames. -/
theorem exists_abs_pathLaplacian_le (hE : IsFrameFamily e) (hM : IsCompact M) {ψ : ℝ → Y → ℝ}
    (hψ : IsSmoothFunctionFamily ψ) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ w ∈ M, ∀ t, |t| ≤ T → ∀ y,
      (∀ i, |pathDeriv (e w) i ψ t y| ≤ C) ∧ |pathLaplacian (e w) ψ t y| ≤ C ∧
        |metricLaplacian (he w) ψ t y| ≤ C := by
  have h1 (i : Option (Fin 3)) := hE.pathDeriv (f := fun _ => ψ) (hψ.comp_left contDiff_snd) i
  have h2 (i : Option (Fin 3)) := hE.pathDeriv (f := fun w => pathDeriv (e w) i ψ) (h1 i) i
  have hM' := hM.prod (isCompact_Icc (a := -T) (b := T))
  obtain ⟨C₁, hC₁, h3⟩ := exists_norm_le_of_isCompact hM' h1
  obtain ⟨C₂, hC₂, h4⟩ := exists_norm_le_of_isCompact hM' h2
  obtain ⟨C₃, hC₃, h5⟩ := exists_norm_le_of_isCompact hM
    fun j : Fin 3 => IsSmoothFunctionFamily.sum (s := Finset.univ)
      fun i : Fin 3 => hE.structureFunction he i j i
  refine ⟨C₁ + 4 * C₂ + 3 * (C₃ * C₁), by positivity, fun w hw t ht y => ?_⟩
  have hwt : (w, t) ∈ M ×ˢ Icc (-T) T := ⟨hw, abs_le.1 ht⟩
  have h6 : |pathLaplacian (e w) ψ t y| ≤ 4 * C₂ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ C₂ fun i _ => h4 i (w, t) hwt y).trans_eq (by simp))
  have h7 : |∑ j, frameDivergence (he w) j y * frameDeriv (e w) j (ψ t) y| ≤ 3 * (C₃ * C₁) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (C₃ * C₁) fun j _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (h5 j w hw y) (h3 (some j) (w, t) hwt y) (abs_nonneg _) hC₃
  have h8 : 0 ≤ C₃ * C₁ := by positivity
  refine ⟨fun i => (h3 i (w, t) hwt y).trans (by linarith), h6.trans (by linarith), ?_⟩
  rw [metricLaplacian]
  exact (abs_add_le _ _).trans (by linarith)

/-- An exponential function is at most a power. -/
theorem exp_neg_le_div {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Real.exp (-(√r * c / 5)) ≤ 15000 / c ^ 4 / r ^ 2 := by
  have h1 := Real.pow_div_factorial_le_exp (√r * c / 5) (by positivity) 4
  have h2 : (√r * c / 5) ^ 4 / (Nat.factorial 4 : ℝ) = r ^ 2 * c ^ 4 / 15000 := by
    have h3 : √r ^ 4 = r ^ 2 := by rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr.le]
    rw [div_pow, mul_pow, h3]
    norm_num [Nat.factorial]
    ring
  rw [h2] at h1
  rw [Real.exp_neg, div_div]
  refine inv_le_of_inv_le₀ (by positivity) (le_trans (le_of_eq ?_) h1)
  field_simp

include he in
/-- **The maximum principle inside an open set**: the bound of the function on the open set enters
with an exponentially small factor. -/
theorem exists_le_exp_of_le_pathLaplacian [T2Space Y] (hE : IsFrameFamily e) (hM : IsCompact M)
    {O A : Set (ℝ × Y)} (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O) : ∃ c, 0 < c ∧ ∀ w ∈ M,
      ∀ r, 1 ≤ r → ∀ P, IsSmoothFunctionFamily P → ∀ T k, 0 ≤ T → 0 ≤ k →
        (∀ p ∈ O, P p.1 p.2 ≤ T) →
        (∀ p ∈ O, 0 < P p.1 p.2 → r / 3 * P p.1 p.2 - k ≤ pathLaplacian (e w) P p.1 p.2) →
        ∀ p ∈ A, P p.1 p.2 ≤ T * Real.exp (-(√r * c / 5)) + 3 * k / r := by
  obtain ⟨ψ, hψ, hψ01, hψA, L, hL, hLO, hψL⟩ := exists_cutoff hO hA hAO
  obtain ⟨S, hS⟩ := hL.exists_bound_of_continuousOn (f := Prod.fst) continuousOn_fst
  obtain ⟨D, hD, hψD⟩ := exists_abs_pathLaplacian_le (he := he) hE hM hψ S
  set c := 1 / (2 * (D + 1))
  have hc : 0 < c := by positivity
  have hcD : c * D ≤ 1 / 2 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨c, hc, fun w hw r hr P hP T k hT hk hPT hPΔ p hp => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hr0 : 0 < r := by linarith
  set l := 3 / (ε * r)
  have hl : 0 < l := by positivity
  have hh : IsSmoothFunctionFamily fun t y => c * ψ t y := hψ.const_smul c
  have hE' : IsSmoothFunctionFamily fun t y => Real.exp (-(√r * (c * ψ t y) / 5)) :=
    (show ContDiff ℝ ∞ fun x : ℝ => Real.exp (-(√r * x / 5)) by fun_prop).contMDiff.comp hh
  have hlP : IsSmoothFunctionFamily fun t y => l * P t y := hP.const_smul l
  have hG : IsSmoothFunctionFamily fun t y => l * P t y -
      l * T * Real.exp (-(√r * (c * ψ t y) / 5)) - (3 * (l * k) + 3) / r :=
    (hlP.sub (hE'.const_smul (l * T))).sub contMDiff_const
  have hk0 : 0 ≤ (3 * (l * k) + 3) / r := by positivity
  have hpos {q : ℝ × Y} (hq : 0 < ψ q.1 q.2) : q ∈ L := by_contra fun h => hq.ne' (hψL q h)
  have key := nonpos_of_pathLaplacian_pos (he w) hG hL (W := {q | 0 < ψ q.1 q.2})
    (isOpen_lt continuous_const hψ.continuous) (fun q hq => hpos hq) (fun q hq hq' => ?_)
    (fun q hq hq' => ?_) (hpos (by rw [hψA p hp]; exact one_pos))
  · rw [hψA p hp, mul_one] at key
    refine le_of_mul_le_mul_left (le_of_sub_nonpos (key.trans_eq' ?_)) hl
    simp only [l]
    field_simp
    ring
  · have h0 : ψ q.1 q.2 = 0 := le_antisymm (not_lt.1 hq') (hψ01 _ _).1
    rw [h0]
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_left (hPT q (hLO hq)) hl.le]
  · have hqL := hpos hq
    obtain ⟨h1, h2, -⟩ := hψD w hw q.1 (hS q hqL) q.2
    refine one_pos.trans_le (one_le_pathLaplacian_sub_exp (he w) hlP hh hr0 (by positivity)
      ?_ ?_ ?_ hq')
    · have h3 (i : Option (Fin 3)) : pathDeriv (e w) i (fun t y => c * ψ t y) q.1 q.2 ^ 2 ≤
          (1 / 2) ^ 2 := by
        rw [pathDeriv_const_mul c hψ, ← sq_abs, abs_mul, abs_of_pos hc]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left (h1 i) hc.le).trans hcD) 2
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h3 i).trans ?_
      norm_num
    · rw [pathLaplacian_const_mul (he w) hψ]
      have h3 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hc.le
      linarith [Real.one_le_sqrt.2 hr]
    · rw [pathLaplacian_const_mul (he w) hP]
      have h3 : 0 ≤ l * T * Real.exp (-(√r * (c * ψ q.1 q.2) / 5)) := by positivity
      have h4 : 0 < P q.1 q.2 := pos_of_mul_pos_right (by linarith) hl.le
      linarith [mul_le_mul_of_nonneg_left (hPΔ q (hLO hqL) h4) hl.le]

include he in
/-- **The maximum principle inside an open set.** -/
theorem exists_le_of_le_pathLaplacian [T2Space Y] (hE : IsFrameFamily e) (hM : IsCompact M)
    {O A : Set (ℝ × Y)} (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O) : ∃ C, 1 ≤ C ∧ ∀ w ∈ M,
      ∀ r, 1 ≤ r → ∀ P, IsSmoothFunctionFamily P → ∀ T k, 0 ≤ T → 0 ≤ k →
        (∀ p ∈ O, P p.1 p.2 ≤ T) →
        (∀ p ∈ O, 0 < P p.1 p.2 → r / 3 * P p.1 p.2 - k ≤ pathLaplacian (e w) P p.1 p.2) →
        ∀ p ∈ A, P p.1 p.2 ≤ C * T / r ^ 2 + (3 * k + 3) / r := by
  obtain ⟨c, hc, h⟩ := exists_le_exp_of_le_pathLaplacian (he := he) hE hM hO hA hAO
  refine ⟨15000 / c ^ 4 + 1, by linarith [show 0 ≤ 15000 / c ^ 4 by positivity],
    fun w hw r hr P hP T k hT hk hPT hPΔ p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_le_div hc hr0) hT
  have h2 : T * (15000 / c ^ 4 / r ^ 2) ≤ (15000 / c ^ 4 + 1) * T / r ^ 2 := by
    rw [← mul_div_assoc, mul_comm T]
    gcongr
    linarith
  have h3 : 3 * k / r ≤ (3 * k + 3) / r := by gcongr; linarith
  linarith [h w hw r hr P hP T k hT hk hPT hPΔ p hp]

end SeibergWitten.LargeField
