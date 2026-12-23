/-
Slowly growing solutions at an end with a kernel.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointPairing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# Limits in the kernel of an end

A homogeneous solution which grows more slowly than the least non-zero eigenvalue of its end, at
a rate slower than the end is approached, converges exponentially to a vector in the kernel.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_kernel_limit_atTop`: the limit.
-/

open Real Set
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A function with exponentially small derivative has a limit, which it approaches
exponentially. -/
theorem exists_abs_sub_le_exp_of_deriv {c c' : ℝ → ℝ} {M q : ℝ} (hq : 0 < q)
    (hc : ∀ t, HasDerivAt c (c' t) t) (hle : ∀ t, 0 ≤ t → |c' t| ≤ M * exp (-q * t)) :
    ∃ L, ∀ t, 0 ≤ t → |c t - L| ≤ M / q * exp (-q * t) := by
  set g : ℝ → ℝ := fun t => M / q * exp (-q * t)
  have hg : ∀ t, HasDerivAt g (-(M * exp (-q * t))) t := fun t =>
    ((((hasDerivAt_id' t).const_mul (-q)).exp).const_mul (M / q)).congr_deriv (by field_simp)
  have hu : MonotoneOn (fun t => c t - g t) (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => ((hc t).sub (hg t)).continuousAt.continuousWithinAt)
    (fun t _ => ((hc t).sub (hg t)).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      rw [((hc t).fun_sub (hg t)).deriv]
      linarith [abs_le.1 (hle t (le_of_lt ht))]
  have hv : AntitoneOn (fun t => c t + g t) (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => ((hc t).add (hg t)).continuousAt.continuousWithinAt)
    (fun t _ => ((hc t).add (hg t)).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      rw [((hc t).fun_add (hg t)).deriv]
      linarith [abs_le.1 (hle t (le_of_lt ht))]
  have hM : 0 ≤ M := by simpa using (abs_nonneg _).trans (hle 0 le_rfl)
  have hle' : ∀ s t, 0 ≤ s → 0 ≤ t → c s - g s ≤ c t + g t := fun s t hs ht => by
    have h1 := hu (mem_Ici.2 hs) (mem_Ici.2 (hs.trans (le_max_left s t))) (le_max_left s t)
    have h2 := hv (mem_Ici.2 ht) (mem_Ici.2 (ht.trans (le_max_right s t))) (le_max_right s t)
    have h3 : (0 : ℝ) ≤ g (max s t) := mul_nonneg (div_nonneg hM hq.le) (exp_pos _).le
    simp only at h1 h2
    linarith
  refine ⟨sSup ((fun t => c t - g t) '' Ici 0), fun t ht => abs_le.2 ⟨?_, ?_⟩⟩
  · have := csSup_le (s := (fun t => c t - g t) '' Ici 0) (nonempty_Ici.image _) (a := c t + g t)
      (by rintro _ ⟨s, hs, rfl⟩; exact hle' s t hs ht)
    linarith
  · have := le_csSup (s := (fun t => c t - g t) '' Ici 0) ⟨c 0 + g 0, by
      rintro _ ⟨s, hs, rfl⟩; exact hle' s 0 hs le_rfl⟩ ⟨t, ht, rfl⟩
    linarith

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}
  {B₀ : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {e : ι → S} {lam : ι → ℝ} {x : ℝ → H}
  {K C κ ρ : ℝ}

/-- **Limits in the kernel.**  A solution which grows more slowly than the non-zero eigenvalues
converges exponentially to a combination of the eigenvectors of the eigenvalue zero. -/
theorem exists_kernel_limit_atTop (hie : ∀ k, i (e k) = b k)
    (hAe : ∀ k, A (e k) + B₀ (b k) = lam k • b k) (hsymm : ∀ p q, ⟪A p, i q⟫ = ⟪i p, A q⟫)
    (hB₀ : ∀ u v, ⟪B₀ u, v⟫ = ⟪u, B₀ v⟫) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
    (hx : IsWeak i A B 0 x) (hxc : Continuous x) (hB : Continuous B)
    (hlim : ∀ t, 0 ≤ t → ‖B t - B₀‖ ≤ K * exp (-κ * t))
    (hgrow : ∀ t, 0 ≤ t → ‖x t‖ ≤ C * exp (ρ * t)) (hρ : 0 ≤ ρ) (hρκ : ρ < κ)
    (hsep : ∀ k, lam k ≠ 0 → ρ < |lam k|) :
    ∃ (F : Finset ι) (a : ι → ℝ) (r C' : ℝ), 0 < r ∧ (∀ k ∈ F, lam k = 0) ∧
      ∀ t, 0 ≤ t → ‖x t - ∑ k ∈ F, a k • b k‖ ≤ C' * exp (-r * t) := by
  classical
  obtain ⟨F₁, hF₁⟩ := hfin 1
  set F := F₁.filter fun k => lam k = 0 with hFdef
  have hF : ∀ k, k ∈ F ↔ lam k = 0 := fun k => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    by_contra hk
    exact absurd (hF₁ k hk) (by rw [h, abs_zero]; norm_num)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hgrow 0 le_rfl)
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hlim 0 le_rfl)
  -- the kernel coefficients
  have hpert : ∀ t, 0 ≤ t → ∀ v : H, ‖(B t - B₀) v‖ ≤ K * exp (-κ * t) * ‖v‖ := fun t ht v =>
    ((B t - B₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hlim t ht) (norm_nonneg v))
  set q := κ - ρ with hq
  have hq0 : 0 < q := sub_pos.2 hρκ
  have hcoef : ∀ k ∈ F, ∃ L, ∀ t, 0 ≤ t → |⟪x t, b k⟫ - L| ≤ K * C / q * exp (-q * t) :=
    fun k hk => by
    refine exists_abs_sub_le_exp_of_deriv hq0 (c' := fun t => -⟪(B t - B₀) (x t), b k⟫)
      (fun t => ?_) fun t ht => ?_
    · have h := hx (e k) t
      simp only [hie, Pi.zero_apply, inner_zero_left] at h
      refine h.congr_deriv ?_
      have hz : ⟪x t, A (e k)⟫ + ⟪B₀ (x t), b k⟫ = 0 := by
        rw [hB₀, ← inner_add_right, hAe, (hF k).1 hk, zero_smul, inner_zero_right]
      rw [sub_apply, inner_sub_left]
      linarith
    · rw [abs_neg, real_inner_comm]
      refine (abs_inner_le k _).trans ((hpert t ht _).trans ?_)
      calc K * exp (-κ * t) * ‖x t‖ ≤ K * exp (-κ * t) * (C * exp (ρ * t)) :=
            mul_le_mul_of_nonneg_left (hgrow t ht) (mul_nonneg hK (exp_pos _).le)
        _ = K * C * exp (-q * t) := by
            rw [show -q * t = -κ * t + ρ * t by rw [hq]; ring, exp_add]
            ring
  choose! L hL using hcoef
  set c := ∑ k ∈ F, L k • b k with hcdef
  -- the end without kernel
  set lam' : ι → ℝ := fun k => if k ∈ F then ρ + 1 else lam k with hlam'
  set B' := B₀ + (ρ + 1) • cut b F with hB'
  have hAe' : ∀ k, A (e k) + B' (b k) = lam' k • b k := fun k => by
    have hcut : cut b F (b k) = if k ∈ F then b k else 0 := by
      rw [cut_apply]
      simp [orthonormal_iff_ite.1 b.orthonormal]
    rw [hB', add_apply, ← add_assoc, hAe, smul_apply, hcut, hlam']
    by_cases h : k ∈ F
    · simp [h, (hF k).1 h]
    · simp [h]
  have hB'symm : ∀ u v, ⟪B' u, v⟫ = ⟪u, B' v⟫ := fun u v => by
    simp [hB', inner_add_left, inner_add_right, real_inner_smul_right, hB₀,
      cut_apply, inner_sum, mul_comm, real_inner_comm]
  have hlarge : ∀ k, ρ < |lam' k| := fun k => by
    by_cases h : k ∈ F
    · simp only [hlam', if_pos h]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [hlam', if_neg h]
      exact hsep k fun h0 => h ((hF k).2 h0)
  have hfin' : ∀ N, ∃ F' : Finset ι, ∀ k ∉ F', N ≤ |lam' k| := fun N => by
    obtain ⟨F₂, hF₂⟩ := hfin N
    refine ⟨F₂ ∪ F, fun k hk => ?_⟩
    rw [Finset.notMem_union] at hk
    simpa [hlam', hk.2] using hF₂ k hk.1
  obtain ⟨ν, hν, hνle⟩ := exists_gap (lam := fun k => |lam' k| - ρ)
    (fun k => (sub_pos.2 (hlarge k)).ne') fun N => (hfin' (N + ρ)).imp fun F' h k hk => by
      rw [abs_of_pos (sub_pos.2 (hlarge k))]
      linarith [h k hk]
  have hgap := isEndGap_of_eigenbasis hie hAe' hsymm hB'symm hfin' (μ := ρ + ν) (by linarith) 0
    fun k => by
      have := hνle k
      rw [abs_of_pos (sub_pos.2 (hlarge k))] at this
      rw [sub_zero]
      linarith
  set r := min q (ν / 2)
  have hr : 0 < r := lt_min hq0 (half_pos hν)
  have hcw : IsWeak i A B (fun t => (B t - B₀) c) fun _ => c := fun φ t => by
    refine (hasDerivAt_const t _).congr_deriv ?_
    have hk : ∀ k ∈ F, ⟪b k, A φ⟫ + ⟪B₀ (b k), i φ⟫ = 0 := fun k hk => by
      rw [← hie k, ← hsymm, ← inner_add_left, hie k, hAe k, (hF k).1 hk, zero_smul, inner_zero_left]
    have hsum : ⟪c, A φ⟫ + ⟪B₀ c, i φ⟫ = 0 := by
      simp only [hcdef, map_sum, map_smul, sum_inner, real_inner_smul_left,
        ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_eq_zero fun k hk' => by rw [hk k hk', mul_zero]
    simp only [sub_apply, inner_sub_left]
    linarith
  have hz := (hx.sub hcw).change fun t => B t + (ρ + 1) • cut b F
  set z : ℝ → H := x - fun _ => c with hzdef
  set f : ℝ → H := fun t => (ρ + 1) • cut b F (z t) - (B t - B₀) c with hf
  have hweak : IsWeak i A (fun t => B t + (ρ + 1) • cut b F) f z := by
    convert hz using 1
    funext t
    simp [hf, hzdef]
    abel
  have hzc : Continuous z := hxc.sub continuous_const
  have hcutle : ∀ t, 0 ≤ t → ‖cut b F (z t)‖ ≤ F.card * (K * C / q * exp (-q * t)) := fun t ht => by
    rw [cut_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * C / q * exp (-q * t))
      fun k hk => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs, hzdef, Pi.sub_apply,
      inner_sub_right, hcdef]
    simpa [inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal, hk,
      real_inner_comm (b k)] using hL k hk t ht
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_of_gap_atTop (B := fun t => B t + (ρ + 1) • cut b F)
    (B₀ := B') (g := 0) (s := -ρ) (r := r) (κ := κ) (K := K) (C := C + ‖c‖)
    (D := (ρ + 1) * (F.card * (K * C / q)) + K * ‖c‖) hgap (hρ.trans_lt hρκ)
    (hB.add continuous_const) hweak
    (((continuous_const.clm_apply hzc).const_smul _).sub
      ((hB.sub continuous_const).clm_apply continuous_const))
    hzc (by rw [sub_zero, abs_neg, abs_of_nonneg hρ]; linarith)
    (by rw [sub_zero, abs_of_pos hr]; linarith [min_le_right q (ν / 2)])
    (fun t ht => by simpa [hB'] using hlim t ht)
    (fun t ht => by
      rw [hzdef, Pi.sub_apply, neg_neg, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hgrow t ht)
        (le_mul_of_one_le_right (norm_nonneg c) (one_le_exp (mul_nonneg hρ ht)))))
    (fun t ht => by
      have hexp : ∀ {s : ℝ}, r ≤ s → exp (-s * t) ≤ exp (-r * t) := fun {s} hs =>
        exp_le_exp.2 (by nlinarith)
      refine (norm_sub_le _ _).trans ((add_le_add ((norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hcutle t ht) (norm_nonneg _))) (hpert t ht c)).trans ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ + 1),
        add_mul ((ρ + 1) * (F.card * (K * C / q))) (K * ‖c‖)]
      refine add_le_add ?_ ?_
      · refine le_of_eq_of_le (b := (ρ + 1) * (F.card * (K * C / q)) * exp (-q * t)) (by ring) ?_
        exact mul_le_mul_of_nonneg_left (hexp (min_le_left _ _)) (mul_nonneg (by linarith)
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hK hC) hq0.le)))
      · refine le_of_eq_of_le (b := K * ‖c‖ * exp (-κ * t)) (by ring) ?_
        exact mul_le_mul_of_nonneg_left (hexp ((min_le_left _ _).trans (by linarith [hq])))
          (mul_nonneg hK (norm_nonneg c)))
  exact ⟨F, L, r, C', hr, fun k hk => (hF k).1 hk, hC'⟩

end FarTopology.InstantonClosed.Cylinder
