import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Absorbing a disc into a patch

Small shifts to the right inside a window of one patch, iterated, carry the window into another
patch. So a set in a patch, together with a disc that meets it only along an arc of its edge,
lies in a single patch.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric Complex

namespace Canon.SurfacePatch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set V}

lemma contDiff_iterate {T : ℂ → ℂ} (h : ContDiff ℝ ∞ T) : ∀ n, ContDiff ℝ ∞ T^[n]
  | 0 => contDiff_id
  | n + 1 => (contDiff_iterate h n).comp h

/-- A shift to the right supported in a bounded window, with a compact part of the window
crossed at a positive speed. -/
lemma exists_shift {W M : Set ℂ} (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hM : IsCompact M)
    (hMW : M ⊆ W) : ∃ T U : ℂ → ℂ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ U ∧ LeftInverse U T ∧
      LeftInverse T U ∧ (∀ w ∉ W, T w = w) ∧ ∃ c > (0 : ℝ), ∀ (n : ℕ), ∀ w ∈ W, ∃ t : ℝ,
        0 ≤ t ∧ T^[n] w = w + t ∧ w + (t : ℝ) ∈ W ∧
          ((∀ τ ∈ Icc 0 t, w + (τ : ℝ) ∈ M) → n * c ≤ t) := by
  obtain ⟨β, hβs, hβd, hβr⟩ := hW.exists_contDiff_support_eq (n := ⊤)
  have hβ0 : ∀ w, 0 ≤ β w := fun w => (hβr (mem_range_self w)).1
  have hβW : ∀ w, β w ≠ 0 ↔ w ∈ W := fun w => by rw [← hβs]; rfl
  have hcs : HasCompactSupport β := by
    rw [HasCompactSupport, tsupport, hβs]
    exact hWb.isCompact_closure
  obtain ⟨B, hB⟩ : ∃ B, ∀ w, ‖fderiv ℝ β w‖ ≤ B :=
    (hcs.fderiv ℝ).exists_bound_of_continuous (hβd.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set s : ℝ := 1 / (2 * (B + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsB : s * B ≤ 1 / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set X : ℂ → ℂ := fun w => ((s * β w : ℝ) : ℂ) with hX
  have hXs : ContDiff ℝ ∞ X :=
    (ofRealCLM.contDiff (n := ∞)).comp ((contDiff_const (c := s)).mul hβd)
  have hXd : ∀ w, ‖fderiv ℝ X w‖ ≤ 1 / 2 := fun w => by
    have h : HasFDerivAt X (ofRealCLM.comp (s • fderiv ℝ β w)) w :=
      ofRealCLM.hasFDerivAt.comp w ((hβd.differentiable (by simp) w).hasFDerivAt.const_mul s)
    rw [h.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ofRealCLM_norm, one_mul, norm_smul, Real.norm_of_nonneg hs0.le]
    exact (mul_le_mul_of_nonneg_left (hB w) hs0.le).trans hsB
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, hfix⟩ := exists_isotopy_of_small hXs fun w => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    exact hXd w
  have hTs : ContDiff ℝ ∞ (T 1) := hT.comp (contDiff_prodMk_right 1)
  have hUs : ContDiff ℝ ∞ (U 1) := hU.comp (contDiff_prodMk_right 1)
  have hTW : ∀ w ∈ W, T 1 w ∈ W := fun w hw => by
    by_contra h
    have h0 : β (T 1 w) = 0 := not_not.1 fun hh => h ((hβW _).1 hh)
    have := hfix 1 (T 1 w) (by simp [hX, h0])
    rw [(LeftInverse.injective (hUT 1)) this] at h
    exact h hw
  have hTo : ∀ w ∉ W, T 1 w = w := fun w hw => hfix 1 w (by
    simp [hX, not_not.1 fun hh => hw ((hβW w).1 hh)])
  obtain ⟨m, hm, hβm⟩ : ∃ m > (0 : ℝ), ∀ w ∈ M, m ≤ β w :=
    hM.exists_forall_le' hβd.continuous.continuousOn fun w hw =>
      (hβ0 w).lt_of_ne' ((hβW w).2 (hMW hw))
  have orbit : ∀ (k : ℕ) (w : ℂ), w ∈ W → ∃ t : ℝ, 0 ≤ t ∧ (T 1)^[k] w = w + t ∧
      w + (t : ℝ) ∈ W ∧ ((∀ τ ∈ Icc 0 t, w + (τ : ℝ) ∈ M) → k * (s * m) ≤ t) := by
    intro k w hw
    induction k with
    | zero => exact ⟨0, le_rfl, by simp, by simpa, fun _ => by simp⟩
    | succ k ih =>
      obtain ⟨t, ht, he, hwt, hb⟩ := ih
      refine ⟨t + s * β (w + t), by have := hβ0 (w + t); positivity, ?_, ?_, fun hM' => ?_⟩
      · rw [iterate_succ_apply', he, hT1, hX]
        push_cast
        ring
      · have := hTW _ hwt
        rw [hT1, hX] at this
        push_cast at this ⊢
        rwa [← add_assoc]
      · have hle : t ≤ t + s * β (w + t) := le_add_of_nonneg_right (mul_nonneg hs0.le (hβ0 _))
        have h3 := hb fun τ hτ => hM' τ ⟨hτ.1, hτ.2.trans hle⟩
        have h4 := mul_le_mul_of_nonneg_left (hβm _ (hM' t ⟨ht, hle⟩)) hs0.le
        push_cast
        linarith
  exact ⟨T 1, U 1, hTs, hUs, hUT 1, hTU 1, hTo, s * m, by positivity, orbit⟩

/-- A set `K` of one patch and a compact part `K'` of a window `W` of another lie in one patch if
rightward segments in the window starting in `K` stay in the first patch, and those from `K'` that
end outside it stay in a compact part of the window. -/
theorem exists_absorb (hS : IsSmoothSurface S) (φ₁ φ₂ : SurfacePatch S) {K : Set V}
    (hK : K ⊆ range φ₁) {W K' M : Set ℂ} (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hK' : K' ⊆ W) (hM : IsCompact M) (hMW : M ⊆ W)
    (h1 : ∀ w ∈ W, φ₂ w ∈ K → ∀ t : ℝ, 0 ≤ t → w + t ∈ W → φ₂ (w + t) ∈ range φ₁)
    (h2 : ∀ w ∈ K', ∀ t : ℝ, 0 ≤ t → w + t ∈ W → φ₂ (w + t) ∉ range φ₁ →
      ∀ τ ∈ Icc 0 t, w + (τ : ℝ) ∈ M) :
    ∃ θ : SurfacePatch S, K ∪ φ₂ '' K' ⊆ range θ := by
  obtain ⟨T, U, hTs, hUs, hUT, hTU, hTo, c, hc, orbit⟩ := exists_shift hW hWb hM hMW
  obtain ⟨ρ, hρ⟩ := hM.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ρ / c)
  obtain ⟨θ, hθ⟩ := φ₂.exists_move hS φ₁ (T := T^[n]) (U := U^[n]) (K := closure W)
    (contDiff_iterate hUs n) ((contDiff_iterate hTs n).differentiable (by simp))
    (hUT.iterate n) (hTU.iterate n)
    hWb.isCompact_closure fun w hw => iterate_fixed (hTo w fun h => hw (subset_closure h)) n
  refine ⟨θ, hθ ▸ ?_⟩
  rintro x (hx | ⟨w, hw, rfl⟩)
  · refine ⟨φ₁.range_subset (hK hx), ?_⟩
    by_cases hr : x ∈ φ₂ '' W
    · obtain ⟨w, hw, rfl⟩ := hr
      obtain ⟨t, ht, he, hwt, -⟩ := orbit n w hw
      rw [moveMap_apply, he]
      exact h1 w hw hx t ht hwt
    · rw [φ₂.moveMap_eq_self (fun w hw => iterate_fixed (hTo w hw) n) hr]
      exact hK hx
  · refine ⟨φ₂.mem w, ?_⟩
    obtain ⟨t, ht, he, hwt, hb⟩ := orbit n w (hK' hw)
    rw [moveMap_apply, he]
    by_contra h
    have hseg := h2 w hw t ht hwt h
    have hlt : 2 * ρ < n * c := (div_lt_iff₀ hc).1 hn
    have h0 : ‖w‖ ≤ ρ := by simpa using hρ (hseg 0 ⟨le_rfl, ht⟩)
    have ht' : ‖w + t‖ ≤ ρ := by simpa using hρ (hseg t ⟨ht, le_rfl⟩)
    have : t ≤ 2 * ρ := by
      have h5 := norm_sub_le (w + t) w
      rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht] at h5
      linarith
    linarith [hb hseg]

/-- A set of one patch and a disc of another lie in one patch if they meet only in the right half
of the edge of the disc and that half lies in the first patch. -/
theorem exists_absorb_semicircle (hS : IsSmoothSurface S) (φ₁ φ₂ : SurfacePatch S) {K : Set V}
    (hK : K ⊆ range φ₁) (hKc : IsClosed K)
    (hmeet : ∀ w, ‖w‖ ≤ 1 → φ₂ w ∈ K → ‖w‖ = 1 ∧ 0 ≤ w.re)
    (harc : ∀ w, ‖w‖ = 1 → 0 ≤ w.re → φ₂ w ∈ range φ₁) :
    ∃ θ : SurfacePatch S, K ∪ φ₂ '' closedBall 0 1 ⊆ range θ := by
  set P := φ₂ ⁻¹' range φ₁ with hP
  have hPo : IsOpen P := φ₂.isOpen_preimage_range φ₁
  have hnorm : ∀ (w : ℂ) (t : ℝ), ‖w + t‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * w.re + t ^ 2 := fun w t => by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im]
    ring
  -- rightward pairs from the set to the complement of the patch reach outside the disc
  obtain ⟨η₁, hη₁, hEsep⟩ : ∃ η₁ > (0 : ℝ), ∀ w, φ₂ w ∈ K → ∀ t : ℝ, 0 ≤ t →
      ‖w‖ < 1 + η₁ → ‖w + t‖ < 1 + η₁ → w + t ∈ P := by
    set E : Set (ℂ × ℝ) := (closedBall 0 2 ×ˢ Icc 0 4) ∩
      {q | φ₂ q.1 ∈ K ∧ q.1 + q.2 ∈ Pᶜ} with hE
    have hEc : IsCompact E := by
      refine ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right ?_
      exact (hKc.preimage (φ₂.continuous.comp continuous_fst)).inter
        (hPo.isClosed_compl.preimage (by fun_prop))
    have hpos : ∀ q ∈ E, 1 < max ‖q.1‖ ‖q.1 + q.2‖ := by
      rintro ⟨w, t⟩ ⟨⟨-, ht⟩, hwK, hwt⟩
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := max_le_iff.1 h
      obtain ⟨hw1, hwre⟩ := hmeet w h1 hwK
      have := hnorm w t
      have ht0 : t = 0 := by
        nlinarith [ht.1, norm_nonneg (w + t), mul_nonneg ht.1 hwre]
      exact hwt (by simpa [hP, ht0] using harc w hw1 hwre)
    obtain ⟨c, hc1, hcE⟩ : ∃ c > (1 : ℝ), ∀ q ∈ E, c ≤ max ‖q.1‖ ‖q.1 + q.2‖ :=
      hEc.exists_forall_le' (by fun_prop) hpos
    refine ⟨min (c - 1) 1, lt_min (by linarith) one_pos, fun w hwK t ht h1 h2 => ?_⟩
    by_contra hwt
    have hw2 : ‖w‖ ≤ 2 := by linarith [min_le_right (c - 1) 1]
    have ht4 : t ≤ 4 := by
      have h5 := norm_sub_le (w + t) w
      rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg ht] at h5
      linarith [min_le_right (c - 1) 1]
    have := hcE (w, t) ⟨⟨mem_closedBall_zero_iff.2 hw2, ht, ht4⟩, hwK, hwt⟩
    linarith [max_lt h1 h2, min_le_left (c - 1) 1]
  obtain ⟨η₂, hη₂, hthick⟩ := ((isCompact_sphere (0 : ℂ) 1).inter_right
    (isClosed_le continuous_const continuous_re)).exists_thickening_subset_open hPo
      (fun w hw => harc w (by simpa using hw.1) hw.2)
  set η := min η₁ η₂ with hη
  have hη0 : 0 < η := lt_min hη₁ hη₂
  refine exists_absorb hS φ₁ φ₂ hK (W := ball 0 (1 + η)) isOpen_ball isBounded_ball
    (closedBall_subset_ball (by linarith)) (isCompact_closedBall 0 1)
    (closedBall_subset_ball (by linarith)) (fun w hw hwK t ht hwt => ?_)
    fun w hw t ht hwt hout τ hτ => ?_
  · rw [mem_ball_zero_iff] at hw hwt
    exact hEsep w hwK t ht (by linarith [min_le_left η₁ η₂]) (by linarith [min_le_left η₁ η₂])
  · rw [mem_closedBall_zero_iff] at hw ⊢
    rw [mem_ball_zero_iff] at hwt
    have hend : ‖w + t‖ ≤ 1 := by
      by_contra h
      push Not at h
      refine hout (hthick (mem_thickening_iff.2 ⟨(‖w + t‖⁻¹ : ℝ) • (w + t), ⟨?_, ?_⟩, ?_⟩))
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (by linarith)
      · have hre : 0 ≤ (w + t).re := by
          by_contra hre
          push Not at hre
          simp only [add_re, ofReal_re] at hre
          nlinarith [hnorm w t, norm_nonneg w]
        simp only [mem_ofPred_eq, smul_re, smul_eq_mul]
        positivity
      · rw [dist_eq_norm]
        calc ‖(w + t) - (‖w + t‖⁻¹ : ℝ) • (w + t)‖
            = |1 - ‖w + t‖⁻¹| * ‖w + t‖ := by
              rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
          _ = ‖w + t‖ - 1 := by
              rw [abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h.le))]
              field_simp
          _ < η₂ := by linarith [min_le_right η₁ η₂]
    have h3 := convex_closedBall (0 : ℂ) 1
    obtain rfl | ht0 := ht.eq_or_lt'
    · simpa [show τ = 0 from le_antisymm hτ.2 hτ.1] using hw
    · have h4 := h3.segment_subset (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hend)
        ⟨1 - τ / t, τ / t, sub_nonneg.2 ((div_le_one ht0).2 hτ.2), div_nonneg hτ.1 ht,
          sub_add_cancel _ _, rfl⟩
      rw [mem_closedBall_zero_iff] at h4
      have ht0' : (t : ℂ) ≠ 0 := mod_cast ht0.ne'
      convert h4 using 2
      simp only [Complex.real_smul]
      push_cast
      field_simp
      ring

/-- A Möbius change of coordinates, cut off to the whole plane, preserving the closed unit disc
and taking the right half of its edge onto a given arc. -/
lemma exists_cap_embedding {u : ℂ} (hu : ‖u‖ = 1) {k : ℝ} (hk : |k| < 1) :
    ∃ χ : ℂ → ℂ, IsPlaneEmbedding χ ∧ χ '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ z, ‖z‖ ≤ 1 → (‖χ z‖ = 1 ↔ ‖z‖ = 1) ∧
        (‖z‖ = 1 → (0 ≤ z.re ↔ 2 * k / (1 + k ^ 2) ≤ (χ z / u).re)) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set R : ℝ := 2 / (1 + |k|) with hR
  have hk0 := abs_nonneg k
  have hR1 : 1 < R := (one_lt_div (by linarith)).2 (by linarith)
  have hkR : |k| * R < 1 := by
    rw [hR, ← mul_div_assoc, div_lt_one (by linarith)]
    linarith
  set b : ℝ := (√(R ^ 2 - 1))⁻¹ with hb
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have hb0 : 0 < b := by positivity
  have hb2 : b ^ 2 * (R ^ 2 - 1) = 1 := by
    rw [hb, inv_pow, Real.sq_sqrt hR2.le, inv_mul_cancel₀ hR2.ne']
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) R with hσ
  have hσball : ∀ w, σ w ∈ ball (0 : ℂ) R := fun w => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) (by linarith : 0 < R)]
    exact σ.map_source (by simp [hσ])
  have hσval : ∀ z : ℂ, σ ((b : ℂ) * z) = (R * b / √(1 + b ^ 2 * ‖z‖ ^ 2) : ℝ) * z := fun z => by
    rw [hσ, OpenPartialHomeomorph.univBall, dif_pos (by linarith : 0 < R)]
    change R • ((√(1 + ‖(b : ℂ) * z‖ ^ 2))⁻¹ • ((b : ℂ) * z)) + 0 = _
    rw [norm_mul, norm_real, Real.norm_of_nonneg hb0.le, mul_pow, add_zero]
    simp only [real_smul]
    push_cast
    ring
  have hden : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → 1 + (k : ℂ) * w ≠ 0 := fun w hw h => by
    rw [mem_ball_zero_iff] at hw
    have h1 : (1 : ℝ) = |k| * ‖w‖ := by
      rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, eq_neg_of_add_eq_zero_right h, norm_neg,
        norm_one]
    nlinarith [mul_le_mul_of_nonneg_left hw.le hk0]
  have hsq : k ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one k).2 hk
  have hkC : (1 : ℂ) - (k : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by linarith : (1 - k ^ 2 : ℝ) ≠ 0)
  set χ : ℂ → ℂ := fun z => u * ((σ (b * z) + k) / (1 + k * σ (b * z))) with hχ
  set g : ℂ → ℂ := fun y => (b⁻¹ : ℝ) * σ.symm ((y / u - k) / (1 - k * (y / u))) with hg
  have hback : ∀ z, (χ z / u - k) / (1 - k * (χ z / u)) = σ (b * z) ∧
      1 - k * (χ z / u) ≠ 0 := fun z => by
    have h0 := hden _ (hσball (b * z))
    have h1 : χ z / u = (σ (b * z) + k) / (1 + k * σ (b * z)) := by
      rw [hχ]
      field_simp
    have h2 : 1 - (k : ℂ) * (χ z / u) = (1 - (k : ℂ) ^ 2) / (1 + k * σ (b * z)) := by
      rw [h1]
      field_simp
      ring
    refine ⟨?_, h2 ▸ div_ne_zero hkC h0⟩
    rw [h2, h1, div_sub' h0, div_div_div_cancel_right₀ h0, div_eq_iff hkC]
    ring
  have hemb : IsPlaneEmbedding χ := by
    have hσd : ContDiff ℝ ∞ (fun z : ℂ => σ (b * z)) :=
      OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_const.mul contDiff_id)
    have hχd : ContDiff ℝ ∞ χ := by
      simp only [hχ, div_eq_mul_inv]
      exact contDiff_const.mul ((hσd.add contDiff_const).mul
        ((contDiff_const.add (contDiff_const.mul hσd)).inv fun z => hden _ (hσball _)))
    refine IsPlaneEmbedding.of_leftInverse (g := g) hχd (fun z => ?_) fun z => ?_
    · refine DifferentiableAt.const_mul ?_ _
      have h1 : DifferentiableAt ℝ σ.symm ((χ z / u - k) / (1 - k * (χ z / u))) := by
        rw [(hback z).1]
        exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
          (isOpen_ball.mem_nhds (hσball _))).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (fun y : ℂ => y / u) (χ z) := by fun_prop
      have h3 : DifferentiableAt ℝ (fun y : ℂ => (y / u - k) / (1 - k * (y / u))) (χ z) := by
        have hne := (hback z).2
        simp only [div_eq_mul_inv] at h2 hne ⊢
        exact (h2.sub_const _).mul (((differentiableAt_const _).sub (h2.const_mul _)).inv hne)
      exact DifferentiableAt.comp (χ z) h1 h3
    · rw [hg]
      simp only [(hback z).1]
      rw [σ.left_inv (by simp [hσ]), ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hb0.ne',
        ofReal_one, one_mul]
  have hnorm : ∀ w : ℂ, normSq (w + k) - normSq (1 + k * w) = (normSq w - 1) * (1 - k ^ 2) :=
    fun w => by
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
        one_im]
      ring
  have hrad : ∀ z : ℂ, normSq (σ (b * z)) - 1 = (‖z‖ ^ 2 - 1) / (1 + b ^ 2 * ‖z‖ ^ 2) := by
    intro z
    rw [hσval, map_mul, normSq_ofReal, normSq_eq_norm_sq z, div_mul_div_comm,
      Real.mul_self_sqrt (by positivity), div_mul_eq_mul_div, div_sub_one (by positivity)]
    congr 1
    linear_combination ‖z‖ ^ 2 * hb2
  have hlevel : ∀ z, normSq (χ z) - 1 = (‖z‖ ^ 2 - 1) / (1 + b ^ 2 * ‖z‖ ^ 2) * (1 - k ^ 2) /
      normSq (1 + k * σ (b * z)) := fun z => by
    have h0 := normSq_pos.2 (hden _ (hσball (b * z)))
    rw [hχ, map_mul, map_div₀, normSq_eq_norm_sq u, hu, one_pow, one_mul, div_sub_one h0.ne',
      hnorm, hrad]
  have hpos : ∀ z, 0 < (1 - k ^ 2) / ((1 + b ^ 2 * ‖z‖ ^ 2) * normSq (1 + k * σ (b * z))) :=
    fun z => div_pos (by linarith)
      (mul_pos (by positivity) (normSq_pos.2 (hden _ (hσball (b * z)))))
  have hlevel' : ∀ z, ‖χ z‖ ^ 2 - 1 =
      (‖z‖ ^ 2 - 1) * ((1 - k ^ 2) / ((1 + b ^ 2 * ‖z‖ ^ 2) * normSq (1 + k * σ (b * z)))) := by
    intro z
    rw [← normSq_eq_norm_sq (χ z), hlevel]
    field_simp
  have hle : ∀ z, ‖χ z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg z), ← sub_nonpos,
      hlevel' z, ← sub_nonpos (a := ‖z‖ ^ 2)]
    exact ⟨fun h => nonpos_of_mul_nonpos_left h (hpos z), fun h =>
      mul_nonpos_of_nonpos_of_nonneg h (hpos z).le⟩
  refine ⟨χ, hemb, Subset.antisymm ?_ fun y hy => ?_, fun z _ => ⟨?_, fun hz => ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    exact (hle z).2 hz
  · rw [mem_closedBall_zero_iff] at hy
    have hyu : ‖y / u‖ ≤ 1 := by rwa [norm_div, hu, div_one]
    have hd : 1 - (k : ℂ) * (y / u) ≠ 0 := fun h => by
      have h1 : (1 : ℝ) = |k| * ‖y / u‖ := by
        rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, ← sub_eq_zero.1 h, norm_one]
      nlinarith [norm_nonneg (y / u)]
    set w := (y / u - k) / (1 - k * (y / u)) with hw
    have hw1 : normSq w ≤ 1 := by
      have h1 : normSq (y / u) ≤ 1 := by
        rw [normSq_eq_norm_sq]
        exact pow_le_one₀ (norm_nonneg _) hyu
      rw [hw, map_div₀, div_le_one (normSq_pos.2 hd)]
      have := hnorm (-(y / u))
      rw [normSq_neg, show -(y / u) + k = -(y / u - k) by ring, normSq_neg,
        show (1 : ℂ) + k * -(y / u) = 1 - k * (y / u) by ring] at this
      nlinarith
    have hwR : w ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      rw [normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg _)] at hw1
      linarith
    have hzy : χ ((b⁻¹ : ℝ) * σ.symm w) = y := by
      have hσw : σ ((b : ℂ) * ((b⁻¹ : ℝ) * σ.symm w)) = w := by
        rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hb0.ne', ofReal_one, one_mul]
        exact σ.right_inv (by rwa [hσ, OpenPartialHomeomorph.univBall_target _ (by linarith)])
      have e1 : w + k = y / u * (1 - (k : ℂ) ^ 2) / (1 - k * (y / u)) := by
        rw [hw, div_add' _ _ _ hd]
        congr 1
        ring
      have e2 : 1 + k * w = (1 - (k : ℂ) ^ 2) / (1 - k * (y / u)) := by
        rw [hw, ← mul_div_assoc, one_add_div hd]
        congr 1
        ring
      simp only [hχ]
      rw [hσw, e1, e2, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ hkC,
        mul_div_cancel₀ _ hu0]
    refine ⟨_, ?_, hzy⟩
    rw [mem_closedBall_zero_iff, ← hle, hzy]
    exact hy
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sub_eq_zero, hlevel' z,
      mul_eq_zero, or_iff_left (hpos z).ne', sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · have hσz : σ (b * z) = z := by
      rw [hσval, hz, one_pow, mul_one]
      have : R * b / √(1 + b ^ 2) = 1 := by
        rw [show 1 + b ^ 2 = (R * b) ^ 2 by linear_combination -hb2,
          Real.sqrt_sq (by positivity), div_self (by positivity)]
      rw [this, ofReal_one, one_mul]
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
    have hd : 0 < 1 + 2 * k * z.re + k ^ 2 := by
      have h0 := normSq_pos.2 (hden _ (hσball (b * z)))
      rw [hσz] at h0
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re,
        one_im] at h0
      nlinarith
    have hre : (χ z / u).re = (z.re * (1 + k ^ 2) + 2 * k) / (1 + 2 * k * z.re + k ^ 2) := by
      rw [hχ]
      simp only [hσz, mul_div_cancel_left₀ _ hu0, div_re, normSq_apply, add_re, add_im, mul_re,
        mul_im, ofReal_re, ofReal_im, one_re, one_im]
      rw [← add_div]
      congr 1
      · linear_combination k * hz2
      · linear_combination k ^ 2 * hz2
    rw [hre, div_le_div_iff₀ (by positivity) hd, ← sub_nonneg (a := _ * (1 + k ^ 2))]
    have e : (z.re * (1 + k ^ 2) + 2 * k) * (1 + k ^ 2) - 2 * k * (1 + 2 * k * z.re + k ^ 2) =
        z.re * (1 - k ^ 2) ^ 2 := by ring
    rw [e]
    exact ⟨fun h => mul_nonneg h (sq_nonneg _), fun h =>
      nonneg_of_mul_nonneg_left h (pow_pos (by linarith) 2)⟩

/-- A set of one patch and a disc of another lie in one patch if they meet only in an arc of the
edge of the disc that lies in the first patch. -/
theorem exists_absorb_disc (hS : IsSmoothSurface S) (φ₁ φ₂ : SurfacePatch S) {K : Set V}
    (hK : K ⊆ range φ₁) (hKc : IsClosed K) {J : Set ℂ} (hJ : IsPreconnected J)
    (hJc : IsCompact J) (hne : J.Nonempty) (hJs : J ⊆ sphere 0 1) (hJp : ¬ sphere 0 1 ⊆ J)
    (hmeet : ∀ w, ‖w‖ ≤ 1 → φ₂ w ∈ K → w ∈ J) (hJP : φ₂ '' J ⊆ range φ₁) :
    ∃ θ : SurfacePatch S, K ∪ φ₂ '' closedBall 0 1 ⊆ range θ := by
  set P := φ₂ ⁻¹' range φ₁ with hP
  have hPo : IsOpen P := φ₂.isOpen_preimage_range φ₁
  obtain ⟨c, hc, hcJ⟩ := not_subset.1 hJp
  rw [mem_sphere_zero_iff_norm] at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hslit : ∀ y ∈ J, y / (-c) ∈ slitPlane ∧ ‖y / (-c)‖ = 1 := fun y hy => by
    have hy1 : ‖y / (-c)‖ = 1 := by
      rw [norm_div, norm_neg, hc, mem_sphere_zero_iff_norm.1 (hJs hy), div_one]
    refine ⟨?_, hy1⟩
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, fun h => by simp [h] at hy1⟩
    have hm : y / (-c) = -1 := by
      have := norm_mul_exp_arg_mul_I (y / (-c))
      rwa [hy1, h, exp_pi_mul_I, ofReal_one, one_mul, eq_comm] at this
    rw [div_eq_iff (neg_ne_zero.2 hc0), neg_mul_neg, one_mul] at hm
    exact hcJ (hm ▸ hy)
  have hargc : ContinuousOn (fun y : ℂ => arg (y / (-c))) J := fun y hy =>
    (ContinuousAt.comp (f := fun y : ℂ => y / (-c)) (continuousAt_arg (hslit y hy).1)
      (by fun_prop)).continuousWithinAt
  set I := (fun y : ℂ => arg (y / (-c))) '' J with hI
  have hIc : IsCompact I := hJc.image_of_continuousOn hargc
  obtain ⟨a, ha⟩ := hIc.exists_isLeast (hne.image _)
  obtain ⟨d, hd⟩ := hIc.exists_isGreatest (hne.image _)
  have hIcc : Icc a d ⊆ I := (hJ.image _ hargc).Icc_subset ha.1 hd.1
  have hrep : ∀ y ∈ J, y = -c * exp (arg (y / (-c)) * Complex.I) := fun y hy => by
    have := norm_mul_exp_arg_mul_I (y / (-c))
    rw [(hslit y hy).2, ofReal_one, one_mul] at this
    rw [this, mul_div_cancel₀ _ (neg_ne_zero.2 hc0)]
  set G : Set ℝ := (fun t : ℝ => -c * exp (t * Complex.I)) ⁻¹' P ∩ Ioo (-Real.pi) Real.pi
  have hG : IsOpen G := (hPo.preimage (by fun_prop)).inter isOpen_Ioo
  have hsub : Icc a d ⊆ G := fun t ht => by
    obtain ⟨y, hy, rfl⟩ := hIcc ht
    refine ⟨?_, neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.1
      (hslit y hy).1).1⟩
    simp only [mem_preimage]
    rw [← hrep y hy]
    exact hJP (mem_image_of_mem _ hy)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open hG hsub
  have had : a ≤ d := hd.2 ha.1
  have hext : ∀ t ∈ Icc (a - δ) (d + δ), t ∈ G := fun t ht => hthick
    (mem_cthickening_of_dist_le t (max a (min d t)) δ _ ⟨le_max_left _ _,
      max_le had (min_le_left _ _)⟩ (by
        rw [Real.dist_eq, abs_le]
        rcases le_total t a with h | h <;> rcases le_total t d with h' | h' <;>
          simp only [min_eq_right, min_eq_left, h, h', max_eq_left, max_eq_right, had] <;>
          constructor <;> linarith [ht.1, ht.2]))
  set α := (d - a) / 2 + δ with hα
  set m := (a + d) / 2 with hm
  have hα0 : 0 < α := by rw [hα]; linarith
  have hαπ : α < Real.pi := by
    have h1 := (hext (a - δ) ⟨le_rfl, by linarith⟩).2.1
    have h2 := (hext (d + δ) ⟨by linarith, le_rfl⟩).2.2
    rw [hα]
    linarith
  set u := -c * exp (m * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, norm_neg, hc, norm_exp_ofReal_mul_I, one_mul]
  have hu0 : u ≠ 0 := mul_ne_zero (neg_ne_zero.2 hc0) (exp_ne_zero _)
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  set k := Real.cos α / (1 + Real.sin α) with hk
  have hk1 : |k| < 1 := by
    rw [hk, abs_div, abs_of_pos (by linarith : (0:ℝ) < 1 + Real.sin α), div_lt_one (by linarith)]
    linarith [Real.abs_cos_le_one α]
  have hkcos : 2 * k / (1 + k ^ 2) = Real.cos α := by
    rw [hk]
    field_simp
    linear_combination -Real.cos α * Real.sin_sq_add_cos_sq α
  obtain ⟨χ, hχ, hdisc, hχc⟩ := exists_cap_embedding hu1 hk1
  refine (exists_absorb_semicircle hS φ₁ (φ₂.comp hχ) hK hKc (fun w hw hwK => ?_)
    fun w hw hre => ?_).imp fun θ hθ => ?_
  · have hJw := hmeet (χ w)
      (by simpa using hdisc.subset ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩) hwK
    have hw1 : ‖w‖ = 1 := (hχc w hw).1.1 (by simpa using hJs hJw)
    refine ⟨hw1, ((hχc w hw).2 hw1).2 ?_⟩
    rw [hkcos, hu, hrep _ hJw, mul_div_mul_left _ _ (neg_ne_zero.2 hc0), ← exp_sub, ← sub_mul,
      ← ofReal_sub, exp_ofReal_mul_I_re]
    have ht : arg (χ w / -c) ∈ Icc a d := ⟨ha.2 ⟨_, hJw, rfl⟩, hd.2 ⟨_, hJw, rfl⟩⟩
    rw [← Real.cos_abs (_ - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hαπ.le
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · have h1 := (hχc w hw.le).1.2 hw
    have h2 := ((hχc w hw.le).2 hw).1 hre
    rw [hkcos] at h2
    set t := arg (χ w / u) with ht
    have hrepw : χ w = -c * exp ((m + t : ℝ) * Complex.I) := by
      have := norm_mul_exp_arg_mul_I (χ w / u)
      rw [norm_div, h1, hu1, div_one, ofReal_one, one_mul, eq_div_iff hu0, hu] at this
      rw [← this, ofReal_add, add_mul, exp_add]
      ring
    have hre' : (χ w / u).re = Real.cos |t| := by
      rw [Real.cos_abs, ht, cos_arg (div_ne_zero (by rintro h; simp [h] at h1) hu0), norm_div, h1,
        hu1]
      simp
    rw [hre'] at h2
    have htα : |t| ≤ α := by
      by_contra h
      exact absurd h2 (not_le.2 (Real.strictAntiOn_cos ⟨hα0.le, hαπ.le⟩
        ⟨abs_nonneg _, abs_arg_le_pi _⟩ (not_le.1 h)))
    have := abs_le.1 htα
    show φ₂ (χ w) ∈ range φ₁
    rw [hrepw]
    exact (hext (m + t) ⟨by linarith [this.1], by linarith [this.2]⟩).1
  · refine (union_subset_union_right K ?_).trans hθ
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hdisc.symm.subset hy
    exact ⟨z, hz, rfl⟩

end Canon.SurfacePatch
