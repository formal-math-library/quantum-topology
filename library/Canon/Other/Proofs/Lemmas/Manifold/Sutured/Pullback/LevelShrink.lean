import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Shrinking the charts of a filling along the level

The profiles of the handles vanish near the ends of the boxes. So a change of the level that is
the identity where they do not, and keeps away from the ends, gives charts of the same filling
that are shorter.

## Main results

* `Canon.Sutured.IsFilling.exists_levelShrink`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A change of the level that is the identity up to `T₀` and shortens the box. -/
private theorem exists_shortening {T₀ : ℝ} (hT₀ : T₀ ∈ Ioo (1 : ℝ) 2) :
    ∃ (ν : ℝ) (H : ℝ ≃ₜ ℝ), ν ∈ Ioo (0 : ℝ) (1 / 2) ∧ ContDiff ℝ ∞ H ∧
      (∀ t, 0 < deriv H t) ∧ StrictMono H ∧ (∀ t ∈ Icc (-T₀) T₀, H t = t) ∧
      H 2 = 2 - 2 * ν ∧ H (-2) = -(2 - 2 * ν) := by
  set q : ℝ → ℝ := fun t => (t ^ 2 - T₀ ^ 2) / (4 - T₀ ^ 2)
  set f : ℝ → ℝ := fun t => Real.smoothTransition (q t)
  have hd : 0 < 4 - T₀ ^ 2 := by nlinarith [hT₀.1, hT₀.2]
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hf0 : ∀ t ∈ Icc (-T₀) T₀, f t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [ht.1, ht.2]) hd.le)
  have hf1 : ∀ t : ℝ, 2 ≤ |t| → f t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by nlinarith [sq_abs t]))
  -- the derivative of the shift is bounded
  have hg : Continuous fun t => f t + t * deriv f t :=
    hf.continuous.add (continuous_id.mul (hf.continuous_deriv (by simp)))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hg.continuousOn
  have hbound : ∀ t, |f t + t * deriv f t| ≤ max K 1 := fun t => by
    by_cases ht : t ∈ Icc (-3 : ℝ) 3
    · exact (Real.norm_eq_abs _).symm.trans_le ((hK t ht).trans (le_max_left _ _))
    · have h3 : 2 < |t| := not_le.1 fun h => ht
        ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
      have hev : f =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h3] with s hs
          using hf1 s (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, mul_zero, add_zero, hf1 t h3.le, abs_one]
      exact le_max_right _ _
  set ν : ℝ := 1 / (3 * max K 1)
  have hK1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have hν0 : 0 < ν := by positivity
  have hν : ν * max K 1 = 1 / 3 := by
    simp only [ν]
    field_simp
  set μ : ℝ → ℝ := fun t => t * (1 - ν * f t)
  have hder : ∀ t, HasDerivAt μ (1 - ν * (f t + t * deriv f t)) t := fun t =>
    ((hasDerivAt_id t).mul ((((hf.differentiable (by simp)) t).hasDerivAt.const_mul ν).const_sub
      1)).congr_deriv (by simp only [id]; ring)
  have hpos : ∀ t, 0 < deriv μ t := fun t => by
    rw [(hder t).deriv]
    nlinarith [abs_le.1 (hbound t)]
  have hmono : StrictMono μ := strictMono_of_deriv_pos hpos
  have hsurj : Surjective μ := fun y => by
    have hc : Continuous μ := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
    have hR : ∀ b : ℝ, 2 ≤ |b| → μ b = b * (1 - ν) := fun b hb => by
      simp only [μ, hf1 b hb, mul_one]
    have hν1 : 1 / 2 < 1 - ν := by nlinarith
    set b : ℝ := 2 * |y| + 2
    have hb : 2 ≤ b := by linarith [abs_nonneg y]
    have h2 := hR b (by rwa [abs_of_nonneg (by linarith)])
    have h1 := hR (-b) (by rwa [abs_neg, abs_of_nonneg (by linarith)])
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show -b ≤ b by linarith) hc.continuousOn
      (show y ∈ Icc (μ (-b)) (μ b) by
        rw [h1, h2]
        constructor <;> nlinarith [le_abs_self y, neg_abs_le y])
    exact ⟨t, ht⟩
  refine ⟨ν, (StrictMono.orderIsoOfSurjective μ hmono hsurj).toHomeomorph, ⟨hν0, by nlinarith⟩,
    contDiff_id.mul (contDiff_const.sub (contDiff_const.mul hf)), hpos, hmono,
    fun t ht => ?_, ?_, ?_⟩
  · show μ t = t
    simp [μ, hf0 t ht]
  · show μ 2 = _
    simp only [μ, hf1 2 (by norm_num)]
    ring
  · show μ (-2) = _
    simp only [μ, hf1 (-2) (by norm_num)]
    ring

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A chart about a handle read after a change of the level that keeps the middle and the signs
and fixes the profile is a chart about the handle. -/
private theorem IsHandleChart.comp_level {x : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}
    (h : IsHandleChart ι γ P Q x e τ) (H : ℝ ≃ₜ ℝ) (hH : ContDiff ℝ ∞ H)
    (hd : ∀ t, 0 < deriv H t) (hmono : StrictMono H)
    (hmid : ∀ t ∈ Icc (-1 : ℝ) 1, H t = t)
    (hbox : ∀ t ∈ Ioo (-2 : ℝ) 2, H t ∈ Ioo (-2 : ℝ) 2 ∧ τ (H t) = τ t) :
    IsHandleChart ι γ P Q x (fun p => e (p.1, H p.2)) τ := by
  let g : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, H p.2)
  have hg : MapsTo g handleBox handleBox := fun p hp => ⟨hp.1, (hbox p.2 hp.2).1⟩
  have hgd : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hH.comp contDiff_snd)
  have hopen : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have h0 : H 0 = 0 := hmid 0 ⟨by norm_num, by norm_num⟩
  have hiff : ∀ t, (0 < H t ↔ 0 < t) ∧ (H t = 0 ↔ t = 0) := fun t =>
    ⟨by conv_lhs => rw [← h0, hmono.lt_iff_lt], by conv_lhs => rw [← h0, hmono.injective.eq_iff]⟩
  have hfix : ∀ q ∈ handleSlab 1, g q = q := fun q hq =>
    Prod.ext rfl (hmid q.2 ⟨hq.2.1.le, hq.2.2.le⟩)
  refine
    { contMDiffOn := h.contMDiffOn.comp hgd.contMDiff.contMDiffOn hg
      isOpenEmbedding := ?_
      bijective := fun p hp => ?_
      circle := ?_
      mem_side := fun p hp => h.mem_side (g p) (hg hp)
      sign_edge := fun p hp y hy hye => ?_
      axis := fun t ht => ?_
      core := fun s hs => ?_
      isHandleProfile := h.isHandleProfile
      mem_filling := fun p hp => ?_
      sign_cap := fun p hp hp1 hp0 => ?_ }
  · refine h.isOpenEmbedding.comp (IsOpenEmbedding.of_comp hg.restrict
      hopen.isOpenEmbedding_subtypeVal ?_)
    exact ((Homeomorph.refl ℂ).prodCongr H).isOpenEmbedding.comp hopen.isOpenEmbedding_subtypeVal
  · set L := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod
      (deriv H p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ)
    have hgF : HasFDerivAt g L p := hasFDerivAt_fst.prodMk
      (((hH.differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)
    have hL : Bijective L := by
      refine ⟨fun a b hab => ?_, fun b => ⟨(b.1, b.2 / deriv H p.2), ?_⟩⟩
      · have h' : ((a.1, deriv H p.2 * a.2) : ℂ × ℝ) = (b.1, deriv H p.2 * b.2) := hab
        obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h'
        exact Prod.ext h1 (mul_left_cancel₀ (hd p.2).ne' h2)
      · exact Prod.ext rfl (mul_div_cancel₀ _ (hd p.2).ne')
    have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g p) := by
      rw [mfderiv_eq_fderiv, hgF.fderiv]
      exact hL
    have hc : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (g q)) p =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (g p)).comp (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) g p) :=
      mfderiv_comp p ((h.contMDiffOn.contMDiffAt (hopen.mem_nhds (hg hp))).mdifferentiableAt
        (by simp)) (hgd.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    show Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => e (g q)) p)
    rw [hc]
    exact (h.bijective (g p) (hg hp)).comp hbij
  · rw [← h.circle]
    exact image_congr fun q hq => by
      obtain ⟨-, hq⟩ := hq
      show e (q.1, H q.2) = e q
      rw [show q.2 = 0 from hq, h0, ← show q.2 = 0 from hq]
  · exact ⟨(h.sign_edge (g p) (hg hp) y hy hye).1.trans (hiff p.2).1,
      (h.sign_edge (g p) (hg hp) y hy hye).2.trans (hiff p.2).2⟩
  · show e (0, H t) ∈ range γ
    rw [hmid t ⟨ht.1.le, ht.2.le⟩]
    exact h.axis t ht
  · have hs' : γ s ∈ e '' handleSlab 1 := by
      obtain ⟨q, hq, hqs⟩ := hs
      exact ⟨q, hq, by rw [← hqs]; exact congrArg e (hfix q hq).symm⟩
    obtain ⟨V, hV, f, hf, hVf⟩ := h.core s hs'
    refine ⟨V, hV, f, hf, fun r hr => ⟨(hVf r hr).1, (hVf r hr).2.trans ?_⟩⟩
    show e (0, f r) = e (0, H (f r))
    rw [hmid _ ⟨(hVf r hr).1.1.le, (hVf r hr).1.2.le⟩]
  · show e (g p) ∈ Q.side ↔ _
    rw [h.mem_filling _ (hg hp), handleHeight, handleHeight, (hbox p.2 hp.2).2]
  · have h1 : handleHeight τ (g p) = 0 := by
      show ‖p.1‖ ^ 2 - 1 + τ (H p.2) = 0
      rw [(hbox p.2 hp.2).2]
      exact hp0
    exact ⟨(h.sign_cap (g p) (hg hp) hp1 h1).1.trans (hiff p.2).1,
      (h.sign_cap (g p) (hg hp) hp1 h1).2⟩

/-- The charts of a filling shrunk along the level away from the ends of the boxes. -/
theorem IsFilling.exists_levelShrink {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ}
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) :
    ∃ (ν : ℝ) (μ : ℝ → ℝ), ν ∈ Ioo (0 : ℝ) (1 / 2) ∧ (∀ t ∈ Icc (-1 : ℝ) 1, μ t = t) ∧
      StrictMonoOn μ (Ioo (-2) 2) ∧ (∀ t ∈ Ioo (-2 : ℝ) 2, |μ t| < 2 - 2 * ν) ∧
      (∀ x ∈ P.filled, IsHandleChart ι γ P Q x (fun p => e x (p.1, μ p.2)) (τ x)) ∧
      ∀ y ∈ Q.side \ ι '' P.side,
        ∃ x ∈ P.filled, y ∈ (fun p => e x (p.1, μ p.2)) '' handleBox := by
  classical
  -- the profiles vanish beyond some level
  choose f hf hfC using fun i : P.filledCircles => i.2
  have := P.finite_filledCircles.to_subtype
  choose a ha b hb hab using fun i : P.filledCircles => (hch _ (hf i)).isHandleProfile.exists_ends
  obtain ⟨T₀, hT₀1, hT₀2, hT₀⟩ : ∃ T₀ : ℝ, 1 < T₀ ∧ T₀ < 2 ∧ ∀ i, b i ≤ T₀ ∧ -a i ≤ T₀ := by
    rcases isEmpty_or_nonempty P.filledCircles with h | h
    · exact ⟨3 / 2, by norm_num, by norm_num, fun i => h.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => max (b i) (-a i)
      exact ⟨_, (hb i₀).1.trans_le (le_max_left _ _), max_lt (hb i₀).2 (by linarith [(ha i₀).1]),
        fun i => max_le_iff.1 (hi₀ i)⟩
  have hflat : ∀ x ∈ P.filled, ∀ t ∈ Ioo (-2 : ℝ) 2, T₀ ≤ |t| → τ x t = 0 := by
    intro x hx t ht h'
    set i : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
    rw [(hconst _ (hf i) x ((hfC i).ge (mem_connectedComponentIn hx))).2]
    refine (hab i t ht).2 ?_
    rcases le_abs.1 h' with h'' | h''
    · exact .inr ((hT₀ i).1.trans h'')
    · exact .inl (by linarith [(hT₀ i).2])
  obtain ⟨ν, H, hν, hH, hd, hmono, hid, h2, hm2⟩ := exists_shortening ⟨hT₀1, hT₀2⟩
  have hlt : ∀ t ∈ Ioo (-2 : ℝ) 2, |H t| < 2 - 2 * ν := fun t ht => abs_lt.2
    ⟨hm2 ▸ hmono ht.1, h2 ▸ hmono ht.2⟩
  have hmid : ∀ t ∈ Icc (-1 : ℝ) 1, H t = t := fun t ht =>
    hid t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ν, H, hν, hmid, hmono.strictMonoOn _, hlt,
    fun x hx => (hch x hx).comp_level H hH hd hmono hmid fun t ht => ?_, fun y hy => ?_⟩
  · have hHt : H t ∈ Ioo (-2 : ℝ) 2 := by
      have := abs_lt.1 (hlt t ht)
      constructor <;> linarith [hν.1]
    refine ⟨hHt, ?_⟩
    by_cases htT : t ∈ Icc (-T₀) T₀
    · rw [hid t htT]
    rw [hflat x hx t ht (not_lt.1 fun h => htT ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩),
      hflat x hx (H t) hHt ?_]
    have he1 := hid T₀ ⟨by linarith, le_rfl⟩
    have he2 := hid (-T₀) ⟨le_rfl, by linarith⟩
    rcases not_and_or.1 (show ¬(-T₀ ≤ t ∧ t ≤ T₀) from htT) with h | h
    · exact le_abs.2 (.inr (by linarith [hmono (not_le.1 h)]))
    · exact le_abs.2 (.inl (by linarith [hmono (not_le.1 h)]))
  · obtain ⟨x, hx, p, hp, hpy⟩ := hcov y hy
    refine ⟨x, hx, p, hp, ?_⟩
    have h1 : ‖p.1‖ < 1 := not_le.1 fun h1 =>
      hy.2 (hpy ▸ ((hch x hx).mem_side p hp).2 h1)
    have hh : 0 ≤ ‖p.1‖ ^ 2 - 1 + τ x p.2 := ((hch x hx).mem_filling p hp).1 (hpy ▸ hy.1)
    have hT : |p.2| < T₀ := not_le.1 fun h => by
      rw [hflat x hx p.2 hp.2 h] at hh
      nlinarith [norm_nonneg p.1]
    show e x (p.1, H p.2) = y
    rw [hid p.2 ⟨(abs_lt.1 hT).1.le, (abs_lt.1 hT).2.le⟩]
    exact hpy

end Canon.Sutured

end
