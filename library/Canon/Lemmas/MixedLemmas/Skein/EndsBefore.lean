/-
The order of the ends of curves on the boundary of a marked surface, and flows that respect it.
-/
import Canon.Lemmas.Supplements.SkeinClasses.DrawnUnion
import Canon.Lemmas.MixedLemmas.Skein.FlowSlide
import Canon.Lemmas.MixedLemmas.Skein.MovedDrawing

/-!
# The order of the ends of curves along the boundary

A forward flow moves the marked points of an oriented surface along its boundary.  If, on each piece
of the boundary without marked points, the ends of some curves come before those of others, then one
forward flow reaches first the former and then the latter.

## Main results

* `Supplements.EndsBefore.notMem`: a flow does not pass an end of `C'` on its way to one of `C`.
* `Supplements.exists_isForwardFlow_apply_eq`: one flow for the ends of both.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein _root_.Skein.HalfPlaneBoundary MixedLemmas.Skein

noncomputable section

namespace Supplements

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ φ' : ℝ → F → F}
  {C C' : Set F}

/-- A marked point moves down the side of an oriented half-disc. -/
theorem exists_strictAntiOn_side [T2Space F] (h : IsForwardFlow o B φ) {b : F} (hb : b ∈ B) :
    ∃ (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ), IsOrientedHalfDisc o ψ ∧
      ContinuousOn f (Ici 0) ∧ StrictAntiOn f (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ), f t ∈ Icc (-3) 0 ∧ ψ (bpt (f t)) = φ t b := by
  obtain ⟨-, ψ, hψ, hψ0, hev⟩ := h.forward hb
  have h1 : ∀ t ∈ Ici (0 : ℝ), ∃ u ∈ Icc (-3 : ℝ) 0, ψ (bpt u) = φ t b := by
    intro t ht
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | h0
    · refine ⟨0, by norm_num, ?_⟩
      rw [h.2.1, ← hψ0]
      exact congrArg ψ (eq_bpt (x := 0) rfl).symm
    · obtain ⟨y, hy, hy0, hy1, e⟩ := hev t h0
      exact ⟨y.1 1, ⟨(abs_le.1 (hy 1)).1, hy1.le⟩, by rw [← eq_bpt hy0, e]⟩
  choose! f hf hfe using h1
  let K : Set ℝ := Icc (-3) 0
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  have hg : Topology.IsClosedEmbedding fun u : K => ψ (bpt u) := by
    refine Continuous.isClosedEmbedding
      (hψ.1.continuous.comp (continuous_bpt.comp continuous_subtype_val)) fun u v e => ?_
    have hK : ∀ u : K, bpt u ∈ standardHalfDisc := fun u =>
      bpt_mem_standardHalfDisc (abs_le.2 ⟨u.2.1, u.2.2.trans (by norm_num)⟩)
    have h2 := hψ.2.2.1 (hK u) (hK v) e
    refine Subtype.ext ?_
    rw [← bpt_val_one u, h2, bpt_val_one]
  have hc : ContinuousOn f (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun t : Ici (0 : ℝ) => (⟨f t, hf t t.2⟩ : K) := by
      rw [hg.isInducing.continuous_iff]
      refine ((h.contMDiff_apply b).continuous.comp continuous_subtype_val).congr fun t => ?_
      exact (hfe t t.2).symm
    exact continuous_subtype_val.comp h2
  have hf0 : f 0 = 0 := by
    have h3 := hfe 0 (mem_Ici.2 le_rfl)
    rw [h.2.1, ← hψ0] at h3
    have h2 := hψ.2.2.1 (bpt_mem_standardHalfDisc (abs_le.2 ⟨(hf 0 (mem_Ici.2 le_rfl)).1,
      (hf 0 (mem_Ici.2 le_rfl)).2.trans (by norm_num)⟩)) (fun k => by
        show |(0 : ℝ)| ≤ 3
        norm_num) h3
    rw [← bpt_val_one (f 0), h2]
    rfl
  have hi : InjOn f (Ici 0) := fun s hs t ht e => h.injective hb (by
    show φ s b = φ t b
    rw [← hfe s hs, ← hfe t ht, e])
  refine ⟨ψ, f, hψ, hc, fun s hs t ht hst => ?_, fun t ht => ⟨hf t ht, hfe t ht⟩⟩
  have h3 := hc.mono fun x (hx : x ∈ Icc 0 t) => hx.1
  have h4 := hi.mono fun x (hx : x ∈ Icc 0 t) => hx.1
  have h0t : (0 : ℝ) ≤ t := ht
  rcases h3.strictMonoOn_of_injOn_Icc' h0t h4 with h5 | h5
  · have h6 := h5 ⟨le_rfl, h0t⟩ ⟨h0t, le_rfl⟩ ((mem_Ici.1 hs).trans_lt hst)
    rw [hf0] at h6
    exact absurd (hf t ht).2 h6.not_ge
  · exact h5 ⟨hs, hst.le⟩ ⟨h0t, le_rfl⟩ hst

/-- A part of an oriented half-disc. -/
theorem isOrientedHalfDisc_comp_stretch {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsOrientedHalfDisc o ψ) {a d : ℝ} (ha : 0 < a) (h : |d| + 3 * a ≤ 3) :
    IsOrientedHalfDisc o (ψ ∘ stretch a d) := by
  obtain ⟨h1, h2, h3, h4⟩ := isOrientedHalfDisc_stretch ha d
  refine ⟨hψ.1.comp h1, fun x => (hψ.2.1 _).comp (h2 x) (hψ.1.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp)), hψ.2.2.1.comp h3 fun x hx k => ?_, fun x => ?_⟩
  · fin_cases k
    · show |(stretch a d x).1 0| ≤ 3
      rw [stretch_val_zero]
      exact hx 0
    · show |(stretch a d x).1 1| ≤ 3
      rw [stretch_val_one]
      have h5 := abs_add_le (a * x.1 1) d
      rw [abs_mul, abs_of_pos ha] at h5
      nlinarith [hx 1]
  · rw [Function.comp_apply, hψ.2.2.2, stretch_val_zero]

/-- **The order of the ends along a flow.**  If `C` ends before `C'`, a forward flow does not carry
a marked point over an end of `C'` to an end of `C`. -/
theorem EndsBefore.notMem [T2Space F] (h : EndsBefore o B C C') (hφ : IsForwardFlow o B φ) {b : F}
    (hb : b ∈ B) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : φ t b ∈ C) : φ s b ∉ C' := by
  intro hs'
  obtain ⟨ψ, f, hψ, hc, hf, hfe⟩ := exists_strictAntiOn_side hφ hb
  have h0 : 0 < t := hs.trans hst
  have h1 : f t < f s := hf hs.le h0.le hst
  have h2 := (hfe t h0.le).1
  have h3 := (hfe s hs.le).1
  have ha : 0 < (f s - f t) / 6 := by linarith
  have key : ∀ w, (f s - f t) / 6 * w + (f s + f t) / 2 = f t + (f s - f t) * ((w + 3) / 6) :=
    fun w => by ring
  have hlt := h _ (isOrientedHalfDisc_comp_stretch hψ ha (d := (f s + f t) / 2) (by
      rw [abs_of_nonpos (by linarith [h2.2, h3.2])]
      linarith [h2.1])) (fun z hz hz0 => ?_) (bpt (-3)) (bpt_mem_standardHalfDisc (by norm_num))
    (bpt 3) (bpt_mem_standardHalfDisc (by norm_num)) (bpt_val_zero _) (bpt_val_zero _) ?_ ?_
  · rw [bpt_val_one, bpt_val_one] at hlt
    norm_num at hlt
  · rw [Function.comp_apply, eq_bpt hz0, stretch_bpt, key]
    have h4 := abs_le.1 (hz 1)
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' hst.le
      (hc.mono fun τ (hτ : τ ∈ Icc s t) => hs.le.trans hτ.1)
      (show f t + (f s - f t) * ((z.1 1 + 3) / 6) ∈ Icc (f t) (f s) from
        ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith)), by nlinarith⟩)
    rw [← e, (hfe τ (hs.le.trans hτ.1)).2]
    exact (hφ.forward hb).1 τ (hs.trans_le hτ.1)
  · rw [Function.comp_apply, stretch_bpt, key, show ((-3 : ℝ) + 3) / 6 = 0 by norm_num, mul_zero,
      add_zero, (hfe t h0.le).2]
    exact ht
  · rw [Function.comp_apply, stretch_bpt, key, show ((3 : ℝ) + 3) / 6 = 1 by norm_num, mul_one,
      add_sub_cancel, (hfe s hs.le).2]
    exact hs'

/-- For short times a forward flow carries a marked point where another one carries it within a
given time. -/
theorem eventually_exists_apply_eq (h : IsForwardFlow o B φ) (h' : IsForwardFlow o B φ')
    {b : F} (hb : b ∈ B) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ s ∈ Ioo 0 r, φ' s b = φ t b := by
  have he : φ' 0 b = φ 0 b := (h'.2.1 b).trans (h.2.1 b).symm
  obtain ⟨θ, hθ0, hθ, hθe⟩ := exists_reparam_near (h'.contMDiff_apply b) (h.contMDiff_apply b)
    (h'.isBoundaryPoint hb) (h.isBoundaryPoint hb) he (h'.edgeSpeed_ne_zero hb 0)
  have hpos : 0 < edgeSpeed (fun s => φ s b) 0 / edgeSpeed (fun s => φ' s b) 0 :=
    div_pos_iff.2 (mul_pos_iff.1 (h.edgeSpeed_mul_pos h' hb hb he.symm))
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hθ.deriv ▸ hpos) hθ0
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), θ t < r :=
    hθ.continuousAt.eventually_lt_const (hθ0.trans_lt hr)
  filter_upwards [self_mem_nhdsWithin, (hsign.and (hlt.and hθe)).filter_mono nhdsWithin_le_nhds]
    with t ht ⟨h1, h2, h3⟩
  rw [sub_zero, sign_pos (mem_Ioi.1 ht), sign_eq_one_iff] at h1
  exact ⟨θ t, ⟨h1, h2⟩, Eq.symm h3⟩

/-- **One flow for two families of ends.**  Let two forward flows carry marked points to the points
of the finite sets `E` and `E'`, the first one without passing over points of `E'`.  Then one
forward flow carries marked points to all of them, first to the points of `E`. -/
theorem exists_isForwardFlow_apply_eq [T2Space F] (hB : B.Finite) (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') {E E' : Set F} (hE : E.Finite) (hE' : E'.Finite)
    (he : ∀ e ∈ E, ∃ p : F × ℝ, p.1 ∈ B ∧ 0 < p.2 ∧ φ p.2 p.1 = e ∧
      ∀ s ∈ Ioc 0 p.2, φ s p.1 ∉ E')
    (he' : ∀ e ∈ E', ∃ p : F × ℝ, p.1 ∈ B ∧ 0 < p.2 ∧ φ' p.2 p.1 = e) :
    ∃ χ, IsForwardFlow o B χ ∧ ∃ r > 0, (∀ e ∈ E, ∃ b ∈ B, ∃ t ∈ Ioo 0 r, χ t b = e) ∧
      ∀ e ∈ E', ∃ b ∈ B, ∃ t > r, χ t b = e := by
  classical
  choose! p hpB hp0 hpe hpE using he
  choose! p' hpB' hp0' hpe' using he'
  obtain ⟨r, hr', hr⟩ := (((eventually_all_finite hE').2 fun e he =>
    (eventually_lt_nhds (hp0' e he)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ e ∈ E, ∃ s ∈ Ioo 0 r,
      φ' s (p e).1 = φ (c * (p e).2) (p e).1 := (eventually_all_finite hE).2 fun e he => by
    have h1 : Tendsto (fun c : ℝ => c * (p e).2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const (p e).2).tendsto' 0 0 (zero_mul _)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun c hc => mul_pos hc (hp0 e he)⟩
    exact h1.eventually (eventually_exists_apply_eq h h' (hpB e he) hr)
  obtain ⟨c, hcs, hc⟩ := (hev.and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨σ, hσ, hσe⟩ := FurtherNotions.MarkedLinks.exists_isSlide_apply_eq h hB hc
    (hE.toFinset.image p) (fun q hq => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨hpB e (hE.mem_toFinset.1 he), hp0 e (hE.mem_toFinset.1 he)⟩) hE' fun q hq t ht => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
      have he := hE.mem_toFinset.1 he
      exact hpE e he t ⟨(mul_pos hc.1 (hp0 e he)).trans_le ht.1, ht.2⟩
  have hσB : ∀ b ∈ B, σ b = b := fun b hb => hσ.apply_eq (Or.inl hb)
  have hσB' : ∀ b ∈ B, σ.symm b = b := fun b hb => by
    rw [← hσB b hb, σ.symm_apply_apply, hσB b hb]
  refine ⟨_, h'.conj (hσ.preserves o).diffeomorph_symm hσB', r, hr, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨s, hs, hse⟩ := hcs e he
    refine ⟨_, hpB e he, s, hs, ?_⟩
    have h1 := hσe (p e) (Finset.mem_image_of_mem p (hE.mem_toFinset.2 he))
    show σ.symm (φ' s (σ (p e).1)) = e
    rw [hσB _ (hpB e he), hse, ← h1, σ.symm_apply_apply, hpe e he]
  · refine ⟨_, hpB' e he, (p' e).2, hr' e he, ?_⟩
    show σ.symm (φ' (p' e).2 (σ (p' e).1)) = e
    rw [hσB _ (hpB' e he), hpe' e he, ← hσ.apply_eq (Or.inr he : e ∈ B ∪ E'), σ.symm_apply_apply,
      hσ.apply_eq (Or.inr he : e ∈ B ∪ E')]

end Supplements
