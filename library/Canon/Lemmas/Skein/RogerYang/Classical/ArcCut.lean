/-
Cutting a simple loop off an arc between two cusps.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcSecants
import Canon.Lemmas.Teichmuller.SecantCut

/-!
# Cutting a loop off an arc

A curve of the upper half-plane that runs from one cusp to another has a sign.  If the curve crosses
itself after a simple loop, then without this loop it has the opposite sign.

## Main results

* `Skein.RogerYang.Classical.IsArcSign.comp_affine`: a change of the parameter keeps the sign.
* `Skein.RogerYang.Classical.IsArcSign.neg_of_loop`: a simple loop changes the sign.
* `Skein.RogerYang.Classical.IsArcSign.neg_of_cut`: the same over the unit interval.
-/

open Filter Set Teichmuller Topology UpperHalfPlane
open scoped MatrixGroups

namespace Skein.RogerYang.Classical

/-- A frame lift is the product of the frame lifts before and after a time. -/
theorem exists_isFrameLiftOn_mul {c : ℝ → ℍ} {u : ℝ → ℂ} {a b x : ℝ} {M : SL(2, ℝ)}
    (h : IsFrameLiftOn c u a b M) (hx : x ∈ Icc a b) :
    ∃ M₁ M₂, IsFrameLiftOn c u a x M₁ ∧ IsFrameLiftOn c u x b M₂ ∧ M₂ * M₁ = M := by
  obtain ⟨g, hg, ha, hb, H⟩ := h
  exact ⟨g x, g b * (g x)⁻¹, ⟨g, hg, ha, rfl, fun t ht => H t ⟨ht.1, ht.2.trans hx.2⟩⟩,
    ⟨fun t => g t * (g x)⁻¹, hg.mul continuous_const, mul_inv_cancel _, rfl, fun t ht =>
      (H x hx).inv.mul (H t ⟨hx.1.trans ht.1, ht.2⟩)⟩, by rw [inv_mul_cancel_right, hb]⟩

variable {c c' : ℝ → ℍ} {l₀ l₁ : Filter ℝ} {g₀ g₁ : SL(2, ℝ)} {e : ℤˣ}

/-- The sign of an arc is that for finer filters at the two ends. -/
theorem IsArcSign.mono {l₀' l₁' : Filter ℝ} (h : IsArcSign l₀ l₁ c g₀ g₁ e) (h₀ : l₀' ≤ l₀)
    (h₁ : l₁' ≤ l₁) : IsArcSign l₀' l₁' c g₀ g₁ e :=
  (h.filter_mono h₀).mono fun _ h => (h.filter_mono h₀).mono fun _ h =>
    (h.filter_mono h₁).mono fun _ h => h.filter_mono h₁

/-- An increasing affine change of the parameter keeps the sign of an arc. -/
theorem IsArcSign.comp_affine {p q : ℝ} (hq : 0 < q)
    (h : IsArcSign (map (fun x => p + q * x) l₀) (map (fun x => p + q * x) l₁) c g₀ g₁ e) :
    IsArcSign l₀ l₁ (fun x => c (p + q * x)) g₀ g₁ e := by
  have hmul : Tendsto (fun ε => q * ε) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 0 (mul_zero q)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun ε hε => mul_pos hq hε⟩
  have hadd : ∀ x ε, p + q * (x + ε) = p + q * x + q * ε := fun x ε => by ring
  refine (eventually_map.1 h).mono fun a' h => (eventually_map.1 h).mono fun a h =>
    (eventually_map.1 h).mono fun b' h => (eventually_map.1 h).mono fun b h =>
      (hmul.eventually h).mono fun ε h => ?_
  obtain ⟨V₀, D, V₁, M, hV₀, hD, hV₁, hM, hpos⟩ := h
  refine ⟨V₀, D, V₁, M, ?_, ?_, ?_, ?_, hpos⟩
  · rw [← hadd] at hV₀
    exact IsFrameLiftOn.comp_affine (c := fun _ => c (p + q * a))
      (u := fun t => secantDir (c (p + q * a)) (c t)) hq.le hV₀
  · refine (hD.comp_affine hq.le).congr (fun _ _ => rfl) fun x _ => ⟨1, one_pos, ?_⟩
    beta_reduce
    rw [hadd, Complex.ofReal_one, one_mul]
  · rw [← hadd] at hV₁
    exact IsFrameLiftOn.comp_affine (c := fun _ => c (p + q * b'))
      (u := fun t => secantDir (c (p + q * b')) (c t)) hq.le hV₁
  · beta_reduce
    rwa [hadd]

variable {s t : ℝ} {g : ℝ × ℝ → ℍ}

/-- The secants along a simple loop between the two passages of a crossing have a frame lift. -/
theorem exists_isFrameLiftOn_loop {δ : ℝ} (h : IsCrossingSquare c s t δ g)
    (hc : ContinuousOn c (Icc s t)) (hδ : 2 * δ ≤ t - s) (hinj : InjOn c (Ico s t)) :
    ∃ M, IsFrameLiftOn c (fun x => secantDir (c x) (c (x + δ))) (s - δ) t M := by
  have hδ0 := h.pos
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ0.le⟩
  have he : c s = c t := by simpa using (h.fst_axis 0 h0).symm.trans (h.snd_axis 0 h0)
  obtain ⟨P₁, P₂, P₃, P₄, k₁, k₂, -, -⟩ := h.exists_corners
  have hcs : ContinuousOn c (Icc s (t - δ)) := hc.mono (Icc_subset_Icc_right (by linarith))
  obtain ⟨L, hL⟩ := exists_isFrameLiftOn (c := c) (u := fun x => secantDir (c x) (c (x + δ)))
    (show s ≤ t - δ by linarith) hcs
    (continuousOn_secantDir hcs (hc.comp (f := fun x : ℝ => x + δ) (by fun_prop) fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)) fun x hx => secantDir_ne_zero fun e => by
      have hx' : x ∈ Ico s t := ⟨hx.1, by linarith [hx.2]⟩
      rcases hx.2.lt_or_eq with h1 | rfl
      · linarith [hinj ⟨by linarith [hx.1], by linarith⟩ hx' e]
      · rw [sub_add_cancel, ← he] at e
        linarith [hinj ⟨le_rfl, by linarith⟩ hx' e]
  exact ⟨_, k₁.trans (hL.trans k₂ (by linarith) (by linarith)) (by linarith) (by linarith)⟩

/-- **A simple loop changes the sign of an arc.**  Let the curve `c` between two cusps cross itself
at the times `s < t`, with a simple loop in between.  If the curve `c'` without this loop has the
sign `e`, then `c` has the sign `-e`. -/
theorem IsArcSign.neg_of_loop {r : ℝ}
    (h : IsArcSign l₀ (map (· - (t - s)) l₁) c' g₀ g₁ e) (hX : IsCrossingSquare c s t r g)
    (hst : s < t) (hc : ContinuousOn c (Icc s t)) (hinj : InjOn c (Ico s t))
    (h₀ : ∀ u ≤ s, c' u = c u) (h₁ : ∀ u, s ≤ u → c' u = c (u + (t - s)))
    (hl₀ : ∀ᶠ a in l₀, a < s) (hl₁ : ∀ᶠ b in l₁, t < b) : IsArcSign l₀ l₁ c g₀ g₁ (-e) := by
  filter_upwards [h, hl₀] with a' h ha'
  filter_upwards [h, hl₀] with a h ha
  filter_upwards [h, hl₁] with b' h hb'
  filter_upwards [h, hl₁] with b h hb
  filter_upwards [h, self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min (lt_min hX.pos (sub_pos.2 ha))
    (half_pos (sub_pos.2 hst)))] with ε h hε hε'
  replace hε : 0 < ε := hε
  obtain ⟨⟨hεr, hεa⟩, hεt⟩ := (lt_min_iff.1 hε'.2).imp_left lt_min_iff.1
  obtain ⟨V₀, D', V₁, M, hV₀, hD', hV₁, hM, hpos⟩ := h
  have hs : ∀ u, c' u = c u ∨ s < u := fun u => (le_or_gt u s).imp_left (h₀ u)
  have ha0 : c' a = c a := h₀ a ha.le
  have hb0 : c' (b' - (t - s)) = c b' := by rw [h₁ _ (by linarith), sub_add_cancel]
  -- the lift along the curve
  obtain ⟨D₁, D₂₃, k₁, k₂₃, rfl⟩ := exists_isFrameLiftOn_mul hD'
    (x := s - ε) ⟨by linarith, by linarith⟩
  obtain ⟨D₂, D₃, k₂, k₃, rfl⟩ := exists_isFrameLiftOn_mul k₂₃ (x := s) ⟨by linarith, by linarith⟩
  have hXε := hX.mono hε hεr.le
  obtain ⟨L, hL⟩ := exists_isFrameLiftOn_loop hXε hc (by linarith) hinj
  have hLD : L = -D₂ := hXε.isFrameLiftOn_neg hc (by linarith) hinj hL <|
    k₂.congr (fun x hx => (h₀ x hx.2).symm) fun x hx => ⟨1, one_pos, by
      rw [h₀ x hx.2, h₁ _ (by linarith [hx.1]), Complex.ofReal_one, one_mul]
      congr 2
      ring⟩
  have j₁ : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + ε))) a (s - ε) D₁ :=
    k₁.congr (fun x hx => (h₀ x (by linarith [hx.2])).symm) fun x hx => ⟨1, one_pos, by
      rw [h₀ x (by linarith [hx.2]), h₀ (x + ε) (by linarith [hx.2]), Complex.ofReal_one, one_mul]⟩
  have j₃ : IsFrameLiftOn c (fun x => secantDir (c x) (c (x + ε))) t b' D₃ := by
    have := IsFrameLiftOn.comp_affine (p := -(t - s)) (q := 1) (a := t) (b := b') zero_le_one
      (by convert k₃ using 1 <;> ring)
    refine this.congr (fun x hx => ?_) fun x hx => ⟨1, one_pos, ?_⟩
    · rw [h₁ _ (by linarith [hx.1])]
      congr 1
      ring
    · rw [h₁ _ (by linarith [hx.1]), h₁ _ (by linarith [hx.1]), Complex.ofReal_one, one_mul]
      congr 2 <;> ring
  refine ⟨V₀, D₃ * (L * D₁), V₁, M, ?_, ?_, ?_, ?_, ?_⟩
  · refine hV₀.congr (fun _ _ => ha0.symm) fun x hx => ⟨1, one_pos, ?_⟩
    rw [ha0, h₀ x (by linarith [hx.2]), Complex.ofReal_one, one_mul]
  · exact (j₁.trans hL (by linarith) (by linarith)).trans j₃ (by linarith) hb'.le
  · have := IsFrameLiftOn.comp_affine (p := -(t - s)) (q := 1) (a := b' + ε) (b := b) zero_le_one
      (by convert hV₁ using 1 <;> ring)
    refine this.congr (fun x hx => hb0.symm) fun x hx => ⟨1, one_pos, ?_⟩
    rw [hb0, h₁ _ (by linarith [hx.1]), Complex.ofReal_one, one_mul]
    congr 2
    ring
  · rwa [ha0, h₀ (a + ε) (by linarith)] at hM
  · rw [hLD]
    refine lt_of_lt_of_eq hpos ?_
    simp [mul_assoc]

/-- **A simple loop changes the sign of an arc** over the unit interval.  The curve without the loop
runs over this interval at constant speed. -/
theorem IsArcSign.neg_of_cut {r : ℝ} (h : IsArcSign (𝓝[>] 0) (𝓝[<] 1)
      (fun u => c (if (1 - (t - s)) * u ≤ s then (1 - (t - s)) * u
        else (1 - (t - s)) * u + (t - s))) g₀ g₁ e)
    (hs : 0 < s) (hst : s < t) (ht : t < 1) (hX : IsCrossingSquare c s t r g)
    (hc : ContinuousOn c (Icc s t)) (hinj : InjOn c (Ico s t)) :
    IsArcSign (𝓝[>] 0) (𝓝[<] 1) c g₀ g₁ (-e) := by
  have hq : 0 < 1 - (t - s) := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [hX.pos], hX.pos.le⟩
  have he : c s = c t := by simpa using (hX.fst_axis 0 h0).symm.trans (hX.snd_axis 0 h0)
  have h₀ : Tendsto (fun x => 0 + (1 - (t - s))⁻¹ * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => by
        rw [zero_add]
        exact mul_pos (inv_pos.2 hq) hx⟩
  have h₁ : Tendsto (fun x => 0 + (1 - (t - s))⁻¹ * (x - (t - s))) (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 1 1 (by
      rw [zero_add, inv_mul_cancel₀ hq.ne'])).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx => by
        rw [mem_Iio, zero_add, inv_mul_lt_iff₀ hq, mul_one]
        exact sub_lt_sub_right hx _⟩
  have h' := (h.mono h₀ (l₁' := map (fun x => 0 + (1 - (t - s))⁻¹ * x)
    (map (· - (t - s)) (𝓝[<] 1))) (by rwa [map_map])).comp_affine (inv_pos.2 hq)
  simp only [zero_add, mul_inv_cancel_left₀ hq.ne'] at h'
  refine h'.neg_of_loop hX hst hc hinj (fun u hu => by rw [if_pos hu]) (fun u hu => ?_)
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hs))
    (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht))
  rcases hu.eq_or_lt with rfl | hu
  · rw [if_pos le_rfl, he, add_sub_cancel]
  · rw [if_neg hu.not_ge]

end Skein.RogerYang.Classical
