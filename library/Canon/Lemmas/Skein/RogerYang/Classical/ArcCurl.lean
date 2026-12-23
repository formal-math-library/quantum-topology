/-
Arcs between two cusps with curls.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcCut
import Canon.Lemmas.Teichmuller.CutArc
import Canon.Lemmas.Teichmuller.SecantCurl

/-!
# Curls of arcs

An arc of a hyperbolic surface between two punctures lifts to a curve of the upper half-plane from a
cusp to a cusp.  When a simple loop of the lift is cut off at a crossing, the rest is again such a
curve, with a corner, and has the opposite sign.

## Main definitions

* `Skein.RogerYang.Classical.IsCrossingArc g₀ g₁ c`: curves between the cusps of the coordinates
  `g₀` and `g₁` that cross themselves in double points.
* `Skein.RogerYang.Classical.arcCuts`: the cuts of a curve of the upper half-plane.

## Main results

* `Skein.RogerYang.Classical.IsCrossingArc.cut`: cutting keeps this class of curves.
* `Skein.RogerYang.Classical.IsCrossingArc.isArcSign_of_longest`: the sign of a curve from which at
  most `n` curls can be cut off one after another is `(-1) ^ n`.
-/

open Filter Set Teichmuller Topology UpperHalfPlane
open scoped MatrixGroups SetRel

noncomputable section

namespace Skein.RogerYang.Classical

/-- A curve of the upper half-plane from the cusp of the coordinate `g₀` to the cusp of the
coordinate `g₁`, over the unit interval, that crosses itself in double points. -/
structure IsCrossingArc (g₀ g₁ : SL(2, ℝ)) (c : ℝ → ℍ) : Prop where
  continuousOn : ContinuousOn c (Ioo 0 1)
  tendsto_zero : Tendsto (fun t => g₀⁻¹ • c t) (𝓝[>] 0) atImInfty
  tendsto_one : Tendsto (fun t => g₁⁻¹ • c t) (𝓝[<] 1) atImInfty
  crossing : ∀ s t, 0 < s → s < t → t < 1 → c s = c t → ∃ r g, IsCrossingSquare c s t r g
  double : ∀ s t u, 0 < s → s < t → t < u → u < 1 → c s = c t → c s ≠ c u

variable {g₀ g₁ : SL(2, ℝ)} {c : ℝ → ℍ} {s t : ℝ}

/-- **Cutting keeps the class of curves.** -/
theorem IsCrossingArc.cut (h : IsCrossingArc g₀ g₁ c) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (he : c s = c t) : IsCrossingArc g₀ g₁ (cutArc c s t) := by
  set l := 1 - (t - s) with hl'
  have hl : 0 < l := by linarith
  have hlow : ∀ u, l * u ≤ s → cutArcTime s t u = l * u := fun u hu => by
    rw [cutArcTime, ← hl', if_pos hu]
  have hhigh : ∀ u, s < l * u → cutArcTime s t u = l * u + (t - s) := fun u hu => by
    rw [cutArcTime, ← hl', if_neg hu.not_ge]
  have hm : ∀ u ∈ Ioo (0 : ℝ) 1, cutArcTime s t u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    cutArcTime_mem_Ioo hs hst ht hu
  have hlt : ∀ {u v : ℝ}, u < v → cutArcTime s t u < cutArcTime s t v := fun huv =>
    cutArcTime_lt_cutArcTime hst (by linarith) huv
  refine ⟨?_, ?_, ?_, fun u v hu huv hv e => ?_, fun u v w hu huv hvw hw e e' => ?_⟩
  · have hf : Continuous fun u => l * u := by fun_prop
    have hle : {u | ¬l * u ≤ s} ⊆ {u | s ≤ l * u} := fun u hu => (not_le.1 hu).le
    have hfun : cutArc c s t = fun u => if l * u ≤ s then c (l * u) else c (l * u + (t - s)) :=
      funext fun u => by rw [cutArc, apply_ite c]
    rw [hfun]
    refine ContinuousOn.if (fun u hu => ?_) ?_ ?_
    · rw [frontier_le_subset_eq hf continuous_const hu.2, he, add_sub_cancel]
    · rw [(isClosed_le hf continuous_const).closure_eq]
      exact h.continuousOn.comp hf.continuousOn fun u hu =>
        ⟨mul_pos hl hu.1.1, hu.2.trans_lt (hst.trans ht)⟩
    · refine h.continuousOn.comp (hf.add_const (t - s)).continuousOn fun u hu => ?_
      have h1 : s ≤ l * u := closure_minimal hle (isClosed_le continuous_const hf) hu.2
      have h2 := mul_lt_mul_of_pos_left hu.1.2 hl
      exact ⟨by linarith, by linarith⟩
  · have h1 : Tendsto (fun u => l * u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 0 (mul_zero l)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun u hu => mul_pos hl hu⟩
    refine (h.tendsto_zero.comp h1).congr' ?_
    filter_upwards [h1.eventually (Ioo_mem_nhdsGT hs)] with u hu
    rw [Function.comp_apply, cutArc_eq, hlow u hu.2.le]
  · have h1 : Tendsto (fun u => l * u + (t - s)) (𝓝[<] 1) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 1 1 (by rw [hl']; ring)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun u hu => by
          have := mul_lt_mul_of_pos_left (mem_Iio.1 hu) hl
          rw [mem_Iio]
          linarith⟩
    refine (h.tendsto_one.comp h1).congr' ?_
    filter_upwards [h1.eventually (Ioo_mem_nhdsLT ht)] with u hu
    rw [Function.comp_apply, cutArc_eq, hhigh u (by linarith [hu.1])]
  · have hu' := hm u ⟨hu, huv.trans hv⟩
    have hv' := hm v ⟨hu.trans huv, hv⟩
    obtain ⟨r, g, hg⟩ := h.crossing _ _ hu'.1 (hlt huv) hv'.2 e
    -- the corner is not a double point any more
    have hus : l * u ≠ s := fun e0 => by
      have h1 := hhigh v (e0 ▸ mul_lt_mul_of_pos_left huv hl)
      have h2 := mul_lt_mul_of_pos_left huv hl
      rw [cutArc_eq, cutArc_eq, hlow u e0.le, e0] at e
      exact h.double s t _ hs hst (by rw [h1]; linarith) hv'.2 he e
    have hvs : l * v ≠ s := fun e0 => by
      have h2 := mul_lt_mul_of_pos_left huv hl
      rw [cutArc_eq, cutArc_eq, hlow u (by linarith), hlow v e0.le, e0] at e
      exact h.double (l * u) s t (mul_pos hl hu) (by linarith) hst ht e (e.trans he)
    have key : ∀ w : ℝ, l * w ≠ s → ∀ᶠ r' in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc (-r') r',
        cutArc c s t (w + x) = c (cutArcTime s t w + l * x) := fun w hw => by
      filter_upwards [Ioo_mem_nhdsGT (div_pos (abs_pos.2 (sub_ne_zero.2 hw)) hl)] with r' hr' x hx
      have h1 := (lt_div_iff₀' hl).1 hr'.2
      have h2 : |l * x| < |l * w - s| := by
        rw [abs_mul, abs_of_pos hl]
        exact (mul_le_mul_of_nonneg_left (abs_le.2 hx) hl.le).trans_lt h1
      rw [cutArc_eq]
      congr 1
      rcases lt_or_gt_of_ne hw with h3 | h3
      · rw [abs_of_neg (sub_neg.2 h3)] at h2
        rw [hlow w h3.le, hlow, mul_add]
        linarith [(abs_lt.1 h2).2]
      · rw [abs_of_pos (sub_pos.2 h3)] at h2
        rw [hhigh w h3, hhigh, mul_add, add_right_comm]
        linarith [(abs_lt.1 h2).1]
    obtain ⟨r', ⟨h1, h2⟩, h3, h4⟩ := (((key u hus).and (key v hvs)).and
      (Ioc_mem_nhdsGT (div_pos hg.pos hl))).exists
    exact ⟨r', _, hg.scale hl h3 ((le_div_iff₀' hl).1 h4) h1 h2⟩
  · exact h.double _ _ _ (hm u ⟨hu, huv.trans (hvw.trans hw)⟩).1 (hlt huv) (hlt hvw)
      (hm w ⟨hu.trans (huv.trans hvw), hw⟩).2 e e'

/-- The cuts of a curve of the upper half-plane over the unit interval: a part between two times
with the same point is left out. -/
def arcCuts : SetRel (ℝ → ℍ) (ℝ → ℍ) :=
  {p | ∃ s t, 0 < s ∧ s < t ∧ t < 1 ∧ p.1 s = p.1 t ∧ p.2 = cutArc p.1 s t}

theorem mem_arcCuts {c d : ℝ → ℍ} :
    c ~[arcCuts] d ↔ ∃ s t, 0 < s ∧ s < t ∧ t < 1 ∧ c s = c t ∧ d = cutArc c s t := Iff.rfl

/-- **The sign of an arc with curls.**  If `n` parts of the curve can be cut off one after another,
and not more, then the curve has the sign `(-1) ^ n`. -/
theorem IsCrossingArc.isArcSign_of_longest (p : RelSeries arcCuts)
    (h : IsCrossingArc g₀ g₁ p.head) (hA : (g₀⁻¹ * g₁) 1 0 ≠ 0)
    (hmax : ∀ q : RelSeries arcCuts, q.head = p.head → q.length ≤ p.length) :
    IsArcSign (𝓝[>] 0) (𝓝[<] 1) p.head g₀ g₁ ((-1) ^ p.length) := by
  refine RelSeries.longest_induction (K := IsCrossingArc g₀ g₁)
    (Q := fun n c => IsArcSign (𝓝[>] 0) (𝓝[<] 1) c g₀ g₁ ((-1) ^ n)) ?_ ?_ ?_ p h hmax
  · intro c d hc hcd
    obtain ⟨s, t, hs, hst, ht, he, rfl⟩ := mem_arcCuts.1 hcd
    exact hc.cut hs hst ht he
  · intro c hc hno
    rw [pow_zero]
    refine isArcSign_one hc.continuousOn (fun s hs t ht e => ?_) hc.tendsto_zero hc.tendsto_one hA
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hno _ ⟨s, t, hs.1, h1, ht.2, e, rfl⟩
    · exact hno _ ⟨t, s, ht.1, h1, hs.2, e.symm, rfl⟩
  · intro n c d hc hcd hstep hQ
    obtain ⟨s, t, hs, hst, ht, he, rfl⟩ := mem_arcCuts.1 hcd
    have hinj : InjOn c (Ico s t) := fun a ha b hb e => by
      by_contra hne
      wlog hab : a < b generalizing a b
      · exact this b hb a ha e.symm (Ne.symm hne) ((not_lt.1 hab).lt_of_ne (Ne.symm hne))
      have hsa : s < a := ha.1.lt_of_ne fun h => by
        rw [← h] at e hab
        exact hc.double s b t hs hab hb.2 ht e he
      obtain ⟨u, v, h0, h1, h2, h3, h4, h5⟩ := cutArc_cutArc c hs hsa hb.2 ht
      exact hstep _ ⟨a, b, hs.trans hsa, hab, hb.2.trans ht, e, rfl⟩
        ⟨u, v, h0, h1, h2, h3.trans (he.trans h4.symm), h5.symm⟩
    obtain ⟨r, g, hg⟩ := hc.crossing s t hs hst ht he
    rw [pow_succ, mul_neg_one]
    exact IsArcSign.neg_of_cut hQ hs hst ht hg (hc.continuousOn.mono fun x hx =>
      ⟨hs.trans_le hx.1, hx.2.trans_lt ht⟩) hinj

end Skein.RogerYang.Classical
