import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonSide
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscImage
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lens coordinates round a bigon

A bigon in the plane that can be pushed has smooth coordinates on a neighbourhood in which it is
the upper half of the unit disc, with the upper side on the semicircle and the lower on the axis;
near it the second set contains the axis and has no points below it and the first none above it
outside the half disc. The coordinates come from the map `w ↦ L (w² - 1) / (w² + 1)`, which folds
the upper half plane onto the plane slit along `[-L, L]`, followed by the straightening of an arc
of the half plane.

## Main results

* `Canon.PlaneCurves.IsPushBigon.exists_lensChart`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold ComplexConjugate

namespace Canon.PlaneCurves

/-- The fold of the upper half plane onto the plane slit along `[-L, L]`. -/
def slitFold (L : ℝ) (w : ℂ) : ℂ := L * (w ^ 2 - 1) / (w ^ 2 + 1)

variable {L : ℝ}

lemma slitFold_im (w : ℂ) :
    (slitFold L w).im = 4 * L * w.re * w.im / normSq (w ^ 2 + 1) := by
  rw [slitFold, div_im, ← sub_div]
  congr 1
  simp [sq]
  ring

lemma hasFDerivAt_slitFold {w : ℂ} (hw : w ^ 2 + 1 ≠ 0) :
    HasFDerivAt (slitFold L) ((4 * L * w / (w ^ 2 + 1) ^ 2) • (1 : ℂ →L[ℝ] ℂ)) w := by
  have h : HasDerivAt (slitFold L) (4 * L * w / (w ^ 2 + 1) ^ 2) w := by
    have := (((hasDerivAt_pow 2 w).sub_const 1).const_mul (L : ℂ)).div
      ((hasDerivAt_pow 2 w).add_const 1) hw
    refine this.congr_deriv ?_
    push_cast
    ring
  exact h.complexToReal_fderiv

lemma contDiffAt_slitFold {w : ℂ} (hw : w ^ 2 + 1 ≠ 0) : ContDiffAt ℝ ∞ (slitFold L) w := by
  have hq : ContDiffAt ℝ ∞ (fun v : ℂ => v ^ 2) w := contDiffAt_id.pow 2
  exact (contDiffAt_const.mul (hq.sub contDiffAt_const)).mul ((hq.add contDiffAt_const).inv hw)

lemma bijective_fderiv_slitFold (hL : L ≠ 0) {w : ℂ} (hw : w ^ 2 + 1 ≠ 0) (hw0 : w ≠ 0) :
    Bijective (fderiv ℝ (slitFold L) w) := by
  rw [(hasFDerivAt_slitFold hw).fderiv]
  have hc : (4 * L * w / (w ^ 2 + 1) ^ 2 : ℂ) ≠ 0 := by simp [hL, hw0, hw]
  exact ⟨fun a b h => by simpa [hc] using h, fun b => ⟨b / (4 * L * w / (w ^ 2 + 1) ^ 2), by
    simp [mul_div_cancel₀ _ hc]⟩⟩

lemma eq_or_eq_neg_of_slitFold_eq (hL : L ≠ 0) {v w : ℂ} (hv : v ^ 2 + 1 ≠ 0)
    (hw : w ^ 2 + 1 ≠ 0) (h : slitFold L v = slitFold L w) : v = w ∨ v = -w := by
  rw [slitFold, slitFold, div_eq_div_iff hv hw] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1
    (mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hL)) (by linear_combination h))

/-- Every point of the plane other than the ends of the slit has exactly one preimage in the upper
half plane or on the positive axis. -/
lemma exists_slitFold_eq (hL : L ≠ 0) {s : ℂ} (h0 : s ≠ L) (h1 : s ≠ -L) :
    ∃ w : ℂ, 0 ≤ w.im ∧ (w.im = 0 → 0 < w.re) ∧ w ^ 2 + 1 ≠ 0 ∧ slitFold L w = s := by
  have hne : (L : ℂ) - s ≠ 0 := sub_ne_zero.2 h0.symm
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (((L : ℂ) + s) / (L - s)) two_pos
  rw [eq_div_iff hne] at hw
  have hw0 : w ≠ 0 := fun e => h1 (by simp [e] at hw; linear_combination -hw)
  obtain ⟨v, hv, hvi, hvr⟩ : ∃ v : ℂ, v ^ 2 = w ^ 2 ∧ 0 ≤ v.im ∧ (v.im = 0 → 0 < v.re) := by
    rcases lt_trichotomy w.im 0 with hi | hi | hi
    · exact ⟨-w, neg_sq w, by simp [hi.le], fun h => absurd h (by simp [hi.ne])⟩
    · rcases (show w.re ≠ 0 from fun h => hw0 (Complex.ext h hi)).lt_or_gt with hr | hr
      · exact ⟨-w, neg_sq w, by simp [hi], fun _ => by simp [hr]⟩
      · exact ⟨w, rfl, hi.ge, fun _ => hr⟩
    · exact ⟨w, rfl, hi.le, fun h => absurd h hi.ne'⟩
  have hv1 : v ^ 2 + 1 ≠ 0 := fun e => hL (ofReal_eq_zero.1 (by
    rw [hv] at e
    linear_combination ((L : ℂ) - s) / 2 * e - hw / 2))
  refine ⟨v, hvi, hvr, hv1, ?_⟩
  rw [slitFold, div_eq_iff hv1, hv]
  linear_combination hw

variable {A B W : Set ℂ} {g : ℂ → ℂ}

/-- A bigon over a straight lower side in a chart of the half plane. -/
private lemma exists_halfPlane_chart (h : IsPushBigon A B g)
    (hlow : g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = unitSegment)
    (hB : ∀ᶠ z in 𝓝ˢ unitSegment, z ∈ B ↔ z.im = 0)
    (hside : ∀ᶠ z in 𝓝ˢ unitSegment,
      z ∈ g '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < z.im) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ g '' closedBall 0 1 ⊆ e.target ∧
      (∀ w ∈ e.source, e w ∈ B → 0 ≤ w.im) ∧
      (∀ w ∈ e.source, w.im = 0 → e w ∈ B) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (e.symm (g z)).im ∧
        ((e.symm (g z)).im = 0 ↔ (‖z‖ = 1 ∧ z.im ≤ 0)) := by
  have hd := h.isBigon.isDiscMap
  set D := g '' closedBall 0 1
  have hD : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn hd.continuousOn
  obtain ⟨N, hN, hσN, hNp⟩ := (eventually_nhdsSet_iff_exists).1 (hB.and hside)
  have hσc : IsCompact unitSegment := isCompact_Icc.image continuous_ofReal
  obtain ⟨δ, hδ, hδN⟩ := hσc.exists_cthickening_subset_open hN hσN
  set L : ℝ := 1 + δ
  have hL : 1 < L := by simp [L, hδ]
  have hLne : L ≠ 0 := by linarith
  have hreal : ∀ x : ℝ, |x| ≤ L → (x : ℂ) ∈ N := fun x hx => hδN <| by
    refine mem_cthickening_of_dist_le (x : ℂ) (max (-1) (min x 1) : ℝ) δ _
      (mem_image_of_mem _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩) ?_
    rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
    simp only [L] at hx
    rw [abs_le] at hx
    rcases le_total x 1 with h' | h'
    · rw [min_eq_left h']
      rcases le_total (-1) x with h'' | h''
      · rw [max_eq_right h'']; constructor <;> linarith
      · rw [max_eq_left h'']; constructor <;> linarith [hx.1]
    · rw [min_eq_right h', max_eq_right (by norm_num)]
      constructor <;> linarith [hx.2]
  have hseg : ∀ z ∈ D, z.im = 0 → z ∈ N → z ∈ unitSegment := fun z hz hzi hzN =>
    ((hNp z hzN).2 hz).resolve_right (by simp [hzi])
  have hend : ∀ x : ℝ, |x| = L → (x : ℂ) ∉ D := fun x hx hxD => by
    have := (mem_unitSegment.1 (hseg _ hxD (ofReal_im x) (hreal x hx.le))).2
    rw [ofReal_re, mem_Icc, ← abs_le] at this
    linarith
  -- the part of the upper half plane over the disc
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
  obtain ⟨η, hη, hηD⟩ : ∃ η > 0, ∀ z ∈ D, η ≤ ‖z - (L : ℂ)‖ := by
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 (hD.isClosed.isOpen_compl.mem_nhds
      (hend L (abs_of_pos (by linarith))))
    exact ⟨η, hη, fun z hz => not_lt.1 fun hlt => hb (by rwa [mem_ball, dist_eq_norm]) hz⟩
  set E : Set ℂ := {w | 0 ≤ w.im ∧ L * ‖w ^ 2 - 1‖ ≤ M * ‖w ^ 2 + 1‖ ∧ η * ‖w ^ 2 + 1‖ ≤ 2 * L}
  have hEne : ∀ w ∈ E, w ^ 2 + 1 ≠ 0 := fun w hw e => by
    have h2 := hw.2.1
    rw [e, norm_zero, mul_zero, show w ^ 2 - 1 = -2 by linear_combination e] at h2
    norm_num at h2
    linarith
  have hEc : IsCompact E := by
    have hq : Continuous fun w : ℂ => ‖w ^ 2 + 1‖ := by fun_prop
    have hq' : Continuous fun w : ℂ => ‖w ^ 2 - 1‖ := by fun_prop
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_im).inter
        ((isClosed_le (hq'.const_mul L) (hq.const_mul M)).inter
          (isClosed_le (hq.const_mul η) continuous_const)))
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * L / η + 2)).subset fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    have h1 : ‖w‖ ^ 2 - 1 ≤ ‖w ^ 2 + 1‖ := by
      have := norm_sub_norm_le (w ^ 2) (-1)
      simpa [norm_pow] using this
    have h2 : ‖w ^ 2 + 1‖ ≤ 2 * L / η := by rw [le_div_iff₀ hη]; linarith [hw.2.2]
    have h3 : 2 * L / η + 2 ≤ ‖w‖ ^ 2 := by
      have : 0 ≤ 2 * L / η := by positivity
      nlinarith
    linarith
  have hEmem : ∀ w : ℂ, 0 ≤ w.im → w ^ 2 + 1 ≠ 0 → slitFold L w ∈ D → w ∈ E := fun w hi hne hw => by
    refine ⟨hi, ?_, ?_⟩
    · have := hM _ hw
      rwa [slitFold, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        div_le_iff₀ (norm_pos_iff.2 hne)] at this
    · have := hηD _ hw
      rwa [slitFold, div_sub' hne, show (L : ℂ) * (w ^ 2 - 1) - (w ^ 2 + 1) * L = -(2 * L : ℝ) by
        push_cast; ring, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), le_div_iff₀ (norm_pos_iff.2 hne)] at this
  have hcontE : ContinuousOn (slitFold L) E := fun w hw =>
    (contDiffAt_slitFold (hEne w hw)).continuousAt.continuousWithinAt
  set O₁ : Set ℂ := ({w | w ^ 2 + 1 ≠ 0} ∩ {w : ℂ | w.re < 0}) ∩ slitFold L ⁻¹' N
  have hO₁ : IsOpen O₁ := ContinuousOn.isOpen_inter_preimage
    (fun w hw => (contDiffAt_slitFold hw.1).continuousAt.continuousWithinAt)
    ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_lt continuous_re continuous_const)) hN
  set K := (E ∩ slitFold L ⁻¹' D) \ O₁
  have hK : IsCompact K := hEc.of_isClosed_subset
    ((hcontE.preimage_isClosed_of_isClosed hEc.isClosed hD.isClosed).inter hO₁.isClosed_compl)
    fun w hw => hw.1.1
  have hKprop : ∀ w ∈ K, 0 ≤ w.im ∧ (w.im = 0 → 0 < w.re) ∧ w ^ 2 + 1 ≠ 0 ∧ slitFold L w ∈ D := by
    rintro w ⟨⟨hwE, hwD : slitFold L w ∈ D⟩, hwO⟩
    refine ⟨hwE.1, fun hi => ?_, hEne w hwE, hwD⟩
    have hs : (slitFold L w).im = 0 := by rw [slitFold_im, hi]; simp
    rcases lt_trichotomy w.re 0 with hr | hr | hr
    · refine absurd ⟨⟨hEne w hwE, hr⟩, ?_⟩ hwO
      show slitFold L w ∈ N
      rw [show w = (w.re : ℂ) from Complex.ext (by simp) (by simp [hi]), slitFold,
        show (L : ℂ) * ((w.re : ℂ) ^ 2 - 1) / ((w.re : ℂ) ^ 2 + 1) =
          ((L * (w.re ^ 2 - 1) / (w.re ^ 2 + 1) : ℝ) : ℂ) by push_cast; rfl]
      refine hreal _ ?_
      rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> nlinarith [sq_nonneg w.re]
    · exfalso
      rw [show w = 0 from Complex.ext hr hi] at hwD
      exact hend (-L) (by rw [abs_neg, abs_of_pos (by linarith)]) (by simpa [slitFold] using hwD)
    · exact hr
  have hKsurj : ∀ s ∈ D, ∃ w ∈ K, slitFold L w = s := fun s hs => by
    obtain ⟨w, hi, hr, hne, hw⟩ := exists_slitFold_eq hLne (s := s)
      (fun e => hend L (abs_of_pos (by linarith)) (e ▸ hs))
      (fun e => hend (-L) (by rw [abs_neg, abs_of_pos (by linarith)]) (by
        rw [ofReal_neg, ← e]; exact hs))
    refine ⟨w, ⟨⟨hEmem w hi hne (hw.symm ▸ hs), show slitFold L w ∈ D from hw.symm ▸ hs⟩,
      fun ⟨⟨_, hneg⟩, hwN⟩ => ?_⟩, hw⟩
    have hneg' : w.re < 0 := hneg
    rcases hi.eq_or_lt with hi' | hi'
    · linarith [hr hi'.symm]
    rcases (hNp _ hwN).2 (hw.symm ▸ hs) with hσ | hpos
    · have := (mem_unitSegment.1 hσ).1
      rw [slitFold_im, div_eq_zero_iff] at this
      rcases this with h' | h'
      · simp [hLne, hneg'.ne, hi'.ne'] at h'
      · exact hne (normSq_eq_zero.1 h')
    · rw [slitFold_im] at hpos
      refine absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)))
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg'.le) hi'.le
  have hinjK : InjOn (slitFold L) K := fun v hv w hw e => by
    obtain ⟨hvi, hvr, hvne, -⟩ := hKprop v hv
    obtain ⟨hwi, hwr, hwne, -⟩ := hKprop w hw
    refine (eq_or_eq_neg_of_slitFold_eq hLne hvne hwne e).resolve_right fun hneg => ?_
    have h1 : v.im = -w.im ∧ v.re = -w.re := by simp [hneg]
    have hw0 : w.im = 0 := le_antisymm (by linarith) hwi
    linarith [hwr hw0, hvr (by linarith)]
  -- the chart
  set U₀ : Set ℂ := {w | w ^ 2 + 1 ≠ 0 ∧ w ≠ 0}
  have hU₀ : IsOpen U₀ :=
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter (isOpen_ne_fun continuous_id continuous_const)
  have hKU₀ : ∀ w ∈ K, w ∈ U₀ := fun w hw => ⟨(hKprop w hw).2.2.1, fun e => by
    have := (hKprop w hw).2.1 (by simp [e])
    simp [e] at this⟩
  have hsmooth : ContDiffOn ℝ ∞ (slitFold L) U₀ := fun w hw =>
    (contDiffAt_slitFold hw.1).contDiffWithinAt
  obtain ⟨t, ht, hti⟩ := hinjK.exists_mem_nhdsSet hK
    (fun w hw => (contDiffAt_slitFold (hKU₀ w hw).1).continuousAt) fun w hw => by
      obtain ⟨ψ, hwψ, -, hψ, -, -⟩ := exists_smoothChart hU₀ hsmooth (hKU₀ w hw)
        (bijective_fderiv_slitFold hLne (hKU₀ w hw).1 (hKU₀ w hw).2)
      exact ⟨ψ.source, ψ.open_source.mem_nhds hwψ, ψ.injOn.congr hψ⟩
  obtain ⟨o, ho, hKo, hot⟩ := mem_nhdsSet_iff_exists.1 ht
  set O : Set ℂ := o ∩ U₀ ∩
    ({w | 0 < w.im} ∪ (U₀ ∩ slitFold L ⁻¹' N ∩ {w | 0 < w.re}))
  have hO : IsOpen O := (ho.inter hU₀).inter ((isOpen_lt continuous_const continuous_im).union
    ((hsmooth.continuousOn.isOpen_inter_preimage hU₀ hN).inter
      (isOpen_lt continuous_const continuous_re)))
  have hKO : K ⊆ O := fun w hw => by
    refine ⟨⟨hKo hw, hKU₀ w hw⟩, ?_⟩
    obtain ⟨hi, hr, hne, hwD⟩ := hKprop w hw
    rcases hi.eq_or_lt with hi' | hi'
    · refine .inr ⟨⟨hKU₀ w hw, ?_⟩, hr hi'.symm⟩
      show slitFold L w ∈ N
      have hreal' : (w : ℂ) = (w.re : ℂ) := Complex.ext (by simp) (by simp [← hi'])
      rw [hreal', slitFold, show (L : ℂ) * ((w.re : ℂ) ^ 2 - 1) / ((w.re : ℂ) ^ 2 + 1) =
        ((L * (w.re ^ 2 - 1) / (w.re ^ 2 + 1) : ℝ) : ℂ) by push_cast; rfl]
      refine hreal _ ?_
      rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> nlinarith [sq_nonneg w.re]
    · exact .inl hi'
  obtain ⟨e, hes, het, he, hes'⟩ := exists_smoothChart_of_injOn hO (hsmooth.mono fun w hw => hw.1.2)
    (hti.mono fun w hw => hot hw.1.1) fun w hw => bijective_fderiv_slitFold hLne hw.1.2.1 hw.1.2.2
  have hsymm : ∀ s ∈ D, e.symm s ∈ K ∧ slitFold L (e.symm s) = s := fun s hs => by
    obtain ⟨w, hw, rfl⟩ := hKsurj s hs
    rw [← he w, e.left_inv (hes.symm ▸ hKO hw)]
    exact ⟨hw, (he w).symm⟩
  refine ⟨e, ?_, hes', fun s hs => ?_, fun w hw hwB => ?_, fun w hw hwi => ?_, fun z hz => ?_⟩
  · rw [hes]
    exact (hsmooth.mono fun w hw => hw.1.2).congr fun w _ => he w
  · obtain ⟨hwK, hws⟩ := hsymm s hs
    rw [het]
    exact ⟨_, hKO hwK, hws⟩
  · rw [hes] at hw
    rcases hw.2 with hi | ⟨⟨_, hwN⟩, hr⟩
    · exact le_of_lt hi
    rw [he] at hwB
    have := ((hNp _ hwN).1).1 hwB
    rw [slitFold_im, div_eq_zero_iff] at this
    rcases this with h' | h'
    · simp [hLne, (show 0 < w.re from hr).ne'] at h'
      exact h'.ge
    · exact absurd (normSq_eq_zero.1 h') hw.1.2.1
  · rw [hes] at hw
    rcases hw.2 with hi | ⟨⟨_, hwN⟩, _⟩
    · exact absurd hwi (ne_of_gt hi)
    rw [he]
    exact (hNp _ hwN).1.2 (by rw [slitFold_im, hwi]; simp)
  · obtain ⟨hwK, hws⟩ := hsymm (g z) (mem_image_of_mem g (mem_closedBall_zero_iff.2 hz))
    obtain ⟨hi, hr, hne, hwD⟩ := hKprop _ hwK
    refine ⟨hi, fun hi0 => ?_, fun hzL => ?_⟩
    · have hs0 : (g z).im = 0 := by rw [← hws, slitFold_im, hi0]; simp
      have hzN : g z ∈ N := by
        rcases (hKO hwK).2 with hpos | ⟨⟨_, hwN⟩, _⟩
        · exact absurd hi0 (ne_of_gt hpos)
        · rwa [mem_preimage, hws] at hwN
      have hσ := hseg (g z) (mem_image_of_mem g (mem_closedBall_zero_iff.2 hz)) hs0 hzN
      obtain ⟨v, hv, hve⟩ := hlow.superset hσ
      rw [← hd.injOn (mem_closedBall_zero_iff.2 hv.1.le) (mem_closedBall_zero_iff.2 hz) hve]
      exact hv
    · have hσ : g z ∈ unitSegment := hlow ▸ mem_image_of_mem g hzL
      have hzN := hσN hσ
      have him := (mem_unitSegment.1 hσ).1
      rw [← hws, slitFold_im, div_eq_zero_iff] at him
      rcases him with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · -- `re w = 0`: the point is outside the slit
          exfalso
          have hre : (e.symm (g z)).re = 0 :=
            (mul_eq_zero.1 h'').resolve_left (by simp [hLne])
          have hq := congrArg Complex.re hws
          rcases hi.eq_or_lt with h0 | h0
          · exact (hr h0.symm).ne' hre
          rw [show e.symm (g z) = ((e.symm (g z)).im : ℂ) * I from
            Complex.ext (by simp [hre]) (by simp)] at hq hne
          set y := (e.symm (g z)).im
          have hy : y ^ 2 ≠ 1 := fun hy1 => hne (by
            rw [mul_pow, I_sq, ← ofReal_pow, hy1]; simp)
          rw [slitFold, show ((y : ℂ) * I) ^ 2 = ((-(y ^ 2) : ℝ) : ℂ) by
            rw [mul_pow, I_sq]; push_cast; ring,
            show (L : ℂ) * (((-(y ^ 2) : ℝ) : ℂ) - 1) / (((-(y ^ 2) : ℝ) : ℂ) + 1) =
              ((L * (-(y ^ 2) - 1) / (-(y ^ 2) + 1) : ℝ) : ℂ) by push_cast; rfl, ofReal_re] at hq
          have hbd := (mem_unitSegment.1 hσ).2
          rw [← hq, mem_Icc, ← abs_le, abs_div, div_le_iff₀ (abs_pos.2 (fun e => hy (by linarith))),
            one_mul, abs_mul, abs_of_pos (show (0 : ℝ) < L by linarith),
            abs_of_nonpos (show -(y ^ 2) - 1 ≤ 0 by nlinarith)] at hbd
          rcases abs_cases (-(y ^ 2) + 1) with ⟨ea, -⟩ | ⟨ea, -⟩ <;> rw [ea] at hbd <;> nlinarith
        · exact h''
      · exact absurd (normSq_eq_zero.1 h') hne

/-- The closed upper semicircle of the unit circle. -/
abbrev upperSemicircle : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.im}

/-- **Lens coordinates round a bigon**: on a neighbourhood of a bigon that can be pushed there are
coordinates in which it is the upper half disc, the second set contains the axis and has no points
below it, and the first none above it outside the half disc. -/
theorem IsPushBigon.exists_lensChart (h : IsPushBigon A B g) (hW : IsOpen W)
    (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧ e.target ⊆ W ∧ upperHalfBall ⊆ e.source ∧
      e '' upperHalfBall = g '' closedBall 0 1 ∧
      e '' unitSegment = g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} ∧
      e '' upperSemicircle = g '' upperSemicircle ∧
      (∀ z : ℂ, z = 1 ∨ z = -1 → e z = g 1 ∨ e z = g (-1)) ∧
      (∀ z ∈ e.source, e z ∈ B → 0 ≤ z.im) ∧ (∀ z ∈ e.source, z.im = 0 → e z ∈ B) ∧
      ∀ z ∈ e.source, e z ∈ A → 0 ≤ z.im → z ∈ upperHalfBall := by
  obtain ⟨J, h', hg0, hg1, hlow, hJB, hside⟩ := h.exists_straight_side
  obtain ⟨e₁, he₁, he₁', hDt, hB₁, haxB, hgim⟩ :=
    exists_halfPlane_chart h' hlow (by simpa using hJB) hside
  set e₀ := e₁.trans J.toHomeomorph.toOpenPartialHomeomorph
  have hJc : ContDiff ℝ ∞ J := J.contMDiff.contDiff
  have hJc' : ContDiff ℝ ∞ J.symm := J.symm.contMDiff.contDiff
  have he₀s : e₀.source = e₁.source := by simp [e₀]
  have he₀ : ∀ w, e₀ w = J (e₁ w) := fun w => rfl
  set g' : ℂ → ℂ := fun z => e₁.symm (J.symm (g z))
  have hg'src : ∀ z ∈ closedBall (0 : ℂ) 1, g' z ∈ e₁.source ∧ e₀ (g' z) = g z := fun z hz => by
    have hmem : J.symm (g z) ∈ e₁.target := hDt (mem_image_of_mem (J.symm ∘ g) hz)
    exact ⟨e₁.map_target hmem, by rw [he₀, e₁.right_inv hmem, J.apply_symm_apply]⟩
  have hg'c : ContinuousOn g' (closedBall 0 1) :=
    e₁.continuousOn_symm.comp (J.symm.continuous.comp_continuousOn h.isBigon.isDiscMap.continuousOn)
      fun z hz => hDt (mem_image_of_mem (J.symm ∘ g) hz)
  have hg'i : InjOn g' (closedBall 0 1) := fun a ha b hb hab =>
    h.isBigon.isDiscMap.injOn ha hb (by rw [← (hg'src a ha).2, ← (hg'src b hb).2, hab])
  -- the upper side
  set up : ℝ → ℂ := fun t => conj (lowerSemicirclePoint t)
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, up t ∈ upperSemicircle ∧ (1 + (up t).re) / 2 = t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := lowerSemicirclePoint_spec ht
    exact ⟨⟨by rwa [norm_conj], by simpa [up] using h2⟩, by simpa [up] using h3⟩
  have hupc : Continuous up := by
    have : lowerSemicirclePoint = fun t => ((2 * t - 1 : ℝ) : ℂ) +
        ((-Real.sqrt (1 - (2 * t - 1) ^ 2) : ℝ) : ℂ) * I := funext fun t => mk_eq_add_mul_I _ _
    simp only [up, this]; fun_prop
  have hup0 : up 0 = -1 ∧ up 1 = 1 := by
    constructor <;> apply Complex.ext <;> norm_num [up, lowerSemicirclePoint]
  have hupim : ∀ t ∈ Icc (0 : ℝ) 1, (up t).im ≤ 0 → t = 0 ∨ t = 1 := fun t ht hle => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hup t ht
    have h4 := normSq_eq_norm_sq (up t)
    rw [normSq_apply, le_antisymm hle h2, h1] at h4
    rcases sq_eq_one_iff.1 (show (up t).re ^ 2 = 1 by linarith) with hr | hr
    · exact .inr (by rw [← h3, hr]; norm_num)
    · exact .inl (by rw [← h3, hr]; norm_num)
  have hupall : ∀ z ∈ upperSemicircle, ∃ t ∈ Icc (0 : ℝ) 1, up t = z := fun z ⟨hz, hzi⟩ => by
    refine ⟨(1 + z.re) / 2, half_re_mem_Icc hz.le, (starRingEnd ℂ).injective ?_⟩
    obtain ⟨h1, h2, h3⟩ := lowerSemicirclePoint_spec (half_re_mem_Icc hz.le)
    simp only [up, conj_conj]
    exact eq_of_re_eq_of_im_nonpos h1 (by rwa [norm_conj]) h2 (by simpa using hzi)
      (by rw [conj_re]; linarith)
  set a : ℝ → ℂ := g' ∘ up
  have hmaps : MapsTo up (Icc 0 1) (closedBall 0 1) := fun t ht =>
    mem_closedBall_zero_iff.2 (hup t ht).1.1.le
  have hac : ContinuousOn a (Icc 0 1) := hg'c.comp hupc.continuousOn hmaps
  have hai : InjOn a (Icc 0 1) := fun s hs t ht hst => by
    rw [← (hup s hs).2, ← (hup t ht).2, hg'i (hmaps hs) (hmaps ht) hst]
  have haA : MapsTo a (Icc 0 1) (e₀ ⁻¹' A) := fun t ht => by
    show e₀ (g' (up t)) ∈ A
    rw [(hg'src _ (hmaps ht)).2]
    exact h.isBigon.upper (hup t ht).1
  have he₀c : ContDiffOn ℝ ∞ e₀ e₁.source := hJc.comp_contDiffOn he₁
  have he₀d : ∀ w ∈ e₁.source, Surjective (fderiv ℝ e₀ w) := fun w hw => by
    have h1 := ((he₁.contDiffAt (e₁.open_source.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((he₁'.contDiffAt (e₁.open_target.mem_nhds (e₁.map_source hw))).differentiableAt
      (by simp)).hasFDerivAt
    have h1' : HasFDerivAt e₁ (fderiv ℝ e₁ w) (e₁.symm (e₁ w)) := by rwa [e₁.left_inv hw]
    have hid := (h1'.comp (e₁ w) h2).unique ((hasFDerivAt_id (e₁ w)).congr_of_eventuallyEq
      (eventually_of_mem (e₁.open_target.mem_nhds (e₁.map_source hw)) fun p hp => e₁.right_inv hp))
    rw [show (e₀ : ℂ → ℂ) = J ∘ e₁ from rfl,
      fderiv_comp w (hJc.differentiable (by simp) _) h1.differentiableAt]
    have hJs : Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) J (e₁ w)) :=
      (J.mfderivToContinuousLinearEquiv (by simp) (e₁ w)).surjective
    rw [mfderiv_eq_fderiv] at hJs
    rw [ContinuousLinearMap.coe_comp]
    exact hJs.comp fun v => ⟨_, DFunLike.congr_fun hid v⟩
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt (e₀ ⁻¹' A) (a t) := fun t ht =>
    (h.regular_left _ (haA ht)).preimage e₁.open_source he₀c (hg'src _ (hmaps ht)).1
      (he₀d _ (hg'src _ (hmaps ht)).1)
  obtain ⟨J₂, hJ20, hJ21, hJ2σ, hJ2A⟩ := exists_diffeomorph_straight_arc hac hai haA hreg
  -- it is an arc of the half plane
  set u : ℝ → ℂ := fun t => J₂ ((2 * t - 1 : ℝ) : ℂ)
  have huσ : u '' Icc 0 1 = a '' Icc 0 1 := by
    rw [← hJ2σ, image_image]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨(x + 1) / 2, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      simp only [u]
      congr 2
      ring
  have hu0 : u 0 = a 0 := by simp [u, hJ20]
  have hu1 : u 1 = a 1 := by norm_num [u, hJ21]
  have haim : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (a t).im ∧ ((a t).im = 0 → t = 0 ∨ t = 1) := fun t ht =>
    ⟨(hgim _ (hup t ht).1.1.le).1, fun h0 =>
      hupim t ht ((hgim _ (hup t ht).1.1.le).2.1 h0).2⟩
  have hJ2c : ContDiff ℝ ∞ J₂ := J₂.contMDiff.contDiff
  have hud : ∀ t, HasDerivAt u (fderiv ℝ J₂ ((2 * t - 1 : ℝ) : ℂ) 2) t := fun t => by
    refine (hJ2c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ?_
    simpa using (((hasDerivAt_id t).const_mul 2).sub_const 1).ofReal_comp
  have hJ2inj : ∀ x, Injective (fderiv ℝ J₂ x) := fun x => by
    have := (J₂.mfderivToContinuousLinearEquiv (by simp) x).injective
    rwa [← mfderiv_eq_fderiv]
  have htrans : ∀ t : ℝ, t = 0 ∨ t = 1 → (deriv u t).im ≠ 0 := by
    intro t ht h0
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    set x : ℂ := ((2 * t - 1 : ℝ) : ℂ)
    have hxσ : x ∈ unitSegment := ⟨2 * t - 1, ⟨by linarith [htI.1], by linarith [htI.2]⟩, rfl⟩
    obtain ⟨⟨hn, hi⟩, -⟩ := hup t htI
    have hc : up t = 1 ∨ up t = -1 := by
      rcases ht with rfl | rfl
      exacts [.inr hup0.1, .inl hup0.2]
    have hwx : u t = g' (up t) := by
      rcases ht with rfl | rfl
      exacts [hu0, hu1]
    obtain ⟨hwsrc, hwe⟩ := hg'src (up t) (hmaps htI)
    obtain ⟨q, p, U, hU, hwU, hq, hp, hqA, hpB, hqp⟩ := CrossesAt.preimage e₁.open_source he₀c
      hwsrc (he₀d _ hwsrc) (hwe.symm ▸ h.crosses _ hc)
    set v := deriv u t
    have hv0 : v ≠ 0 := by
      rw [show v = _ from (hud t).deriv]
      exact fun e => two_ne_zero (hJ2inj _ (e.trans (map_zero _).symm))
    have hw0 : (g' (up t)).im = 0 := (hgim _ hn.le).2.2 ⟨hn, by
      rcases hc with e | e <;> simp [e]⟩
    have hkillq : fderiv ℝ q (g' (up t)) v = 0 := by
      have hd : HasDerivAt (fun s => q (u s)) (fderiv ℝ q (g' (up t)) v) t := by
        refine HasFDerivAt.comp_hasDerivAt (l := q) t ?_ (hud t).differentiableAt.hasDerivAt
        rw [hwx]
        exact ((hq.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)).hasFDerivAt
      refine hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hlim : Tendsto (fun s : ℝ => ((2 * s - 1 : ℝ) : ℂ)) (𝓝 t) (𝓝 x) :=
        (by fun_prop : Continuous fun s : ℝ => ((2 * s - 1 : ℝ) : ℂ)).tendsto t
      filter_upwards [hlim.eventually (eventually_nhdsSet_iff_forall.1 hJ2A x hxσ),
        (hud t).continuousAt.preimage_mem_nhds (hwx.symm ▸ hU.mem_nhds hwU)] with s hs hsU
      exact (hqA.subset ⟨hs.2 (ofReal_im _), hsU⟩).2
    have hkillp : fderiv ℝ p (g' (up t)) v = 0 := by
      have hline : HasDerivAt (fun s : ℝ => g' (up t) + (s : ℂ) * v) v 0 := by
        simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add (g' (up t))
      have hd : HasDerivAt (fun s : ℝ => p (g' (up t) + (s : ℂ) * v))
          (fderiv ℝ p (g' (up t)) v) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := p) 0 (by
          simpa using ((hp.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)).hasFDerivAt)
          hline
      refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hlim : Tendsto (fun s : ℝ => g' (up t) + (s : ℂ) * v) (𝓝 0) (𝓝 (g' (up t))) := by
        simpa using hline.continuousAt.tendsto
      filter_upwards [hlim.eventually (hU.eventually_mem hwU),
        hlim.eventually (e₁.open_source.eventually_mem hwsrc)] with s hsU hs
      refine (hpB.subset ⟨?_, hsU⟩).2
      show J (e₁ _) ∈ B
      exact haxB _ hs (by simp [hw0, show v.im = 0 from h0])
    obtain ⟨y₁, hy₁⟩ := hqp (1, 0)
    obtain ⟨y₂, hy₂⟩ := hqp (0, 1)
    rw [((hq.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp)).fderiv_prodMk
      ((hp.contDiffAt (hU.mem_nhds hwU)).differentiableAt (by simp))] at hqp
    have hinj : Injective ((fderiv ℝ q (g' (up t))).prod (fderiv ℝ p (g' (up t)))) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((fderiv ℝ q (g' (up t))).prod (fderiv ℝ p (g' (up t))) : ℂ →ₗ[ℝ] ℝ × ℝ))
        (by simp [Complex.finrank_real_complex])).2 hqp
    exact hv0 (hinj (by simp [hkillq, hkillp]))
  have hU : IsHalfPlaneArc u :=
    { smooth := ⟨univ, isOpen_univ, subset_univ _, contDiffOn_univ.2
        (hJ2c.comp (ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))⟩
      deriv_ne := fun t _ e => two_ne_zero (hJ2inj _ (((hud t).deriv ▸ e).trans (map_zero _).symm))
      injOn := fun s _ t _ hst => by
        have := ofReal_inj.1 (J₂.injective hst)
        linarith
      im_pos := fun t ht => by
        obtain ⟨r, hr, hre⟩ : u t ∈ a '' Icc 0 1 :=
          huσ ▸ mem_image_of_mem u (Ioo_subset_Icc_self ht)
        rw [← hre]
        refine (haim r hr).1.lt_of_ne fun h0 => ?_
        rcases (haim r hr).2 h0.symm with rfl | rfl
        · rw [← hu0] at hre
          have := ofReal_inj.1 (J₂.injective hre)
          linarith [ht.1]
        · rw [← hu1] at hre
          have := ofReal_inj.1 (J₂.injective hre)
          linarith [ht.2]
      im_zero := by
        rw [hu0]
        exact (hgim _ (hup 0 (by simp)).1.1.le).2.2
          ⟨(hup 0 (by simp)).1.1, by simp [hup0.1]⟩
      im_one := by
        rw [hu1]
        exact (hgim _ (hup 1 (by simp)).1.1.le).2.2
          ⟨(hup 1 (by simp)).1.1, by simp [hup0.2]⟩
      transverse_zero := htrans 0 (.inl rfl)
      transverse_one := htrans 1 (.inr rfl) }
  obtain ⟨F, G, hF, hG, hGF, hFG, hFax, hFim, hFu⟩ := hU.exists_straightening
  set m : ℝ := ((u 0).re + (u 1).re) / 2
  set c : ℝ := |(u 0).re - (u 1).re| / 2
  have hc : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 fun e => zero_ne_one
    (hU.injOn (by simp) (by simp) (Complex.ext e (by rw [hU.im_zero, hU.im_one])))))
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  -- all coordinates together
  set Ψ : ℂ → ℂ := fun z => G ((m : ℂ) + c * z)
  set Ψ' : ℂ → ℂ := fun w => (F w - m) / c
  have hΨl : ∀ z, Ψ' (Ψ z) = z := fun z => by simp [Ψ, Ψ', hFG _, hcC]
  have hΨr : ∀ w, Ψ (Ψ' w) = w := fun w => by
    simp [Ψ, Ψ', mul_div_cancel₀ _ hcC, hGF _]
  have hΨc : ContDiff ℝ ∞ Ψ := hG.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hΨ'c : ContDiff ℝ ∞ Ψ' := (hF.sub contDiff_const).div_const _
  have hΨim : ∀ w, (0 ≤ (Ψ' w).im ↔ 0 ≤ w.im) ∧ (w.im = 0 → (Ψ' w).im = 0) := fun w => by
    refine ⟨?_, fun h0 => by simp [Ψ', hFax w h0, h0, div_ofReal_im]⟩
    rw [← hFim w]
    simp only [Ψ', div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact ⟨fun h' => by simpa using (le_div_iff₀ hc).1 h', fun h' => div_nonneg h' hc.le⟩
  let Φ : ℂ ≃ₜ ℂ := ⟨⟨Ψ, Ψ', hΨl, hΨr⟩, hΨc.continuous, hΨ'c.continuous⟩
  set g₃ : ℂ → ℂ := Ψ' ∘ g'
  have hg₃ : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ (g₃ z) = g' z := fun z _ => hΨr _
  have hsemi : g₃ '' upperSemicircle = upperSemicircle := by
    have h1 : g' '' upperSemicircle = u '' Icc 0 1 := by
      rw [huσ, image_comp]
      refine congrArg _ (subset_antisymm (fun z hz => ?_) ?_)
      · obtain ⟨t, ht, rfl⟩ := hupall z hz
        exact mem_image_of_mem up ht
      · rintro _ ⟨t, ht, rfl⟩
        exact (hup t ht).1
    rw [image_comp, h1, show Ψ' = (fun z : ℂ => (z - m) / c) ∘ F from rfl, image_comp, hFu]
    refine subset_antisymm ?_ fun z ⟨hz, hzi⟩ => ⟨m + c * z, ⟨by simpa using mul_nonneg hc.le hzi,
      by simp [hz, abs_of_pos hc]⟩, by simp [hcC]⟩
    rintro _ ⟨z, ⟨hzi, hz⟩, rfl⟩
    exact ⟨by simp [hz, abs_of_pos hc, hc.ne'], by
      simpa [div_ofReal_im] using div_nonneg hzi hc.le⟩
  have hg₃im : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (g₃ z).im ∧ (‖z‖ = 1 → z.im ≤ 0 → (g₃ z).im = 0) :=
    fun z hz => ⟨(hΨim _).1.2 (hgim z hz).1, fun h1 h2 => (hΨim _).2 ((hgim z hz).2.2 ⟨h1, h2⟩)⟩
  have hcorner : ∀ z : ℂ, z = 1 ∨ z = -1 → g₃ z = 1 ∨ g₃ z = -1 := fun z hz => by
    have hzn : ‖z‖ = 1 ∧ z.im = 0 := by rcases hz with rfl | rfl <;> simp
    obtain ⟨h1, h2⟩ : ‖g₃ z‖ = 1 ∧ 0 ≤ (g₃ z).im :=
      hsemi.subset (mem_image_of_mem g₃ ⟨hzn.1, hzn.2.ge⟩)
    have h0 := (hg₃im z hzn.1.le).2 hzn.1 hzn.2.le
    have h4 := normSq_eq_norm_sq (g₃ z)
    rw [h1, normSq_apply, h0] at h4
    rcases sq_eq_one_iff.1 (show (g₃ z).re ^ 2 = 1 by linarith) with hr | hr
    · exact .inl (Complex.ext hr h0)
    · exact .inr (Complex.ext (by simp [hr]) (by simp [h0]))
  have hg₃c : ContinuousOn g₃ (closedBall 0 1) := hΨ'c.continuous.comp_continuousOn hg'c
  have hg₃i : InjOn g₃ (closedBall 0 1) := Φ.symm.injective.comp_injOn hg'i
  set lo := {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0}
  have hlo : g₃ '' lo = unitSegment := by
    set ρ : ℝ → ℝ := fun t => (g₃ (lowerSemicirclePoint t)).re
    have hl : ∀ t ∈ Icc (0 : ℝ) 1, lowerSemicirclePoint t ∈ lo ∧
        (1 + (lowerSemicirclePoint t).re) / 2 = t := fun t ht => by
      obtain ⟨h1, h2, h3⟩ := lowerSemicirclePoint_spec ht
      exact ⟨⟨h1, h2⟩, h3⟩
    have hρv : ∀ t ∈ Icc (0 : ℝ) 1, g₃ (lowerSemicirclePoint t) = (ρ t : ℂ) := fun t ht =>
      Complex.ext (by simp [ρ])
        (by simp [(hg₃im _ (hl t ht).1.1.le).2 (hl t ht).1.1 (hl t ht).1.2])
    have hρc : ContinuousOn ρ (Icc 0 1) := by
      refine continuous_re.comp_continuousOn (hg₃c.comp ?_ fun t ht =>
        mem_closedBall_zero_iff.2 (hl t ht).1.1.le)
      have : lowerSemicirclePoint = fun t => ((2 * t - 1 : ℝ) : ℂ) +
          ((-Real.sqrt (1 - (2 * t - 1) ^ 2) : ℝ) : ℂ) * I := funext fun t => mk_eq_add_mul_I _ _
      rw [this]; fun_prop
    have hρi : InjOn ρ (Icc 0 1) := fun s hs t ht hst => by
      rw [← (hl s hs).2, ← (hl t ht).2, hg₃i (mem_closedBall_zero_iff.2 (hl s hs).1.1.le)
        (mem_closedBall_zero_iff.2 (hl t ht).1.1.le) (by rw [hρv s hs, hρv t ht, hst])]
    have h0 : lowerSemicirclePoint 0 = -1 ∧ lowerSemicirclePoint 1 = 1 := by
      constructor <;> apply Complex.ext <;> norm_num [lowerSemicirclePoint]
    have he0 : ρ 0 = 1 ∨ ρ 0 = -1 := by
      rcases hcorner (-1) (.inr rfl) with e | e <;> simp [ρ, h0.1, e]
    have he1 : ρ 1 = 1 ∨ ρ 1 = -1 := by
      rcases hcorner 1 (.inl rfl) with e | e <;> simp [ρ, h0.2, e]
    have hne : ρ 0 ≠ ρ 1 := fun e => zero_ne_one (hρi (by simp) (by simp) e)
    have himg : ρ '' Icc 0 1 = Icc (-1) 1 := by
      rcases hρc.strictMonoOn_of_injOn_Icc' zero_le_one hρi with hm | hm
      · have hlt := hm (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
          zero_lt_one
        rw [hρc.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn]
        rcases he0 with e | e <;> rcases he1 with e' | e' <;> rw [e, e'] at hlt ⊢ <;>
          norm_num at hlt
      · have hlt := hm (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
          zero_lt_one
        rw [hρc.image_Icc_of_antitoneOn zero_le_one hm.antitoneOn]
        rcases he0 with e | e <;> rcases he1 with e' | e' <;> rw [e, e'] at hlt ⊢ <;>
          norm_num at hlt
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      have htI := half_re_mem_Icc hz.le
      obtain ⟨⟨h1, h2⟩, h3⟩ := hl _ htI
      rw [← eq_of_re_eq_of_im_nonpos h1 hz h2 hzi (by linarith), hρv _ htI]
      exact mem_image_of_mem _ (himg ▸ mem_image_of_mem ρ htI)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, ht, rfl⟩ := himg.superset hx
      exact ⟨_, (hl t ht).1, hρv t ht⟩
  have hHfr : frontier upperHalfBall = upperSemicircle ∪ unitSegment := by
    have hcl : IsClosed upperHalfBall :=
      isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
    rw [hcl.frontier_eq, upperHalfBall, interior_inter, interior_closedBall _ one_ne_zero,
      Complex.interior_setOfPred_le_im]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_union,
      mem_ofPred_eq, mem_unitSegment]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h1.lt_or_eq with h | h
      · have hi : z.im = 0 := le_antisymm (not_lt.1 fun h' => h3 ⟨h, h'⟩) h2
        exact .inr ⟨hi, abs_le.1 ((abs_re_le_norm z).trans h1)⟩
      · exact .inl ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1.le, h2⟩, fun h => h.1.ne h1⟩
      · refine ⟨⟨?_, h1.ge⟩, fun h => h.2.ne' h1⟩
        rw [← abs_re_eq_norm.2 h1]
        exact abs_le.2 h2
  have hcirc : upperSemicircle ∪ lo = sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm, lo]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (le_total 0 z.im).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩
  have hHimg : g₃ '' closedBall 0 1 = upperHalfBall := by
    have hconv : Convex ℝ upperHalfBall :=
      (convex_closedBall _ _).inter (convex_halfSpace_im_ge 0)
    have hne : (interior upperHalfBall).Nonempty := by
      refine ⟨I / 2, ?_⟩
      rw [upperHalfBall, interior_inter, interior_closedBall _ one_ne_zero,
        Complex.interior_setOfPred_le_im]
      constructor
      · rw [mem_ball_zero_iff]; norm_num
      · show (0 : ℝ) < (I / 2).im
        simp
    obtain ⟨φ, -, hφc, hφf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
      hne (isBounded_closedBall.subset inter_subset_left)
    have hcl : IsClosed upperHalfBall :=
      isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
    rw [hcl.closure_eq] at hφc
    rw [image_closedBall_eq_of_image_sphere φ.symm hg₃c hg₃i ?_, ← hφc, image_image]
    · simp
    · rw [← hcirc, image_union, hsemi, hlo, ← hHfr, hcirc, ← hφf, image_image]
      simp
  -- where the sets are as stated
  set P : ℂ → Prop := fun z => Ψ z ∈ e₁.source ∧ e₀ (Ψ z) ∈ W ∧
    (e₀ (Ψ z) ∈ A → 0 ≤ z.im → z ∈ upperHalfBall)
  have hP : ∀ x ∈ upperHalfBall, ∀ᶠ z in 𝓝 x, P z := by
    rw [← hHimg]
    rintro _ ⟨y, hy, rfl⟩
    have hΨy := hg₃ y hy
    obtain ⟨hsrc, hey⟩ := hg'src y hy
    have hlim : Tendsto Ψ (𝓝 (g₃ y)) (𝓝 (g' y)) := hΨy ▸ hΨc.continuous.tendsto _
    have hlim₀ : Tendsto (fun z => e₀ (Ψ z)) (𝓝 (g₃ y)) (𝓝 (g y)) :=
      hey ▸ ((he₀c.continuousOn.continuousAt (e₁.open_source.mem_nhds hsrc)).tendsto.comp hlim)
    refine (hlim.eventually (e₁.open_source.eventually_mem hsrc)).and
      ((hlim₀.eventually (hW.eventually_mem (hgW (mem_image_of_mem g hy)))).and ?_)
    by_cases hyA : g y ∉ A
    · filter_upwards [hlim₀.eventually (h.isClosed_left.isOpen_compl.eventually_mem hyA)]
        with z hz hzA using absurd hzA hz
    push Not at hyA
    by_cases hyH : g₃ y ∈ interior upperHalfBall
    · filter_upwards [isOpen_interior.mem_nhds hyH] with z hz _ _
      exact interior_subset hz
    have hmem : g₃ y ∈ upperHalfBall := hHimg ▸ mem_image_of_mem g₃ hy
    have hcl : IsClosed upperHalfBall :=
      isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
    have hfr : g₃ y ∈ frontier upperHalfBall := hcl.frontier_eq.superset ⟨hmem, hyH⟩
    obtain ⟨t, ht, hty⟩ : ∃ t ∈ Icc (0 : ℝ) 1, a t = g' y := by
      suffices hyU : y ∈ upperSemicircle by
        obtain ⟨t, ht, rfl⟩ := hupall y hyU
        exact ⟨t, ht, rfl⟩
      rw [hHfr] at hfr
      rcases hfr with hs | hs
      · obtain ⟨y', hy', e⟩ := hsemi.superset hs
        exact hg₃i (mem_closedBall_zero_iff.2 hy'.1.le) hy e ▸ hy'
      · obtain ⟨y', hy', e⟩ := hlo.superset hs
        obtain rfl := hg₃i (mem_closedBall_zero_iff.2 hy'.1.le) hy e
        exact ⟨hy'.1, not_lt.1 fun hneg => h.lower_notMem y' hy'.1 hneg hyA⟩
    obtain ⟨x, hxσ, hxJ⟩ : ∃ x ∈ unitSegment, J₂ x = g' y :=
      hJ2σ.superset ⟨t, ht, hty⟩
    have hlimσ : Tendsto (fun z => J₂.symm (Ψ z)) (𝓝 (g₃ y)) (𝓝 x) := by
      have := (J₂.symm.continuous.tendsto (g' y)).comp hlim
      rwa [← hxJ, J₂.symm_apply_apply] at this
    have hside' : ∀ᶠ r in 𝓝 x.re, r ∈ Icc (-1 : ℝ) 1 ∨ (J₂ (r : ℂ)).im < 0 := by
      obtain ⟨hxi, hxr⟩ := mem_unitSegment.1 hxσ
      rcases hxr.1.eq_or_lt with h1 | h1
      swap
      rcases hxr.2.eq_or_lt with h2 | h2
      swap
      · filter_upwards [Icc_mem_nhds h1 h2] with r hr using .inl hr
      all_goals
        obtain ⟨t₀, ht₀, htx⟩ : ∃ t₀ : ℝ, (t₀ = 0 ∨ t₀ = 1) ∧ x.re = 2 * t₀ - 1 := by
          first
            | exact ⟨1, .inr rfl, by linarith⟩
            | exact ⟨0, .inl rfl, by linarith⟩
        have hd : HasDerivAt (fun s => (u s).im) (deriv u t₀).im t₀ :=
          imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hud t₀).differentiableAt.hasDerivAt
        have h0 : (u t₀).im = 0 := by
          rcases ht₀ with rfl | rfl
          exacts [hU.im_zero, hU.im_one]
        have hsl := (hasDerivAt_iff_tendsto_slope_left_right.1 hd)
        have hnz : (deriv u t₀).im ≠ 0 := htrans t₀ ht₀
        have hlimr : Tendsto (fun r : ℝ => (r + 1) / 2) (𝓝 x.re) (𝓝 t₀) :=
          (by fun_prop : Continuous fun r : ℝ => (r + 1) / 2).tendsto' _ _ (by rw [htx]; ring)
        suffices key : ∀ᶠ s in 𝓝 t₀, s ∈ Icc (0 : ℝ) 1 ∨ (u s).im < 0 by
          filter_upwards [hlimr.eventually key] with r hr
          refine hr.imp (fun h' => ⟨by linarith [h'.1], by linarith [h'.2]⟩) fun h' => ?_
          rwa [show u ((r + 1) / 2) = J₂ (r : ℂ) by simp only [u]; congr 2; ring] at h'
        rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
        refine eventually_sup.2 ⟨eventually_sup.2 ⟨?_, ?_⟩, eventually_pure.2
          (.inl (by rcases ht₀ with rfl | rfl <;> simp))⟩ <;> rcases ht₀ with rfl | rfl
        rotate_left
        · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
          exact .inl ⟨hs.1.le, hs.2.le⟩
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
          exact .inl ⟨hs.1.le, hs.2.le⟩
        rotate_left
        · have hpos : 0 < (deriv u 0).im := by
            refine lt_of_le_of_ne (ge_of_tendsto hsl.2 ?_) hnz.symm
            filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
            rw [slope_def_field, h0, sub_zero, sub_zero]
            exact div_nonneg (hU.im_pos s hs).le hs.1.le
          filter_upwards [hsl.1.eventually_const_lt hpos, self_mem_nhdsWithin]
            with s hs (hs0 : s < 0)
          rw [slope_def_field, h0, sub_zero, sub_zero] at hs
          exact .inr ((div_pos_iff.1 hs).resolve_left fun h' => lt_asymm hs0 h'.2).1
        · have hneg : (deriv u 1).im < 0 := by
            refine lt_of_le_of_ne (le_of_tendsto hsl.1 ?_) hnz
            filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
            rw [slope_def_field, h0, sub_zero]
            exact div_nonpos_of_nonneg_of_nonpos (hU.im_pos s hs).le (by linarith [hs.2])
          filter_upwards [hsl.2.eventually_lt_const hneg, self_mem_nhdsWithin]
            with s hs (hs0 : 1 < s)
          rw [slope_def_field, h0, sub_zero] at hs
          exact .inr ((div_neg_iff.1 hs).resolve_left fun h' => by linarith [h'.2]).1
    filter_upwards [hlimσ.eventually (eventually_nhdsSet_iff_forall.1 hJ2A x hxσ),
      (continuous_re.continuousAt.tendsto.comp hlimσ).eventually hside'] with z hz hzs hzA hzi
    simp only [comp_apply] at hzs
    have hreal : ((J₂.symm (Ψ z)).re : ℂ) = J₂.symm (Ψ z) := by
      have h0 : (J₂.symm (Ψ z)).im = 0 := hz.1 (by
        show e₀ (J₂ (J₂.symm (Ψ z))) ∈ A
        rwa [J₂.apply_symm_apply])
      exact Complex.ext (by simp) (by simp [h0])
    rw [hreal, J₂.apply_symm_apply] at hzs
    rcases hzs with hin | hneg
    · have hΨa : Ψ z ∈ a '' Icc 0 1 := hJ2σ.subset
        ⟨J₂.symm (Ψ z), ⟨_, hin, hreal⟩, J₂.apply_symm_apply _⟩
      obtain ⟨s, hs, hse⟩ := hΨa
      rw [← hΨl z, ← hse]
      exact hHimg.subset ⟨up s, hmaps hs, rfl⟩
    · exact absurd ((hΨim (Ψ z)).1.1 (by rwa [hΨl])) (not_le.2 hneg)
  set U₃ := interior {z | P z}
  have hHU : upperHalfBall ⊆ U₃ := fun x hx => mem_interior_iff_mem_nhds.2 (hP x hx)
  set e := (Φ.toOpenPartialHomeomorph.trans e₀).restrOpen U₃ isOpen_interior
  have hes : ∀ z ∈ e.source, P z := fun z hz => interior_subset (s := {z | P z}) hz.2
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, e (g₃ z) = g z := fun z hz => by
    show e₀ (Ψ (g₃ z)) = g z
    rw [hg₃ z hz, (hg'src z hz).2]
  have himg : ∀ S ⊆ closedBall (0 : ℂ) 1, e '' (g₃ '' S) = g '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun z hz => heq z (hS hz)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z hz hzi => ?_,
    fun z hz hzA hzi => (hes z hz).2.2 hzA hzi⟩
  · exact he₀c.comp hΨc.contDiffOn fun z hz => (hes z hz).1
  · refine (hΨ'c.comp_contDiffOn ((he₁'.comp hJc'.contDiffOn fun w hw => ?_))).congr
      fun w _ => rfl
    exact hw.1.1.2
  · intro w hw
    have := hes _ (e.map_target hw)
    rw [← e.right_inv hw]
    exact this.2.1
  · intro z hz
    refine ⟨⟨mem_univ _, ?_⟩, hHU hz⟩
    show Ψ z ∈ e₀.source
    rw [he₀s]
    exact (interior_subset (s := {z | P z}) (hHU hz)).1
  · rw [← hHimg, himg _ Subset.rfl]
  · rw [← hlo, himg]
    exact fun z hz => mem_closedBall_zero_iff.2 hz.1.le
  · conv_lhs => rw [← hsemi]
    rw [himg]
    exact fun z hz => mem_closedBall_zero_iff.2 hz.1.le
  · intro z hz
    have hzn : z ∈ closedBall (0 : ℂ) 1 := by rcases hz with rfl | rfl <;> simp
    have hm : ∀ w : ℂ, w = 1 ∨ w = -1 → w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
      rcases hw with rfl | rfl <;> simp
    have hneq : g₃ 1 ≠ g₃ (-1) := fun h' => by
      have := congrArg Complex.re (hg₃i (hm 1 (.inl rfl)) (hm _ (.inr rfl)) h')
      norm_num at this
    rcases hcorner 1 (.inl rfl) with e1 | e1 <;> rcases hcorner (-1) (.inr rfl) with e2 | e2
    · exact absurd (e1.trans e2.symm) hneq
    · rcases hz with rfl | rfl
      · exact .inl (by conv_lhs => rw [← e1, heq 1 (hm 1 (.inl rfl))])
      · exact .inr (by conv_lhs => rw [← e2, heq (-1) (hm _ (.inr rfl))])
    · rcases hz with rfl | rfl
      · exact .inr (by conv_lhs => rw [← e2, heq (-1) (hm _ (.inr rfl))])
      · exact .inl (by conv_lhs => rw [← e1, heq 1 (hm 1 (.inl rfl))])
    · exact absurd (e1.trans e2.symm) hneq
  · intro z hz hzB
    rw [← hΨl z, (hΨim _).1]
    exact hB₁ _ (hes z hz).1 hzB
  · refine haxB _ (hes z hz).1 ?_
    have h0 : ((m : ℂ) + c * z).im = 0 := by simp [hzi]
    show (G _).im = 0
    rw [← hFax _ h0, hGF]
    exact h0

end Canon.PlaneCurves

end
