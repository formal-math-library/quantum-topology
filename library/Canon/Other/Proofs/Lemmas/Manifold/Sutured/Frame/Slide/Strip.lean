import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The strips of slid rays

A ray of a slide chart is carried by the translation to the curve `y = -m t + L x τ t`,
`τ t = smoothTransition (2 - t)`, at each height `x`. On the strip that these sweep the sheet
beyond the top arc is that arc alone, so the copy of the arc cuts the strip into the part at the
core and the part below the arc, each of them connected.

## Main definitions

* `Canon.Sutured.slidRay`, `Canon.Sutured.slidStrip`

## Main results

* `Canon.Sutured.Frame.IsSlideChart.exists_mem_topArc`
* `Canon.Sutured.Frame.IsSlideChart.isPreconnected_topArc`
* `Canon.Sutured.Frame.IsSlideChart.eventually_mem_topArc`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The ray of slope `m` carried by the translation by `L`, at `(t, x)`. -/
def slidRay (L : ℝ → ℝ) (m : ℝ) (q : ℝ × ℝ) : ℂ × ℝ :=
  (⟨-m * q.1 + L q.2 * smoothTransition (2 - q.1), q.1⟩, q.2)

/-- The parameters of the ray of slope `m` off the open core, in the box of a slide. -/
def slidStrip (A : ℂ ≃L[ℝ] ℂ) (m : ℝ) : Set (ℝ × ℝ) :=
  Icc ‖A ⟨-m, 1⟩‖⁻¹ 3 ×ˢ Icc 0 1

theorem continuous_slidRay {L : ℝ → ℝ} (hL : Continuous L) (m : ℝ) :
    Continuous (slidRay L m) := by
  have : slidRay L m = fun q : ℝ × ℝ =>
      ((((-m * q.1 + L q.2 * smoothTransition (2 - q.1) : ℝ) : ℂ) + q.1 * Complex.I), q.2) :=
    funext fun q => Prod.ext (Complex.ext (by simp [slidRay]) (by simp [slidRay])) rfl
  rw [this]
  have := smoothTransition.continuous
  fun_prop

theorem isCompact_slidStrip (A : ℂ ≃L[ℝ] ℂ) (m : ℝ) : IsCompact (slidStrip A m) :=
  isCompact_Icc.prod isCompact_Icc

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {Λ : ℝ}
  {A : ℂ ≃L[ℝ] ℂ} {M Lv C : Finset ℝ} {top r : ℝ} {g : ℝ × ℝ → ℝ} {a L : ℝ → ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) N}

namespace Frame.IsSlideChart

variable (he : F.IsSlideChart φ i Λ A M Lv top r C g a L f) {m : ℝ} (hm : m ∈ M)
include he hm

omit hm in
/-- The ray meets the core at a time in `(0, 1)`. -/
theorem norm_ray_mem :
    0 < ‖A ⟨-m, 1⟩‖⁻¹ ∧ ‖A ⟨-m, 1⟩‖⁻¹ < 1 ∧ m * ‖A ⟨-m, 1⟩‖⁻¹ < 1 / 4 := by
  have h0 : 0 < ‖A ⟨-m, 1⟩‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im ((map_eq_zero_iff A A.injective).1 h)
    simp at this
  have hpos : 0 < ‖A ⟨-m, 1⟩‖⁻¹ := inv_pos.2 h0
  obtain ⟨hre, him⟩ := he.core_small (‖A ⟨-m, 1⟩‖⁻¹ • ⟨-m, 1⟩) (by
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_one, zero_mul, sub_zero, add_zero, abs_lt] at hre him
  exact ⟨hpos, him.2, by nlinarith [hre.1]⟩

/-- A strip lies in the box, outside the open core, where the translated finger is. -/
theorem slidRay_mem {q : ℝ × ℝ} (hq : q ∈ slidStrip A m) :
    slidRay L m q ∈ slideBox Λ ∧ 1 ≤ ‖A ((slidRay L m q).1 - L q.2)‖ ∧
      -3 * m ≤ (slidRay L m q).1.re ∧ (slidRay L m q).1.re ≤ L q.2 := by
  obtain ⟨ht, hx⟩ := hq
  obtain ⟨h0, h1, -⟩ := (he.norm_ray_mem (m := m))
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  obtain ⟨hL0, hL1⟩ := (he.profile_mem q.2).1
  have hs0 := smoothTransition.nonneg (2 - q.1)
  have hs1 := smoothTransition.le_one (2 - q.1)
  have hlo : -3 * m ≤ (slidRay L m q).1.re := by
    simp only [slidRay]; nlinarith [ht.2, mul_nonneg hL0 hs0]
  have hhi : (slidRay L m q).1.re ≤ L q.2 := by
    simp only [slidRay]; nlinarith [ht.1]
  refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ht.2⟩,
    abs_le.2 ⟨by show -1 ≤ q.2; linarith [hx.1], hx.2⟩⟩, ?_, hlo, hhi⟩
  · show -3 ≤ q.1
    linarith [ht.1]
  rcases le_or_gt q.1 1 with hle | hgt
  · have : (slidRay L m q).1 - L q.2 = q.1 • (⟨-m, 1⟩ : ℂ) := Complex.ext
      (by simp [slidRay, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - q.1 by linarith)]; ring)
      (by simp [slidRay])
    have hn : 0 < ‖A ⟨-m, 1⟩‖ := inv_pos.1 h0
    rw [this, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (h0.trans_le ht.1)]
    exact (inv_mul_cancel₀ hn.ne').ge.trans (mul_le_mul_of_nonneg_right ht.1 hn.le)
  · by_contra hlt
    have := (he.core_small _ (not_le.1 hlt).le).2
    rw [show ((slidRay L m q).1 - L q.2).im = q.1 by simp [slidRay],
      abs_of_pos (zero_lt_one.trans hgt)] at this
    linarith

/-- Along a ray `re` falls strictly. -/
theorem re_slidRay_lt {t t' x : ℝ} (htt : t < t') :
    (slidRay L m (t', x)).1.re < (slidRay L m (t, x)).1.re := by
  simp only [slidRay]
  have h := smoothTransition.monotone (show (2 : ℝ) - t' ≤ 2 - t by linarith)
  nlinarith [(he.slopes m hm).1, mul_le_mul_of_nonneg_left h (he.profile_mem x).1.1]

/-- In the strip beyond the top arc the sheet is that arc. -/
theorem sheet_slidRay_iff {q : ℝ × ℝ} (hq : q ∈ slidStrip A m)
    (ha : a (slidRay L m q).1.re ≤ q.2) :
    φ (f (slidRay L m q)) = 1 ↔ q.2 = a (slidRay L m q).1.re := by
  obtain ⟨hbox, -, hlo, hhi⟩ := he.slidRay_mem hm hq
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  rw [he.sheet_iff _ hbox hq.2.1]
  exact he.top_iff q.2 hq.2 _ (by linarith) (by linarith) ha

/-- Where the ray leaves the core it is beyond the top arc. -/
theorem lt_of_eq_norm_inv {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    a (slidRay L m (‖A ⟨-m, 1⟩‖⁻¹, x)).1.re < x := by
  obtain ⟨h0, h1, h2⟩ := (he.norm_ray_mem (m := m))
  refine (he.clear x hx _ (abs_le.2 ?_)).2
  simp only [slidRay,
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - ‖A ⟨-m, 1⟩‖⁻¹ by linarith)]
  constructor <;> nlinarith [(he.slopes m hm).1]

omit hm in
/-- The top arc never comes above the top level. -/
theorem top_arc_le (y : ℝ) : a y ≤ top := by
  rcases le_or_gt y 1 with h | h
  · rw [he.top_left y h]
  · rw [← he.top_left 1 le_rfl]
    exact he.antitone_top h.le

/-- The part of a strip beyond the top arc is connected and holds the segment at the core. -/
theorem isPreconnected_above :
    IsPreconnected {q ∈ slidStrip A m | a (slidRay L m q).1.re < q.2} := by
  set t₁ := ‖A ⟨-m, 1⟩‖⁻¹
  set U := {q ∈ slidStrip A m | a (slidRay L m q).1.re < q.2}
  have ht₁ : t₁ ≤ 3 := by linarith [((he.norm_ray_mem (m := m))).2.1]
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, (t₁, x) ∈ U := fun x hx =>
    ⟨⟨⟨le_rfl, ht₁⟩, hx⟩, he.lt_of_eq_norm_inv hm hx⟩
  refine isPreconnected_of_forall (t₁, (1 : ℝ)) fun q hq => ⟨{t₁} ×ˢ Icc (0 : ℝ) 1 ∪
    Icc t₁ q.1 ×ˢ {q.2}, union_subset ?_ ?_, .inl ⟨rfl, right_mem_Icc.2 zero_le_one⟩,
    .inr ⟨right_mem_Icc.2 hq.1.1.1, rfl⟩, ?_⟩
  · rintro ⟨t, x⟩ ⟨rfl, hx⟩
    exact hmem x hx
  · rintro ⟨t, x⟩ ⟨ht, rfl⟩
    refine ⟨⟨⟨ht.1, ht.2.trans hq.1.1.2⟩, hq.1.2⟩, lt_of_le_of_lt (he.antitone_top ?_) hq.2⟩
    rcases ht.2.eq_or_lt with h | h
    · rw [show t = q.1 from h]
    · exact (he.re_slidRay_lt hm h).le
  · exact IsPreconnected.union (t₁, q.2) ⟨rfl, hq.1.2⟩ ⟨left_mem_Icc.2 hq.1.1.1, rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton)

/-- The part of a strip below the top arc is connected. -/
theorem isPreconnected_below :
    IsPreconnected {q ∈ slidStrip A m | q.2 < a (slidRay L m q).1.re} := by
  have ht₁ : ‖A ⟨-m, 1⟩‖⁻¹ ≤ 3 := by linarith [((he.norm_ray_mem (m := m))).2.1]
  obtain ⟨hm0, -⟩ := he.slopes m hm
  have hend : ∀ x, a (slidRay L m (3, x)).1.re = top := fun x => he.top_left _ (by
    simp only [slidRay, smoothTransition.zero_of_nonpos (show (2 : ℝ) - 3 ≤ 0 by norm_num)]
    linarith)
  have htop := (he.top_mem.2 top he.top_mem.1).1
  refine isPreconnected_of_forall (3, 0) fun q hq => ⟨{(3 : ℝ)} ×ˢ Icc 0 q.2 ∪
    Icc q.1 3 ×ˢ {q.2}, union_subset ?_ ?_, .inl ⟨rfl, left_mem_Icc.2 hq.1.2.1⟩,
    .inr ⟨left_mem_Icc.2 hq.1.1.2, rfl⟩, ?_⟩
  · rintro ⟨t, x⟩ ⟨rfl, hx⟩
    exact ⟨⟨⟨ht₁, le_rfl⟩, hx.1, hx.2.trans hq.1.2.2⟩, by
      show x < _
      rw [hend]
      linarith [hx.2, hq.2, he.top_arc_le (slidRay L m q).1.re]⟩
  · rintro ⟨t, x⟩ ⟨ht, rfl⟩
    refine ⟨⟨⟨hq.1.1.1.trans ht.1, ht.2⟩, hq.1.2⟩, hq.2.trans_le (he.antitone_top ?_)⟩
    rcases ht.1.eq_or_lt with h | h
    · rw [show t = q.1 from h.symm]
    · exact (he.re_slidRay_lt hm h).le
  · exact IsPreconnected.union (3, q.2) ⟨rfl, right_mem_Icc.2 hq.1.2.1⟩
      ⟨right_mem_Icc.2 hq.1.1.2, rfl⟩
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton)

/-- The copy of the top arc runs through all values of `re` from `-3 m` to `r`. -/
theorem exists_mem_topArc {y : ℝ} (hy : y ∈ Icc (-3 * m) r) :
    ∃ q ∈ slidStrip A m, (slidRay L m q).1.re = y ∧ q.2 = a y := by
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  obtain ⟨-, har, -⟩ := he.top_edge
  have hmem : ∀ u ≤ r, a u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨har ▸ he.antitone_top hu, by linarith [he.top_arc_le u, (he.top_mem.2 top he.top_mem.1).2.2]⟩
  -- the top arc stays left of the translated finger
  have hclear : ∀ u ∈ Icc (-3 * m) y, u - L (a u) ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun u hu h =>
    (he.clear (a u) (hmem u (hu.2.trans hy.2)) u (abs_le.2 h)).2.false
  have hleft : y - L (a y) < -(1 / 2) := by
    by_contra hle
    have hlow : -3 * m - L (a (-3 * m)) ≤ -(1 / 2) := by
      by_contra hgt
      exact hclear _ (left_mem_Icc.2 hy.1)
        ⟨(not_le.1 hgt).le, by linarith [(he.profile_mem (a (-3 * m))).1.1, (he.slopes m hm).1]⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hy.1
      (continuous_id.sub (he.contDiff_profile.continuous.comp he.contDiff_top.continuous)
        |>.continuousOn (s := Icc (-3 * m) y)) ⟨hlow, not_lt.1 hle⟩
    simp only [Pi.sub_apply, id, Function.comp] at hu'
    exact hclear u hu ⟨hu'.ge, by linarith⟩
  obtain ⟨h0, h1, h2⟩ := (he.norm_ray_mem (m := m))
  set φr : ℝ → ℝ := fun t => (slidRay L m (t, a y)).1.re
  have hc : Continuous φr := Complex.continuous_re.comp (continuous_fst.comp
    ((continuous_slidRay he.contDiff_profile.continuous m).comp (by fun_prop)))
  have hlo : φr 3 ≤ y := by
    simp only [φr, slidRay, smoothTransition.zero_of_nonpos (show (2 : ℝ) - 3 ≤ 0 by norm_num)]
    linarith [hy.1]
  have hhi : y ≤ φr ‖A ⟨-m, 1⟩‖⁻¹ := by
    simp only [φr, slidRay,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - ‖A ⟨-m, 1⟩‖⁻¹ by linarith)]
    nlinarith
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (show ‖A ⟨-m, 1⟩‖⁻¹ ≤ 3 by linarith)
    hc.continuousOn ⟨hlo, hhi⟩
  exact ⟨(t, a y), ⟨ht, hmem y hy.2⟩, hty, rfl⟩

omit hm in
/-- A copy of the top arc ends at `re = r`. -/
theorem le_of_mem_topArc {q : ℝ × ℝ} (hq : q ∈ slidStrip A m)
    (ha : q.2 = a (slidRay L m q).1.re) : (slidRay L m q).1.re ≤ r :=
  not_lt.1 fun h => by linarith [he.top_edge.2.2 _ h, hq.2.1]

/-- The copy of the top arc is connected. -/
theorem isPreconnected_topArc :
    IsPreconnected {q ∈ slidStrip A m | q.2 = a (slidRay L m q).1.re} := by
  set T := {q ∈ slidStrip A m | q.2 = a (slidRay L m q).1.re}
  have hre : Continuous fun q : ℝ × ℝ => (slidRay L m q).1.re :=
    Complex.continuous_re.comp
      (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m))
  have hT : IsCompact T := (isCompact_slidStrip A m).inter_right
    (isClosed_eq continuous_snd (he.contDiff_top.continuous.comp hre))
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let u : T → Icc (-3 * m) r := fun q => ⟨(slidRay L m q.1).1.re,
    (he.slidRay_mem hm q.2.1).2.2.1, he.le_of_mem_topArc q.2.1 q.2.2⟩
  have hu : Bijective u := by
    constructor
    · rintro ⟨⟨t, x⟩, hq⟩ ⟨⟨t', x'⟩, hq'⟩ h
      have h' : (slidRay L m (t, x)).1.re = (slidRay L m (t', x')).1.re := congrArg Subtype.val h
      obtain rfl : x = x' := by rw [show x = _ from hq.2, show x' = _ from hq'.2, h']
      rcases lt_trichotomy t t' with ht | rfl | ht
      · exact absurd h' (he.re_slidRay_lt hm ht).ne'
      · rfl
      · exact absurd h' (he.re_slidRay_lt hm ht).ne
    · rintro ⟨y, hy⟩
      obtain ⟨q, hq, hqy, hqa⟩ := he.exists_mem_topArc hm hy
      exact ⟨⟨q, hq, hqy.symm ▸ hqa⟩, Subtype.ext hqy⟩
  let E : T ≃ₜ Icc (-3 * m) r := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u hu)
    ((hre.comp continuous_subtype_val).subtype_mk _)
  rw [isPreconnected_iff_preconnectedSpace]
  have : PreconnectedSpace (Icc (-3 * m) r) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  exact E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous

/-- Near the copy of the top arc the sheet is that copy. -/
theorem eventually_mem_topArc {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ slidStrip A m)
    (ha₀ : q₀.2 = a (slidRay L m q₀).1.re) :
    ∀ᶠ q in 𝓝 q₀, q ∈ slidStrip A m → φ (f (slidRay L m q)) = 1 →
      q.2 = a (slidRay L m q).1.re := by
  obtain ⟨hbox, -, hlo, hhi⟩ := he.slidRay_mem hm hq₀
  obtain ⟨hm0, hmΛ⟩ := he.slopes m hm
  set y₀ := (slidRay L m q₀).1.re
  set x₀ := q₀.2
  have hy₀r : y₀ ≤ r := he.le_of_mem_topArc hq₀ ha₀
  have htop : top < 1 := by linarith [(he.top_mem.2 top he.top_mem.1).2.2]
  have hL : Continuous fun u => u - L (a u) :=
    continuous_id.sub (he.contDiff_profile.continuous.comp he.contDiff_top.continuous)
  -- the arc is a zero of `g` near `y₀`, from the left at least
  have hzero : ∀ᶠ u in 𝓝 y₀, 0 ≤ a u → g (a u, u) = 0 := by
    filter_upwards [(hL.tendsto y₀).eventually (eventually_lt_nhds (b := 1 / 2)
      (show y₀ - L (a y₀) < 1 / 2 by rw [← ha₀]; linarith)),
      Ioi_mem_nhds (show -Λ < y₀ by linarith)] with u hu hu' hau
    exact (he.top_iff _ ⟨hau, (he.top_arc_le u).trans htop.le⟩ u (le_of_lt hu') (by linarith)
      le_rfl).2 rfl
  set G := fderiv ℝ g (x₀, y₀)
  have hG : HasStrictFDerivAt g G (x₀, y₀) :=
    he.contDiff_sheet.contDiffAt.hasStrictFDerivAt (by simp)
  have hg0 : g (x₀, y₀) = 0 := ha₀ ▸ hzero.self_of_nhds (ha₀ ▸ hq₀.2.1)
  have hGne : G ≠ 0 := he.regular x₀ hq₀.2 y₀ ⟨by linarith, abs_le.1 hbox.1 |>.2⟩ hg0
  -- the sheet is not tangent to the lines of constant `y`
  have hGx : G (1, 0) ≠ 0 := fun hx => by
    have hder : HasDerivWithinAt (fun u => g (a u, u)) (G (deriv a y₀, 1)) (Iic y₀) y₀ := by
      refine HasFDerivAt.comp_hasDerivWithinAt (f := fun u => (a u, u)) y₀
        (ha₀ ▸ hG.hasFDerivAt : HasFDerivAt g G (a y₀, y₀)) ?_
      exact ((he.contDiff_top.differentiable (by simp) y₀).hasDerivAt.prodMk
        (hasDerivAt_id' y₀)).hasDerivWithinAt
    have hev : (fun u => g (a u, u)) =ᶠ[𝓝[Iic y₀] y₀] fun _ => (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hzero, self_mem_nhdsWithin] with u hu hu'
      exact hu (he.top_edge.2.1 ▸ he.antitone_top (le_trans hu' hy₀r))
    have hGy : G (deriv a y₀, 1) = 0 := (uniqueDiffWithinAt_Iic y₀).eq_deriv _ hder
      ((hasDerivWithinAt_const y₀ (Iic y₀) (0 : ℝ)).congr_of_eventuallyEq hev
        (by rw [← ha₀]; exact hg0))
    refine hGne (ContinuousLinearMap.ext fun w => ?_)
    rw [show w = (w.1 - w.2 * deriv a y₀) • ((1, 0) : ℝ × ℝ) + w.2 • (deriv a y₀, (1 : ℝ)) from
      Prod.ext (by simp) (by simp), map_add, map_smul, map_smul, hx, hGy]
    simp
  set E : ℝ × ℝ →L[ℝ] ℝ × ℝ := G.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hEinj : Injective E := (injective_iff_map_eq_zero E).2 fun w hw => by
    obtain ⟨h1, h2⟩ : G w = 0 ∧ w.2 = 0 := ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
    rw [show w = w.1 • ((1, 0) : ℝ × ℝ) from Prod.ext (by simp) (by simp [h2]), map_smul,
      smul_eq_mul, mul_eq_zero] at h1
    exact Prod.ext (h1.resolve_right hGx) h2
  set E' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo E.toLinearMap hEinj).toContinuousLinearEquiv
  have hE' : HasStrictFDerivAt (fun w : ℝ × ℝ => (g w, w.2)) (E' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (x₀, y₀) :=
    (hG.prodMk hasStrictFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  set φe := hE'.toOpenPartialHomeomorph (fun w : ℝ × ℝ => (g w, w.2))
  have hsrc := φe.open_source.mem_nhds hE'.mem_toOpenPartialHomeomorph_source
  have hre : Continuous fun q : ℝ × ℝ => (slidRay L m q).1.re :=
    Complex.continuous_re.comp
      (continuous_fst.comp (continuous_slidRay he.contDiff_profile.continuous m))
  have h1 : Tendsto (fun q : ℝ × ℝ => (q.2, (slidRay L m q).1.re)) (𝓝 q₀) (𝓝 (x₀, y₀)) :=
    (continuous_snd.prodMk hre).tendsto q₀
  have h2 : Tendsto (fun q : ℝ × ℝ => (a (slidRay L m q).1.re, (slidRay L m q).1.re)) (𝓝 q₀)
      (𝓝 (x₀, y₀)) := by
    have := ((he.contDiff_top.continuous.comp hre).prodMk hre).tendsto q₀
    simp only [Function.comp] at this
    rwa [show (a (slidRay L m q₀).1.re) = x₀ from ha₀.symm] at this
  filter_upwards [h1 hsrc, h2 hsrc, (hre.tendsto q₀).eventually hzero] with q hq1 hq2 hq0 hq hφ
  by_cases hle : a (slidRay L m q).1.re ≤ q.2
  · exact (he.sheet_slidRay_iff hm hq hle).1 hφ
  have hgq : g (q.2, (slidRay L m q).1.re) = 0 :=
    (he.sheet_iff _ (he.slidRay_mem hm hq).1 hq.2.1).1 hφ
  exact congrArg Prod.fst (φe.injOn hq1 hq2 (show ((g _, _) : ℝ × ℝ) = (g _, _) from
    Prod.ext (hgq.trans (hq0 (hq.2.1.trans (not_le.1 hle).le)).symm) rfl))

end Frame.IsSlideChart

end Canon.Sutured

end
