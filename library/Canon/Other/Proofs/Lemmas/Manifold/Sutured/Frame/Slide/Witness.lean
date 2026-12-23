import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Good
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Sides

/-!
# Witnesses on the slid rays

In a slide chart the sheet and the sutures do not depend on `t`, and a slid ray is a graph over the
part of the plane `t = 0` below the top arc. The arcs that a planar witness crosses come to the
edge, so the swap after the slide keeps their copies, and the copy of the witness on a ray, with
the segment to `t = 5/2`, is a witness after the slide. Conversely a witness in a strip below the
copy of the top arc, put on the plane right of `y = 1`, is a planar one.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.hasWitness_of_planar`
* `Canon.Sutured.Frame.Slides.IsSlid.hasPlanarWitness_of_strip`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- A frequency among the values of an injective map on a compact set is one among the points. -/
private theorem frequently_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    (hinj : InjOn f K) {q : X} (hq : q ∈ K) {p : Y → Prop}
    (h : ∃ᶠ w in 𝓝 (f q), w ∈ f '' K ∧ p w) : ∃ᶠ q' in 𝓝[K] q, p (f q') := by
  intro hev
  obtain ⟨U, hU, hqU, hUK⟩ := mem_nhdsWithin.1 hev
  have hcl : IsClosed (f '' (K \ U)) :=
    ((hK.diff hU).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine h ?_
  filter_upwards [hcl.isOpen_compl.mem_nhds (show f q ∉ f '' (K \ U) from
    fun ⟨y, ⟨hy, hyU⟩, he⟩ => hyU (hinj hy hq he ▸ hqU))] with w hw
  rintro ⟨⟨y, hy, rfl⟩, hp⟩
  exact hUK ⟨not_not.1 fun hyU => hw ⟨y, ⟨hy, hyU⟩, rfl⟩, hy⟩ hp

/-- A real function without zeros on the unit interval has one sign. -/
private theorem sign_iff_of_ne_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, g u ≠ 0) (t : ℝ) :
    (0 < t * g 1 ↔ 0 < t * g 0) ∧ (0 ≤ t * g 1 ↔ 0 ≤ t * g 0) := by
  have hpos : 0 < g 0 * g 1 := by
    by_contra! hle
    have h : (0 : ℝ) ∈ g '' Icc 0 1 := by
      rcases mul_nonpos_iff.1 hle with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact intermediate_value_Icc' zero_le_one hg ⟨h2, h1⟩
      · exact intermediate_value_Icc zero_le_one hg ⟨h1, h2⟩
    obtain ⟨u, hu, hu0⟩ := h
    exact h0 u hu hu0
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h2 : 0 < t * g 0 * (t * g 1) := by nlinarith [mul_pos (mul_self_pos.2 ht) hpos]
  refine ⟨⟨fun h => pos_of_mul_pos_left h2 h.le, fun h => pos_of_mul_pos_right h2 h.le⟩,
    fun h => (pos_of_mul_pos_left h2 h).le, fun h => (pos_of_mul_pos_right h2 h).le⟩

/-- The part of a compact set over a preconnected set is preconnected, for an injective map. -/
private theorem isPreconnected_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (hinj : InjOn f K) {A : Set Y} (hA : IsPreconnected A)
    (hAK : A ⊆ f '' K) : IsPreconnected (K ∩ f ⁻¹' A) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [← Subtype.image_preimage_coe]
  exact ((hA.preimage_of_isClosedMap hinj.injective hf.domRestrict.isClosedMap
    (by rwa [range_domRestrict]))).image _ continuous_subtype_val.continuousOn

namespace Frame.Slides

variable {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P} {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ} {φ' : N → ℂ} {b : S.Index} {m : ℝ} {q : ℝ × ℝ}

/-- The point of the plane `t = 0` below a point of a ray. -/
private def shadow (S : F.Slides φ) (b : S.Index) (m : ℝ) (q : ℝ × ℝ) : N :=
  S.chart b (((slidRay (S.shift b) m q).1.re : ℂ), q.2)

private theorem shadow_mem_box (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    (((slidRay (S.shift b) m q).1.re : ℂ), q.2) ∈ slideBox (S.len b) := by
  obtain ⟨⟨hre, -, hx⟩, -⟩ := (S.isSlideChart b).slidRay_mem hm hq
  exact ⟨by simpa using hre, by simp, hx⟩

private theorem continuous_re_slidRay (S : F.Slides φ) (b : S.Index) (m : ℝ) :
    Continuous fun q => (slidRay (S.shift b) m q).1.re :=
  Complex.continuous_re.comp
    (continuous_fst.comp (continuous_slidRay (S.isSlideChart b).contDiff_profile.continuous m))

private theorem continuousOn_shadow (hm : m ∈ S.slopes b) :
    ContinuousOn (S.shadow b m) (slidStrip (S.shape b) m) :=
  (S.chart b).continuousOn.comp
    ((Complex.continuous_ofReal.comp (S.continuous_re_slidRay b m)).prodMk
      continuous_snd).continuousOn
    fun _ hq => (S.isSlideChart b).box_subset (shadow_mem_box hm hq)

private theorem injOn_shadow (hm : m ∈ S.slopes b) :
    InjOn (S.shadow b m) (slidStrip (S.shape b) m) := by
  intro p hp q hq he
  have he' := (S.chart b).injOn ((S.isSlideChart b).box_subset (shadow_mem_box hm hp))
    ((S.isSlideChart b).box_subset (shadow_mem_box hm hq)) he
  obtain ⟨hre, hx⟩ := Prod.ext_iff.1 he'
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  obtain rfl : x = x' := hx
  have hre' : (slidRay (S.shift b) m (t, x)).1.re = (slidRay (S.shift b) m (t', x)).1.re :=
    Complex.ofReal_inj.1 hre
  rcases lt_trichotomy t t' with h | rfl | h
  · exact absurd hre' ((S.isSlideChart b).re_slidRay_lt hm h).ne'
  · rfl
  · exact absurd hre' ((S.isSlideChart b).re_slidRay_lt hm h).ne

/-- The sheet does not depend on `t`. -/
private theorem eq_one_iff_shadow (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    φ (S.point b m q) = 1 ↔ φ (S.shadow b m q) = 1 := by
  have he := S.isSlideChart b
  refine (he.sheet_iff _ (he.slidRay_mem hm hq).1 hq.2.1).trans
    (Iff.symm ((he.sheet_iff _ (shadow_mem_box hm hq) hq.2.1).trans ?_))
  simp [slidRay]

private theorem height_shadow (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    (P.height (S.shadow b m q) = 0 ↔ q.2 = 0) ∧ (0 < P.height (S.shadow b m q) ↔ 0 < q.2) :=
  have hsrc := (S.isSlideChart b).box_subset (shadow_mem_box hm hq)
  ⟨(S.isSlideChart b).isLevelChart.eq_zero_iff _ hsrc,
    (S.isSlideChart b).isLevelChart.pos_iff _ hsrc⟩

/-- The copy of the planar region on a ray. -/
private theorem exists_shadow_eq (hm : m ∈ S.slopes b) {y x : ℝ}
    (hy : y ∈ Icc (-3 * m) (S.reach b)) (hx : x ∈ Icc 0 (S.arc b y)) :
    ∃ q ∈ slidStrip (S.shape b) m, (slidRay (S.shift b) m q).1.re = y ∧ q.2 = x := by
  have he := S.isSlideChart b
  obtain ⟨hm0, -⟩ := he.slopes m hm
  obtain ⟨h0, h1, h2⟩ := he.norm_ray_mem (m := m)
  have hx1 : x ∈ Icc (0 : ℝ) 1 :=
    ⟨hx.1, by linarith [hx.2, he.top_arc_le y, (S.top_mem_Ioo b).2]⟩
  obtain ⟨hL0, -⟩ := (he.profile_mem x).1
  have hclear : ∀ u ≤ y, u - S.shift b x ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun u hu h =>
    ((hx.2.trans (he.antitone_top hu))).not_gt (he.clear x hx1 u (abs_le.2 h)).2
  have hleft : y ≤ S.shift b x - 1 / 2 := by
    by_contra! hle
    rcases le_or_gt y (S.shift b x + 1 / 2) with h | h
    · exact hclear y le_rfl ⟨by linarith, by linarith⟩
    · exact hclear (S.shift b x) (by linarith) ⟨by linarith, by linarith⟩
  set f : ℝ → ℝ := fun t => (slidRay (S.shift b) m (t, x)).1.re
  have hf : Continuous f := (S.continuous_re_slidRay b m).comp (by fun_prop)
  have hlo : f 3 ≤ y := by
    simp only [f, slidRay, smoothTransition.zero_of_nonpos (show (2 : ℝ) - 3 ≤ 0 by norm_num)]
    linarith [hy.1]
  have hhi : y ≤ f ‖S.shape b ⟨-m, 1⟩‖⁻¹ := by
    simp only [f, slidRay,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - ‖S.shape b ⟨-m, 1⟩‖⁻¹ by linarith)]
    linarith
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' (show ‖S.shape b ⟨-m, 1⟩‖⁻¹ ≤ 3 by linarith)
    hf.continuousOn ⟨hlo, hhi⟩
  exact ⟨(t, x), ⟨ht, hx1⟩, hty, rfl⟩

/-- The way of a point of the box to the plane `t = 0`, right of `y = lo`. -/
private def toPlane (lo u : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (((p.1.re + u * (max p.1.re lo - p.1.re) : ℝ) : ℂ) + (((1 - u) * p.1.im : ℝ) : ℂ) * Complex.I,
    p.2)

private theorem toPlane_zero (lo : ℝ) (p : ℂ × ℝ) : toPlane lo 0 p = p := by
  simp [toPlane, Complex.re_add_im]

private theorem toPlane_one (lo : ℝ) (p : ℂ × ℝ) :
    toPlane lo 1 p = (((max p.1.re lo : ℝ) : ℂ), p.2) := by
  simp [toPlane]

private theorem continuous_toPlane (lo : ℝ) :
    Continuous fun z : (ℂ × ℝ) × ℝ => toPlane lo z.2 z.1 := by
  unfold toPlane
  fun_prop

/-- The way stays in the box, and moves along `y` only left of `y = 1`. -/
private theorem toPlane_mem {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) {lo : ℝ}
    (hlo : lo ∈ Icc (-S.len b) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    toPlane lo u p ∈ slideBox (S.len b) ∧
      ((toPlane lo u p).1.re = p.1.re ∨ ((toPlane lo u p).1.re ≤ 1 ∧ p.1.re ≤ 1)) := by
  have hre : (toPlane lo u p).1.re = p.1.re + u * (max p.1.re lo - p.1.re) := by simp [toPlane]
  have hΛ : 1 ≤ S.len b := (S.isSlideChart b).toIsSlideBox.one_le
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨⟨?_, ?_, h3⟩, ?_⟩
  · rw [hre, abs_le]
    have hd := sub_nonneg.2 (le_max_left p.1.re lo)
    have hm : max p.1.re lo ≤ S.len b := max_le (abs_le.1 h1).2 (hlo.2.trans hΛ)
    constructor <;> nlinarith [(abs_le.1 h1).1, hu.1, hu.2, mul_nonneg hu.1 hd]
  · simpa [toPlane, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)] using
      (mul_le_of_le_one_left (abs_nonneg p.1.im) (by linarith [hu.1] : 1 - u ≤ 1)).trans h2
  · rcases le_total lo p.1.re with h | h
    · exact .inl (by rw [hre, max_eq_left h]; ring)
    · refine .inr ⟨?_, h.trans hlo.2⟩
      rw [hre, max_eq_right h]
      nlinarith [hu.1, hu.2, hlo.2]

/-- On the way the sheet is seen always or never. -/
private theorem eq_one_iff_toPlane {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) (h0 : 0 ≤ p.2)
    {lo : ℝ} (hlo : lo ∈ Icc (-S.len b) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    φ (S.chart b (toPlane lo u p)) = 1 ↔ φ (S.chart b p) = 1 := by
  have he := S.isSlideChart b
  obtain ⟨hbox, hre⟩ := toPlane_mem hp hlo hu
  rw [he.sheet_iff _ hbox h0, he.sheet_iff _ hp h0]
  show S.sheet b (p.2, (toPlane lo u p).1.re) = 0 ↔ _
  rcases hre with h | ⟨h1, h2⟩
  · rw [h]
  · have hx : p.2 ∈ Icc (0 : ℝ) 1 := ⟨h0, (abs_le.1 hp.2.2).2⟩
    rw [he.levels _ hx _ ⟨(abs_le.1 hbox.1).1, h1⟩, he.levels _ hx _ ⟨(abs_le.1 hp.1).1, h2⟩]

/-- On the edge the sign is zero on the whole way or has one sign. -/
private theorem mul_sign_nonpos_iff {p : ℂ × ℝ} (hp : p ∈ slideBox (S.len b)) (h0 : p.2 = 0)
    {lo : ℝ} (hlo : lo ∈ Icc (-S.len b) 1) (τ : ℝ) :
    τ * P.sign (S.chart b (toPlane lo 1 p)) ≤ 0 ↔ τ * P.sign (S.chart b p) ≤ 0 := by
  have he := S.isSlideChart b
  have hC : ∀ u ∈ Icc (0 : ℝ) 1,
      P.sign (S.chart b (toPlane lo u p)) = 0 ↔ p.1.re ∈ S.cuts b := fun u hu => by
    obtain ⟨hbox, hre⟩ := toPlane_mem hp hlo hu
    refine (he.suture_iff _ hbox h0).trans ?_
    rcases hre with h | ⟨h1, h2⟩
    · rw [h]
    · exact iff_of_false (fun h => (he.sutures_between _ h).1.not_ge h1)
        fun h => (he.sutures_between _ h).1.not_ge h2
  by_cases hp0 : p.1.re ∈ S.cuts b
  · have h1 := (hC 1 (right_mem_Icc.2 zero_le_one)).2 hp0
    have h := (hC 0 (left_mem_Icc.2 zero_le_one)).2 hp0
    rw [toPlane_zero] at h
    rw [h1, h]
  · have h := sign_iff_of_ne_zero (g := fun u => P.sign (S.chart b (toPlane lo u p)))
      (P.continuous_sign.comp_continuousOn ((S.chart b).continuousOn.comp
        ((continuous_toPlane lo).comp (by fun_prop : Continuous fun u : ℝ => (p, u))).continuousOn
        fun u hu => he.box_subset (toPlane_mem hp hlo hu).1))
      (fun u hu h => hp0 ((hC u hu).1 h)) τ
    simp only [toPlane_zero] at h
    exact not_lt.symm.trans (Iff.trans (not_congr h.1) not_lt)

/-- Near the sheet the imaginary part has on the whole way one sign. -/
private theorem eventually_im_iff_toPlane (hφ : P.IsSheet φ) {p : ℂ × ℝ}
    (hp : p ∈ slideBox (S.len b)) (h0 : 0 ≤ p.2) {lo : ℝ} (hlo : lo ∈ Icc (-S.len b) 1)
    (h1 : φ (S.chart b p) = 1) :
    ∀ᶠ p' in 𝓝 p, p' ∈ slideBox (S.len b) → 0 ≤ p'.2 → ∀ t : ℝ,
      (0 < t * (φ (S.chart b (toPlane lo 1 p'))).im ↔ 0 < t * (φ (S.chart b p')).im) ∧
      (0 ≤ t * (φ (S.chart b (toPlane lo 1 p'))).im ↔ 0 ≤ t * (φ (S.chart b p')).im) := by
  have he := S.isSlideChart b
  have hev : ∀ᶠ p' in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1, 0 < (φ (S.chart b (toPlane lo u p'))).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun p' u => 0 < (φ (S.chart b (toPlane lo u p'))).re) fun u hu => ?_
    refine (Complex.continuous_re.continuousAt.comp (hφ.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun z : (ℂ × ℝ) × ℝ => toPlane lo z.2 z.1)
        ((S.chart b).continuousAt (he.box_subset (toPlane_mem hp hlo hu).1))
        (continuous_toPlane lo).continuousAt))).eventually_const_lt ?_
    simp [(eq_one_iff_toPlane hp h0 hlo hu).2 h1]
  filter_upwards [hev] with p' hre hp' h0' t
  by_cases hp1 : φ (S.chart b p') = 1
  · simp [hp1, (eq_one_iff_toPlane hp' h0' hlo (right_mem_Icc.2 zero_le_one)).2 hp1]
  have h := sign_iff_of_ne_zero (g := fun u => (φ (S.chart b (toPlane lo u p'))).im)
    (Complex.continuous_im.comp_continuousOn (hφ.contMDiff.continuous.comp_continuousOn
      ((S.chart b).continuousOn.comp
        ((continuous_toPlane lo).comp (by fun_prop : Continuous fun u : ℝ => (p', u))).continuousOn
        fun u hu => he.box_subset (toPlane_mem hp' hlo hu).1)))
    (fun u hu hi => hp1 ((eq_one_iff_toPlane hp' h0' hlo hu).1 (hφ.eq_one_of_im_eq_zero
      ((he.nonneg_iff (toPlane_mem hp' hlo hu).1).2 h0') hi (hre u hu).le))) t
  simpa only [toPlane_zero] using h

private theorem shadow_eq_toPlane (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m) :
    S.shadow b m q = S.chart b (toPlane (-S.len b) 1 (slidRay (S.shift b) m q)) := by
  rw [toPlane_one, max_eq_left (abs_le.1 ((S.isSlideChart b).slidRay_mem hm hq).1.1).1]
  rfl

/-- Where the shadow sees a suture or a sign, so does the point. -/
private theorem mul_sign_nonpos (hm : m ∈ S.slopes b) (hq : q ∈ slidStrip (S.shape b) m)
    (h0 : q.2 = 0) {τ : ℝ} (h : τ * P.sign (S.shadow b m q) ≤ 0) :
    τ * P.sign (S.point b m q) ≤ 0 :=
  (mul_sign_nonpos_iff ((S.isSlideChart b).slidRay_mem hm hq).1 h0
    (left_mem_Icc.2 (by linarith [(S.isSlideChart b).toIsSlideBox.one_le])) τ).1
      (shadow_eq_toPlane hm hq ▸ h)

/-- Near the sheet the imaginary part of the sheet has at a point the sign that it has below. -/
private theorem eventually_im_sign (hφ : P.IsSheet φ) (hm : m ∈ S.slopes b)
    (hq : q ∈ slidStrip (S.shape b) m) (h1 : φ (S.shadow b m q) = 1) :
    ∀ᶠ q' in 𝓝 q, q' ∈ slidStrip (S.shape b) m → ∀ s : ℝ,
      (0 < s * (φ (S.shadow b m q')).im → 0 < s * (φ (S.point b m q')).im) ∧
      (0 ≤ s * (φ (S.shadow b m q')).im → 0 ≤ s * (φ (S.point b m q')).im) := by
  have he := S.isSlideChart b
  filter_upwards [(continuous_slidRay he.contDiff_profile.continuous m).continuousAt.eventually
    (eventually_im_iff_toPlane hφ (he.slidRay_mem hm hq).1 hq.2.1
      (left_mem_Icc.2 (by linarith [he.toIsSlideBox.one_le])) ((S.eq_one_iff_shadow hm hq).2 h1))]
    with q' hev hq' s
  obtain ⟨hpos, hnn⟩ := hev (he.slidRay_mem hm hq').1 hq'.2.1 s
  rw [shadow_eq_toPlane hm hq']
  exact ⟨hpos.1, hnn.1⟩

/-- The square of the base lies below the rays. -/
private theorem baseSquare_subset_shadow (hm : m ∈ S.slopes b) :
    S.baseSquare b ⊆ S.shadow b m '' slidStrip (S.shape b) m := by
  rintro _ ⟨w, ⟨-, him, hre, hwx⟩, rfl⟩
  obtain ⟨q, hq, hqy, hqx⟩ := exists_shadow_eq hm
    ⟨by linarith [hre.1, ((S.isSlideChart b).slopes m hm).1], hre.2⟩ hwx
  refine ⟨q, hq, congrArg (S.chart b) (Prod.ext ?_ hqx)⟩
  exact Complex.ext (by simpa using hqy) (by simp [him])

namespace IsSlid

variable (h : S.IsSlid F₂ G σ ψ φ')
include h

/-- After the slide a planar witness lies on every ray. -/
theorem hasWitness_of_planar [T2Space N] [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ)
    (hb : S.HasPlanarWitness b) (hm : m ∈ S.slopes b) :
    S.HasWitness φ' (discSet P F₂.core F₂.disc) (S.screenArc F₂ φ' b m) b m := by
  have he := S.isSlideChart b
  obtain ⟨V, hVQ, hV, hjoin, x, hx, hxlev, hxV⟩ := hb
  set St := slidStrip (S.shape b) m
  set sh := S.shadow b m
  set p := S.point b m
  have hSt : IsCompact St := isCompact_slidStrip _ _
  have hshc : ContinuousOn sh St := continuousOn_shadow hm
  have hinj : InjOn sh St := injOn_shadow hm
  have hpc : ContinuousOn p St := S.continuousOn_point hm
  have hpd : MapsTo p St (discSet P F₂.core F₂.disc) := fun q hq => h.point_mem hm hq
  obtain ⟨hm0, -⟩ := he.slopes m hm
  have hQ : S.baseSquare b ⊆ sh '' St := baseSquare_subset_shadow hm
  have hVsh : V ⊆ sh '' St := hVQ.trans hQ
  -- the swap keeps what the witness meets
  have hkept : ∀ q ∈ St, sh q ∈ V → φ (sh q) = 1 → φ' (p q) = 1 := by
    intro q hq hqV hq1
    set A := connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) (sh q)
    have hAsh : A ⊆ sh '' St :=
      (connectedComponentIn_subset _ _).trans (inter_subset_left.trans hQ)
    have hA' : IsPreconnected (St ∩ sh ⁻¹' A) :=
      isPreconnected_inter_preimage hSt hshc hinj isPreconnected_connectedComponentIn hAsh
    have hA1 : ∀ q' ∈ St ∩ sh ⁻¹' A, φ (p q') = 1 := fun q' hq' =>
      (S.eq_one_iff_shadow hm hq'.1).2 (connectedComponentIn_subset _ _ hq'.2).2
    have hqA : q ∈ St ∩ sh ⁻¹' A := ⟨hq, mem_connectedComponentIn ⟨hVQ hqV, hq1⟩⟩
    have hsub : p '' (St ∩ sh ⁻¹' A) ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} :=
      image_subset_iff.2 fun q' hq' => ⟨hpd hq'.1, hA1 q' hq'⟩
    have hpA := hA'.image p (hpc.mono inter_subset_left)
    obtain ⟨e, heA, hee⟩ := hjoin _ hqV hq1
    obtain ⟨q', hq', rfl⟩ := hAsh heA
    refine h.arcs_kept _ (hpd hq) (hA1 q hqA) ⟨p q', hpA.subset_connectedComponentIn
      (mem_image_of_mem _ hqA) hsub (mem_image_of_mem _ ⟨hq', heA⟩), ?_⟩
    exact (S.height_point_nonneg hm hq').2.2 ((height_shadow hm hq').1.1 hee)
  -- the segment from `t = 5 / 2` to the planar witness
  have htop := S.top_mem_Ioo b
  obtain ⟨q₁, hq₁, hy₁, hx₁⟩ := exists_shadow_eq hm (y := 1) (x := x)
    ⟨by linarith, he.top_edge.1.le⟩ ⟨hx.1, by rw [he.top_left 1 le_rfl]; exact hx.2.le⟩
  have hq₁t : q₁.1 ≤ 5 / 2 := by
    by_contra! hlt
    linarith [(S.re_slidRay_of_two_le hm (show (2 : ℝ) ≤ q₁.1 by linarith) q₁.2).1]
  have hq₁V : sh q₁ ∈ V := by
    rwa [show sh q₁ = S.chart b (1, x) by simp [sh, shadow, hy₁, hx₁]]
  set L := (fun t => (t, x)) '' Icc q₁.1 (5 / 2)
  have hL : L ⊆ St := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨hq₁.1.1.trans ht.1, by linarith [ht.2]⟩, hx.1, by linarith [hx.2, htop.2]⟩
  have hq₁L : q₁ ∈ L := ⟨q₁.1, ⟨le_rfl, hq₁t⟩, Prod.ext rfl hx₁.symm⟩
  have hxl : x ∉ S.levels b := fun hxm => lt_irrefl x (hxlev x hxm hx.2)
  have hback : ∀ q ∈ St, φ' (p q) = 1 → φ' =ᶠ[𝓝 (p q)] φ ∧ φ (sh q) = 1 := fun q hq h1 => by
    have hev := h.eventuallyEq _ ⟨(S.height_point_nonneg hm hq).1, h1⟩ (.inl (hpd hq))
    exact ⟨hev, (S.eq_one_iff_shadow hm hq).1 (hev.self_of_nhds.symm.trans h1)⟩
  have hLoff : ∀ q ∈ L, φ' (p q) ≠ 1 := by
    rintro _ ⟨t, ht, rfl⟩ h1
    obtain ⟨-, h1'⟩ := hback _ (hL ⟨t, ht, rfl⟩) h1
    have hbox := shadow_mem_box hm (hL ⟨t, ht, rfl⟩)
    refine hxl ((he.levels x ⟨hx.1, by linarith [hx.2, htop.2]⟩ _ ⟨?_, ?_⟩).1
      (by simpa using (he.sheet_iff _ hbox hx.1).1 h1'))
    · exact (abs_le.1 (he.slidRay_mem hm (hL ⟨t, ht, rfl⟩)).1.1).1
    · rcases ht.1.eq_or_lt with h' | h'
      · show (slidRay (S.shift b) m (t, x)).1.re ≤ 1
        rw [← h', ← hx₁]
        exact hy₁.le
      · calc (slidRay (S.shift b) m (t, x)).1.re ≤ (slidRay (S.shift b) m (q₁.1, x)).1.re :=
              (he.re_slidRay_lt hm h').le
          _ = 1 := by rw [← hx₁]; exact hy₁
  set W := St ∩ sh ⁻¹' V
  set V' := p '' (W ∪ L)
  have hWL : W ∪ L ⊆ St := union_subset inter_subset_left hL
  have hLpre : IsPreconnected L := isPreconnected_Icc.image _ (by fun_prop)
  have hWc : IsCompact W :=
    hSt.of_isClosed_subset (hshc.preimage_isClosed_of_isClosed hSt.isClosed hV.isCompact.isClosed)
      inter_subset_left
  refine ⟨V', image_subset_iff.2 fun q hq => hpd (hWL hq), ⟨?_, ?_, ?_, ?_⟩, x, hx, hxlev,
    mem_image_of_mem _ (mem_union_right W (mem_image_of_mem _ (right_mem_Icc.2 hq₁t)))⟩
  · exact (hWc.union (isCompact_Icc.image (by fun_prop))).image_of_continuousOn (hpc.mono hWL)
  · exact (IsPreconnected.union q₁ (show q₁ ∈ W from ⟨hq₁, hq₁V⟩) hq₁L
      (isPreconnected_inter_preimage hSt hshc hinj hV.isPreconnected hVsh) hLpre).image p
      (hpc.mono hWL)
  · rintro _ ⟨q, hq, rfl⟩ h1
    obtain ⟨hev, h1'⟩ := hback q (hWL hq) h1
    obtain ⟨hqs, hqV⟩ : q ∈ W := hq.resolve_right fun hqL => hLoff q hqL h1
    obtain ⟨hh, hside⟩ := hV.sides _ hqV h1'
    have hsrc := he.box_subset (he.slidRay_mem hm hqs).1
    refine ⟨(he.isLevelChart.pos_iff _ hsrc).2 ((height_shadow hm hqs).2.1 hh),
      hside.imp ?_ fun hfr s hs => ?_⟩
    · rintro ⟨w, ⟨hwim, hwre, hwx⟩, hweq⟩
      obtain ⟨q', hq', hqy', hqx'⟩ := exists_shadow_eq hm (y := w.1.re) (x := w.2)
        ⟨by linarith [hwre.1], hwre.2⟩
        ⟨hwx ▸ (by rw [← he.top_edge.2.1]; exact he.antitone_top hwre.2), hwx.le⟩
      have hw : w = (((slidRay (S.shift b) m q').1.re : ℂ), q'.2) :=
        Prod.ext (Complex.ext (by simp [hqy']) (by simp [hwim])) hqx'.symm
      obtain rfl := hinj hq' hqs ((congrArg (S.chart b) hw).symm.trans hweq)
      exact h.topArc_mem_screenArc hm hq' (by rw [hqx', hqy', hwx])
    · refine (hpc q hqs).tendsto.frequently
        (p := fun w => w ∈ V' ∧ 0 < s * (φ' w).im) ?_
      have hfr' := frequently_of_injOn hSt hshc hinj hqs
        (p := fun w => w ∈ V ∧ 0 < s * (φ w).im)
        ((hfr s hs).mono fun w hw => ⟨hVsh hw.1, hw⟩)
      refine (hfr'.and_eventually (((eventually_im_sign hφ hm hqs h1').filter_mono
        nhdsWithin_le_nhds).and (((hpc q hqs).tendsto.eventually hev).and
          self_mem_nhdsWithin))).mono ?_
      rintro q' ⟨⟨hw, hpos⟩, hsign, hev', hq'⟩
      exact ⟨mem_image_of_mem _ (mem_union_left L (show q' ∈ W from ⟨hq', hw⟩)),
        hev' ▸ (hsign hq' s).1 hpos⟩
  · -- one part of the witness or the segment
    suffices hseen : ∀ q ∈ W, φ' (p q) ≠ 1 → ∀ τ : ℝ, τ ≠ 0 →
        (∃ u ∈ connectedComponentIn (V' \ φ' ⁻¹' {1}) (p q),
          P.height u = 0 ∧ τ * P.sign u ≤ 0) ∨
        ∃ z ∈ V', φ' z = 1 ∧ ∃ᶠ u in 𝓝 z,
          u ∈ connectedComponentIn (V' \ φ' ⁻¹' {1}) (p q) ∧ 0 ≤ τ * (φ' u).im by
      rintro _ ⟨q, hq | hqL, rfl⟩ h1 τ hτ
      · exact hseen q hq h1 τ hτ
      · rw [connectedComponentIn_eq ((hLpre.image p (hpc.mono hL)).subset_connectedComponentIn
          (mem_image_of_mem _ hqL) (show p '' L ⊆ V' \ φ' ⁻¹' {1} from image_subset_iff.2
            fun r hr => ⟨mem_image_of_mem _ (mem_union_right W hr), hLoff r hr⟩)
          (mem_image_of_mem _ hq₁L))]
        exact hseen q₁ ⟨hq₁, hq₁V⟩ (hLoff q₁ hq₁L) τ hτ
    intro q ⟨hqs, hqV⟩ h1 τ hτ
    have hne : φ (sh q) ≠ 1 := fun h1' => h1 (hkept q hqs hqV h1')
    set C := connectedComponentIn (V \ φ ⁻¹' {1}) (sh q)
    have hCV : C ⊆ V \ φ ⁻¹' {1} := connectedComponentIn_subset _ _
    have hC : ∀ r ∈ St, sh r ∈ C → p r ∈ connectedComponentIn (V' \ φ' ⁻¹' {1}) (p q) :=
      fun r hr hrC => (((isPreconnected_inter_preimage hSt hshc hinj
        isPreconnected_connectedComponentIn fun w hw => hVsh (hCV hw).1).image p
        (hpc.mono inter_subset_left)).subset_connectedComponentIn
        (mem_image_of_mem _ ⟨hqs, mem_connectedComponentIn ⟨hqV, hne⟩⟩)
        (show p '' (St ∩ sh ⁻¹' C) ⊆ V' \ φ' ⁻¹' {1} from image_subset_iff.2 fun r hr =>
          ⟨mem_image_of_mem _ (mem_union_left L (show r ∈ W from ⟨hr.1, (hCV hr.2).1⟩)),
            fun h' => (hCV hr.2).2 (hback r hr.1 h').2⟩)) (mem_image_of_mem _ ⟨hr, hrC⟩)
    rcases hV.seen _ hqV hne τ hτ with ⟨u, hu, huh, hus⟩ | ⟨w, hwV, hw1, hfr⟩
    · obtain ⟨r, hr, rfl⟩ := hVsh (hCV hu).1
      have hr0 := (height_shadow hm hr).1.1 huh
      exact .inl ⟨p r, hC r hr hu, (S.height_point_nonneg hm hr).2.2 hr0,
        mul_sign_nonpos hm hr hr0 hus⟩
    · obtain ⟨r, hr, rfl⟩ := hVsh hwV
      have h1' := hkept r hr hwV hw1
      have hev := h.eventuallyEq _ ⟨(S.height_point_nonneg hm hr).1, h1'⟩ (.inl (hpd hr))
      refine .inr ⟨p r, mem_image_of_mem _ (mem_union_left L (show r ∈ W from ⟨hr, hwV⟩)), h1', ?_⟩
      refine (hpc r hr).tendsto.frequently
        (p := fun u => u ∈ connectedComponentIn (V' \ φ' ⁻¹' {1}) (p q) ∧ 0 ≤ τ * (φ' u).im) ?_
      have hfr' := frequently_of_injOn hSt hshc hinj hr (p := fun u => u ∈ C ∧ 0 ≤ τ * (φ u).im)
        (hfr.mono fun u hu => ⟨hVsh (hCV hu.1).1, hu⟩)
      refine (hfr'.and_eventually (((eventually_im_sign hφ hm hr hw1).filter_mono
        nhdsWithin_le_nhds).and (((hpc r hr).tendsto.eventually hev).and
          self_mem_nhdsWithin))).mono ?_
      rintro r' ⟨⟨huC, hnn⟩, hsign, hev', hr'⟩
      exact ⟨hC r' hr' huC, hev' ▸ (hsign hr' τ).2 hnn⟩

/-- A witness in the strip below the copy of the top arc gives a planar one. -/
theorem hasPlanarWitness_of_strip [T2Space N] [IsManifold (𝓡 3) ∞ N] (hret : S.NoReturn)
    (hφ : P.IsSheet φ)
    (hplanar : ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hm : m ∈ S.slopes b) {V : Set N} (hV : P.IsTwoSided φ' (S.screenArc F₂ φ' b m) V)
    (hVs : V ⊆ S.point b m '' {q ∈ slidStrip (S.shape b) m |
      q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re})
    {x : ℝ} (hx : x ∈ Ico 0 (S.top b)) (hlev : ∀ l ∈ S.levels b, l < S.top b → l < x)
    (hxV : S.point b m (5 / 2, x) ∈ V) : S.HasPlanarWitness b := by
  have he := S.isSlideChart b
  set e := S.chart b
  set St := slidStrip (S.shape b) m
  set sh := S.shadow b m
  have hlo : (1 : ℝ) ∈ Icc (-S.len b) 1 := ⟨by linarith [he.toIsSlideBox.one_le], le_rfl⟩
  have h01 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hsrc : ∀ q ∈ St, slidRay (S.shift b) m q ∈ e.source := fun q hq =>
    he.box_subset (he.slidRay_mem hm hq).1
  set Φ : N → N := fun w => e (toPlane 1 1 (e.symm w))
  have hΦ' : ∀ q ∈ St, Φ (S.point b m q) = e (toPlane 1 1 (slidRay (S.shift b) m q)) :=
    fun q hq => by simp only [Φ, Slides.point, e, (S.chart b).left_inv (hsrc q hq)]
  have hΦ : ∀ q ∈ St, Φ (S.point b m q) =
      e (((max (slidRay (S.shift b) m q).1.re 1 : ℝ) : ℂ), q.2) := fun q hq => by
    rw [hΦ' q hq, toPlane_one]
    rfl
  have hVt : V ⊆ e.target := hVs.trans (image_subset_iff.2 fun q hq => e.map_source (hsrc q hq.1))
  have hΦc : ContinuousOn Φ V := by
    refine e.continuousOn.comp (((continuous_toPlane 1).comp
      (by fun_prop : Continuous fun p : ℂ × ℝ => (p, (1 : ℝ)))).comp_continuousOn
        (e.symm.continuousOn.mono hVt)) fun w hw => ?_
    obtain ⟨q, hq, rfl⟩ := hVs hw
    simp only [Slides.point, e, (S.chart b).left_inv (hsrc q hq.1)]
    exact he.box_subset (toPlane_mem (he.slidRay_mem hm hq.1).1 hlo h01).1
  have hΦ1 : ∀ w ∈ V, φ (Φ w) = 1 ↔ φ w = 1 := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hVs hw
    rw [hΦ' q hq.1]
    exact eq_one_iff_toPlane (he.slidRay_mem hm hq.1).1 hq.1.2.1 hlo h01
  have harc : ∀ q ∈ St, q.2 ≤ S.arc b (slidRay (S.shift b) m q).1.re →
      max (slidRay (S.shift b) m q).1.re 1 ∈ Icc 1 (S.reach b) ∧
        S.arc b (max (slidRay (S.shift b) m q).1.re 1) =
          S.arc b (slidRay (S.shift b) m q).1.re := fun q hq hqa => by
    obtain ⟨hr, -, hneg⟩ := he.top_edge
    refine ⟨⟨le_max_right _ _, max_le (not_lt.1 fun hlt => ?_) hr.le⟩, ?_⟩
    · linarith [hneg _ hlt, hq.2.1]
    · rcases le_total (1 : ℝ) (slidRay (S.shift b) m q).1.re with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, he.top_left _ h, he.top_left 1 le_rfl]
  have hmem : ∀ q ∈ St, ((((max (slidRay (S.shift b) m q).1.re 1 : ℝ) : ℂ), q.2) : ℂ × ℝ) ∈
      slideBox (S.len b) := fun q hq => by
    have h := (toPlane_mem (he.slidRay_mem hm hq).1 hlo h01).1
    rw [toPlane_one] at h
    exact h
  have hQ : ∀ w ∈ V, Φ w ∈ S.baseSquare b := fun w hw => by
    obtain ⟨q, ⟨hq, hqa⟩, rfl⟩ := hVs hw
    obtain ⟨h1, h2⟩ := harc q hq hqa
    rw [hΦ q hq]
    exact mem_image_of_mem _
      ⟨hmem q hq, by simp, by simpa using h1, hq.2.1, by simpa [h2] using hqa⟩
  -- the swap keeps what the witness meets
  have hkept : ∀ w ∈ V, φ w = 1 → φ' w = 1 := fun w hw h1 => by
    obtain ⟨q, ⟨hq, hqa⟩, rfl⟩ := hVs hw
    obtain ⟨hy, -⟩ := harc q hq hqa
    set y := (slidRay (S.shift b) m q).1.re
    have hzQ := hQ _ hw
    have hz1 := (hΦ1 _ hw).2 h1
    set A := connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) (Φ (S.point b m q))
    have hAsh : A ⊆ sh '' St := (connectedComponentIn_subset _ _).trans
      (inter_subset_left.trans (baseSquare_subset_shadow hm))
    have hAp : IsPreconnected (St ∩ sh ⁻¹' A) := isPreconnected_inter_preimage
      (isCompact_slidStrip _ _) (continuousOn_shadow hm) (injOn_shadow hm)
      isPreconnected_connectedComponentIn hAsh
    obtain ⟨q₁, hq₁, hsq₁⟩ := hAsh (mem_connectedComponentIn ⟨hzQ, hz1⟩)
    have hpl := hsq₁.trans (hΦ q hq)
    obtain ⟨hre₁, hx₁⟩ := Prod.ext_iff.1 (e.injOn (he.box_subset (shadow_mem_box hm hq₁))
      (he.box_subset (hmem q hq))
      hpl)
    replace hre₁ : (slidRay (S.shift b) m q₁).1.re = max y 1 := Complex.ofReal_inj.1 hre₁
    replace hx₁ : q₁.2 = q.2 := hx₁
    set L := (fun t => (t, q.2)) '' uIcc q₁.1 q.1
    have hL : L ⊆ St := image_subset_iff.2 fun t ht =>
      ⟨uIcc_subset_Icc hq₁.1 hq.1 ht, hq.2⟩
    have hL1 : ∀ r ∈ L, φ (S.point b m r) = 1 := by
      rintro _ ⟨t, ht, rfl⟩
      rcases lt_or_ge y 1 with hy1 | hy1
      · have hlev' : q.2 ∈ S.levels b := (he.levels q.2 hq.2 y
          ⟨(abs_le.1 (he.slidRay_mem hm hq).1.1).1, hy1.le⟩).1
            ((he.sheet_iff _ (he.slidRay_mem hm hq).1 hq.2.1).1 h1)
        rw [max_eq_right hy1.le] at hre₁
        have hst := hL ⟨t, ht, rfl⟩
        refine (he.sheet_iff _ (he.slidRay_mem hm hst).1 hq.2.1).2
          ((he.levels q.2 hq.2 _ ⟨(abs_le.1 (he.slidRay_mem hm hst).1.1).1, ?_⟩).2 hlev')
        have hanti : Antitone fun s => (slidRay (S.shift b) m (s, q.2)).1.re := fun s s' hs =>
          hs.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (he.re_slidRay_lt hm h).le
        have hq₁eq : slidRay (S.shift b) m (q₁.1, q.2) = slidRay (S.shift b) m q₁ := by rw [← hx₁]
        rcases le_total q₁.1 q.1 with h | h
        · rw [uIcc_of_le h] at ht
          exact (hanti ht.1).trans (by simp only [hq₁eq]; exact hre₁.le)
        · rw [uIcc_of_ge h] at ht
          exact (hanti ht.1).trans (show y ≤ 1 from hy1.le)
      · have : q₁ = q := injOn_shadow hm hq₁ hq <| by
          rw [show S.shadow b m q₁ = _ from hpl, max_eq_left hy1]
          rfl
        rw [this, uIcc_self, mem_singleton_iff] at ht
        rwa [ht]
    obtain ⟨u, huA, hu0⟩ := hplanar _ hzQ hz1
    obtain ⟨r, hr, rfl⟩ := hAsh huA
    have hU : IsPreconnected ((St ∩ sh ⁻¹' A) ∪ L) := IsPreconnected.union q₁
      (show q₁ ∈ St ∩ sh ⁻¹' A from ⟨hq₁, by
        rw [mem_preimage, hsq₁]; exact mem_connectedComponentIn ⟨hzQ, hz1⟩⟩)
      ⟨q₁.1, left_mem_uIcc, Prod.ext rfl hx₁.symm⟩ hAp
      (isPreconnected_uIcc.image _ (by fun_prop))
    have hsub : S.point b m '' ((St ∩ sh ⁻¹' A) ∪ L) ⊆ discSet P F₂.core F₂.disc ∩ φ ⁻¹' {1} := by
      rintro _ ⟨r', hr' | hr', rfl⟩
      · exact ⟨h.point_mem hm hr'.1,
          (S.eq_one_iff_shadow hm hr'.1).2 (connectedComponentIn_subset _ _ hr'.2).2⟩
      · exact ⟨h.point_mem hm (hL hr'), hL1 r' hr'⟩
    refine h.arcs_kept _ (h.point_mem hm hq) h1 ⟨S.point b m r,
      (hU.image _ ((S.continuousOn_point hm).mono
        (union_subset inter_subset_left hL))).subset_connectedComponentIn
          ⟨q, .inr ⟨q.1, right_mem_uIcc, rfl⟩, rfl⟩ hsub
          (mem_image_of_mem _ (.inl ⟨hr, huA⟩)), ?_⟩
    exact (S.height_point_nonneg hm hr).2.2 ((height_shadow hm hr).1.1 hu0)
  have hVd : ∀ w ∈ V, w ∈ discSet P F₂.core F₂.disc := fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hVs hw
    exact h.point_mem hm hq.1
  have hback : ∀ w ∈ V, φ' w = 1 → φ' =ᶠ[𝓝 w] φ ∧ φ w = 1 := fun w hw h1 => by
    have hev := h.eventuallyEq w ⟨(hVd w hw).1.1, h1⟩ (.inl (hVd w hw))
    exact ⟨hev, hev.self_of_nhds.symm.trans h1⟩
  have hsign : ∀ w ∈ V, φ' w = 1 → ∀ᶠ u in 𝓝[V] w, ∀ t : ℝ,
      (0 < t * (φ (Φ u)).im ↔ 0 < t * (φ' u).im) ∧
      (0 ≤ t * (φ (Φ u)).im ↔ 0 ≤ t * (φ' u).im) := fun w hw h1 => by
    obtain ⟨hev, h1'⟩ := hback w hw h1
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hVs hw
    have ht := (e.continuousAt_symm (e.map_source (hsrc q hq))).tendsto
    rw [e.left_inv (hsrc q hq)] at ht
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds (ht.eventually
      (eventually_im_iff_toPlane hφ (he.slidRay_mem hm hq).1 hq.2.1 hlo h1')),
      self_mem_nhdsWithin] with u hu hiff huV
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hVs huV
    simp only [Slides.point, e, (S.chart b).left_inv (hsrc r hr)] at hiff
    rw [hΦ' r hr, show φ' (S.point b m r) = φ (S.point b m r) from hu]
    exact hiff (he.slidRay_mem hm hr).1 hr.2.1
  have hΦQ : Φ '' V ⊆ S.baseSquare b := image_subset_iff.2 hQ
  refine ⟨Φ '' V, hΦQ, ⟨hV.isCompact.image_of_continuousOn hΦc,
    hV.isPreconnected.image _ hΦc, ?_, ?_⟩, fun z hz => hplanar z (hΦQ hz),
    x, hx, hlev, _, hxV, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ hz1
    have h1 := hkept w hw ((hΦ1 w hw).1 hz1)
    obtain ⟨hh, hside⟩ := hV.sides w hw h1
    obtain ⟨q, ⟨hq, hqa⟩, rfl⟩ := hVs hw
    obtain ⟨hy, hya⟩ := harc q hq hqa
    refine ⟨?_, hside.imp (fun hK => ?_) fun hfr s hs => ?_⟩
    · rw [hΦ' q hq]
      exact (he.isLevelChart.pos_iff _
        (he.box_subset (toPlane_mem (he.slidRay_mem hm hq).1 hlo h01).1)).2
          ((he.isLevelChart.pos_iff _ (hsrc q hq)).1 hh)
    · rw [hΦ q hq]
      refine mem_image_of_mem _ ⟨by simp, by simpa using hy, ?_⟩
      simp only [Complex.ofReal_re, hya]
      exact hqa.eq_or_lt.resolve_right fun hlt => (h.point_notMem_screen hret hm hq hlt).1
        (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨m, hm, hK⟩⟩)
    · exact (hΦc _ hw).tendsto.frequently (((frequently_nhdsWithin_iff.2
        ((hfr s hs).mono fun u hu => (⟨hu, hu.1⟩ : (u ∈ V ∧ 0 < s * (φ' u).im) ∧ u ∈ V)))
          |>.and_eventually (hsign _ hw h1)).mono fun u hu =>
            ⟨mem_image_of_mem Φ hu.1.1, (hu.2 s).1.2 hu.1.2⟩)
  · rintro _ ⟨w, hw, rfl⟩ hz1 τ hτ
    have h1 : φ' w ≠ 1 := fun h' => hz1 ((hΦ1 w hw).2 (hback w hw h').2)
    set K := connectedComponentIn (V \ φ' ⁻¹' {1}) w
    have hKV : K ⊆ V \ φ' ⁻¹' {1} := connectedComponentIn_subset _ _
    have hK : Φ '' K ⊆ connectedComponentIn (Φ '' V \ φ ⁻¹' {1}) (Φ w) :=
      (isPreconnected_connectedComponentIn.image Φ
        (hΦc.mono (hKV.trans sdiff_subset))).subset_connectedComponentIn
          (mem_image_of_mem Φ (mem_connectedComponentIn ⟨hw, h1⟩)) <| by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨mem_image_of_mem Φ (hKV hu).1,
              fun h' => (hKV hu).2 (hkept u (hKV hu).1 ((hΦ1 u (hKV hu).1).1 h'))⟩
    rcases hV.seen w hw h1 τ hτ with ⟨u, hu, hu0, hus⟩ | ⟨z, hz, hz1', hfr⟩
    · obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hVs (hKV hu).1
      have hr0 : r.2 = 0 := (he.isLevelChart.eq_zero_iff _ (hsrc r hr)).1 hu0
      refine .inl ⟨_, hK (mem_image_of_mem Φ hu), ?_, ?_⟩ <;> rw [hΦ' r hr]
      · exact (he.isLevelChart.eq_zero_iff _
          (he.box_subset (toPlane_mem (he.slidRay_mem hm hr).1 hlo h01).1)).2 hr0
      · exact (mul_sign_nonpos_iff (he.slidRay_mem hm hr).1 hr0 hlo τ).2 hus
    · refine .inr ⟨Φ z, mem_image_of_mem Φ hz, (hΦ1 z hz).2 (hback z hz hz1').2, ?_⟩
      exact (hΦc z hz).tendsto.frequently (((frequently_nhdsWithin_iff.2 (hfr.mono fun u hu =>
        (⟨hu, (hKV hu.1).1⟩ : (u ∈ K ∧ 0 ≤ τ * (φ' u).im) ∧ u ∈ V)))
          |>.and_eventually (hsign z hz hz1')).mono fun u hu =>
            ⟨hK (mem_image_of_mem Φ hu.1.1), (hu.2 τ).2.2 hu.1.2⟩)
  · have hst := S.mem_slidStrip (m := m) (b := b)
      (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1, by linarith [hx.2, (S.top_mem_Ioo b).2]⟩)
    rw [hΦ _ hst, max_eq_right ((S.re_slidRay_of_two_le hm (by norm_num) x).1.le.trans zero_le_one)]
    simp [e]

end IsSlid

end Frame.Slides

end Canon.Sutured

end
