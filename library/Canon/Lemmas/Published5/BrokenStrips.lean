/-
Maps of the strip that break into two.
-/
import Canon.FloerAnalysis.Translation
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.Published5.StripGluing

/-!
# Broken strips

Let `u n` be maps of the strip that converge to `f` off the upper end and, moved down by `r n`, to
`g` off the lower end, and let the long piece between the two be mapped close to `f i`.  Then `f`
and `g` are unique, `f i` is `g (-i)`, and every two such maps are the limit of a sequence.
-/

noncomputable section

open Set Filter Metric
open FloerAnalysis FloerAnalysis.StripPath
open scoped Topology unitInterval Real

namespace Published5

/-- The two ends of the strip are different. -/
theorem neg_I_ne_I : -Complex.I ≠ Complex.I := fun h => by
  have := congrArg Complex.im h
  norm_num at this

variable {X : Type*} [TopologicalSpace X]

/-- The points of the strip in the two notations. -/
theorem coe_stripPoint_eq (p : ℝ × I) :
    (stripPoint p : ℂ) = HeegaardFloer.stripPoint ((p.2 : ℝ), p.1) := by
  rw [coe_stripPoint, HeegaardFloer.stripMap, HeegaardFloer.stripPoint, stripPair]
  rw [show (π : ℂ) * Complex.I * ((p.2 : ℝ) + p.1 * Complex.I) =
    Complex.I * π * ((p.2 : ℝ) + Complex.I * p.1) by ring]

/-- The value of the extension at a point of the strip. -/
theorem diskExtension_stripPoint_eq (u : C(closedBall (0 : ℂ) 1, X)) (t : ℝ) (s : I) :
    HeegaardFloer.diskExtension u (HeegaardFloer.stripPoint ((s : ℝ), t)) = stripArc u t s := by
  rw [← coe_stripPoint_eq (t, s)]
  exact StripDisc.diskExtension_apply (stripPoint (t, s)).2

/-- Translation adds to the time. -/
theorem stripArc_translate (τ t : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    stripArc (translate τ u) t = stripArc u (t + τ) :=
  ContinuousMap.ext fun s => GLUB.translate_stripPointIn τ u s t

/-- Translation keeps the values at the ends. -/
theorem translate_bottom_top (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate τ u bottomPoint = u bottomPoint ∧ translate τ u topPoint = u topPoint := by
  have h : |-Real.tanh (π * τ / 2)| < 1 := by
    rw [abs_neg]
    exact Real.abs_tanh_lt_one _
  exact ⟨congrArg u (Subtype.ext (HeegaardFloer.diskTranslationFun_neg_I h)),
    congrArg u (Subtype.ext (HeegaardFloer.diskTranslationFun_I h))⟩

/-- Translating up undoes translating down. -/
theorem translate_neg_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate (-τ) (translate τ u) = u := by
  have h : |Real.tanh (π * τ / 2)| < 1 := Real.abs_tanh_lt_one _
  refine ContinuousMap.ext fun z => congrArg u ?_
  simp only [show π * -τ / 2 = -(π * τ / 2) by ring, Real.tanh_neg]
  simpa using HeegaardFloer.diskTranslation_neg_comp (c := -Real.tanh (π * τ / 2))
    (by rwa [abs_neg]) z

/-- The map `u` is `f` below and `g`, moved up by `r`, above, with the two ends between them pushed
together. -/
def IsGlued (r : ℝ) (f g u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  u bottomPoint = f bottomPoint ∧ u topPoint = g topPoint ∧
    (∀ t < r / 2, stripArc u t = stripArc f (stretch r t)) ∧
    (∀ t > r / 2, stripArc u t = stripArc g (-stretch r (r - t))) ∧
    stripArc u (r / 2) = ContinuousMap.const I (f topPoint)

/-- The maps `u n` of the strip break into `f` below and `g`, moved up by `r n`, above, and the long
piece between the two is mapped close to the upper end of `f`. -/
def IsBroken (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (r : ℕ → ℝ) (f g : C(closedBall (0 : ℂ) 1, X)) :
    Prop :=
  Tendsto r atTop atTop ∧
    Tendsto (fun n => (u n).restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I}) atTop
      (𝓝 (f.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I})) ∧
    Tendsto (fun n => (translate (r n) (u n)).restrict
      {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I}) atTop
        (𝓝 (g.restrict {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I})) ∧
    ∀ U ∈ 𝓝 (f topPoint), ∃ R, ∀ᶠ n in atTop, ∀ t ∈ Icc R (r n - R), ∀ s, stripArc (u n) t s ∈ U

variable {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ} {f g : C(closedBall (0 : ℂ) 1, X)}

/-- Glued maps of longer and longer strips break into the two maps. -/
theorem isBroken_of_isGlued (hfg : f topPoint = g bottomPoint) (hr : Tendsto r atTop atTop)
    (hu : ∀ᶠ n in atTop, IsGlued (r n) f g (u n)) : IsBroken u r f g := by
  refine ⟨hr, tendsto_restrict_top (hu.mono fun n h => h.1) fun R => ?_,
    tendsto_restrict_bottom (hu.mono fun n h => (translate_bottom_top _ _).2.trans h.2.1)
      fun R => ?_, fun U hU => ?_⟩
  · filter_upwards [hu, hr.eventually_ge_atTop (4 * R), hr.eventually_gt_atTop 0]
      with n h h1 h2 t ht
    rw [h.2.2.1 t (by linarith), stretch_of_le (by linarith)]
  · filter_upwards [hu, hr.eventually_ge_atTop (-4 * R), hr.eventually_gt_atTop 0]
      with n h h1 h2 t ht
    rw [stripArc_translate, h.2.2.2.1 _ (by linarith [show R ≤ t from ht]),
      stretch_of_le (by linarith [show R ≤ t from ht])]
    congr 1
    ring
  · obtain ⟨R₁, h1⟩ := exists_forall_mem_top (f.continuous.continuousAt hU)
    obtain ⟨R₂, h2⟩ := exists_forall_mem_bottom (g.continuous.continuousAt (hfg ▸ hU))
    refine ⟨max R₁ (-R₂), hu.mono fun n h t ht s => ?_⟩
    rcases lt_trichotomy t (r n / 2) with h3 | h3 | h3
    · rw [h.2.2.1 t h3]
      exact h1 (_, s) (((le_max_left _ _).trans ht.1).trans (le_stretch h3))
    · rw [h3, h.2.2.2.2]
      exact mem_of_mem_nhds hU
    · rw [h.2.2.2.1 t h3]
      refine h2 (_, s) ?_
      have := le_stretch (r := r n) (t := r n - t) (by linarith)
      linarith [le_max_right R₁ (-R₂), ht.2]

/-- Translations by higher and higher heights converge to the value at the upper end, off the lower
end, and those by lower and lower heights to the value at the lower end. -/
theorem tendsto_translate (w : C(closedBall (0 : ℂ) 1, X)) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => (translate (r n) w).restrict
        {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I}) atTop
          (𝓝 ((ContinuousMap.const _ (w topPoint)).restrict
            {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ -Complex.I})) ∧
      Tendsto (fun n => (translate (-r n) w).restrict
        {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I}) atTop
          (𝓝 ((ContinuousMap.const _ (w bottomPoint)).restrict
            {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ Complex.I})) := by
  constructor
  · refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Eventually.of_forall fun _ => mapsTo_empty _ _
    obtain ⟨R, hR⟩ := exists_above (hK.image continuous_subtype_val)
      (by rintro ⟨z, -, hz⟩; exact z.2 (congrArg Subtype.val hz))
    obtain ⟨R', hR'⟩ := exists_forall_mem_top (w.continuous.continuousAt (hU.mem_nhds (hKU hz₀)))
    filter_upwards [hr.eventually_ge_atTop (R' - R)] with n hn z hz
    change translate (r n) w z ∈ U
    rcases hR z (mem_image_of_mem _ hz) with h | ⟨t, ht, s, h⟩
    · rw [h, (translate_bottom_top _ _).2]
      exact hKU hz₀
    · rw [h]
      have := DFunLike.congr_fun (stripArc_translate (r n) t w) s
      exact (show translate (r n) w (stripPoint (t, s)) = _ from this) ▸
        hR' (t + r n, s) (by linarith [show R ≤ t from ht])
  · refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
    rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · exact Eventually.of_forall fun _ => mapsTo_empty _ _
    obtain ⟨R, hR⟩ := exists_below (hK.image continuous_subtype_val)
      (by rintro ⟨z, -, hz⟩; exact z.2 (congrArg Subtype.val hz))
    obtain ⟨R', hR'⟩ := exists_forall_mem_bottom
      (w.continuous.continuousAt (hU.mem_nhds (hKU hz₀)))
    filter_upwards [hr.eventually_ge_atTop (R - R')] with n hn z hz
    change translate (-r n) w z ∈ U
    rcases hR z (mem_image_of_mem _ hz) with h | ⟨t, ht, s, h⟩
    · rw [h, (translate_bottom_top _ _).1]
      exact hKU hz₀
    · rw [h]
      have := DFunLike.congr_fun (stripArc_translate (-r n) t w) s
      exact (show translate (-r n) w (stripPoint (t, s)) = _ from this) ▸
        hR' (t + -r n, s) (by linarith)

/-- One map breaks, at longer and longer distances, into itself and a constant map, above or
below. -/
theorem isBroken_const (w : C(closedBall (0 : ℂ) 1, X)) (hr : Tendsto r atTop atTop) :
    IsBroken (fun _ => w) r w (ContinuousMap.const _ (w topPoint)) ∧
      IsBroken (fun n => translate (-r n) w) r (ContinuousMap.const _ (w bottomPoint)) w := by
  refine ⟨⟨hr, tendsto_const_nhds, (tendsto_translate w hr).1, fun U hU => ?_⟩,
    hr, (tendsto_translate w hr).2, ?_, fun U hU => ?_⟩
  · obtain ⟨R, hR⟩ := exists_forall_mem_top (w.continuous.continuousAt hU)
    exact ⟨R, Eventually.of_forall fun n t ht s => hR (t, s) ht.1⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    have := translate_neg_translate (-r n) w
    rw [neg_neg] at this
    rw [this]
  · obtain ⟨R, hR⟩ := exists_forall_mem_bottom (w.continuous.continuousAt hU)
    refine ⟨-R, Eventually.of_forall fun n t ht s => ?_⟩
    rw [stripArc_translate]
    exact hR (t + -r n, s) (by linarith [ht.2])

/-- Two maps that agree at the ends can be glued. -/
theorem exists_isGlued (hfg : f topPoint = g bottomPoint) {r : ℝ} (hr : 0 < r) :
    ∃ u, IsGlued r f g u :=
  exists_glued hfg hr

/-- The map `d` glued to the lower end of `q`: above a low level nothing changes, and below it every
edge stays in a set that contains this edge for both maps. -/
theorem exists_glued_bottom {d q : C(closedBall (0 : ℂ) 1, X)} (hdq : d topPoint = q bottomPoint)
    {r : ℝ} (hr : 0 < r) : ∃ u : C(closedBall (0 : ℂ) 1, X), IsGlued r d q (translate (-r) u) ∧
      u bottomPoint = d bottomPoint ∧ u topPoint = q topPoint ∧
      (∀ t ≥ -(r / 4), stripArc u t = stripArc q t) ∧ ∀ (s : I) (S : Set X), d topPoint ∈ S →
        (∀ t, stripArc d t s ∈ S) → (∀ t ≤ -(r / 4), stripArc q t s ∈ S) →
          ∀ t ≤ -(r / 4), stripArc u t s ∈ S := by
  obtain ⟨w, hw⟩ := exists_isGlued hdq hr
  have h1 := translate_neg_translate r w
  have h2 := fun t => stripArc_translate r t w
  refine ⟨translate r w, by rwa [h1], (translate_bottom_top r w).1.trans hw.1,
    (translate_bottom_top r w).2.trans hw.2.1, fun t ht => ?_, fun s S hd h3 h4 t ht => ?_⟩
  · rw [h2, hw.2.2.2.1 _ (by linarith [show -(r / 4) ≤ t from ht]),
      stretch_of_le (by linarith [show -(r / 4) ≤ t from ht])]
    congr 1
    ring
  · rw [h2]
    rcases lt_trichotomy (t + r) (r / 2) with h | h | h
    · rw [hw.2.2.1 _ h]
      exact h3 _
    · rw [h, hw.2.2.2.2]
      exact hd
    · rw [hw.2.2.2.1 _ h]
      have := le_stretch (r := r) (t := r - (t + r)) (by linarith)
      exact h4 _ (by linarith)

/-- The map `d` glued to the upper end of `q`. -/
theorem exists_glued_top {d q : C(closedBall (0 : ℂ) 1, X)} (hqd : q topPoint = d bottomPoint)
    {r : ℝ} (hr : 0 < r) : ∃ u : C(closedBall (0 : ℂ) 1, X), IsGlued r q d u ∧
      u bottomPoint = q bottomPoint ∧ u topPoint = d topPoint ∧
      (∀ t ≤ r / 4, stripArc u t = stripArc q t) ∧ ∀ (s : I) (S : Set X), q topPoint ∈ S →
        (∀ t, stripArc d t s ∈ S) → (∀ t ≥ r / 4, stripArc q t s ∈ S) →
          ∀ t ≥ r / 4, stripArc u t s ∈ S := by
  obtain ⟨u, hu⟩ := exists_isGlued hqd hr
  refine ⟨u, hu, hu.1, hu.2.1, fun t ht => ?_, fun s S hd h3 h4 t ht => ?_⟩
  · rw [hu.2.2.1 _ (by linarith), stretch_of_le ht]
  · rcases lt_trichotomy t (r / 2) with h | h | h
    · rw [hu.2.2.1 _ h]
      exact h4 _ (le_trans ht (le_stretch h))
    · rw [h, hu.2.2.2.2]
      exact hd
    · rw [hu.2.2.2.1 _ h]
      exact h3 _

section Limits

variable (h : IsBroken u r f g)
include h

/-- The values at the lower end converge to that of the lower limit. -/
theorem IsBroken.tendsto_bottom :
    Tendsto (fun n => u n bottomPoint) atTop (𝓝 (f bottomPoint)) :=
  tendsto_eval h.2.1 (z := fun _ => bottomPoint) tendsto_const_nhds neg_I_ne_I

/-- The values at the upper end converge to that of the upper limit. -/
theorem IsBroken.tendsto_top : Tendsto (fun n => u n topPoint) atTop (𝓝 (g topPoint)) :=
  (tendsto_eval h.2.2.1 (z := fun _ => topPoint) tendsto_const_nhds neg_I_ne_I.symm).congr
    fun _ => (translate_bottom_top _ _).2

/-- The values at converging heights converge to those of the lower limit. -/
theorem IsBroken.tendsto_below {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) (s : I) :
    Tendsto (fun n => stripArc (u n) (t n) s) atTop (𝓝 (stripArc f t₀ s)) :=
  tendsto_eval h.2.1 (z := fun n => stripPoint (t n, s))
    ((map_continuous stripPoint).continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    fun h => stripPoint_ne_topPoint _ (Subtype.ext h)

/-- The values at converging heights, moved up, converge to those of the upper limit. -/
theorem IsBroken.tendsto_above {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) (s : I) :
    Tendsto (fun n => stripArc (u n) (t n + r n) s) atTop (𝓝 (stripArc g t₀ s)) :=
  (tendsto_eval h.2.2.1 (z := fun n => stripPoint (t n, s))
    ((map_continuous stripPoint).continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds))
    fun h => stripPoint_ne_bottomPoint _ (Subtype.ext h)).congr fun n =>
      DFunLike.congr_fun (stripArc_translate (r n) (t n) (u n)) s

/-- The two limits agree at the ends between them. -/
theorem IsBroken.top_eq_bottom [T2Space X] : f topPoint = g bottomPoint := by
  by_contra hne
  obtain ⟨U, W, hU, hW, hfU, hgW, hd⟩ := t2_separation hne
  obtain ⟨R, hR⟩ := h.2.2.2 U (hU.mem_nhds hfU)
  obtain ⟨R', hR'⟩ := exists_forall_mem_bottom (g.continuous.continuousAt (hW.mem_nhds hgW))
  set t := min (-R) R'
  have h1 := h.tendsto_above (t := fun _ => t) tendsto_const_nhds 0
  obtain ⟨n, h2, h3, h4⟩ := ((h1.eventually (hW.mem_nhds (hR' (t, 0) (min_le_right _ _)))).and
    (hR.and (h.1.eventually_ge_atTop (R - t)))).exists
  exact disjoint_left.1 hd (h3 _ ⟨by linarith, by linarith [min_le_left (-R) R']⟩ 0) h2

end Limits

end Published5

end
