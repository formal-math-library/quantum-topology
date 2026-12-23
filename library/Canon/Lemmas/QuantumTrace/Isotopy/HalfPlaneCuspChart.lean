/-
The cusp chart of an interior cusp of the universal cover, on the upper half-plane.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.TranslateCuspChart
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.Basic

/-!
# The cusp chart on the upper half-plane

Let the triangles of a tree of ideal triangles be the translates of finitely many triangles by
the elements of a group `G` acting on the glued space `X`, with the vertices named by cusps, as
in `Canon/Lemmas/QuantumTrace/Isotopy/TranslateCuspChart.lean`, and let `p : X → S` be the
quotient covering map of the action.  This file puts the cusp chart of an interior cusp `v` in
the form in which a homeomorphism of `X` is normalised near the cusp: an open embedding `χ` of
the open upper half-plane, the cusp lying at `im → +∞`, with

* `χ (w + 1) = γ • χ w` for an element `γ` of `G` fixing the cusp;
* only the powers of `γ` carry a point of the image to a point of the image;
* the image in `S` of every closed horoball `χ '' {R ≤ im}` is closed;
* the height at the cusp of `χ w` is `1 - 1 / (3 (1 + im w))`, and the image of `χ` is the set
  of the points of height more than `2 / 3`.

A map of `X` that keeps the filter of the neighbourhoods of the cusp sends `χ '' {R₀ ≤ im}`
into the image of `χ`, and sends points with large `im` to points with large `im`.

## Main statements

* `Surface.IdealRealization.isClosed_image_cuspHeight_ge`: the image in the quotient of a closed
  horoball is closed.
* `Surface.IdealRealization.exists_halfPlane_cuspChart`: the chart.
* `Surface.IdealRealization.exists_im_le_of_tendsto_cusp`: what a map that keeps the cusp does to
  the chart.
-/

open Set Topology Filter

namespace Surface

namespace IdealRealization

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]

/-- **The image of a closed horoball in the quotient is closed.**  For a quotient covering map
`p` of the action of the group on the glued space and `h ≥ 2 / 3`, the image under `p` of the
set of the points of height at least `h` at a cusp is closed: its preimage is the union of the
horoballs of the translates of the cusp, a locally finite family of closed sets. -/
theorem isClosed_image_cuspHeight_ge (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}
    (hp : IsQuotientCoveringMap p G) (v : C) {h : ℝ} (hh : 2 / 3 ≤ h) :
    IsClosed (p '' {z | h ≤ hV.cuspHeight v z}) := by
  rw [← hp.toIsQuotientMap.isClosed_preimage]
  have hpre : p ⁻¹' (p '' {z | h ≤ hV.cuspHeight v z}) =
      ⋃ w : MulAction.orbit G v, {z | h ≤ hV.cuspHeight (w : C) z} := by
    ext z
    simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 e
      refine ⟨g⁻¹ • v, ⟨g⁻¹, rfl⟩, ?_⟩
      have := cuspHeight_smul hV hmk hvert g⁻¹ v (g • z)
      rw [inv_smul_smul] at this
      rw [this]
      exact hy
    · rintro ⟨w, ⟨g, rfl⟩, hz⟩
      refine ⟨g⁻¹ • z, ?_, hp.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, rfl⟩⟩
      have := cuspHeight_smul hV hmk hvert g v (g⁻¹ • z)
      rw [smul_inv_smul] at this
      rw [← this]
      exact hz
  rw [hpre]
  have hlf : LocallyFinite fun w : C => {z | h ≤ hV.cuspHeight w z} := by
    intro z
    obtain ⟨U, w₀, hU, hw₀⟩ := exists_nhds_cuspHeight_lt hV z
    refine ⟨U, hU, (finite_singleton w₀).subset ?_⟩
    rintro w ⟨z', hz', hz'U⟩
    exact hw₀ w z' hz'U (hh.trans hz')
  exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun w =>
    isClosed_le continuous_const (hV.continuous_cuspHeight _)

/-- The map from the open upper half-plane to the strip `ℝ × (0, 1]` that sends `w` to the point
with the abscissa `re w` at the level `1 / (1 + im w)`. -/
noncomputable def halfPlaneToStrip (w : {w : ℂ // 0 < w.im}) : ℝ × Ioc (0 : ℝ) 1 :=
  ((w : ℂ).re, ⟨1 / (1 + (w : ℂ).im), by
    have := w.2
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩⟩)

/-- The map from the upper half-plane to the strip is an embedding. -/
theorem isEmbedding_halfPlaneToStrip : IsEmbedding halfPlaneToStrip := by
  have hcont : Continuous halfPlaneToStrip := by
    refine (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk ?_ _)
    have him : Continuous fun w : {w : ℂ // 0 < w.im} => 1 + (w : ℂ).im :=
      continuous_const.add (Complex.continuous_im.comp continuous_subtype_val)
    exact continuous_const.div him fun w => by
      have := w.2
      exact ne_of_gt (by linarith)
  -- a continuous left inverse, up to the inclusion of the half-plane in the plane
  let ρ : ℝ × Ioc (0 : ℝ) 1 → ℂ := fun q => ⟨q.1, 1 / (q.2 : ℝ) - 1⟩
  have hρ : Continuous ρ := by
    have h2 : Continuous fun q : ℝ × Ioc (0 : ℝ) 1 => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun q : ℝ × Ioc (0 : ℝ) 1 => 1 / (q.2 : ℝ) - 1 :=
      (continuous_const.div h2 fun q => q.2.2.1.ne').sub continuous_const
    exact (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk h3)).congr
      fun q => rfl
  refine IsEmbedding.of_comp hcont hρ ?_
  have hcomp : ρ ∘ halfPlaneToStrip = Subtype.val := by
    funext w
    have hw := w.2
    apply Complex.ext
    · rfl
    · change 1 / (1 / (1 + (w : ℂ).im)) - 1 = (w : ℂ).im
      rw [one_div_one_div]
      ring
  rw [hcomp]
  exact IsEmbedding.subtypeVal

/-- The image of the upper half-plane in the strip is the part of the strip below the level
`1`. -/
theorem range_halfPlaneToStrip : range halfPlaneToStrip = {q | (q.2 : ℝ) < 1} := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    have hw := w.2
    change 1 / (1 + (w : ℂ).im) < 1
    rw [div_lt_one (by linarith)]
    linarith
  · intro hq
    have hq' : (q.2 : ℝ) < 1 := hq
    have hq0 : (0 : ℝ) < q.2 := q.2.2.1
    have him : 0 < 1 / (q.2 : ℝ) - 1 := by
      rw [sub_pos, lt_div_iff₀ hq0]
      linarith
    refine ⟨⟨⟨q.1, 1 / (q.2 : ℝ) - 1⟩, him⟩, Prod.ext rfl (Subtype.ext ?_)⟩
    change 1 / (1 + (1 / (q.2 : ℝ) - 1)) = q.2
    rw [add_sub_cancel, one_div_one_div]

/-- **The cusp chart of an interior cusp, on the upper half-plane.**  In the setting of
`Surface.IdealRealization.exists_isCuspChart`, with `p` a quotient covering map of the action
of the group, there are an element `γ` of the group fixing the cusp `v` and an open embedding
`χ` of the open upper half-plane in the glued space such that `χ (w + 1) = γ • χ w`, only the
powers of `γ` carry a point of the image of `χ` to a point of this image, the image under `p`
of `χ '' {R ≤ im}` is closed for every `R > 0`, the height at `v` of `χ w` is
`1 - 1 / (3 (1 + im w))`, and every point of height more than `2 / 3` at `v` is in the image
of `χ`. -/
theorem exists_halfPlane_cuspChart [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {v : C} (hv : ∃ p j, vert p j = v)
    (hnext : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' p q)
    (hprev : ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' q p)
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}
    (hp : IsQuotientCoveringMap p G) :
    ∃ (γ : G) (χ : {w : ℂ // 0 < w.im} → IdealRealization side'),
      IsOpenEmbedding χ ∧
      (∀ (w : ℂ) (hw : 0 < w.im), χ ⟨w + 1, by simpa using hw⟩ = γ • χ ⟨w, hw⟩) ∧
      (∀ (g : G) (w w' : {w : ℂ // 0 < w.im}), g • χ w = χ w' → g ∈ Subgroup.zpowers γ) ∧
      (∀ R : ℝ, 0 < R → IsClosed (p '' (χ '' {w | R ≤ (w : ℂ).im}))) ∧
      γ • v = v ∧
      (∀ w : {w : ℂ // 0 < w.im}, hV.cuspHeight v (χ w) = 1 - 1 / (3 * (1 + (w : ℂ).im))) ∧
      ∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range χ := by
  obtain ⟨γ, χ₀, hχ₀, hγ, hheight, hsurj⟩ :=
    exists_isCuspChart htree hV hmk hmul hvert hv hnext hprev hfan
  have hH : ∀ w : {w : ℂ // 0 < w.im},
      hV.cuspHeight v (χ₀ (halfPlaneToStrip w)) = 1 - 1 / (3 * (1 + (w : ℂ).im)) := by
    intro w
    have hw := w.2
    rw [hheight]
    change 1 - 1 / (1 + (w : ℂ).im) / 3 = _
    rw [div_div, mul_comm]
  have hsurj' : ∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range (χ₀ ∘ halfPlaneToStrip) := by
    intro z hz
    obtain ⟨q, rfl⟩ := hsurj z hz.le
    rw [hheight] at hz
    have hq : q ∈ range halfPlaneToStrip := by
      rw [range_halfPlaneToStrip]
      change (q.2 : ℝ) < 1
      linarith
    obtain ⟨w, rfl⟩ := hq
    exact ⟨w, rfl⟩
  refine ⟨γ, χ₀ ∘ halfPlaneToStrip, ?_, ?_, ?_, ?_, hγ, hH, hsurj'⟩
  · refine (isOpenEmbedding_iff _).2
      ⟨hχ₀.isClosedEmbedding.isEmbedding.comp isEmbedding_halfPlaneToStrip, ?_⟩
    rw [range_comp, range_halfPlaneToStrip]
    exact hχ₀.isOpen_image
  · intro w hw
    have := hχ₀.map_add_one (halfPlaneToStrip ⟨w, hw⟩)
    rw [Function.comp_apply, Function.comp_apply, ← this]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (w + 1).re = w.re + 1
      simp
    · change 1 / (1 + (w + 1).im) = 1 / (1 + w.im)
      simp
  · intro g w w' e
    exact hχ₀.mem_zpowers g ⟨_, ⟨_, mem_range_self (halfPlaneToStrip w), rfl⟩,
      ⟨halfPlaneToStrip w', e.symm⟩⟩
  · intro R hR
    have himage : (χ₀ ∘ halfPlaneToStrip) '' {w | R ≤ (w : ℂ).im} =
        {z | 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v z} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : R ≤ (w : ℂ).im := hw
        change 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v (χ₀ (halfPlaneToStrip w))
        rw [hH]
        have : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · intro hz
        have hz' : 1 - 1 / (3 * (1 + R)) ≤ hV.cuspHeight v z := hz
        have h1 : 1 / (3 * (1 + R)) < 1 / 3 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        obtain ⟨w, rfl⟩ := hsurj' z (by linarith)
        refine ⟨w, ?_, rfl⟩
        have hw := w.2
        rw [Function.comp_apply, hH] at hz'
        have h2 : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R)) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
        change R ≤ (w : ℂ).im
        linarith
    rw [himage]
    refine isClosed_image_cuspHeight_ge hV hmk hvert hp v ?_
    have h1 : 1 / (3 * (1 + R)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- **A map that keeps a cusp, read in the chart of the cusp.**  Let `χ` be a map of the upper
half-plane to the glued space such that the height at the cusp `v` of `χ w` is
`1 - 1 / (3 (1 + im w))` and every point of height more than `2 / 3` is in the image of `χ`.  If
a map `Φ` of the glued space tends to the cusp `v` along the neighbourhoods of `v`, then it
sends `χ w` into the image of `χ` as soon as `im w` is large, and `Φ (χ w) = χ w'` with `im w`
large forces `im w'` to be large. -/
theorem exists_im_le_of_tendsto_cusp {F : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}
    (hV : IsVertexLabelling side vert) {v : C}
    {χ : {w : ℂ // 0 < w.im} → IdealRealization side}
    (hheight : ∀ w : {w : ℂ // 0 < w.im},
      hV.cuspHeight v (χ w) = 1 - 1 / (3 * (1 + (w : ℂ).im)))
    (hsurj : ∀ z, 2 / 3 < hV.cuspHeight v z → z ∈ range χ)
    {Φ : IdealRealization side → IdealRealization side}
    (hΦ : Tendsto Φ (hV.cusp v) (hV.cusp v)) :
    (∃ R₀ : ℝ, 0 < R₀ ∧ ∀ w : {w : ℂ // 0 < w.im}, R₀ ≤ (w : ℂ).im → Φ (χ w) ∈ range χ) ∧
      ∀ M : ℝ, ∃ R : ℝ, ∀ w w' : {w : ℂ // 0 < w.im}, R ≤ (w : ℂ).im → Φ (χ w) = χ w' →
        M ≤ (w' : ℂ).im := by
  -- for every level `c < 1`, points high enough at the cusp are sent above the level `c`
  have key : ∀ c : ℝ, c < 1 → ∃ R : ℝ, 0 < R ∧ ∀ w : {w : ℂ // 0 < w.im}, R ≤ (w : ℂ).im →
      c < hV.cuspHeight v (Φ (χ w)) := by
    intro c hc
    have hmem : {z | c < hV.cuspHeight v z} ∈ hV.cusp v :=
      preimage_mem_comap (Ioi_mem_nhds hc)
    obtain ⟨t, ht, hts⟩ := hΦ hmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨1 / ε, by positivity, fun w hw => ?_⟩
    have hw0 := w.2
    refine hts (hball ?_)
    show hV.cuspHeight v (χ w) ∈ Metric.ball (1 : ℝ) ε
    rw [hheight, Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - 1 / (3 * (1 + (w : ℂ).im)) - 1 =
      -(1 / (3 * (1 + (w : ℂ).im))) by ring, abs_neg, abs_of_pos (by positivity),
      div_lt_iff₀ (by positivity)]
    have h1 : 1 ≤ ε * (w : ℂ).im := by
      rw [div_le_iff₀ hε] at hw
      linarith
    nlinarith
  constructor
  · obtain ⟨R, hR, h⟩ := key (2 / 3) (by norm_num)
    exact ⟨R, hR, fun w hw => hsurj _ (h w hw)⟩
  · intro M
    obtain ⟨R, -, h⟩ := key (1 - 1 / (3 * (1 + max M 0))) (by
      have : (0 : ℝ) < 1 / (3 * (1 + max M 0)) := by positivity
      linarith)
    refine ⟨R, fun w w' hw e => ?_⟩
    have hw0 := w'.2
    have h1 := h w hw
    rw [e, hheight] at h1
    have h2 : 1 / (3 * (1 + (w' : ℂ).im)) < 1 / (3 * (1 + max M 0)) := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
    have := le_max_left M 0
    linarith

end IdealRealization

end Surface
