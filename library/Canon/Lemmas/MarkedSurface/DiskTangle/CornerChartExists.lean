/-
Corner charts from a star chart at a marked corner of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerChart
import Canon.Lemmas.MarkedSurface.DiskTangle.StarChart

/-!
# Corner charts exist

A chart at the corner `a` of a lens, planar or half-planar, in which the rest `K₀` of the
diagram is a star off `a`, the two arcs of the lens are the rays `re z = im z ≥ 0` and
`re z = -im z ≥ 0` and the lens is the cone between them, gives the data of a corner chart
(`MarkedSurface.IsCornerChart`), provided that the star has at least one ray and `K₀` is closed:
then `a` lies on `K₀`.  If the star has no ray, `a` is not a limit of other points of `K₀`.

## Main results

* `MarkedSurface.isCornerChart_of_planar`, `MarkedSurface.isCornerChart_of_halfPlanar`: the
  corner chart of a planar and of a half-planar chart.
* `MarkedSurface.IsSweep.exists_isCornerChart_of_star_chart`: at a corner of a sweep with a
  common star chart, either `K₀` does not accumulate at the corner or there is a corner chart.
* `MarkedSurface.IsSweep.exists_corner_chain_of_star_chart`: the chain of star moves at a
  corner, from a common star chart and the chain in a corner chart.
-/

open Set Metric Topology

namespace MarkedSurface

open CornerChain

variable {S : Type*} [TopologicalSpace S]

/-- A point of the cone `|re z| ≤ im z` below the height `s₀` has norm less than `3 s₀`. -/
private theorem norm_lt_of_mem_cone {s₀ : ℝ} (hs : 0 < s₀) {z : ℂ} (hz : z ∈ cone s₀) :
    ‖z‖ < 3 * s₀ := by
  have h0 : 0 ≤ z.im := (abs_nonneg _).trans hz.1
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ z.im + z.im := add_le_add hz.1 (abs_of_nonneg h0).le
    _ < 3 * s₀ := by linarith [hz.2]

/-- A star with one more direction is the union of the star and the new ray. -/
private theorem mem_star_insert_iff [DecidableEq ℂ] {u : ℂ} {d : Finset ℂ} {z : ℂ} :
    z ∈ star (insert u d) ↔ z ∈ star d ∨ z ∈ star {u} := by
  constructor
  · rintro ⟨v, hv, t, ht, rfl⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Or.inr ⟨v, Finset.mem_singleton_self v, t, ht, rfl⟩
    · exact Or.inl ⟨v, hv, t, ht, rfl⟩
  · rintro (⟨v, hv, t, ht, rfl⟩ | ⟨v, hv, t, ht, rfl⟩)
    · exact ⟨v, Finset.mem_insert_of_mem hv, t, ht, rfl⟩
    · rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨v, Finset.mem_insert_self v d, t, ht, rfl⟩

/-- The origin lies on a star with at least one ray. -/
private theorem zero_mem_star_of_nonempty {d : Finset ℂ} (hd : d.Nonempty) : (0 : ℂ) ∈ star d := by
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, hw, 0, le_rfl, by simp⟩

/-- The point at the distance `δ / 2` on the ray of a unit direction. -/
private theorem norm_ofReal_mul_of_norm_eq_one {δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖((δ / 2 : ℝ) : ℂ) * w‖ = δ / 2 := by
  rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **The corner chart of a planar chart.**  A planar chart `e` at `a` in which `K₀` is, off
`a`, a star with at least one ray and with no ray along the two diagonals, `α` and `β` are the
rays `re z = im z ≥ 0` and `re z = -im z ≥ 0` and `B` is the cone between them is a corner
chart, if `K₀` is closed. -/
theorem isCornerChart_of_planar {B K₀ α β : Set S} {a : S} {dirs : Finset ℂ}
    (e : OpenPartialHomeomorph S ℂ) (hae : a ∈ e.source) (he0 : e a = 0)
    (hd : ∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) (hne : dirs.Nonempty) (hK₀ : IsClosed K₀)
    (hK : e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target)
    (hα : e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hβ : e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hB : e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target) :
    ∃ s₀ : ℝ, IsCornerChart B K₀ α β a dirs e.source e e.symm s₀ := by
  classical
  rw [image_inter_source_eq_iff] at hK hα hβ hB
  have h0t : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hae
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  have hs₀ : 0 < ε / 3 := by positivity
  have hcone : cone (ε / 3) ⊆ e.target := fun z hz => hεt (by
    rw [mem_ball_zero_iff]
    have := norm_lt_of_mem_cone hs₀ hz
    linarith)
  -- the corner lies on `K₀`: it is a limit of points of a ray
  have haK : a ∈ K₀ := by
    obtain ⟨w, hw⟩ := hne
    rw [← hK₀.closure_eq, mem_closure_iff_nhds]
    intro N hN
    have hsa : e.symm 0 = a := by rw [← he0, e.left_inv hae]
    have hN' : e.symm ⁻¹' N ∈ 𝓝 (0 : ℂ) := e.continuousAt_symm h0t (hsa.symm ▸ hN)
    obtain ⟨δ, hδ, hδN⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem hN' (e.open_target.mem_nhds h0t))
    have hn := norm_ofReal_mul_of_norm_eq_one hδ (hd w hw).1
    have hz : ((δ / 2 : ℝ) : ℂ) * w ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, hn]
      linarith
    have hz0 : ((δ / 2 : ℝ) : ℂ) * w ≠ 0 := fun h => by
      rw [h, norm_zero] at hn
      linarith
    have hzt := (hδN hz).2
    have hx := (hK _ (e.map_target hzt)).2 (by
      rw [e.right_inv hzt]
      exact ⟨⟨w, hw, δ / 2, by positivity, rfl⟩, hz0⟩)
    exact ⟨e.symm _, (hδN hz).1, hx.1⟩
  refine ⟨ε / 3, ⟨e.open_source, hae, he0, e.continuousOn, e.injOn, hs₀,
    e.continuousOn_symm.mono hcone, fun z hz => e.map_target (hcone hz),
    fun z hz => e.right_inv (hcone hz), ?_, fun w hw => (hd w hw).2, ?_, hα, hβ, hB, ?_⟩⟩
  · -- the chart over the open upper half-plane
    have hs : IsOpen {x | x ∈ e.source ∧ 0 < (e x).im} :=
      e.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im)
    refine ⟨e.restr {x | x ∈ e.source ∧ 0 < (e x).im}, ?_, fun x _ => rfl⟩
    rw [e.restr_source' _ hs]
    exact inter_eq_right.2 fun x hx => hx.1
  · -- the star
    intro x hx
    by_cases hxa : x = a
    · rw [hxa, he0]
      exact iff_of_true haK (zero_mem_star_of_nonempty hne)
    · have hne0 : e x ≠ 0 := fun h => hxa (e.injOn hx hae (h.trans he0.symm))
      exact ⟨fun hxK => ((hK x hx).1 ⟨hxK, hxa⟩).1, fun hxs => ((hK x hx).2 ⟨hxs, hne0⟩).1⟩
  · -- one more ray
    intro K' u s hs hu _ hK'
    refine ⟨insert u dirs, Finset.insert_nonempty u dirs, fun v hv => ?_, Or.inl ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact (hd v hv).1
    · have hso : IsOpen {x | x ∈ e.source ∧ (e x).im < s} :=
        e.isOpen_inter_preimage (isOpen_lt Complex.continuous_im continuous_const)
      have hsrc : (e.restr {x | x ∈ e.source ∧ (e x).im < s}).source =
          {x | x ∈ e.source ∧ (e x).im < s} := by
        rw [e.restr_source' _ hso]
        exact inter_eq_right.2 fun x hx => hx.1
      refine ⟨e.restr {x | x ∈ e.source ∧ (e x).im < s}, ?_, he0, ?_⟩
      · rw [hsrc]
        refine ⟨hae, ?_⟩
        rw [he0]
        exact hs
      · rw [image_inter_source_eq_iff, hsrc]
        intro x hx
        rw [mem_star_insert_iff]
        exact hK' x hx.1 hx.2

/-- **The corner chart of a half-planar chart.**  A half-planar chart `e` at `a` in which `K₀`
is, off `a`, a star with at least one ray, with rays into the open half-plane and none along the
two diagonals, `α` and `β` are the rays `re z = im z ≥ 0` and `re z = -im z ≥ 0` and `B` is the
cone between them gives a corner chart, if `K₀` is closed: the chart followed by the inclusion
of the half-plane, with the inverse of the chart on the closed upper half-plane. -/
theorem isCornerChart_of_halfPlanar {B K₀ α β : Set S} {a : S} {dirs : Finset ℂ}
    (e : OpenPartialHomeomorph S halfPlane) (hae : a ∈ e.source) (he0 : (e a : ℂ) = 0)
    (hd : ∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) (hd' : ∀ w ∈ dirs, 0 < w.im)
    (hne : dirs.Nonempty) (hK₀ : IsClosed K₀)
    (hK : e '' ((K₀ \ {a}) ∩ e.source) =
      (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target)
    (hα : e '' (α ∩ e.source) =
      (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hβ : e '' (β ∩ e.source) =
      (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hB : e '' (B ∩ e.source) =
      (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target) :
    ∃ (g : ℂ → S) (s₀ : ℝ),
      IsCornerChart B K₀ α β a dirs e.source (fun x => (e x : ℂ)) g s₀ := by
  classical
  rw [image_inter_source_eq_iff] at hK hα hβ hB
  have h0t : e a ∈ e.target := e.map_source hae
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 e.open_target (e a) h0t
  have hball : ∀ z : halfPlane, ‖(z : ℂ)‖ < ε → z ∈ e.target := fun z hz => hεt (by
    rw [mem_ball, Subtype.dist_eq, he0, dist_zero_right]
    exact hz)
  have hs₀ : 0 < ε / 3 := by positivity
  have him : ∀ z ∈ cone (ε / 3), 0 ≤ z.im := fun z hz => (abs_nonneg _).trans hz.1
  have hcone : ∀ z ∈ cone (ε / 3), ∀ h : 0 ≤ z.im, (⟨z, h⟩ : halfPlane) ∈ e.target :=
    fun z hz h => hball ⟨z, h⟩ (by
      have := norm_lt_of_mem_cone hs₀ hz
      change ‖z‖ < ε
      linarith)
  -- the inverse on the closed upper half-plane
  obtain ⟨g, hg⟩ : ∃ g : ℂ → S, ∀ (z : ℂ) (h : 0 ≤ z.im), g z = e.symm ⟨z, h⟩ :=
    ⟨fun z => if h : 0 ≤ z.im then e.symm ⟨z, h⟩ else a, fun z h => dif_pos h⟩
  -- the corner lies on `K₀`: it is a limit of points of a ray
  have haK : a ∈ K₀ := by
    obtain ⟨w, hw⟩ := hne
    rw [← hK₀.closure_eq, mem_closure_iff_nhds]
    intro N hN
    have hN' : e.symm ⁻¹' N ∈ 𝓝 (e a) :=
      e.continuousAt_symm h0t ((e.left_inv hae).symm ▸ hN)
    obtain ⟨δ, hδ, hδN⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem hN' (e.open_target.mem_nhds h0t))
    have hn := norm_ofReal_mul_of_norm_eq_one hδ (hd w hw).1
    have hzim : 0 ≤ (((δ / 2 : ℝ) : ℂ) * w).im := by
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg (by positivity) (hd' w hw).le
    have hz : (⟨((δ / 2 : ℝ) : ℂ) * w, hzim⟩ : halfPlane) ∈ ball (e a) δ := by
      rw [mem_ball, Subtype.dist_eq, he0, dist_zero_right]
      change ‖((δ / 2 : ℝ) : ℂ) * w‖ < δ
      rw [hn]
      linarith
    have hz0 : ((δ / 2 : ℝ) : ℂ) * w ≠ 0 := fun h => by
      rw [h, norm_zero] at hn
      linarith
    have hzt := (hδN hz).2
    have hx := (hK _ (e.map_target hzt)).2 (by
      rw [e.right_inv hzt]
      exact ⟨⟨w, hw, δ / 2, by positivity, rfl⟩, hz0⟩)
    exact ⟨e.symm _, (hδN hz).1, hx.1⟩
  refine ⟨g, ε / 3, ⟨e.open_source, hae, he0,
    continuous_subtype_val.comp_continuousOn e.continuousOn,
    fun x hx y hy hxy => e.injOn hx hy (Subtype.ext hxy), hs₀, ?_, ?_, ?_, ?_,
    fun w hw => (hd w hw).2, ?_, hα, hβ, hB, ?_⟩⟩
  · -- continuity of the inverse
    rw [continuousOn_iff_continuous_domRestrict]
    have hι : Continuous fun z : cone (ε / 3) => (⟨z.1, him z.1 z.2⟩ : halfPlane) :=
      Continuous.subtype_mk continuous_subtype_val _
    have hres : (cone (ε / 3)).domRestrict g = fun z => e.symm ⟨z.1, him z.1 z.2⟩ :=
      funext fun z => hg z.1 _
    rw [hres]
    exact e.continuousOn_symm.comp_continuous hι fun z => hcone z.1 z.2 _
  · intro z hz
    rw [hg z (him z hz)]
    exact e.map_target (hcone z hz _)
  · intro z hz
    rw [hg z (him z hz), e.right_inv (hcone z hz _)]
  · -- the chart over the open upper half-plane
    exact ⟨e.trans upperChart, rfl, fun x _ => rfl⟩
  · -- the star
    intro x hx
    by_cases hxa : x = a
    · rw [hxa]
      rw [he0]
      exact iff_of_true haK (zero_mem_star_of_nonempty hne)
    · have hne0 : (e x : ℂ) ≠ 0 := fun h =>
        hxa (e.injOn hx hae (Subtype.ext (h.trans he0.symm)))
      exact ⟨fun hxK => ((hK x hx).1 ⟨hxK, hxa⟩).1, fun hxs => ((hK x hx).2 ⟨hxs, hne0⟩).1⟩
  · -- one more ray
    intro K' u s hs hu hu' hK'
    refine ⟨insert u dirs, Finset.insert_nonempty u dirs, fun v hv => ?_,
      Or.inr ⟨fun v hv => ?_, ?_⟩⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact (hd v hv).1
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu'
      · exact hd' v hv
    · have hso : IsOpen {x | x ∈ e.source ∧ (e x : ℂ).im < s} :=
        e.isOpen_inter_preimage
          (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const)
      have hsrc : (e.restr {x | x ∈ e.source ∧ (e x : ℂ).im < s}).source =
          {x | x ∈ e.source ∧ (e x : ℂ).im < s} := by
        rw [e.restr_source' _ hso]
        exact inter_eq_right.2 fun x hx => hx.1
      refine ⟨e.restr {x | x ∈ e.source ∧ (e x : ℂ).im < s}, ?_, he0, ?_⟩
      · rw [hsrc]
        refine ⟨hae, ?_⟩
        rw [he0]
        exact hs
      · rw [image_inter_source_eq_iff, hsrc]
        intro x hx
        change x ∈ K' ↔ (e x : ℂ) ∈ star (insert u dirs)
        rw [mem_star_insert_iff]
        exact hK' x hx.1 hx.2

/-- **Corner charts at a corner of a sweep, from a common star chart.**  Let the corner `a` of
a sweep have a chart, planar or half-planar, in which the rest `K₀` of the diagram is a star off
`a`, the arcs `α`, `β` are the rays `re z = im z ≥ 0` and `re z = -im z ≥ 0` and the lens is the
cone between them.  Then either `a` has a neighbourhood which contains no other point of `K₀`
(the star has no ray), or there is a corner chart at `a`. -/
theorem IsSweep.exists_isCornerChart_of_star_chart {M B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b)
    (hstar : ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      ((∃ e : OpenPartialHomeomorph S ℂ, a ∈ e.source ∧ e a = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target) ∨
        ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane, a ∈ e.source ∧
          (e a : ℂ) = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target))) :
    (∃ U ∈ 𝓝 a, K₀ ∩ U ⊆ {a}) ∨
      ∃ (dirs : Finset ℂ) (W : Set S) (f : S → ℂ) (g : ℂ → S) (s₀ : ℝ),
        IsCornerChart B K₀ α β a dirs W f g s₀ := by
  obtain ⟨dirs, hd, hch⟩ := hstar
  rcases dirs.eq_empty_or_nonempty with rfl | hne
  · -- no ray: the corner is not a limit of other points of `K₀`
    left
    rcases hch with ⟨e, hae, -, hK, -⟩ | ⟨-, e, hae, -, hK, -⟩
    · refine ⟨e.source, e.open_source.mem_nhds hae, ?_⟩
      rintro x ⟨hxK, hxe⟩
      by_contra hxa
      have hx : e x ∈ (star ∅ \ {0}) ∩ e.target := hK ▸ mem_image_of_mem e ⟨⟨hxK, hxa⟩, hxe⟩
      obtain ⟨⟨⟨v, hv, -⟩, -⟩, -⟩ := hx
      exact absurd hv (Finset.notMem_empty v)
    · refine ⟨e.source, e.open_source.mem_nhds hae, ?_⟩
      rintro x ⟨hxK, hxe⟩
      by_contra hxa
      have hx : e x ∈ (fun z : halfPlane => (z : ℂ)) ⁻¹' (star ∅ \ {0}) ∩ e.target :=
        hK ▸ mem_image_of_mem e ⟨⟨hxK, hxa⟩, hxe⟩
      obtain ⟨⟨⟨v, hv, -⟩, -⟩, -⟩ := hx
      exact absurd hv (Finset.notMem_empty v)
  · right
    rcases hch with ⟨e, hae, he0, hK, hα, hβ, hB⟩ | ⟨hd', e, hae, he0, hK, hα, hβ, hB⟩
    · obtain ⟨s₀, hC⟩ := isCornerChart_of_planar e hae he0 hd hne h.closed hK hα hβ hB
      exact ⟨dirs, _, _, _, s₀, hC⟩
    · obtain ⟨g, s₀, hC⟩ :=
        isCornerChart_of_halfPlanar e hae he0 hd hd' hne h.closed hK hα hβ hB
      exact ⟨dirs, _, _, g, s₀, hC⟩

/-- **The chain at a corner, from a common star chart and the chain in a corner chart.**  A
statement about arcs `α₁` and lenses `B₁ ⊆ B` which nothing of `K₀` enters at the corner `a`
holds at a corner with a common star chart as soon as it holds whenever there is a corner
chart: if the star has no ray, the arc `α` and the lens `B` themselves will do. -/
theorem IsSweep.exists_corner_chain_of_star_chart {M B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) {P : Set S → Prop} (h0 : P α)
    (hstar : ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      ((∃ e : OpenPartialHomeomorph S ℂ, a ∈ e.source ∧ e a = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target) ∨
        ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane, a ∈ e.source ∧
          (e a : ℂ) = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target)))
    (hchain : ∀ (dirs : Finset ℂ) (W : Set S) (f : S → ℂ) (g : ℂ → S) (s₀ : ℝ),
      IsCornerChart B K₀ α β a dirs W f g s₀ →
      ∃ α₁ B₁ : Set S, P α₁ ∧ IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧
        ∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a}) :
    ∃ α₁ B₁ : Set S, P α₁ ∧ IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧
      ∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a} := by
  rcases h.exists_isCornerChart_of_star_chart hstar with ⟨U, hU, hKU⟩ | ⟨dirs, W, f, g, s₀, hC⟩
  · exact ⟨α, B, h0, h, subset_rfl, U, hU, fun x hx => hKU ⟨hx.1.1, hx.2⟩⟩
  · exact hchain dirs W f g s₀ hC

end MarkedSurface
