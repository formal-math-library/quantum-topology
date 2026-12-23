/-
Round circles in the plane with finitely many points removed.
-/
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Surface.PuncturedDisc
import Mathlib.Topology.UnitInterval

/-!
# Round circles in a finitely punctured plane

Let `U` be the plane with finitely many points, the punctures, removed, and let a round circle
lie in `U`.  The closed unit disc without its centre has a closed embedding into `U` that maps
the unit circle onto the given circle exactly when one puncture lies inside the circle, or all
punctures lie inside it (`Surface.PuncturedPlane.exists_isClosedEmbedding_iff`).  In the first
case the image is the round disc without that puncture; in the second it is the outside of
the circle, a punctured disc around the point at infinity.

The proof of the forward direction shows that the punctured disc converges to a single puncture
at its missing centre, fills the centre in, and quotes `Surface.Disc.range_eq_closedBall`; the
outside is reduced to the inside by the inversion in the circle.

The last two sections treat round circles as curves of an arbitrary subset `U` of the plane:
a round circle in `U` bounds an embedded closed disc of `U` exactly when the round disc lies in
`U` (`Surface.PuncturedPlane.exists_isEmbedding_closedBall_iff`), and two round circles are the
boundary circles of an embedded closed annulus only if they are nested, the annulus being the
closed region between them (`Surface.PuncturedPlane.range_annulus`,
`Surface.PuncturedPlane.nested_of_annulus`).
-/

open Topology Metric Set Filter

namespace Surface.PuncturedPlane

/-- The open unit disc of the complex plane without its centre is preconnected. -/
theorem isPreconnected_punctured_ball : IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  have h : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h0, hr⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h0, hr⟩, mem_univ _⟩, ?_⟩
      simp
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, hr⟩, -⟩, rfl⟩
      have : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h0.le]
      show 0 < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < 1
      rw [this]
      exact ⟨h0, hr⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- The centre of the closed unit disc is a limit of other points of the disc. -/
theorem zero_mem_closure_punctured_closedBall :
    (0 : ℂ) ∈ closure (closedBall (0 : ℂ) 1 \ {0}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hm : 0 < min ε 1 / 2 := by positivity
  refine ⟨((min ε 1 / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hm.le]
    linarith [min_le_right ε 1]
  · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
    exact hm.ne'
  · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg hm.le]
    linarith [min_le_left ε 1]

/-- Let `g` embed the closed unit disc without its centre in the plane, with values in a compact
set, and let `V` be a finite set such that the image of `g` together with `V` is closed.  Then
`g` converges to a point of `V` at the missing centre. -/
theorem tendsto_puncture {V : Set ℂ} (hV : V.Finite)
    {g : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ} (hg : IsEmbedding g)
    (hcl : IsClosed (range g ∪ V)) {K : Set ℂ} (hK : IsCompact K) (hgK : ∀ z, g z ∈ K) :
    ∃ v ∈ V, Tendsto g
      (comap (Subtype.val : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ) (𝓝 0)) (𝓝 v) := by
  set F : Filter ↥(closedBall (0 : ℂ) 1 \ {0}) := comap Subtype.val (𝓝 (0 : ℂ)) with hF
  have hne : F.NeBot := mem_closure_iff_comap_neBot.1 zero_mem_closure_punctured_closedBall
  have hle : map g F ≤ 𝓟 K := by
    rw [le_principal_iff, mem_map]
    exact univ_mem' hgK
  have hclV : ∀ y, ClusterPt y (map g F) → y ∈ V := by
    intro y hy
    have hy1 : y ∈ closure (range g) := by
      refine mem_closure_iff_clusterPt.2 (hy.mono ?_)
      rw [le_principal_iff, mem_map]
      exact univ_mem' fun z => mem_range_self z
    have hy2 : y ∈ range g ∪ V := closure_minimal subset_union_left hcl hy1
    rcases hy2 with ⟨z, rfl⟩ | hyV
    · exfalso
      have hz : ClusterPt z F := hg.isInducing.mapClusterPt_iff.1 hy
      have h1 : (𝓝 z ⊓ F).map Subtype.val ≤ 𝓝 (z : ℂ) ⊓ 𝓝 0 :=
        le_inf ((map_mono inf_le_left).trans continuous_subtype_val.continuousAt)
          ((map_mono inf_le_right).trans map_comap_le)
      have := hz.neBot
      have h2 : (𝓝 (z : ℂ) ⊓ 𝓝 0).NeBot := NeBot.mono (map_neBot) h1
      exact z.2.2 (eq_of_nhds_neBot h2)
    · exact hyV
  obtain ⟨v, -, hv⟩ := hK.exists_clusterPt hle
  have hvV := hclV v hv
  refine ⟨v, hvV, ?_⟩
  refine hK.le_nhds_of_unique_clusterPt (le_principal_iff.1 hle) ?_
  intro w _ hw
  by_contra hwv
  have hwV := hclV w hw
  obtain ⟨O₁, O₂, hO₁, hO₂, hvO, hVO, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := v))
      (hV.subset sdiff_subset).isCompact
      (disjoint_singleton_left.2 (fun h : v ∈ V \ {v} => h.2 rfl))
  have hVO' : V ⊆ O₁ ∪ O₂ := by
    intro y hy
    by_cases hyv : y = v
    · exact Or.inl (hvO hyv)
    · exact Or.inr (hVO ⟨hy, hyv⟩)
  have hev : O₁ ∪ O₂ ∈ map g F := by
    by_contra hnot
    rw [Filter.mem_iff_inf_principal_compl] at hnot
    have : NeBot (map g F ⊓ 𝓟 (O₁ ∪ O₂)ᶜ) := ⟨hnot⟩
    obtain ⟨y, -, hy⟩ := hK.exists_clusterPt
      (f := map g F ⊓ 𝓟 (O₁ ∪ O₂)ᶜ) (inf_le_left.trans hle)
    have hyV := hclV y (hy.mono inf_le_left)
    have hyc : y ∈ (O₁ ∪ O₂)ᶜ := by
      have := mem_closure_iff_clusterPt.2 (hy.mono inf_le_right)
      rwa [IsClosed.closure_eq (hO₁.union hO₂).isClosed_compl] at this
    exact hyc (hVO' hyV)
  obtain ⟨t, ht, hts⟩ := mem_comap.1 (mem_map.1 hev)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
  let T : Set ↥(closedBall (0 : ℂ) 1 \ {0}) := {z | ‖(z : ℂ)‖ ≤ min (ε / 2) 1}
  have hT : IsPreconnected T := by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    have hval : Subtype.val '' T = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ min (ε / 2) 1} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨norm_pos_iff.2 w.2.2, hw⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨z, mem_closedBall_zero_iff.2 (h1.trans (min_le_right _ _)), norm_pos_iff.1 h0⟩,
          h1, rfl⟩
    rw [hval]
    exact PuncturedDisc.isPreconnected_punctured_closedBall _
  have hTF : T ∈ F := by
    have hpos : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
    refine mem_comap.2 ⟨closedBall 0 (min (ε / 2) 1), closedBall_mem_nhds _ hpos, ?_⟩
    intro z hz
    exact mem_closedBall_zero_iff.1 hz
  have hTg : g '' T ⊆ O₁ ∪ O₂ := by
    rintro _ ⟨z, hz, rfl⟩
    refine hts (hεt ?_)
    rw [mem_ball_zero_iff]
    have hz' : ‖(z : ℂ)‖ ≤ min (ε / 2) 1 := hz
    linarith [min_le_left (ε / 2) 1]
  have hgT : IsPreconnected (g '' T) := hT.image g hg.continuous.continuousOn
  have h1 : (g '' T ∩ O₁).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := hv.neBot.nonempty_of_mem
      (inter_mem_inf (hO₁.mem_nhds (hvO rfl)) (image_mem_map hTF))
    exact ⟨y, hy2, hy1⟩
  have h2 : (g '' T ∩ O₂).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := hw.neBot.nonempty_of_mem
      (inter_mem_inf (hO₂.mem_nhds (hVO ⟨hwV, hwv⟩)) (image_mem_map hTF))
    exact ⟨y, hy2, hy1⟩
  obtain ⟨y, -, hy1, hy2⟩ := hgT O₁ O₂ hO₁ hO₂ hTg h1 h2
  exact (disjoint_left.1 hdisj) hy1 hy2

/-- A continuous injective map of the closed unit disc without its centre into the plane which
maps the unit circle onto a round circle takes all its values on one side of that circle:
inside or on it, or else outside or on it. -/
theorem inside_or_outside {g : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ} (hg : Continuous g)
    (hinj : Function.Injective g) {c : ℂ} {r : ℝ}
    (hbd : g '' {z | ‖(z : ℂ)‖ = 1} = sphere c r) :
    (∀ z, g z ∈ closedBall c r) ∨ ∀ z, g z ∈ (ball c r)ᶜ := by
  let T : Set ↥(closedBall (0 : ℂ) 1 \ {0}) := {z | ‖(z : ℂ)‖ < 1}
  have hT : IsPreconnected T := by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    have hval : Subtype.val '' T = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨norm_pos_iff.2 w.2.2, hw⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨z, mem_closedBall_zero_iff.2 h1.le, norm_pos_iff.1 h0⟩, h1, rfl⟩
    rw [hval]
    exact isPreconnected_punctured_ball
  have hne : ∀ z ∈ T, dist (g z) c ≠ r := by
    intro z hz h
    have hmem : g z ∈ g '' {z | ‖(z : ℂ)‖ = 1} := by
      rw [hbd]
      exact h
    obtain ⟨w, hw, hwz⟩ := hmem
    rw [hinj hwz] at hw
    exact (ne_of_lt hz) hw
  have hcont : ContinuousOn (fun z => dist (g z) c) T := (hg.dist continuous_const).continuousOn
  have hcircle : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), ¬ ‖(z : ℂ)‖ < 1 → dist (g z) c = r := by
    intro z hz
    have h1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2.1) (not_lt.1 hz)
    have hmem : g z ∈ sphere c r := by
      rw [← hbd]
      exact ⟨z, h1, rfl⟩
    exact mem_sphere.1 hmem
  by_cases hex : ∃ z ∈ T, dist (g z) c < r
  · left
    obtain ⟨z₀, hz₀, hlt⟩ := hex
    intro z
    rw [mem_closedBall]
    by_cases hz : ‖(z : ℂ)‖ < 1
    · by_contra hgt
      rw [not_le] at hgt
      obtain ⟨w, hw, hwr⟩ := hT.intermediate_value hz₀ hz hcont ⟨hlt.le, hgt.le⟩
      exact hne w hw hwr
    · exact (hcircle z hz).le
  · right
    intro z
    rw [mem_compl_iff, mem_ball, not_lt]
    by_cases hz : ‖(z : ℂ)‖ < 1
    · exact not_lt.1 fun h => hex ⟨z, hz, h⟩
    · exact (hcircle z hz).ge

/-- Let `g` embed the closed unit disc without its centre in the plane, off a finite set `V`,
so that the image of `g` together with `V` is closed.  If `g` maps the unit circle onto the
round circle of centre `c` and radius `r` and takes its values in the closed round disc, then
its image is the closed round disc without one point, and this point belongs to `V`. -/
theorem insert_range_eq_closedBall {V : Set ℂ} (hV : V.Finite)
    {g : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ} (hg : IsEmbedding g) (hgV : ∀ z, g z ∉ V)
    (hcl : IsClosed (range g ∪ V)) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hbd : g '' {z | ‖(z : ℂ)‖ = 1} = sphere c r) (hin : ∀ z, g z ∈ closedBall c r) :
    ∃ v ∈ V, insert v (range g) = closedBall c r := by
  obtain ⟨v, hvV, hv⟩ := tendsto_puncture hV hg hcl (isCompact_closedBall c r) hin
  refine ⟨v, hvV, ?_⟩
  let G : closedBall (0 : ℂ) 1 → ℂ := fun z => if h : (z : ℂ) = 0 then v else g ⟨z, z.2, h⟩
  have hG0 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 0 → G z = v := fun z h => dif_pos h
  have hG1 : ∀ (z : closedBall (0 : ℂ) 1) (h : (z : ℂ) ≠ 0), G z = g ⟨z, z.2, h⟩ :=
    fun z h => dif_neg h
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : (z : ℂ) = 0
    · rw [ContinuousAt, hG0 z hz, Metric.tendsto_nhds]
      intro ε hε
      have h1 : g ⁻¹' (ball v ε) ∈
          comap (Subtype.val : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ) (𝓝 0) :=
        hv (ball_mem_nhds v hε)
      obtain ⟨t, ht, hts⟩ := mem_comap.1 h1
      have h2 : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' t ∈ 𝓝 z :=
        continuous_subtype_val.continuousAt (by rw [hz]; exact ht)
      filter_upwards [h2] with x hx
      by_cases hx0 : (x : ℂ) = 0
      · rw [hG0 x hx0, dist_self]
        exact hε
      · rw [hG1 x hx0]
        exact hts hx
    · have hopen : IsOpen {x : closedBall (0 : ℂ) 1 | (x : ℂ) ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      have hcont : ContinuousOn G {x : closedBall (0 : ℂ) 1 | (x : ℂ) ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hres : ({x : closedBall (0 : ℂ) 1 | (x : ℂ) ≠ 0}).domRestrict G =
            fun x : {x : closedBall (0 : ℂ) 1 | (x : ℂ) ≠ 0} => g ⟨(x.1 : ℂ), x.1.2, x.2⟩ :=
          funext fun x => hG1 x.1 x.2
        rw [hres]
        exact hg.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      exact hcont.continuousAt (hopen.mem_nhds hz)
  have hGi : Function.Injective G := by
    intro z z' h
    by_cases hz : (z : ℂ) = 0 <;> by_cases hz' : (z' : ℂ) = 0
    · exact Subtype.ext (hz.trans hz'.symm)
    · rw [hG0 z hz, hG1 z' hz'] at h
      exact absurd (h ▸ hvV) (hgV _)
    · rw [hG1 z hz, hG0 z' hz'] at h
      exact absurd (h.symm ▸ hvV) (hgV _)
    · rw [hG1 z hz, hG1 z' hz'] at h
      exact Subtype.ext (Subtype.mk.inj (hg.injective h))
  have hGb : G '' {z | ‖(z : ℂ)‖ = 1} = sphere c r := by
    rw [← hbd]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : (z : ℂ) ≠ 0 := by
        intro h
        have hz1 : ‖(z : ℂ)‖ = 1 := hz
        rw [h, norm_zero] at hz1
        exact zero_ne_one hz1
      exact ⟨⟨z, z.2, hz0⟩, hz, (hG1 z hz0).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, z.2.1⟩, hz, hG1 ⟨z, z.2.1⟩ z.2.2⟩
  rw [← Surface.Disc.range_eq_closedBall hGc hGi hr hGb]
  ext y
  constructor
  · rintro (rfl | ⟨z, rfl⟩)
    · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, hG0 _ rfl⟩
    · exact ⟨⟨z, z.2.1⟩, hG1 ⟨z, z.2.1⟩ z.2.2⟩
  · rintro ⟨z, rfl⟩
    by_cases hz : (z : ℂ) = 0
    · exact Or.inl (hG0 z hz)
    · exact Or.inr ⟨⟨z, z.2, hz⟩, (hG1 z hz).symm⟩

/-- The inversion in the circle of centre `c` and radius `r`, in the holomorphic form
`y ↦ c + r² / (y - c)`: it maps the circle onto itself and exchanges its two sides. -/
noncomputable def inversion (c : ℂ) (r : ℝ) (y : ℂ) : ℂ := c + (r : ℂ) ^ 2 / (y - c)

/-- The inversion divides `r²` by the distance to the centre. -/
theorem dist_inversion (c : ℂ) (r : ℝ) (y : ℂ) :
    dist (inversion c r y) c = r ^ 2 / dist y c := by
  rw [inversion, dist_eq_norm, add_sub_cancel_left, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, dist_eq_norm]

/-- The inversion does not take the value `c` away from `c`. -/
theorem inversion_ne {c : ℂ} {r : ℝ} (hr : r ≠ 0) {y : ℂ} (hy : y ≠ c) : inversion c r y ≠ c := by
  intro h
  have h1 : dist (inversion c r y) c = 0 := by rw [h, dist_self]
  rw [dist_inversion] at h1
  have h2 : 0 < r ^ 2 / dist y c := div_pos (by positivity) (dist_pos.2 hy)
  exact h2.ne' h1

/-- The inversion is an involution away from its centre. -/
theorem inversion_inversion {c : ℂ} {r : ℝ} (hr : r ≠ 0) {y : ℂ} (hy : y ≠ c) :
    inversion c r (inversion c r y) = y := by
  have h1 : y - c ≠ 0 := sub_ne_zero.2 hy
  have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  simp only [inversion, add_sub_cancel_left]
  field_simp
  ring

/-- The inversion is continuous away from its centre. -/
theorem continuousOn_inversion (c : ℂ) (r : ℝ) : ContinuousOn (inversion c r) {y | y ≠ c} :=
  continuousOn_const.add
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun _ hy => sub_ne_zero.2 hy)

/-- Let `g` embed the closed unit disc without its centre in the plane, off a finite set `V`,
so that the image of `g` together with `V` is closed.  If `g` maps the unit circle onto the
round circle of centre `c` and radius `r` and takes no value inside that circle, then its image
is the whole outside of the circle, together with the circle. -/
theorem range_eq_compl_ball {V : Set ℂ} (hV : V.Finite)
    {g : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ} (hg : IsEmbedding g) (hgV : ∀ z, g z ∉ V)
    (hcl : IsClosed (range g ∪ V)) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hbd : g '' {z | ‖(z : ℂ)‖ = 1} = sphere c r) (hout : ∀ z, g z ∈ (ball c r)ᶜ) :
    range g = (ball c r)ᶜ := by
  have hr0 : r ≠ 0 := hr.ne'
  have hnc : ∀ y : ℂ, y ∈ (ball c r)ᶜ → y ≠ c := by
    rintro y hy rfl
    exact hy (mem_ball_self hr)
  have hgc : ∀ z, g z ≠ c := fun z => hnc _ (hout z)
  have hle : ∀ y : ℂ, y ∈ (ball c r)ᶜ → inversion c r y ∈ closedBall c r := by
    intro y hy
    have hy' : r ≤ dist y c := not_lt.1 hy
    rw [mem_closedBall, dist_inversion, div_le_iff₀ (lt_of_lt_of_le hr hy')]
    nlinarith
  -- the inverted embedding
  let J : {y : ℂ // y ≠ c} → {y : ℂ // y ≠ c} := fun y => ⟨inversion c r y, inversion_ne hr0 y.2⟩
  have hJc : Continuous J :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 (continuousOn_inversion c r)) _
  have hJJ : Function.LeftInverse J J := fun y => Subtype.ext (inversion_inversion hr0 y.2)
  have hJ : IsEmbedding J := IsEmbedding.of_leftInverse hJJ hJc hJc
  have hg' : IsEmbedding (fun z => inversion c r (g z)) :=
    IsEmbedding.subtypeVal.comp (hJ.comp (hg.codRestrict {y : ℂ | y ≠ c} hgc))
  let V' : Set ℂ := insert c (inversion c r '' (V ∩ (ball c r)ᶜ))
  have hV' : V'.Finite := ((hV.subset inter_subset_left).image _).insert c
  have hg'V' : ∀ z, inversion c r (g z) ∉ V' := by
    rintro z (h | ⟨v, ⟨hvV, hvout⟩, hv⟩)
    · exact inversion_ne hr0 (hgc z) h
    · have h1 : inversion c r (inversion c r v) = inversion c r (inversion c r (g z)) := by
        rw [hv]
      rw [inversion_inversion hr0 (hnc v hvout), inversion_inversion hr0 (hgc z)] at h1
      exact hgV z (h1 ▸ hvV)
  have hcl' : IsClosed (range (fun z => inversion c r (g z)) ∪ V') := by
    have hE : IsClosed ((range g ∪ V) ∩ (ball c r)ᶜ) := hcl.inter isOpen_ball.isClosed_compl
    have hopen : IsOpen ({y : ℂ | y ≠ c} ∩ inversion c r ⁻¹' ((range g ∪ V) ∩ (ball c r)ᶜ)ᶜ) :=
      (continuousOn_inversion c r).isOpen_inter_preimage isOpen_ne hE.isOpen_compl
    have heq : (range (fun z => inversion c r (g z)) ∪ V')ᶜ =
        {y : ℂ | y ≠ c} ∩ inversion c r ⁻¹' ((range g ∪ V) ∩ (ball c r)ᶜ)ᶜ := by
      ext y
      constructor
      · intro hy
        have hyc : y ≠ c := fun h => hy (Or.inr (Or.inl h))
        refine ⟨hyc, ?_⟩
        rintro ⟨hjy | hjy, hjout⟩
        · obtain ⟨z, hz⟩ := hjy
          refine hy (Or.inl ⟨z, ?_⟩)
          show inversion c r (g z) = y
          rw [hz, inversion_inversion hr0 hyc]
        · refine hy (Or.inr (Or.inr ⟨inversion c r y, ⟨hjy, hjout⟩, ?_⟩))
          exact inversion_inversion hr0 hyc
      · rintro ⟨hyc, hy⟩ (⟨z, rfl⟩ | rfl | ⟨v, ⟨hvV, hvout⟩, rfl⟩)
        · refine hy ⟨Or.inl ⟨z, ?_⟩, ?_⟩
          · exact (inversion_inversion hr0 (hgc z)).symm
          · show inversion c r (inversion c r (g z)) ∈ (ball c r)ᶜ
            rw [inversion_inversion hr0 (hgc z)]
            exact hout z
        · exact hyc rfl
        · refine hy ⟨Or.inr ?_, ?_⟩
          · show inversion c r (inversion c r v) ∈ V
            rw [inversion_inversion hr0 (hnc v hvout)]
            exact hvV
          · show inversion c r (inversion c r v) ∈ (ball c r)ᶜ
            rw [inversion_inversion hr0 (hnc v hvout)]
            exact hvout
    rw [← isOpen_compl_iff, heq]
    exact hopen
  have hsph : inversion c r '' sphere c r = sphere c r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sphere, dist_inversion, mem_sphere.1 hx]
      field_simp
    · intro hy
      have hyc : y ≠ c := by
        rintro rfl
        rw [mem_sphere, dist_self] at hy
        exact hr0 hy.symm
      refine ⟨inversion c r y, ?_, inversion_inversion hr0 hyc⟩
      rw [mem_sphere, dist_inversion, mem_sphere.1 hy]
      field_simp
  have hbd' : (fun z => inversion c r (g z)) '' {z | ‖(z : ℂ)‖ = 1} = sphere c r := by
    rw [← hsph, ← hbd, image_image]
  obtain ⟨v', -, hins⟩ := insert_range_eq_closedBall hV' hg' hg'V' hcl' hr hbd'
    (fun z => hle _ (hout z))
  have hv'c : v' = c := by
    have hc : c ∈ insert v' (range fun z => inversion c r (g z)) := by
      rw [hins]
      exact mem_closedBall_self hr.le
    rcases hc with h | ⟨z, hz⟩
    · exact h.symm
    · exact absurd hz (inversion_ne hr0 (hgc z))
  rw [hv'c] at hins
  refine Subset.antisymm (range_subset_iff.2 hout) ?_
  intro y hy
  have hyc : y ≠ c := hnc y hy
  have hmem : inversion c r y ∈ insert c (range fun z => inversion c r (g z)) := by
    rw [hins]
    exact hle y hy
  rcases hmem with h | ⟨z, hz⟩
  · exact absurd h (inversion_ne hr0 hyc)
  · refine ⟨z, ?_⟩
    have hz' : inversion c r (g z) = inversion c r y := hz
    have h1 : inversion c r (inversion c r (g z)) = inversion c r (inversion c r y) := by
      rw [hz']
    rwa [inversion_inversion hr0 (hgc z), inversion_inversion hr0 hyc] at h1

/-- Let `U` be the plane with finitely many points removed, and let the round circle of centre
`c` and radius `r` lie in `U`.  If the closed unit disc without its centre has a closed
embedding in `U` that maps the unit circle onto this circle, then exactly one of the removed
points lies inside the circle, or all of them do. -/
theorem puncture_inside_of_isClosedEmbedding {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥U}
    (hf : IsClosedEmbedding f)
    (hC : f '' {z | ‖(z : ℂ)‖ = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r}) :
    (∃ v, Uᶜ ∩ ball c r = {v}) ∨ Uᶜ ⊆ ball c r := by
  have hg : IsEmbedding (fun z => (f z : ℂ)) := IsEmbedding.subtypeVal.comp hf.isEmbedding
  have hgV : ∀ z, (f z : ℂ) ∉ Uᶜ := fun z h => h (f z).2
  have hcl : IsClosed (range (fun z => (f z : ℂ)) ∪ Uᶜ) := by
    obtain ⟨T, hT, hTf⟩ := isClosed_induced_iff.1 hf.isClosed_range
    have heq : range (fun z => (f z : ℂ)) ∪ Uᶜ = T ∪ Uᶜ := by
      ext y
      constructor
      · rintro (⟨z, rfl⟩ | hy)
        · have hz : f z ∈ Subtype.val ⁻¹' T := by
            rw [hTf]
            exact mem_range_self z
          exact Or.inl hz
        · exact Or.inr hy
      · rintro (hy | hy)
        · by_cases hyU : y ∈ U
          · have hz : (⟨y, hyU⟩ : ↥U) ∈ range f := by
              rw [← hTf]
              exact hy
            obtain ⟨z, hz⟩ := hz
            exact Or.inl ⟨z, congrArg Subtype.val hz⟩
          · exact Or.inr hyU
        · exact Or.inr hy
    rw [heq]
    exact hT.union hU.isClosed
  have hbd : (fun z => (f z : ℂ)) '' {z | ‖(z : ℂ)‖ = 1} = sphere c r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmem : f z ∈ f '' {z | ‖(z : ℂ)‖ = 1} := ⟨z, hz, rfl⟩
      rw [hC] at hmem
      exact hmem
    · intro hy
      have hmem : (⟨y, hS hy⟩ : ↥U) ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
        rw [hC]
        exact hy
      obtain ⟨z, hz, hzy⟩ := hmem
      exact ⟨z, hz, congrArg Subtype.val hzy⟩
  rcases inside_or_outside hg.continuous hg.injective hbd with hin | hout
  · left
    obtain ⟨v, hvU, hins⟩ := insert_range_eq_closedBall hU hg hgV hcl hr hbd hin
    have hvb : v ∈ closedBall c r := by
      rw [← hins]
      exact mem_insert _ _
    refine ⟨v, ?_⟩
    ext y
    constructor
    · rintro ⟨hyU, hyb⟩
      have hy : y ∈ insert v (range fun z => (f z : ℂ)) := by
        rw [hins]
        exact ball_subset_closedBall hyb
      rcases hy with h | ⟨z, rfl⟩
      · exact h
      · exact absurd hyU (hgV z)
    · rintro rfl
      refine ⟨hvU, ?_⟩
      rw [mem_ball]
      refine lt_of_le_of_ne (mem_closedBall.1 hvb) fun h => ?_
      exact hvU (hS h)
  · right
    have hrange := range_eq_compl_ball hU hg hgV hcl hr hbd hout
    intro y hyU
    by_contra hyb
    have hy : y ∈ range fun z => (f z : ℂ) := by
      rw [hrange]
      exact hyb
    obtain ⟨z, rfl⟩ := hy
    exact hgV z hyU

/-- The outside of a round circle, with the circle, is a copy of the closed unit disc without its
centre: `z ↦ c + r / z`, with inverse `y ↦ r / (y - c)`. -/
noncomputable def outsideHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ↥(closedBall (0 : ℂ) 1 \ {0}) ≃ₜ ↥(ball c r)ᶜ where
  toFun z := ⟨c + (r : ℂ) / z, by
    have hz0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 z.2.2
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hr.le, le_div_iff₀ hz0]
    nlinarith⟩
  invFun y := ⟨(r : ℂ) / (y - c), by
    have hy : r ≤ dist (y : ℂ) c := not_lt.1 y.2
    have hy0 : 0 < dist (y : ℂ) c := lt_of_lt_of_le hr hy
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        ← dist_eq_norm, div_le_one hy0]
      exact hy
    · rw [mem_singleton_iff, div_eq_zero_iff, not_or]
      exact ⟨Complex.ofReal_ne_zero.2 hr.ne', sub_ne_zero.2 (dist_pos.1 hy0)⟩⟩
  left_inv z := by
    apply Subtype.ext
    have hz : (z : ℂ) ≠ 0 := z.2.2
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    show (r : ℂ) / (c + (r : ℂ) / z - c) = z
    rw [add_sub_cancel_left]
    field_simp
  right_inv y := by
    apply Subtype.ext
    have hy : (y : ℂ) - c ≠ 0 := by
      have hy' : r ≤ dist (y : ℂ) c := not_lt.1 y.2
      exact sub_ne_zero.2 (dist_pos.1 (lt_of_lt_of_le hr hy'))
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    show c + (r : ℂ) / ((r : ℂ) / ((y : ℂ) - c)) = y
    field_simp
    ring
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.add (continuous_const.div continuous_subtype_val fun z => z.2.2)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.div (continuous_subtype_val.sub continuous_const) fun y => by
      have hy' : r ≤ dist (y : ℂ) c := not_lt.1 y.2
      exact sub_ne_zero.2 (dist_pos.1 (lt_of_lt_of_le hr hy'))) _

/-- The coordinate of `outsideHomeomorph c hr z` is `c + r / z`. -/
theorem coe_outsideHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ↥(closedBall (0 : ℂ) 1 \ {0})) :
    (outsideHomeomorph c hr z : ℂ) = c + (r : ℂ) / z := rfl

/-- If all removed points lie inside a round circle, then the outside of the circle is the image
of a closed embedding of the closed unit disc without its centre which maps the unit circle
onto the given circle. -/
theorem exists_isClosedEmbedding_of_subset_ball {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hU : Uᶜ ⊆ ball c r) :
    ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥U, IsClosedEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r} := by
  have hsub : (ball c r)ᶜ ⊆ U := fun y hy => by
    by_contra hyU
    exact hy (hU hyU)
  have hcl : IsClosed (Subtype.val ⁻¹' (ball c r)ᶜ : Set ↥U) :=
    isOpen_ball.isClosed_compl.preimage continuous_subtype_val
  refine ⟨fun z => inclusion hsub (outsideHomeomorph c hr z),
    (IsClosedEmbedding.inclusion hsub hcl).comp (outsideHomeomorph c hr).isClosedEmbedding, ?_⟩
  have hdist : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}),
      dist (outsideHomeomorph c hr z : ℂ) c = r / ‖(z : ℂ)‖ := by
    intro z
    rw [coe_outsideHomeomorph, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖(z : ℂ)‖ = 1 := hz
    show dist (outsideHomeomorph c hr z : ℂ) c = r
    rw [hdist, hz1, div_one]
  · intro hx
    have hx' : dist (x : ℂ) c = r := hx
    have hxb : (x : ℂ) ∈ (ball c r)ᶜ := by
      rw [mem_compl_iff, mem_ball, not_lt, hx']
    refine ⟨(outsideHomeomorph c hr).symm ⟨x, hxb⟩, ?_, ?_⟩
    · have h1 := hdist ((outsideHomeomorph c hr).symm ⟨x, hxb⟩)
      rw [Homeomorph.apply_symm_apply] at h1
      have h2 : r / ‖(((outsideHomeomorph c hr).symm ⟨x, hxb⟩ :
          ↥(closedBall (0 : ℂ) 1 \ {0})) : ℂ)‖ = r := by
        rw [← h1]
        exact hx'
      have h3 : 0 < ‖(((outsideHomeomorph c hr).symm ⟨x, hxb⟩ :
          ↥(closedBall (0 : ℂ) 1 \ {0})) : ℂ)‖ :=
        norm_pos_iff.2 ((outsideHomeomorph c hr).symm ⟨x, hxb⟩).2.2
      show ‖(((outsideHomeomorph c hr).symm ⟨x, hxb⟩ : ↥(closedBall (0 : ℂ) 1 \ {0})) : ℂ)‖ = 1
      field_simp at h2
      linarith
    · apply Subtype.ext
      show ((outsideHomeomorph c hr ((outsideHomeomorph c hr).symm ⟨x, hxb⟩) : ↥(ball c r)ᶜ) : ℂ)
        = x
      rw [Homeomorph.apply_symm_apply]

/-- A closed round disc without a point `v` of its interior is a copy of the closed unit disc
without its centre: `z ↦ c + r * m z`, where `m` is the Möbius transformation of the unit disc
that moves `0` to `(v - c) / r`. -/
noncomputable def insideHomeomorph {c v : ℂ} {r : ℝ} (hv : v ∈ ball c r) :
    ↥(closedBall (0 : ℂ) 1 \ {0}) ≃ₜ ↥(closedBall c r \ {v}) :=
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hv)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hw : ‖(v - c) / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr, ← dist_eq_norm]
    exact mem_ball.1 hv
  have hw' : ‖-((v - c) / (r : ℂ))‖ < 1 := by rwa [norm_neg]
  have hu : ∀ y : ↥(closedBall c r \ {v}), ‖((y : ℂ) - c) / (r : ℂ)‖ ≤ 1 := fun y => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr, ← dist_eq_norm]
    exact mem_closedBall.1 y.2.1
  { toFun := fun z => ⟨c + (r : ℂ) * PuncturedDisc.moebius ((v - c) / (r : ℂ)) z, by
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
        have := PuncturedDisc.norm_moebius_le_one hw hz1
        nlinarith
      · intro h
        have h1 : PuncturedDisc.moebius ((v - c) / (r : ℂ)) z = (v - c) / (r : ℂ) := by
          rw [eq_div_iff hr']
          have h2 : c + (r : ℂ) * PuncturedDisc.moebius ((v - c) / (r : ℂ)) z = v := h
          linear_combination h2
        exact z.2.2 ((PuncturedDisc.moebius_eq_iff hw hz1).1 h1)⟩
    invFun := fun y => ⟨PuncturedDisc.moebius (-((v - c) / (r : ℂ))) (((y : ℂ) - c) / (r : ℂ)), by
      refine ⟨mem_closedBall_zero_iff.2 (PuncturedDisc.norm_moebius_le_one hw' (hu y)), ?_⟩
      intro h
      have h0 : PuncturedDisc.moebius (-((v - c) / (r : ℂ))) (((y : ℂ) - c) / (r : ℂ)) = 0 := h
      have h1 := PuncturedDisc.moebius_neg_moebius hw' (hu y)
      rw [neg_neg, h0] at h1
      have h2 : PuncturedDisc.moebius ((v - c) / (r : ℂ)) 0 = (v - c) / (r : ℂ) := by
        simp [PuncturedDisc.moebius]
      rw [h2] at h1
      have h3 : (y : ℂ) = v := by
        have h4 := congrArg (fun t : ℂ => t * (r : ℂ)) h1
        simp only [div_mul_cancel₀ _ hr'] at h4
        linear_combination -h4
      exact y.2.2 h3⟩
    left_inv := fun z => by
      apply Subtype.ext
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
      show PuncturedDisc.moebius (-((v - c) / (r : ℂ)))
        ((c + (r : ℂ) * PuncturedDisc.moebius ((v - c) / (r : ℂ)) z - c) / (r : ℂ)) = z
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr']
      exact PuncturedDisc.moebius_neg_moebius hw hz1
    right_inv := fun y => by
      apply Subtype.ext
      have h1 := PuncturedDisc.moebius_neg_moebius hw' (hu y)
      rw [neg_neg] at h1
      show c + (r : ℂ) * PuncturedDisc.moebius ((v - c) / (r : ℂ))
        (PuncturedDisc.moebius (-((v - c) / (r : ℂ))) (((y : ℂ) - c) / (r : ℂ))) = y
      rw [h1, mul_div_cancel₀ _ hr']
      ring
    continuous_toFun := Continuous.subtype_mk
      (continuous_const.add (continuous_const.mul
        ((PuncturedDisc.continuousOn_moebius hw).comp_continuous continuous_subtype_val
          fun z => z.2.1))) _
    continuous_invFun := Continuous.subtype_mk
      ((PuncturedDisc.continuousOn_moebius hw').comp_continuous
        ((continuous_subtype_val.sub continuous_const).div_const _)
        fun y => mem_closedBall_zero_iff.2 (hu y)) _ }

/-- The coordinate of `insideHomeomorph hv z` is `c + r * m z`, with `m` the Möbius
transformation of parameter `(v - c) / r`. -/
theorem coe_insideHomeomorph {c v : ℂ} {r : ℝ} (hv : v ∈ ball c r)
    (z : ↥(closedBall (0 : ℂ) 1 \ {0})) :
    (insideHomeomorph hv z : ℂ) = c + (r : ℂ) * PuncturedDisc.moebius ((v - c) / (r : ℂ)) z :=
  rfl

/-- The homeomorphism `insideHomeomorph` maps the unit circle onto the round circle. -/
theorem dist_insideHomeomorph_eq_iff {c v : ℂ} {r : ℝ} (hv : v ∈ ball c r)
    (z : ↥(closedBall (0 : ℂ) 1 \ {0})) :
    dist (insideHomeomorph hv z : ℂ) c = r ↔ ‖(z : ℂ)‖ = 1 := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hv)
  have hw : ‖(v - c) / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr, ← dist_eq_norm]
    exact mem_ball.1 hv
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2.1
  rw [coe_insideHomeomorph, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, ← PuncturedDisc.norm_moebius_eq_one_iff hw hz1]
  constructor
  · intro h
    have h1 : r * ‖PuncturedDisc.moebius ((v - c) / (r : ℂ)) z‖ = r * 1 := by rw [h, mul_one]
    exact mul_left_cancel₀ hr.ne' h1
  · intro h
    rw [h, mul_one]

/-- If exactly one removed point lies inside a round circle contained in `U`, then the closed
round disc without that point is the image of a closed embedding in `U` of the closed unit disc
without its centre, and the embedding maps the unit circle onto the given circle. -/
theorem exists_isClosedEmbedding_of_inter_ball_eq {U : Set ℂ} {c : ℂ} {r : ℝ}
    (hS : sphere c r ⊆ U) {v : ℂ} (hv : Uᶜ ∩ ball c r = {v}) :
    ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥U, IsClosedEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r} := by
  have hvm : v ∈ Uᶜ ∩ ball c r := by
    rw [hv]
    exact mem_singleton v
  have hsub : closedBall c r \ {v} ⊆ U := by
    rintro y ⟨hyb, hyv⟩
    by_contra hyU
    have hyb' : y ∈ ball c r := by
      rw [mem_ball]
      refine lt_of_le_of_ne (mem_closedBall.1 hyb) fun h => ?_
      exact hyU (hS h)
    have hy : y ∈ Uᶜ ∩ ball c r := ⟨hyU, hyb'⟩
    rw [hv] at hy
    exact hyv hy
  have hcl : IsClosed (Subtype.val ⁻¹' (closedBall c r \ {v}) : Set ↥U) := by
    have heq : (Subtype.val ⁻¹' (closedBall c r \ {v}) : Set ↥U) =
        Subtype.val ⁻¹' closedBall c r := by
      ext x
      constructor
      · exact fun hx => hx.1
      · intro hx
        refine ⟨hx, ?_⟩
        rintro (h : (x : ℂ) = v)
        exact hvm.1 (h ▸ x.2)
    rw [heq]
    exact isClosed_closedBall.preimage continuous_subtype_val
  refine ⟨fun z => inclusion hsub (insideHomeomorph hvm.2 z),
    (IsClosedEmbedding.inclusion hsub hcl).comp (insideHomeomorph hvm.2).isClosedEmbedding, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (dist_insideHomeomorph_eq_iff hvm.2 z).2 hz
  · intro hx
    have hx' : dist (x : ℂ) c = r := hx
    have hxb : (x : ℂ) ∈ closedBall c r \ {v} := by
      refine ⟨mem_closedBall.2 hx'.le, ?_⟩
      rintro (h : (x : ℂ) = v)
      exact hvm.1 (h ▸ x.2)
    refine ⟨(insideHomeomorph hvm.2).symm ⟨x, hxb⟩, ?_, ?_⟩
    · have h1 := dist_insideHomeomorph_eq_iff hvm.2 ((insideHomeomorph hvm.2).symm ⟨x, hxb⟩)
      rw [Homeomorph.apply_symm_apply] at h1
      exact h1.1 hx'
    · apply Subtype.ext
      show ((insideHomeomorph hvm.2 ((insideHomeomorph hvm.2).symm ⟨x, hxb⟩) :
        ↥(closedBall c r \ {v})) : ℂ) = x
      rw [Homeomorph.apply_symm_apply]

/-- **Round circles in a finitely punctured plane.**  Let `U` be the plane with finitely many
points removed, and let the round circle of centre `c` and radius `r` lie in `U`.  The closed
unit disc without its centre has a closed embedding in `U` that maps the unit circle onto this
circle if and only if exactly one of the removed points lies inside the circle, or all of them
do. -/
theorem exists_isClosedEmbedding_iff {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) :
    (∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥U, IsClosedEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r}) ↔
      (∃ v, Uᶜ ∩ ball c r = {v}) ∨ Uᶜ ⊆ ball c r := by
  constructor
  · rintro ⟨f, hf, hC⟩
    exact puncture_inside_of_isClosedEmbedding hU hr hS hf hC
  · rintro (⟨v, hv⟩ | h)
    · exact exists_isClosedEmbedding_of_inter_ball_eq hS hv
    · exact exists_isClosedEmbedding_of_subset_ball hr h

/-! ### Round circles as curves of a subset of the plane -/

/-- A round circle that lies in a subset `U` of the plane is the image of an embedding of the
circle into `U`. -/
theorem exists_isEmbedding_circle {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) :
    ∃ γ : Circle → ↥U, IsEmbedding γ ∧ range γ = {x : ↥U | (x : ℂ) ∈ sphere c r} := by
  have hmem : ∀ z : Circle, c + (r : ℂ) * (z : ℂ) ∈ sphere c r := fun z => by
    simp [mem_sphere_iff_norm, Circle.norm_coe, abs_of_pos hr]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hcont : Continuous fun z : Circle => c + (r : ℂ) * (z : ℂ) := by fun_prop
  have hinj : Function.Injective fun z : Circle => c + (r : ℂ) * (z : ℂ) := fun z w h =>
    Circle.ext (mul_left_cancel₀ hr0 (add_left_cancel h))
  refine ⟨fun z => ⟨c + (r : ℂ) * (z : ℂ), hS (hmem z)⟩, ?_, ?_⟩
  · exact IsEmbedding.of_comp (hcont.subtype_mk _) continuous_subtype_val
      (hcont.isClosedEmbedding hinj).isEmbedding
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact hmem z
    · intro hx
      have hx' : ‖(x : ℂ) - c‖ = r := mem_sphere_iff_norm.1 hx
      refine ⟨⟨((x : ℂ) - c) / r, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
      · rw [norm_div, hx', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
      · show c + (r : ℂ) * (((x : ℂ) - c) / r) = x
        field_simp
        ring

/-- A round circle in a subset `U` of the plane is the boundary circle of an embedded closed
disc of `U` exactly when the round closed disc lies in `U`. -/
theorem exists_isEmbedding_closedBall_iff {U : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) :
    (∃ f : closedBall (0 : ℂ) 1 → ↥U, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r}) ↔ closedBall c r ⊆ U := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  constructor
  · rintro ⟨f, hf, hbd⟩
    have hbd' : (fun z => (f z : ℂ)) '' {z | ‖(z : ℂ)‖ = 1} = sphere c r := by
      rw [← image_image (fun x : ↥U => (x : ℂ)) f, hbd]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hS hx⟩, hx, rfl⟩
    have h := Disc.range_eq_closedBall (continuous_subtype_val.comp hf.continuous)
      (Subtype.val_injective.comp hf.injective) hr hbd'
    intro x hx
    rw [← h] at hx
    obtain ⟨z, rfl⟩ := hx
    exact (f z).2
  · intro hU
    have hmem : ∀ z : closedBall (0 : ℂ) 1, c + (r : ℂ) * (z : ℂ) ∈ closedBall c r := fun z => by
      have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      nlinarith
    have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => c + (r : ℂ) * (z : ℂ) := by fun_prop
    have hinj : Function.Injective fun z : closedBall (0 : ℂ) 1 => c + (r : ℂ) * (z : ℂ) :=
      fun z w h => Subtype.ext (mul_left_cancel₀ hr0 (add_left_cancel h))
    refine ⟨fun z => ⟨c + (r : ℂ) * (z : ℂ), hU (hmem z)⟩, ?_, ?_⟩
    · exact IsEmbedding.of_comp (hcont.subtype_mk _) continuous_subtype_val
        (hcont.isClosedEmbedding hinj).isEmbedding
    · ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' : ‖(z : ℂ)‖ = 1 := hz
        show c + (r : ℂ) * (z : ℂ) ∈ sphere c r
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, hz', mul_one]
      · intro hx
        have hx' : ‖(x : ℂ) - c‖ = r := mem_sphere_iff_norm.1 hx
        have hn : ‖((x : ℂ) - c) / r‖ = 1 := by
          rw [norm_div, hx', Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
        refine ⟨⟨((x : ℂ) - c) / r, mem_closedBall_zero_iff.2 hn.le⟩, hn, Subtype.ext ?_⟩
        show c + (r : ℂ) * (((x : ℂ) - c) / r) = x
        field_simp
        ring

/-! ### Annuli between round circles -/

/-- Let `W` be a set of the plane such that every point outside `W` and off two round circles
lies inside both circles or inside neither.  If the second circle lies outside the first one,
then `W` has a point inside the second circle and outside the first. -/
theorem exists_mem_of_sphere_subset {W : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr' : 0 < r')
    (hK : ∀ p, p ∉ W ∪ sphere c r ∪ sphere c' r' → (p ∈ ball c r ↔ p ∈ ball c' r'))
    (hS' : sphere c' r' ⊆ {z | r < dist z c}) :
    ∃ b ∈ W, b ∈ ball c' r' ∧ r < dist b c := by
  have hq : c' + (r' : ℂ) ∈ sphere c' r' := by
    simp [mem_sphere_iff_norm, abs_of_pos hr']
  have hopen : IsOpen {z : ℂ | r < dist z c} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hcl : c' + (r' : ℂ) ∈ closure (ball c' r') := by
    rw [closure_ball c' hr'.ne']
    exact sphere_subset_closedBall hq
  obtain ⟨b, hbE, hbB⟩ := mem_closure_iff.1 hcl _ hopen (hS' hq)
  refine ⟨b, ?_, hbB, hbE⟩
  by_contra hbW
  have hb : b ∉ W ∪ sphere c r ∪ sphere c' r' := by
    rintro ((h | h) | h)
    · exact hbW h
    · exact (ne_of_gt hbE) (mem_sphere.1 h)
    · exact (ne_of_lt (mem_ball.1 hbB)) (mem_sphere.1 h)
  exact lt_asymm (mem_ball.1 ((hK b hb).2 hbB)) hbE

/-- Let `W` be a preconnected set of the plane that misses two round circles, such that every
point outside `W` and off the circles lies inside both circles or inside neither.  If the first
circle lies inside the second and the second outside the first, then `W` together with the two
circles is the closed region between the circles. -/
theorem union_sphere_eq_of_nested {W : Set ℂ} (hW : IsPreconnected W) {c c' : ℂ} {r r' : ℝ}
    (hr' : 0 < r') (hWS : Disjoint W (sphere c r)) (hWS' : Disjoint W (sphere c' r'))
    (hK : ∀ p, p ∉ W ∪ sphere c r ∪ sphere c' r' → (p ∈ ball c r ↔ p ∈ ball c' r'))
    (hS' : sphere c' r' ⊆ {z | r < dist z c}) (hS : sphere c r ⊆ ball c' r') :
    W ∪ sphere c r ∪ sphere c' r' = closedBall c' r' \ ball c r := by
  obtain ⟨b, hbW, hbB', hbE⟩ := exists_mem_of_sphere_subset hr' hK hS'
  have hopen : ∀ (a : ℂ) (s : ℝ), IsOpen {z : ℂ | s < dist z a} := fun a s =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hdisj : ∀ (a : ℂ) (s : ℝ), Disjoint (ball a s) {z : ℂ | s < dist z a} := fun a s => by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact lt_asymm (mem_ball.1 hz) hz'
  have hcov : ∀ (a : ℂ) (s : ℝ), Disjoint W (sphere a s) →
      W ⊆ ball a s ∪ {z : ℂ | s < dist z a} := by
    intro a s hd z hz
    rcases lt_trichotomy (dist z a) s with h | h | h
    · exact Or.inl (mem_ball.2 h)
    · exact absurd (mem_sphere.2 h) (Set.disjoint_left.1 hd hz)
    · exact Or.inr h
  have hWB' : W ⊆ ball c' r' := by
    rcases hW.subset_or_subset isOpen_ball (hopen c' r') (hdisj c' r') (hcov c' r' hWS') with
      h | h
    · exact h
    · exact absurd (h hbW) (not_lt.2 (mem_ball.1 hbB').le)
  have hWE : W ⊆ {z : ℂ | r < dist z c} := by
    rcases hW.subset_or_subset isOpen_ball (hopen c r) (hdisj c r) (hcov c r hWS) with h | h
    · exact absurd (mem_ball.1 (h hbW)) (not_lt.2 (le_of_lt hbE))
    · exact h
  ext x
  constructor
  · rintro ((hx | hx) | hx)
    · exact ⟨ball_subset_closedBall (hWB' hx), fun hxB => lt_asymm (mem_ball.1 hxB) (hWE hx)⟩
    · exact ⟨ball_subset_closedBall (hS hx), fun hxB => (mem_ball.1 hxB).ne (mem_sphere.1 hx)⟩
    · exact ⟨sphere_subset_closedBall hx, fun hxB => lt_asymm (mem_ball.1 hxB) (hS' hx)⟩
  · rintro ⟨hx1, hx2⟩
    by_contra hx
    have hxB' : x ∉ ball c' r' := fun h => hx2 ((hK x hx).2 h)
    have hxS' : x ∈ sphere c' r' :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hx1) (not_lt.1 fun h => hxB' (mem_ball.2 h)))
    exact hx (Or.inr hxS')

/-- **Annuli between round circles.**  If a continuous injective map of the closed annulus
`Circle × [0, 1]` into the plane maps its two boundary circles onto two round circles, then one
of the round circles lies inside the other, and the image of the annulus is the closed region
between them. -/
theorem range_annulus {f : Circle × unitInterval → ℂ} (hf : Continuous f)
    (hinj : Function.Injective f) {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h0 : f '' {p | p.2 = 0} = sphere c r) (h1 : f '' {p | p.2 = 1} = sphere c' r') :
    (closedBall c r ⊆ ball c' r' ∧ range f = closedBall c' r' \ ball c r) ∨
      (closedBall c' r' ⊆ ball c r ∧ range f = closedBall c r \ ball c' r') := by
  -- the two boundary loops
  let γ₀ : C(Circle, ℂ) := ⟨fun z => f (z, 0), by fun_prop⟩
  let γ₁ : C(Circle, ℂ) := ⟨fun z => f (z, 1), by fun_prop⟩
  have hγ₀ : Function.Injective γ₀ := fun z w h => congrArg Prod.fst (hinj h)
  have hγ₁ : Function.Injective γ₁ := fun z w h => congrArg Prod.fst (hinj h)
  have hr₀ : range γ₀ = sphere c r := by
    rw [← h0]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, rfl⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      have ht' : t = 0 := ht
      subst ht'
      exact ⟨z, rfl⟩
  have hr₁ : range γ₁ = sphere c' r' := by
    rw [← h1]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 1), rfl, rfl⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      have ht' : t = 1 := ht
      subst ht'
      exact ⟨z, rfl⟩
  -- the image of the open annulus
  set W : Set ℂ := f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1} with hWdef
  have hrange : range f = W ∪ sphere c r ∪ sphere c' r' := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp0 : p.2 = 0
      · exact Or.inl (Or.inr (h0 ▸ mem_image_of_mem f hp0))
      · by_cases hp1 : p.2 = 1
        · exact Or.inr (h1 ▸ mem_image_of_mem f hp1)
        · exact Or.inl (Or.inl (mem_image_of_mem f ⟨hp0, hp1⟩))
    · rintro ((hx | hx) | hx)
      · exact image_subset_range _ _ hx
      · rw [← h0] at hx
        exact image_subset_range _ _ hx
      · rw [← h1] at hx
        exact image_subset_range _ _ hx
  have hWS : Disjoint W (sphere c r) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hx
    rw [← h0] at hx
    obtain ⟨q, hq, hqp⟩ := hx
    have hq' : q.2 = 0 := hq
    rw [hinj hqp] at hq'
    exact hp.1 hq'
  have hWS' : Disjoint W (sphere c' r') := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hx
    rw [← h1] at hx
    obtain ⟨q, hq, hqp⟩ := hx
    have hq' : q.2 = 1 := hq
    rw [hinj hqp] at hq'
    exact hp.2 hq'
  have hSS' : Disjoint (sphere c r) (sphere c' r') := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [← h0] at hx
    rw [← h1] at hx'
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨q', hq', hqq⟩ := hx'
    have e0 : q.2 = 0 := hq
    have e1 : q'.2 = 1 := hq'
    rw [hinj hqq, e0] at e1
    exact zero_ne_one e1
  have hW : IsPreconnected W := by
    have hI : IsPreconnected {t : unitInterval | t ≠ 0 ∧ t ≠ 1} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have : (Subtype.val '' {t : unitInterval | t ≠ 0 ∧ t ≠ 1} : Set ℝ) = Ioo 0 1 := by
        ext x
        constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
            lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩
        · rintro ⟨hx0, hx1⟩
          exact ⟨⟨x, hx0.le, hx1.le⟩, ⟨fun h => hx0.ne' (congrArg Subtype.val h),
            fun h => hx1.ne (congrArg Subtype.val h)⟩, rfl⟩
      rw [this]
      exact isPreconnected_Ioo
    have hT : {p : Circle × unitInterval | p.2 ≠ 0 ∧ p.2 ≠ 1} =
        univ ×ˢ {t : unitInterval | t ≠ 0 ∧ t ≠ 1} := by
      ext p
      simp
    rw [hWdef, hT]
    exact (isPreconnected_univ.prod hI).image f hf.continuousOn
  -- a point off the annulus sees both circles alike
  have hK : ∀ p, p ∉ W ∪ sphere c r ∪ sphere c' r' → (p ∈ ball c r ↔ p ∈ ball c' r') := by
    rw [← hrange]
    intro p hp
    have hp0 : ∀ z, γ₀ z ≠ p := fun z h => hp ⟨_, h⟩
    have hp1 : ∀ z, γ₁ z ≠ p := fun z h => hp ⟨_, h⟩
    have hhom : (Disc.directionFrom p γ₀ hp0).Homotopic (Disc.directionFrom p γ₁ hp1) := by
      refine ⟨⟨⟨fun sz => Disc.direction ⟨f (sz.2, sz.1) - p,
        sub_ne_zero.2 fun h => hp ⟨_, h⟩⟩, ?_⟩, ?_, ?_⟩⟩
      · exact Disc.continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
      · intro z
        rfl
      · intro z
        rfl
    have hpS : p ∉ sphere c r := fun h => hp (by
      rw [← h0] at h
      exact image_subset_range _ _ h)
    have hpS' : p ∉ sphere c' r' := fun h => hp (by
      rw [← h1] at h
      exact image_subset_range _ _ h)
    constructor
    · intro hpB
      by_contra hpB'
      have hout : p ∉ closedBall c' r' := fun h =>
        (mem_closedBall.1 h).lt_or_eq.elim (fun h' => hpB' (mem_ball.2 h'))
          fun h' => hpS' (mem_sphere.2 h')
      obtain ⟨y, hy⟩ := Disc.nullhomotopic_directionFrom_of_mem_closedBall γ₁ hr'.le
        (fun z => sphere_subset_closedBall (hr₁ ▸ mem_range_self z)) hout
      exact Disc.not_nullhomotopic_directionFrom_of_mem_ball γ₀ hγ₀ hr₀ hpB hp0
        ⟨y, hhom.trans hy⟩
    · intro hpB'
      by_contra hpB
      have hout : p ∉ closedBall c r := fun h =>
        (mem_closedBall.1 h).lt_or_eq.elim (fun h' => hpB (mem_ball.2 h'))
          fun h' => hpS (mem_sphere.2 h')
      obtain ⟨y, hy⟩ := Disc.nullhomotopic_directionFrom_of_mem_closedBall γ₀ hr.le
        (fun z => sphere_subset_closedBall (hr₀ ▸ mem_range_self z)) hout
      exact Disc.not_nullhomotopic_directionFrom_of_mem_ball γ₁ hγ₁ hr₁ hpB' hp1
        ⟨y, hhom.symm.trans hy⟩
  have hK' : ∀ p, p ∉ W ∪ sphere c' r' ∪ sphere c r → (p ∈ ball c' r' ↔ p ∈ ball c r) :=
    fun p hp => (hK p (by rwa [union_right_comm])).symm
  -- the position of each circle with respect to the other
  have hSpre : IsPreconnected (sphere c r) := hr₀ ▸ isPreconnected_range γ₀.continuous
  have hS'pre : IsPreconnected (sphere c' r') := hr₁ ▸ isPreconnected_range γ₁.continuous
  have hopen : ∀ (a : ℂ) (s : ℝ), IsOpen {z : ℂ | s < dist z a} := fun a s =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hdisj : ∀ (a : ℂ) (s : ℝ), Disjoint (ball a s) {z : ℂ | s < dist z a} := fun a s => by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact lt_asymm (mem_ball.1 hz) hz'
  have hcov : ∀ (A : Set ℂ) (a : ℂ) (s : ℝ), Disjoint A (sphere a s) →
      A ⊆ ball a s ∪ {z : ℂ | s < dist z a} := by
    intro A a s hd z hz
    rcases lt_trichotomy (dist z a) s with h | h | h
    · exact Or.inl (mem_ball.2 h)
    · exact absurd (mem_sphere.2 h) (Set.disjoint_left.1 hd hz)
    · exact Or.inr h
  have hnest : ∀ {a a' : ℂ} {s s' : ℝ}, 0 ≤ s' → sphere a' s' ⊆ ball a s →
      closedBall a' s' ⊆ ball a s := by
    intro a a' s s' hs' h
    rw [← convexHull_sphere_eq_closedBall a' hs']
    exact (convex_ball a s).convexHull_subset_iff.2 h
  have hx₀ : γ₀ 1 ∈ sphere c r := hr₀ ▸ mem_range_self _
  rcases hS'pre.subset_or_subset isOpen_ball (hopen c r) (hdisj c r)
    (hcov _ c r hSS'.symm) with hS'B | hS'E
  · rcases hSpre.subset_or_subset isOpen_ball (hopen c' r') (hdisj c' r')
      (hcov _ c' r' hSS') with hSB' | hSE'
    · exfalso
      have h2 := hnest hr'.le hS'B
      have h3 := hnest hr.le hSB'
      have : γ₀ 1 ∈ ball c r := h2 (ball_subset_closedBall (h3 (sphere_subset_closedBall hx₀)))
      exact (mem_ball.1 this).ne (mem_sphere.1 hx₀)
    · right
      refine ⟨hnest hr'.le hS'B, ?_⟩
      rw [hrange, union_right_comm]
      exact union_sphere_eq_of_nested hW hr hWS' hWS hK' hSE' hS'B
  · rcases hSpre.subset_or_subset isOpen_ball (hopen c' r') (hdisj c' r')
      (hcov _ c' r' hSS') with hSB' | hSE'
    · left
      refine ⟨hnest hr.le hSB', ?_⟩
      rw [hrange]
      exact union_sphere_eq_of_nested hW hr' hWS hWS' hK hS'E hSB'
    · exfalso
      obtain ⟨b', hb'W, -, hb'E⟩ := exists_mem_of_sphere_subset hr' hK hS'E
      obtain ⟨b, hbW, hbB, -⟩ := exists_mem_of_sphere_subset hr hK' hSE'
      rcases hW.subset_or_subset isOpen_ball (hopen c r) (hdisj c r) (hcov _ c r hWS) with
        h | h
      · exact lt_asymm (mem_ball.1 (h hb'W)) hb'E
      · exact lt_asymm (mem_ball.1 hbB) (h hbW)

/-- If two round circles of a subset `U` of the plane are the two boundary circles of a closed
annulus embedded in `U`, then one circle lies inside the other and the closed region between
them lies in `U`. -/
theorem nested_of_annulus {U : Set ℂ} {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hS : sphere c r ⊆ U) (hS' : sphere c' r' ⊆ U) {f : Circle × unitInterval → ↥U}
    (hf : Continuous f) (hinj : Function.Injective f)
    (h0 : f '' {p | p.2 = 0} = {x : ↥U | (x : ℂ) ∈ sphere c r})
    (h1 : f '' {p | p.2 = 1} = {x : ↥U | (x : ℂ) ∈ sphere c' r'}) :
    (closedBall c r ⊆ ball c' r' ∧ closedBall c' r' \ ball c r ⊆ U) ∨
      (closedBall c' r' ⊆ ball c r ∧ closedBall c r \ ball c' r' ⊆ U) := by
  have himg : ∀ (a : ℂ) (s : ℝ), sphere a s ⊆ U →
      (fun x : ↥U => (x : ℂ)) '' {x : ↥U | (x : ℂ) ∈ sphere a s} = sphere a s := by
    intro a s h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, h hx⟩, hx, rfl⟩
  have h0' : (fun p => (f p : ℂ)) '' {p | p.2 = 0} = sphere c r := by
    rw [← image_image (fun x : ↥U => (x : ℂ)) f, h0, himg c r hS]
  have h1' : (fun p => (f p : ℂ)) '' {p | p.2 = 1} = sphere c' r' := by
    rw [← image_image (fun x : ↥U => (x : ℂ)) f, h1, himg c' r' hS']
  have hsub : range (fun p => (f p : ℂ)) ⊆ U := by
    rintro _ ⟨p, rfl⟩
    exact (f p).2
  rcases range_annulus (continuous_subtype_val.comp hf) (Subtype.val_injective.comp hinj) hr hr'
    h0' h1' with ⟨h, hrange⟩ | ⟨h, hrange⟩
  · exact Or.inl ⟨h, hrange ▸ hsub⟩
  · exact Or.inr ⟨h, hrange ▸ hsub⟩

/-- Two concentric round circles are the two boundary circles of a closed annulus embedded in a
subset `U` of the plane as soon as the closed region between them lies in `U`. -/
theorem exists_annulus_of_concentric {U : Set ℂ} {c : ℂ} {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    (hU : closedBall c r' \ ball c r ⊆ U) :
    ∃ f : Circle × unitInterval → ↥U, IsEmbedding f ∧
      f '' {p | p.2 = 0} = {x : ↥U | (x : ℂ) ∈ sphere c r} ∧
      f '' {p | p.2 = 1} = {x : ↥U | (x : ℂ) ∈ sphere c r'} := by
  let ρ : unitInterval → ℝ := fun t => r + (t : ℝ) * (r' - r)
  have hρ : ∀ t, r ≤ ρ t ∧ ρ t ≤ r' := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · show r ≤ r + (t : ℝ) * (r' - r)
      nlinarith
    · show r + (t : ℝ) * (r' - r) ≤ r'
      nlinarith
  have hρpos : ∀ t, 0 < ρ t := fun t => hr.trans_le (hρ t).1
  let g : Circle × unitInterval → ℂ := fun p => c + (ρ p.2 : ℂ) * (p.1 : ℂ)
  have hnorm : ∀ p, ‖g p - c‖ = ρ p.2 := fun p => by
    show ‖c + (ρ p.2 : ℂ) * (p.1 : ℂ) - c‖ = ρ p.2
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρpos _).le,
      Circle.norm_coe, mul_one]
  have hmem : ∀ p, g p ∈ closedBall c r' \ ball c r := fun p => by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_iff_norm, hnorm]
      exact (hρ p.2).2
    · rw [mem_ball_iff_norm, hnorm, not_lt]
      exact (hρ p.2).1
  have hcont : Continuous g := by
    have : Continuous ρ := by fun_prop
    fun_prop
  have hinj : Function.Injective g := by
    intro p q hpq
    have hn : ρ p.2 = ρ q.2 := by rw [← hnorm p, ← hnorm q, hpq]
    have ht : p.2 = q.2 := by
      apply Subtype.ext
      have : (p.2 : ℝ) * (r' - r) = (q.2 : ℝ) * (r' - r) := add_left_cancel hn
      exact mul_right_cancel₀ (sub_pos.2 hrr').ne' this
    have hz : p.1 = q.1 := by
      apply Circle.ext
      have h2 : (ρ p.2 : ℂ) * (p.1 : ℂ) = (ρ p.2 : ℂ) * (q.1 : ℂ) := by
        have h3 : c + (ρ p.2 : ℂ) * (p.1 : ℂ) = c + (ρ q.2 : ℂ) * (q.1 : ℂ) := hpq
        rw [← hn] at h3
        exact add_left_cancel h3
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hρpos _).ne') h2
    exact Prod.ext hz ht
  have hlevel : ∀ (t : unitInterval) (x : ↥U), (x : ℂ) ∈ sphere c (ρ t) →
      ∃ p : Circle × unitInterval, p.2 = t ∧ g p = x := by
    intro t x hx
    have hx' : ‖(x : ℂ) - c‖ = ρ t := mem_sphere_iff_norm.1 hx
    refine ⟨(⟨((x : ℂ) - c) / ρ t, mem_sphere_zero_iff_norm.2 ?_⟩, t), rfl, ?_⟩
    · rw [norm_div, hx', Complex.norm_real, Real.norm_of_nonneg (hρpos t).le,
        div_self (hρpos t).ne']
    · show c + (ρ t : ℂ) * (((x : ℂ) - c) / ρ t) = x
      have : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρpos t).ne'
      field_simp
      ring
  have hρ0 : ρ 0 = r := by simp [ρ]
  have hρ1 : ρ 1 = r' := by simp [ρ]
  refine ⟨fun p => ⟨g p, hU (hmem p)⟩, ?_, ?_, ?_⟩
  · exact IsEmbedding.of_comp (hcont.subtype_mk _) continuous_subtype_val
      (hcont.isClosedEmbedding hinj).isEmbedding
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      show g p ∈ sphere c r
      rw [mem_sphere_iff_norm, hnorm, hp', hρ0]
    · intro hx
      have hx' : (x : ℂ) ∈ sphere c r := hx
      rw [← hρ0] at hx'
      obtain ⟨p, hp, hpx⟩ := hlevel 0 x hx'
      exact ⟨p, hp, Subtype.ext hpx⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 1 := hp
      show g p ∈ sphere c r'
      rw [mem_sphere_iff_norm, hnorm, hp', hρ1]
    · intro hx
      have hx' : (x : ℂ) ∈ sphere c r' := hx
      rw [← hρ1] at hx'
      obtain ⟨p, hp, hpx⟩ := hlevel 1 x hx'
      exact ⟨p, hp, Subtype.ext hpx⟩

end Surface.PuncturedPlane
