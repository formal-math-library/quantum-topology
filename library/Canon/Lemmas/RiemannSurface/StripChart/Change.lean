/-
Changes between charts over the strip.
-/
import Canon.Lemmas.RiemannSurface.StripChart.Basic
import Canon.Lemmas.Complex.InverseHolomorphic

/-!
# Changes of coordinates

Where both charts are the map to the strip the change is the identity; elsewhere the overlap is
inside, and the change is biholomorphic between open subsets of the open strip.  In both cases it
is given on an open set of the plane and preserves the open and the closed strip.

## Main results

* `StripCover.StripChart.differentiableAt_coord_symm`: the inverse of a chart is holomorphic.
* `StripCover.StripChart.exists_change`: the changes of coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter DiscBranchedCover BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace StripCover.StripChart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} (c : StripChart v)

omit [BorderedRiemannSurface X] in
/-- A value of a chart lies in its region and in the closed strip. -/
theorem mem_region {q : X} (hq : q ∈ c.source) :
    c.toFun q ∈ c.region ∧ c.toFun q ∈ closedStrip :=
  c.target_eq.subset (c.map_source' hq)

omit [BorderedRiemannSurface X] in
/-- The part of the open strip in the region is open and lies in the image. -/
theorem isOpen_inner : IsOpen (c.region ∩ openStrip) ∧ c.region ∩ openStrip ⊆ c.target :=
  ⟨c.open_region.inter isOpen_openStrip,
    fun _ hw => c.target_eq.symm.subset ⟨hw.1, openStrip_subset_closedStrip hw.2⟩⟩

omit [BorderedRiemannSurface X] in
/-- The boundary of the surface is exactly the part over the edges. -/
theorem symm_mem_boundary_iff {w : ℂ} (hw : w ∈ c.target) :
    c.invFun w ∈ (𝓡∂ 2).boundary X ↔ w ∉ openStrip := by
  rw [c.mem_boundary_iff _ (c.map_target' hw), c.right_inv' hw]
  rfl

/-- **The inverse of a chart is holomorphic** inside. -/
theorem differentiableAt_coord_symm {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {w : ℂ} (hw : w ∈ c.region ∩ openStrip)
    (hwe : c.invFun w ∈ e.source) :
    DifferentiableAt ℂ (fun w => coord e (c.invFun w)) w := by
  set O : Set ℂ := insideTarget e ∩ param e ⁻¹' c.source
  have hOo : IsOpen O :=
    ((continuousOn_param e).mono fun z hz => hz.2).isOpen_inter_preimage
      (isOpen_insideTarget e) c.open_source
  set V : Set ℂ := c.region ∩ openStrip ∩ c.invFun ⁻¹' e.source
  have hVo : IsOpen V := (c.continuousOn_invFun.mono c.isOpen_inner.2).isOpen_inter_preimage
    c.isOpen_inner.1 e.open_source
  have hmaps : MapsTo (fun z => c.toFun (param e z)) O V := fun z hz => by
    have hb : param e z ∉ (𝓡∂ 2).boundary X := fun hb => by
      have h := (coord_im_eq_zero_iff he (e.map_target hz.1.2)).2 hb
      rw [coord, e.right_inv hz.1.2, toComplex_ofComplex hz.1.1.le] at h
      exact hz.1.1.ne' h
    refine ⟨⟨(c.mem_region hz.2).1, not_not.1 fun h => hb ((c.mem_boundary_iff _ hz.2).2 h)⟩, ?_⟩
    rw [mem_preimage, c.left_inv' hz.2]
    exact e.map_target hz.1.2
  have hmaps' : MapsTo (fun w => coord e (c.invFun w)) V O := fun w hw => by
    have hwt := c.isOpen_inner.2 hw.1
    have hi : 0 < (coord e (c.invFun w)).im := (coord_im_nonneg e _).lt_of_ne fun h =>
      (c.symm_mem_boundary_iff hwt).1 ((coord_im_eq_zero_iff he hw.2).1 h.symm) hw.1.2
    refine ⟨⟨hi, (coord_mem_half e hw.2).2⟩, ?_⟩
    rw [mem_preimage, param_coord e hw.2]
    exact c.map_target' hwt
  have hinv : InvOn (fun w => coord e (c.invFun w)) (fun z => c.toFun (param e z)) O V :=
    ⟨fun z hz => by
      show coord e (c.invFun (c.toFun (param e z))) = z
      rw [c.left_inv' hz.2, coord_param e ⟨hz.1.1.le, hz.1.2⟩],
    fun w hw => by
      show c.toFun (param e (coord e (c.invFun w))) = w
      rw [param_coord e hw.2, c.right_inv' (c.isOpen_inner.2 hw.1)]⟩
  exact (Complex.differentiableOn_of_bijOn_of_invOn hOo hVo
    (fun z hz => (c.holomorphic e he z hz.1.1 hz.1.2 hz.2).differentiableWithinAt)
    (hinv.bijOn hmaps hmaps') hinv
    ((continuousOn_coord e).comp
      (c.continuousOn_invFun.mono fun w hw => c.isOpen_inner.2 hw.1) fun w hw => hw.2)
    ).differentiableAt (hVo.mem_nhds ⟨hw, hwe⟩)

variable (d : StripChart v)

/-- Inside, a change of charts is holomorphic. -/
theorem differentiableAt_change {w : ℂ} (hw : w ∈ c.region ∩ openStrip)
    (hwd : c.invFun w ∈ d.source) : DifferentiableAt ℂ (fun w => d.toFun (c.invFun w)) w := by
  set e := chartAt (EuclideanHalfSpace 2) (c.invFun w)
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hes : c.invFun w ∈ e.source := mem_chart_source _ _
  have hi : 0 < (coord e (c.invFun w)).im := (coord_im_nonneg e _).lt_of_ne fun h =>
    (c.symm_mem_boundary_iff (c.isOpen_inner.2 hw)).1
      ((coord_im_eq_zero_iff he hes).1 h.symm) hw.2
  have hc := (c.continuousOn_invFun.mono c.isOpen_inner.2).continuousAt
    (c.isOpen_inner.1.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun z => d.toFun (param e z)) (coord e (c.invFun w)) :=
    d.holomorphic e he _ hi (coord_mem_half e hes).2 (by rwa [param_coord e hes])
  refine (h2.comp w (c.differentiableAt_coord_symm he hw hes)).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (e.open_source.mem_nhds hes)] with w' hw'
  simp only [Function.comp_apply, param_coord e hw']

omit [BorderedRiemannSurface X] in
/-- A common point of two charts is in the open strip of one exactly when in that of the other. -/
theorem mem_openStrip_iff {q : X} (hc : q ∈ c.source) (hd : q ∈ d.source) :
    c.toFun q ∈ openStrip ↔ d.toFun q ∈ openStrip :=
  not_iff_not.1 ((c.mem_boundary_iff q hc).symm.trans (d.mem_boundary_iff q hd))

/-- **Changes of coordinates.** -/
theorem exists_change :
    ∃ T : OpenPartialHomeomorph ℂ ℂ, DifferentiableOn ℂ T T.source ∧
      DifferentiableOn ℂ T.symm T.target ∧
      T.source ∩ closedStrip = c.toFun '' (c.source ∩ d.source) ∧
      (∀ q ∈ c.source ∩ d.source, T (c.toFun q) = d.toFun q) ∧
      (∀ z ∈ T.source, (T z ∈ openStrip ↔ z ∈ openStrip) ∧
        (T z ∈ closedStrip ↔ z ∈ closedStrip)) ∧
      (EqOn c.toFun v c.source → EqOn d.toFun v d.source → EqOn T id T.source) := by
  have himg : ∀ a b : StripChart v,
      a.toFun '' (a.source ∩ b.source) = a.target ∩ a.invFun ⁻¹' b.source := fun a b => by
    refine subset_antisymm ?_ fun w hw =>
      ⟨a.invFun w, ⟨a.map_target' hw.1, hw.2⟩, a.right_inv' hw.1⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨a.map_source' hq.1, by rw [mem_preimage, a.left_inv' hq.1]; exact hq.2⟩
  by_cases hv : EqOn c.toFun v c.source ∧ EqOn d.toFun v d.source
  · obtain ⟨u, huo, hu⟩ := continuousOn_iff'.1 c.continuousOn_invFun _ d.open_source
    refine ⟨OpenPartialHomeomorph.ofSet (u ∩ c.region) (huo.inter c.open_region),
      differentiableOn_id, differentiableOn_id, ?_, fun q hq => ?_,
      fun z _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ => fun _ _ => rfl⟩
    · rw [himg, OpenPartialHomeomorph.ofSet_source, inter_assoc, ← c.target_eq, ← hu,
        inter_comm]
    · show c.toFun q = d.toFun q
      rw [hv.1 hq.1, hv.2 hq.2]
  · have hin : ∀ q ∈ c.source ∩ d.source, c.toFun q ∈ openStrip := fun q hq => by
      rcases not_and_or.1 hv with h | h
      · exact c.kind.resolve_left h (c.mem_region hq.1).1
      · exact (c.mem_openStrip_iff d hq.1 hq.2).2 (d.kind.resolve_left h (d.mem_region hq.2).1)
    set O := c.region ∩ openStrip ∩ c.invFun ⁻¹' d.source
    set O' := d.region ∩ openStrip ∩ d.invFun ⁻¹' c.source
    have hOo : IsOpen O := (c.continuousOn_invFun.mono c.isOpen_inner.2).isOpen_inter_preimage
      c.isOpen_inner.1 d.open_source
    have hOo' : IsOpen O' := (d.continuousOn_invFun.mono d.isOpen_inner.2).isOpen_inter_preimage
      d.isOpen_inner.1 c.open_source
    have hmaps : MapsTo (fun w => d.toFun (c.invFun w)) O O' := fun w hw => by
      have hq := c.map_target' (c.isOpen_inner.2 hw.1)
      refine ⟨⟨(d.mem_region hw.2).1, (c.mem_openStrip_iff d hq hw.2).1 ?_⟩, ?_⟩
      · rw [c.right_inv' (c.isOpen_inner.2 hw.1)]
        exact hw.1.2
      · rw [mem_preimage, d.left_inv' hw.2]
        exact hq
    have hmaps' : MapsTo (fun w => c.toFun (d.invFun w)) O' O := fun w hw => by
      have hq := d.map_target' (d.isOpen_inner.2 hw.1)
      refine ⟨⟨(c.mem_region hw.2).1, (d.mem_openStrip_iff c hq hw.2).1 ?_⟩, ?_⟩
      · rw [d.right_inv' (d.isOpen_inner.2 hw.1)]
        exact hw.1.2
      · rw [mem_preimage, c.left_inv' hw.2]
        exact hq
    refine ⟨{ toFun := fun w => d.toFun (c.invFun w)
              invFun := fun w => c.toFun (d.invFun w)
              source := O
              target := O'
              map_source' := hmaps
              map_target' := hmaps'
              left_inv' := fun w hw => by
                rw [d.left_inv' hw.2, c.right_inv' (c.isOpen_inner.2 hw.1)]
              right_inv' := fun w hw => by
                rw [c.left_inv' hw.2, d.right_inv' (d.isOpen_inner.2 hw.1)]
              open_source := hOo
              open_target := hOo'
              continuousOn_toFun := fun w hw =>
                (c.differentiableAt_change d hw.1 hw.2).continuousAt.continuousWithinAt
              continuousOn_invFun := fun w hw =>
                (d.differentiableAt_change c hw.1 hw.2).continuousAt.continuousWithinAt },
      fun w hw => (c.differentiableAt_change d hw.1 hw.2).differentiableWithinAt,
      fun w hw => (d.differentiableAt_change c hw.1 hw.2).differentiableWithinAt, ?_,
      fun q hq => ?_,
      fun z hz => ?_, fun h h' => absurd ⟨h, h'⟩ hv⟩
    · rw [himg]
      refine subset_antisymm (fun w hw => ⟨c.isOpen_inner.2 hw.1.1, hw.1.2⟩) fun w hw => ?_
      have h := hin _ ⟨c.map_target' hw.1, hw.2⟩
      rw [c.right_inv' hw.1] at h
      exact ⟨⟨⟨(c.target_eq.subset hw.1).1, h⟩, hw.2⟩, openStrip_subset_closedStrip h⟩
    · show d.toFun (c.invFun (c.toFun q)) = d.toFun q
      rw [c.left_inv' hq.1]
    · exact ⟨iff_of_true (hmaps hz).1.2 hz.1.2, iff_of_true
        (openStrip_subset_closedStrip (hmaps hz).1.2) (openStrip_subset_closedStrip hz.1.2)⟩

end StripCover.StripChart
