/-
The boundary edges of an oriented surface are lines, ordered by the direction of the boundary.
-/
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Lemmas.MixedLemmas.Skein.BoundaryCircle

/-!
# The order of a boundary edge

A boundary component of an oriented surface that is not compact, a boundary edge, is a line.  A
point of it comes before another one, in the direction that the orientation induces on the
boundary (`Skein.BoundaryPrecedes`), exactly when it does so on this line.  For the proof one
slides the surface along the edge: the slides carry a half-disc with two points of the edge on its
boundary side to a half-disc with any other two points.

## Main results

* `Published5.nonempty_homeomorph_real_of_not_isCompact`: a boundary edge is a line.
* `Published5.exists_homeomorph_real_precedes_iff`: its order is the order of this line.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.HalfPlaneBoundary Skein.RelFibred

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {v w : S}

/-- Two boundary points of which one comes before the other lie on one boundary component. -/
theorem mem_connectedComponentIn_of_precedes (h : BoundaryPrecedes o v w) :
    v ∈ (𝓡∂ 2).boundary S ∧ w ∈ connectedComponentIn ((𝓡∂ 2).boundary S) v := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, rfl, rfl⟩ := h
  have hb : ∀ s, ψ (bpt s) ∈ (𝓡∂ 2).boundary S := fun s => (hψ.2.2.2 _).2 (bpt_val_zero s)
  rw [eq_bpt hx, eq_bpt hy]
  exact ⟨hb _, (isPreconnected_range
    (hψ.1.continuous.comp continuous_bpt)).subset_connectedComponentIn
    ⟨_, rfl⟩ (range_subset_iff.2 hb) ⟨_, rfl⟩⟩

/-- An orientation-preserving diffeomorphism of an oriented surface keeps the order of the
boundary. -/
theorem precedes_of_diffeomorph (h : BoundaryPrecedes o v w) (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hφ : o.Preserves o φ) : BoundaryPrecedes o (φ v) (φ w) := by
  obtain ⟨ψ, ⟨h1, h2, h3, h4⟩, x, hxD, y, hyD, hx, hy, hyx, rfl, rfl⟩ := h
  refine ⟨φ ∘ ψ, ⟨φ.contMDiff.comp h1, fun z => (hφ (ψ z)).comp (h2 z)
    (φ.contMDiff.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)),
    φ.injective.comp_injOn h3, fun z => ?_⟩, x, hxD, y, hyD, hx, hy, hyx, rfl, rfl⟩
  rw [← h4 z, Function.comp_apply, ← mem_preimage, φ.preimage_boundary (by simp)]

/-- Every boundary point of an oriented surface comes before another one. -/
theorem exists_precedes (o : Manifold.Orientation (𝓡∂ 2) S) (hv : v ∈ (𝓡∂ 2).boundary S) :
    ∃ w, w ≠ v ∧ BoundaryPrecedes o v w := by
  obtain ⟨ψ, hψ, h0, -⟩ := exists_isOrientedHalfDisc_subset o hv Filter.univ_mem
  have e0 : bpt 0 = 0 := (eq_bpt (x := (0 : EuclideanHalfSpace 2)) rfl).symm
  have m0 : bpt 0 ∈ standardHalfDisc := bpt_mem_standardHalfDisc (by norm_num)
  have m1 : bpt (-1) ∈ standardHalfDisc := bpt_mem_standardHalfDisc (by norm_num)
  refine ⟨ψ (bpt (-1)), fun h => ?_, ψ, hψ, bpt 0, m0, bpt (-1), m1, bpt_val_zero _,
    bpt_val_zero _, by rw [bpt_val_one, bpt_val_one]; norm_num, by rw [e0, h0], rfl⟩
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1)
    (hψ.2.2.1 m1 m0 (h.trans (by rw [e0, h0])))
  simp only [bpt_val_one] at h1
  norm_num at h1

variable [T2Space S] [SecondCountableTopology S]

/-- **A boundary edge is a line.**  A boundary component of a surface that is not compact is
homeomorphic to the real line. -/
theorem nonempty_homeomorph_real_of_not_isCompact {x : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    Nonempty (connectedComponentIn ((𝓡∂ 2).boundary S) x ≃ₜ ℝ) := by
  have : ConnectedSpace (connectedComponentIn ((𝓡∂ 2).boundary S) x) :=
    isConnected_iff_connectedSpace.1
      ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  refine (OpenArc.nonempty_homeomorph_real_or_circle fun z => ?_).resolve_right fun ⟨e⟩ =>
    hc (isCompact_iff_compactSpace.2 e.symm.compactSpace)
  have hzb : z.1 ∈ (𝓡∂ 2).boundary S := connectedComponentIn_subset _ _ z.2
  obtain ⟨κ, -, hκt, -, hκ0⟩ := MixedLemmas.Skein.exists_isSmoothChart_target_eq_univ hzb
    isOpen_univ (mem_univ _)
  have hr : ∀ w, κ (κ.symm w) = w := fun w => κ.right_inv (hκt.ge (mem_univ w))
  have hs : ∀ w, κ.symm w ∈ κ.source := fun w => κ.map_target (hκt.ge (mem_univ w))
  -- the boundary line of the chart
  have hγ : Continuous fun t : ℝ => κ.symm (halfPoint 0 t) :=
    (continuousOn_univ.1 (hκt ▸ κ.continuousOn_symm)).comp
      (continuous_halfPoint.comp (continuous_const.prodMk continuous_id))
  have hγC : ∀ t, κ.symm (halfPoint 0 t) ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x :=
    fun t => by
      rw [connectedComponentIn_eq z.2]
      refine (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, hκ0⟩
        (range_subset_iff.2 fun s => ?_) ⟨t, rfl⟩
      rw [ModelWithCorners.boundary, mem_ofPred_eq, Brouwer.isBoundaryPoint_halfSpace_iff κ (hs _),
        hr]
      exact max_self 0
  refine ⟨fun t => ⟨_, hγC t⟩, .of_continuous_injective_isOpenMap (hγ.subtype_mk _)
    (fun s t hst => ?_) fun O hO => ?_, ⟨0, Subtype.ext hκ0⟩⟩
  · have h1 := congrArg (fun w => (κ w).1 1) (congrArg Subtype.val hst)
    simpa only [hr, halfPoint_val_one] using h1
  · have h1 : IsOpen (κ.source ∩ κ ⁻¹' {w | w.1 1 ∈ O}) := κ.isOpen_inter_preimage
      (hO.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        continuous_subtype_val))
    refine (congrArg IsOpen (Set.ext fun w => ?_)).mp (h1.preimage continuous_subtype_val)
    refine ⟨fun hw => ⟨_, hw.2, Subtype.ext (MixedLemmas.Skein.symm_halfPoint_of_mem_boundary hw.1
      (connectedComponentIn_subset _ _ w.2))⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨hs _, by rwa [mem_preimage, mem_ofPred_eq, hr]⟩

omit [SecondCountableTopology S] in
/-- If `v` comes before `w`, then it comes before every point that is joined to `w` in the boundary
by a connected set without `v`; and the same for the points after which `v` comes. -/
theorem precedes_of_isPreconnected {w' : S} {J : Set S} (hJ : IsPreconnected J)
    (hJb : J ⊆ (𝓡∂ 2).boundary S) (hv : v ∉ J) (hw : w ∈ J) (hw' : w' ∈ J) :
    (BoundaryPrecedes o v w → BoundaryPrecedes o v w') ∧
      (BoundaryPrecedes o w v → BoundaryPrecedes o w' v) := by
  obtain ⟨φ, hφ, hφw⟩ := MixedLemmas.Skein.exists_isSlide_of_isPreconnected
    (isClosed_singleton (x := v)) hJ hJb (disjoint_singleton_right.2 hv) hw hw'
  have hφv : φ v = v := hφ.apply_eq rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [hφv, hφw] using precedes_of_diffeomorph h φ (hφ.preserves o)
  · simpa only [hφv, hφw] using precedes_of_diffeomorph h φ (hφ.preserves o)

/-- **The order of a boundary edge.**  A boundary component of an oriented surface that is not
compact is a line on which a point comes before another one, in the direction of the boundary,
exactly when its coordinate is the smaller one. -/
theorem exists_homeomorph_real_precedes_iff (o : Manifold.Orientation (𝓡∂ 2) S) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S)
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    ∃ e : connectedComponentIn ((𝓡∂ 2).boundary S) x ≃ₜ ℝ,
      ∀ v w, BoundaryPrecedes o v.1 w.1 ↔ e v < e w := by
  obtain ⟨e₀⟩ := nonempty_homeomorph_real_of_not_isCompact hx hc
  obtain ⟨y, hyx, hxy⟩ := exists_precedes o hx
  set C := connectedComponentIn ((𝓡∂ 2).boundary S) x with hC
  have hCb : C ⊆ (𝓡∂ 2).boundary S := connectedComponentIn_subset _ _
  have hyC : y ∈ C := (mem_connectedComponentIn_of_precedes hxy).2
  have hxC : x ∈ C := mem_connectedComponentIn hx
  -- a coordinate for which the point after `x` is the greater one
  obtain ⟨e, he⟩ : ∃ e : C ≃ₜ ℝ, e ⟨x, hxC⟩ < e ⟨y, hyC⟩ := by
    rcases lt_or_gt_of_ne fun h : e₀ ⟨x, hxC⟩ = e₀ ⟨y, hyC⟩ =>
      hyx (congrArg Subtype.val (e₀.injective h)).symm with h | h
    exacts [⟨e₀, h⟩, ⟨e₀.trans (Homeomorph.neg ℝ), neg_lt_neg h⟩]
  have hmove : ∀ {v w w' : C} (J : Set ℝ), J.OrdConnected → e v ∉ J → e w ∈ J → e w' ∈ J →
      (BoundaryPrecedes o v.1 w.1 → BoundaryPrecedes o v.1 w'.1) ∧
        (BoundaryPrecedes o w.1 v.1 → BoundaryPrecedes o w'.1 v.1) := by
    intro v w w' J hJ hv hw hw'
    refine precedes_of_isPreconnected (J := (fun t => (e.symm t).1) '' J)
      (hJ.isPreconnected.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn)
      (image_subset_iff.2 fun t _ => hCb (e.symm t).2) ?_ ⟨e w, hw, by simp⟩ ⟨e w', hw', by simp⟩
    rintro ⟨t, ht, h⟩
    exact hv (by rwa [← Subtype.ext h, e.apply_symm_apply])
  have hlt : ∀ v w : C, e v < e w → BoundaryPrecedes o v.1 w.1 := by
    intro v w hvw
    obtain ⟨t, ht⟩ := exists_gt (max (e ⟨y, hyC⟩) (e w))
    have hy := (le_max_left _ _).trans_lt ht
    have hw := (le_max_right _ _).trans_lt ht
    have h1 : BoundaryPrecedes o x (e.symm t).1 :=
      (hmove (v := ⟨x, hxC⟩) (w := ⟨y, hyC⟩) (Ioi (e ⟨x, hxC⟩)) ordConnected_Ioi
        (by simp) he (by simpa using he.trans hy)).1 hxy
    have h2 : BoundaryPrecedes o v.1 (e.symm t).1 :=
      (hmove (v := e.symm t) (w := ⟨x, hxC⟩) (Iio t) ordConnected_Iio (by simp)
        (he.trans hy) (hvw.trans hw)).2 h1
    exact (hmove (v := v) (w := e.symm t) (Ioi (e v)) ordConnected_Ioi (by simp)
      (by simpa using hvw.trans hw) hvw).1 h2
  have hcomp : ∀ v : C, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) v.1) := fun v => by
    rwa [← connectedComponentIn_eq v.2]
  refine ⟨e, fun v w => ⟨fun h => ?_, hlt v w⟩⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with h1 | h1
  · exact BoundaryDirection.not_boundaryPrecedes_symm (hcomp v) h (hlt w v h1)
  · have h2 : w = v := e.injective h1
    rw [h2] at h
    exact BoundaryDirection.not_boundaryPrecedes_symm (hcomp v) h h

end Published5
