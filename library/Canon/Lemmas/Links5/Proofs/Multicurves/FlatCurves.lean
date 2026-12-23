/-
The curves of a flat link form a multicurve.
-/
import Canon.Lemmas.SharedLemmasB.RelMulticurveClasses
import Canon.Lemmas.Links5.Proofs.Multicurves.IsotopyOfMotion
import Canon.Skein.MarkedMulticurve

/-!
# The curves of a flat link

The curves under a flat link of a marked surface with its marked points on the boundary are disjoint
smooth closed curves, none of which bounds a disc, and smooth proper arcs.  So they are the curves
of exactly one multicurve.

## Main results

* `Links5.isSmoothRelMulticurve_curves`: the curves of a flat link.
* `Links5.existsUnique_multicurve`: the multicurve with these curves.
-/

open Set TopologicalSpace Surface
open scoped Manifold ContDiff
open Canon Canon.Skein Canon.MarkedSurface

noncomputable section

namespace Links5

variable {S : MarkedSurface}

/-- A closed curve that bounds a smooth disc of the surface is a trivial loop of the surface without
its marked points, if these are on the boundary. -/
theorem isTrivialLoop_of_boundsSmoothDisk (hS : S.BoundaryMarked) {T : Tangle S.punctured}
    {i : Fin T.numLoops}
    (h : BoundsSmoothDisk (range fun t => ((T.loop i t).proj.1 : S.carrier))) :
    T.IsTrivialLoop i := by
  obtain ⟨e, he, he', hball, hrange⟩ := h
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z : Metric.closedBall (0 : ℂ) 1, L z ∈ e.target := fun z => hball (by
    rw [mem_closedBall_zero_iff, L.norm_map]
    exact mem_closedBall_zero_iff.1 z.2)
  have hm : ∀ z : Metric.closedBall (0 : ℂ) 1, e.symm (L z) ∈ S.punctured := fun z hz =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (_root_.Skein.SurfaceDiagram.isInteriorPoint_of_isSmoothChart ⟨he, he'⟩
        (e.map_target (hL z))) (hS hz)
  have hf : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (⟨_, hm z⟩ : S.punctured) :=
    (e.continuousOn_symm.comp_continuous (L.continuous.comp continuous_subtype_val) hL).subtype_mk _
  refine ⟨fun z => ⟨_, hm z⟩, (hf.isClosedEmbedding fun z w hzw => Subtype.ext (L.injective
    (e.symm.injOn (hL z) (hL w) (congrArg Subtype.val hzw)))).isEmbedding,
    Subtype.val_injective.image_injective ?_⟩
  rw [← range_comp, ← image_comp]
  refine Eq.trans ?_ hrange.symm
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨L z, by rw [mem_sphere_zero_iff_norm, L.norm_map]; exact hz, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : ‖L.symm v‖ = 1 := by
      rw [L.symm.norm_map]
      exact mem_sphere_zero_iff_norm.1 hv
    exact ⟨⟨L.symm v, mem_closedBall_zero_iff.2 hv'.le⟩, hv', by simp⟩

/-- The points of the curves under a tangle that lie on the boundary of the surface are those under
the ends of the tangle. -/
theorem exists_endPoint_eq {T : Tangle S.punctured} {x : S.carrier} (hx : x ∈ curves T)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) : ∃ p : T.End, ((T.endPoint p).proj.1 : S.carrier) = x := by
  have hnot : ∀ y : S.punctured, (y : S.carrier) = x → ¬(𝓡∂ 2).IsInteriorPoint y := by
    rintro y rfl
    exact fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 h) hb
  obtain ⟨k, hk, rfl⟩ := hx
  rcases hk with hk | hk
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hk
    exact (hnot _ rfl (T.isTangleBand.loop_interior i t)).elim
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hk
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact ⟨(j, false), rfl⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact ⟨(j, true), rfl⟩
      · exact (hnot _ rfl (T.isTangleBand.arc_interior j t ⟨h0, h1⟩)).elim

/-- The curves of a flat link are disjoint smooth closed curves, none of which bounds a smooth disc,
and smooth proper arcs. -/
theorem isSmoothRelMulticurve_curves (hS : S.BoundaryMarked) (C : S.FlatMulticurve) :
    IsSmoothRelMulticurve (curves C.link.toTangle ∩ (𝓡∂ 2).boundary S.carrier)
      (curves C.link.toTangle) := by
  set T := C.link.toTangle with hT
  have h := isMovingCurves_const C.isFlat.1
  have hcurves : curves T = (⋃ i, range fun t => ((T.loop i t).proj.1 : S.carrier)) ∪
      ⋃ j, (fun t => ((T.arc j t).proj.1 : S.carrier)) '' Icc 0 1 := by
    simp only [curves, Tangle.support, image_union, image_iUnion, ← range_comp, ← image_comp]
    rfl
  have hends : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (𝓡∂ 2).IsBoundaryPoint ((T.arc j t).proj.1 : S.carrier) → t = 0 ∨ t = 1 := fun j t ht hb => by
    by_contra! hne
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.arc_interior j 0 t
      ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩) hb
  have hinj : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), A 1 ≠ 0 → Function.Injective A :=
    fun A hA => (injective_iff_map_eq_zero A).2 fun v hv => by
      rw [← mul_one v, ← smul_eq_mul, map_smul] at hv
      exact (smul_eq_zero.1 hv).resolve_right hA
  refine ⟨T.numLoops, T.numArcs, fun i => range fun t => ((T.loop i t).proj.1 : S.carrier),
    fun j t => ((T.arc j t).proj.1 : S.carrier), fun i => ⟨⟨_, ?_, fun t => h.loop_periodic i 0 t,
      fun t => hinj _ (h.loop_velocity i 0 t), fun t u htu => (h.loop_injective i i 0 t u htu).2,
      fun t => h.loop_interior i (0, t), rfl⟩,
      fun hd => C.isFlat.2.1 i (isTrivialLoop_of_boundsSmoothDisk hS hd)⟩,
    fun j => ⟨?_, fun t ht h0 => h.arc_velocity j 0 t ht (DFunLike.congr_fun h0 1),
      fun t ht u hu htu => (h.arc_injective j j 0 t ht u hu htu).2, fun t ht => ⟨hends j t ht, ?_⟩,
      h.arc_transverse j 0⟩,
    fun i j hij => ?_, fun i j hij => ?_, fun i j => ?_, hcurves, ?_⟩
  · exact (h.loop_smooth i).comp (contMDiff_const (c := (0 : ℝ)).prodMk_space contMDiff_id)
  · exact (h.arc_smooth j).comp (contMDiff_const (c := (0 : ℝ)).prodMk_space
      contMDiff_id).contMDiffOn fun t ht => ⟨mem_univ _, ht⟩
  · rintro (rfl | rfl)
    exacts [(h.arc_boundary j 0).1, (h.arc_boundary j 0).2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    exact hij (h.loop_injective i j 0 t u hu.symm).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    exact hij (h.arc_injective i j 0 t ht u hu hut.symm).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu, hut⟩
    exact h.disjoint i j 0 t u hu hut.symm
  · ext x
    constructor
    · rintro ⟨hx, hb⟩
      rw [hcurves] at hx
      rcases hx with hx | hx
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
        exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (h.loop_interior i (0, t)) hb).elim
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
        rcases hends j t ht hb with rfl | rfl
        exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨hcurves ▸ Or.inr (mem_iUnion.2 ⟨j, 0, by simp, rfl⟩), (h.arc_boundary j 0).1⟩
      · exact ⟨hcurves ▸ Or.inr (mem_iUnion.2 ⟨j, 1, by simp, rfl⟩), (h.arc_boundary j 0).2⟩

/-- A multicurve of a marked surface is determined by its points. -/
theorem multicurve_ext {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {D D' : _root_.Skein.Multicurve B}
    (h : D.carrier = D'.carrier) : D = D' := by
  obtain ⟨D, hD⟩ := D
  obtain ⟨D', hD'⟩ := D'
  obtain rfl : D = D' := _root_.Skein.SurfaceDiagram.ext' h (funext fun p =>
    (D.mark_eq_false_of_notMem (by rw [hD.1]; exact notMem_empty p)).trans
      (D'.mark_eq_false_of_notMem (by rw [hD'.1]; exact notMem_empty p)).symm)
  rfl

/-- **The multicurve of a flat link.**  The curves under a flat link of a marked surface with its
marked points on the boundary are those of exactly one multicurve. -/
theorem existsUnique_multicurve (hS : S.BoundaryMarked) (C : S.FlatMulticurve) :
    ∃! D : _root_.Skein.Multicurve (S.marked : Set S.carrier),
      D.carrier = curves C.link.toTangle := by
  have hC := isSmoothRelMulticurve_curves hS C
  obtain ⟨D₀, hD₀, h0⟩ :=
    _root_.Skein.SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC
  have hloc : ∀ p ∈ D₀.carrier, _root_.Skein.SurfaceDiagram.IsArcAt D₀.carrier p ∨
      _root_.Skein.SurfaceDiagram.IsEndAt D₀.carrier p := fun p hp =>
    (D₀.local_model p hp).imp_right fun h => h.resolve_left fun h' =>
      eq_empty_iff_forall_notMem.1 h0 p h'
  rw [hD₀] at hloc
  let D : _root_.Skein.SurfaceDiagram (S.marked : Set S.carrier) :=
    { carrier := curves C.link.toTangle
      mark := fun p => ((fun _ => False : S.carrier → Prop) : Filter.Germ (nhds p) Prop)
      isCompact_carrier := hC.isCompact
      local_model := fun p hp => (hloc p hp).imp_right Or.inr
      mark_eq := fun _ _ => rfl
      end_mem := fun p hp hb => by
        obtain ⟨q, rfl⟩ := exists_endPoint_eq hp hb
        exact ⟨(C.link.endPoint q).proj.1.2, C.isLink.2 q⟩ }
  have hD : D.crossings = ∅ := by
    ext p
    simp [_root_.Skein.SurfaceDiagram.mem_crossings_iff, D]
  exact ⟨⟨D, SharedLemmasB.isMulticurve_iff_isSmoothRelMulticurve.2 ⟨hD, hC⟩⟩, rfl,
    fun D' h => multicurve_ext h⟩

end Links5
