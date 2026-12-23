import Canon.Lemmas.OpenClosedTFT.Boundary.ManifoldArcs
import Canon.Lemmas.Topology.UnitInterval
import Canon.Published3.OpenClosed.Windows

/-!
# Windows of a family of arcs

The free part of finitely many disjoint arcs in a closed oriented one-manifold has two kinds of
components: arcs, which join end points of the given arcs, and circles. The windows of the arc
system of the free part, which are defined as the components without an end point, are the official
windows, the components that are circles.

## Main results

* `Published3.Links.Windows.range_window_circleArcs`: arcs on circles.
* `Published3.Links.Windows.range_window`: arcs in a closed oriented one-manifold.
-/

open Set OpenClosedTFT
open scoped Real

namespace Published3.Links.Windows

/-- A homeomorphism carries windows to windows. -/
theorem mem_windows {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F'] (e : F ≃ₜ F')
    {c : ConnectedComponents F} (h : c ∈ windows F) :
    e.connectedComponentsEquiv c ∈ windows F' := by
  obtain ⟨x, rfl, ⟨f⟩⟩ := h
  have he : e '' connectedComponent x = connectedComponent (e x) := by
    simpa [connectedComponentIn_univ] using e.image_connectedComponentIn (mem_univ x)
  exact ⟨e x, rfl, ⟨(Homeomorph.setCongr he.symm).trans ((e.image _).symm.trans f)⟩⟩

variable {P I : Type*} [TopologicalSpace P] [DiscreteTopology P] [Finite I]

/-- **Windows of arcs on circles.** The components without an end point are the circles among the
components of the free part. -/
theorem range_window_circleArcs (A : CircleArcs P I) :
    range (fun w : A.boundaryArcs.Window => w.1) = windows A.free := by
  ext c
  constructor
  · rintro ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    have hp : ∀ i, A.comp i ≠ (q : P × Circle).1 := fun k hk => by
      obtain ⟨i, hi⟩ := A.exists_mk_eq_finish q hk
      exact hc ⟨i, hi.symm⟩
    let f : Circle → A.free := fun x => ⟨(q.1.1, x), A.mem_free_of_comp_ne hp x⟩
    have hf : Continuous f := by fun_prop
    have hi : Function.Injective f := fun x y h => (Prod.ext_iff.1 (congrArg Subtype.val h)).2
    have hr : range f = connectedComponent q := by
      refine ((isPreconnected_range hf).subset_connectedComponent ⟨q.1.2, rfl⟩).antisymm
        fun r hr => ⟨r.1.2, Subtype.ext (Prod.ext ?_ rfl)⟩
      exact (((continuous_fst.comp continuous_subtype_val).image_connectedComponent_eq_singleton
        q).subset ⟨r, hr, rfl⟩).symm
    exact ⟨q, rfl, ⟨(Homeomorph.setCongr hr.symm).trans
      (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm⟩⟩
  · rintro ⟨x, rfl, ⟨h⟩⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    rintro ⟨i, hi⟩
    obtain ⟨j, z, g⟩ := A.exists_isGap i
    have hz : z < A.hi i + 2 * π := by
      have := g.le i (A.lo i + 2 * π) rfl (Circle.exp_add_two_pi _) (A.hi_lt i)
      linarith [A.lo_lt_hi i]
    let f : Icc (A.hi i) z → A.free := fun t => ⟨_, g.mem_free t.2⟩
    have hf : Continuous f := by fun_prop
    have hinj : Function.Injective f := fun t u h => Subtype.ext (Circle.exp_injOn_Icc
      (by linarith) t.2 u.2 (Prod.ext_iff.1 (congrArg Subtype.val h)).2)
    have hr : range f = connectedComponent x := by
      ext q
      rw [← ConnectedComponents.coe_eq_coe', show ConnectedComponents.mk x = _ from hi.symm]
      refine Iff.trans ⟨?_, ?_⟩ (g.mk_eq_iff q).symm
      · rintro ⟨t, rfl⟩
        exact ⟨rfl, t, t.2, rfl⟩
      · rintro ⟨h1, t, ht, h2⟩
        exact ⟨⟨t, ht⟩, Subtype.ext (Prod.ext h1.symm h2)⟩
    let e := (hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph
    exact not_nonempty_homeomorph_circle_unitInterval
      ⟨(h.symm.trans (Homeomorph.setCongr hr.symm)).trans (e.symm.trans (iccHomeoI _ _ g.lt))⟩

/-- **Windows of arcs in a one-manifold.** The components without an end point are the circles among
the components of the free part. -/
theorem range_window {N : BordismB.ClosedOrientedManifold 1} (A : ArcFamily N I) :
    range (fun w : A.boundaryArcs.Window => w.1) = windows A.free := by
  have h := range_window_circleArcs A.circleArcs
  let W := A.circleArcs.boundaryArcs.windowCongr A.boundaryArcs A.freeHomeomorph (Equiv.refl I)
    fun _ => rfl
  ext c
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := W.surjective w
    exact mem_windows A.freeHomeomorph (h.subset ⟨v, rfl⟩)
  · intro hc
    obtain ⟨v, hv⟩ := h.symm.subset (mem_windows A.freeHomeomorph.symm hc)
    exact ⟨W v, A.freeHomeomorph.connectedComponentsEquiv.eq_symm_apply.1 hv⟩

end Published3.Links.Windows
