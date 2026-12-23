/-
The glued circle of a gluing of surfaces.
-/
import Canon.StableMappingClass.Stability

/-!
# The glued circle

A gluing glues one component of the boundary.  When the boundary is connected, this says that the
image misses the boundary of the new surface, as it always does when there is none.

## Main results

* `StableMappingClass.IsGluingOn.disjoint_range_boundary`: the image of a surface with connected
  boundary misses the boundary of the surface obtained by gluing.
* `StableMappingClass.isGluingOn_of_disjoint`: a gluing along the whole of a connected boundary.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {e : S → S'} {g n : ℕ}

/-- The embedding of a gluing is closed. -/
theorem IsGluingOn.isClosedEmbedding (h : IsGluingOn o o' e g n) : IsClosedEmbedding e := h.1

/-- The embedding of a gluing is smooth. -/
theorem IsGluingOn.contMDiff (h : IsGluingOn o o' e g n) : ContMDiff I I' ∞ e := h.2.1

/-- The embedding of a gluing preserves the orientation. -/
theorem IsGluingOn.preserves (h : IsGluingOn o o' e g n) : o.Preserves o' e := h.2.2.2.1

/-- The glued surface has the given type. -/
theorem IsGluingOn.isOfType (h : IsGluingOn o o' e g n) :
    Surface.IsOfType ↥(closure (range e)ᶜ) g n 0 := h.2.2.2.2.2

omit [IsManifold I' ∞ S'] in
/-- Everything misses the boundary of a manifold without boundary. -/
theorem disjoint_range_boundary_of_boundaryless [BoundarylessManifold I' S'] (f : S → S') :
    Disjoint (range f) (I'.boundary S') := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact disjoint_empty _

/-- The differential of an orientation-preserving map is injective. -/
theorem injective_mfderiv_of_preserves (heo : o.Preserves o' e) (p : S) :
    Injective (mfderiv I I' e p) := fun v w hvw => by
  obtain ⟨A, hA, -⟩ := heo p
  exact A.injective ((hA v).trans (hvw.trans (hA w).symm))

/-- An orientation-preserving map sends only boundary points to boundary points. -/
theorem mem_boundary_of_apply_mem_boundary (hes : ContMDiff I I' ∞ e) (heo : o.Preserves o' e)
    {p : S} (hp : e p ∈ I'.boundary S') : p ∈ I.boundary S := by
  by_contra hb
  refine ((I'.isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_) hp
  obtain ⟨A, hA, -⟩ := heo p
  exact (hes.mdifferentiable (by simp) p).isInteriorPoint_of_surjective_mfderiv
    (fun w => ⟨A.symm w, (hA _).symm.trans (A.apply_symm_apply w)⟩)
    ((I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)

/-- A surface with connected boundary is glued along all of it. -/
theorem IsGluingOn.disjoint_range_boundary (h : IsGluingOn o o' e g n)
    (hc : IsPreconnected (I.boundary S)) : Disjoint (range e) (I'.boundary S') := by
  obtain ⟨b, hb, hbC⟩ := h.2.2.2.2.1
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ hp
  have hp' := mem_boundary_of_apply_mem_boundary h.contMDiff h.preserves hp
  exact (hbC.ge (hc.subset_connectedComponentIn hb subset_rfl hp')).2 hp

/-- An embedding of a surface with connected boundary off the boundary, with a surface of type
`(g, n)` outside, is a gluing. -/
theorem isGluingOn_of_disjoint (hcl : IsClosedEmbedding e) (hes : ContMDiff I I' ∞ e)
    (heo : o.Preserves o' e) (hc : IsConnected (I.boundary S))
    (hd : Disjoint (range e) (I'.boundary S'))
    (hT : Surface.IsOfType ↥(closure (range e)ᶜ) g n 0) : IsGluingOn o o' e g n := by
  obtain ⟨b, hb⟩ := hc.nonempty
  refine ⟨hcl, hes, injective_mfderiv_of_preserves heo, heo, ⟨b, hb, ?_⟩, hT⟩
  refine Subset.antisymm (fun p hp => hc.isPreconnected.subset_connectedComponentIn hb
    subset_rfl hp.1) fun p hp => ⟨connectedComponentIn_subset _ _ hp, fun hp' => ?_⟩
  exact disjoint_left.1 hd ⟨p, rfl⟩ hp'

/-- For a surface with connected boundary a gluing is an embedding off the boundary with a
surface of the given type outside. -/
theorem isGluingOn_iff_disjoint (hc : IsConnected (I.boundary S)) :
    IsGluingOn o o' e g n ↔ IsClosedEmbedding e ∧ ContMDiff I I' ∞ e ∧ o.Preserves o' e ∧
      Disjoint (range e) (I'.boundary S') ∧
      Surface.IsOfType ↥(closure (range e)ᶜ) g n 0 :=
  ⟨fun h => ⟨h.isClosedEmbedding, h.contMDiff, h.preserves,
    h.disjoint_range_boundary hc.isPreconnected, h.isOfType⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => isGluingOn_of_disjoint h₁ h₂ h₃ hc h₄ h₅⟩

end StableMappingClass
