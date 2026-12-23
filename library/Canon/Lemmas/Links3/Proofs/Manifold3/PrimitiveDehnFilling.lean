import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# Dehn filling by primitive coefficients

A filling of parametrised boundary tori by coprime pairs `(a, b)` is the Dehn filling along the
curves `a · meridian + b · longitude` of those tori; the tori with coefficient `∞` are left alone.

## Main results

* `Published3.Links.isDehnFillingWithPrimitiveCoefficients_iff`
* `Published3.Links.isDehnFillingWithPrimitiveCoefficients_iff_of_hasTorusCusps`
-/

open Set Topology

namespace Published3.Links

variable {ι M : Type*} [Finite ι] [TopologicalSpace M]

/-- The curve `a · meridian + b · longitude` on the torus with the coefficient `(a, b)`. -/
noncomputable def fillingCurve (e : ι → Canon.Torus → M) (d : ι → Canon.PrimitiveSurgeryCoefficient)
    (i : {i // (d i).isSome}) (u : Circle) : M :=
  e i (Canon.torusCurve ((d i).get i.2).1.1 ((d i).get i.2).1.2 u)

/-- Let the tori that are to be filled be embedded as components of the boundary of the
three-manifold `M`. Then a filling of them by primitive coefficients is the Dehn filling along the
curves that the coefficients name. -/
theorem isDehnFillingWithPrimitiveCoefficients_iff {e : ι → Canon.Torus → M}
    {d : ι → Canon.PrimitiveSurgeryCoefficient} (hM : TopManifold.IsTopologicalManifold 3 M)
    (he : ∀ i, (d i).isSome → IsEmbedding (e i))
    (hb : ∀ i, (d i).isSome → ∃ x ∈ TopManifold.boundary 3 M,
      range (e i) = connectedComponentIn (TopManifold.boundary 3 M) x)
    (N : Type*) [TopologicalSpace N] :
    Canon.IsDehnFillingWithPrimitiveCoefficients e d N ↔
      Manifold3.IsDehnFilling M (fun i : {i // (d i).isSome} => range (e i)) (fillingCurve e d)
        N := by
  constructor
  · rintro ⟨j, h, hf⟩
    obtain ⟨g, hg⟩ := hf.exists_isDehnFillingGluing
    exact ⟨hM, fun i => hb i i.2, j, g, hg⟩
  · rintro ⟨-, -, j, g, hg⟩
    exact ⟨j, _, hg.isDehnFillingBy (fun i => he i i.2) (fun _ => rfl) (fun _ _ => rfl)
      fun i => ⟨Canon.isNontrivialSimpleClosedCurve_range_torusCurve ((d i).get i.2).2, rfl⟩⟩

/-- The cross-sections of the cusps are the components of the boundary. -/
theorem range_eq_connectedComponentIn_of_hasTorusCusps {e : ι → Canon.Torus → M}
    (h : Canon.HasTorusCusps M e) (i : ι) : ∃ x ∈ TopManifold.boundary 3 M,
      range (e i) = connectedComponentIn (TopManifold.boundary 3 M) x := by
  have := h.isManifold.t2Space
  have hclosed : ∀ k, IsClosed (range (e k)) := fun k =>
    (isCompact_range (h.isEmbedding k).continuous).isClosed
  rw [TopManifold.boundary_eq_other_of_other h.isManifold, ← h.iUnion_range]
  have hx : e i 1 ∈ ⋃ k, range (e k) := mem_iUnion_of_mem i (mem_range_self 1)
  refine ⟨e i 1, hx, Subset.antisymm ?_ ?_⟩
  · exact (isPreconnected_range (h.isEmbedding i).continuous).subset_connectedComponentIn
      (mem_range_self 1) (subset_iUnion (fun k => range (e k)) i)
  · have hrest : IsClosed (⋃ k ∈ {k | k ≠ i}, range (e k)) :=
      (toFinite _).isClosed_biUnion fun k _ => hclosed k
    have hdis : Disjoint (range (e i)) (⋃ k ∈ {k | k ≠ i}, range (e k)) :=
      disjoint_iUnion₂_right.2 fun k hk => h.disjoint (Ne.symm hk)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hclosed i) hrest (fun y hy => ?_) (by rw [hdis.inter_eq, inter_empty])).resolve_right
        fun hsub => disjoint_left.1 hdis (mem_range_self 1) (hsub (mem_connectedComponentIn hx))
    obtain ⟨k, hk⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (mem_biUnion (show k ∈ {k | k ≠ i} from hki) hk)

/-- For a compact manifold whose boundary consists of the cross-sections of torus cusps, filling by
primitive coefficients is Dehn filling along the curves that they name. -/
theorem isDehnFillingWithPrimitiveCoefficients_iff_of_hasTorusCusps {e : ι → Canon.Torus → M}
    (h : Canon.HasTorusCusps M e) (d : ι → Canon.PrimitiveSurgeryCoefficient) (N : Type*)
    [TopologicalSpace N] :
    Canon.IsDehnFillingWithPrimitiveCoefficients e d N ↔
      Manifold3.IsDehnFilling M (fun i : {i // (d i).isSome} => range (e i)) (fillingCurve e d)
        N :=
  isDehnFillingWithPrimitiveCoefficients_iff (.ofOther h.isManifold) (fun i _ => h.isEmbedding i)
    (fun i _ => range_eq_connectedComponentIn_of_hasTorusCusps h i) N

end Published3.Links
