/-
Manifolds without closed components and the lattice of a connected surface.
-/
import Canon.WRT.IntegralLattice
import Canon.Lemmas.Manifold.HalfLine

/-!
# The lattice of a connected surface

A 3-manifold with boundary a connected surface has no closed component exactly when it is
connected, so the lattice of such a surface is spanned by the vectors of the connected ones; with
boundary the empty surface only the empty manifold has no closed component.

## Main results

* `WRT.PointFilling.noClosedComponent_iff_connectedSpace`
* `WRT.PointFilling.noClosedComponent_iff_isEmpty`
* `WRT.PointStateSpace.lattice_eq_span_connected`
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {S : ExtendedSurface} {P : BandedPoints S}

namespace PointFilling

/-- The boundary of a filling is the image of the surface. -/
theorem boundary_eq_image (F : PointFilling P) :
    (𝓡∂ (2 + 1)).boundary F.2.1.toBordismB.carrier =
      F.2.1.toBordismB.outCollar '' {q | q.1.1 0 = 0} := by
  have hE : IsEmpty F.1.1.surface.carrier := F.1.2
  refine F.2.1.toBordismB.boundary_eq.trans ?_
  rw [show F.2.1.toBordismB.inCollar '' {q | q.1.1 0 = 0} = ∅ from
    image_eq_empty.2 (eq_empty_of_forall_notMem fun q _ => hE.false q.2), empty_union]

/-- With boundary a connected surface, a manifold has no closed component exactly when it is
connected. -/
theorem noClosedComponent_iff_connectedSpace [ConnectedSpace S.surface.carrier]
    (F : PointFilling P) :
    F.NoClosedComponent ↔ ConnectedSpace F.2.1.toBordismB.carrier := by
  let c : S.surface.carrier → F.2.1.toBordismB.carrier := fun s =>
    F.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, s)
  have hc : Continuous c :=
    F.2.1.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hmem : ∀ s, c s ∈ (𝓡∂ (2 + 1)).boundary F.2.1.toBordismB.carrier := fun s => by
    rw [F.boundary_eq_image]
    exact ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hsub : (𝓡∂ (2 + 1)).boundary F.2.1.toBordismB.carrier ⊆ range c := by
    rw [F.boundary_eq_image]
    rintro _ ⟨⟨t, s⟩, ht, rfl⟩
    refine ⟨s, ?_⟩
    show F.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, s) = _
    rw [Manifold.halfLine_ext (show Manifold.halfLineCoord t = _ from
      ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)]
  obtain ⟨s₀⟩ := ‹ConnectedSpace S.surface.carrier›.toNonempty
  constructor
  · intro h
    have key : ∀ x, x ∈ connectedComponent (c s₀) := fun x => by
      obtain ⟨y, hy, hyb⟩ := h x
      obtain ⟨s, rfl⟩ := hsub hyb
      have hs : c s ∈ connectedComponent (c s₀) :=
        (isPreconnected_range hc).subset_connectedComponent (mem_range_self s₀)
          (mem_range_self s)
      rw [connectedComponent_eq hs, ← connectedComponent_eq hy]
      exact mem_connectedComponent
    exact connectedSpace_iff_connectedComponent.2 ⟨c s₀, eq_univ_of_forall key⟩
  · intro h x
    refine ⟨c s₀, ?_, hmem s₀⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

/-- With boundary the empty surface, only the empty manifold has no closed component. -/
theorem noClosedComponent_iff_isEmpty [IsEmpty S.surface.carrier] (F : PointFilling P) :
    F.NoClosedComponent ↔ IsEmpty F.2.1.toBordismB.carrier := by
  refine ⟨fun h => ⟨fun x => ?_⟩, fun h x => h.elim x⟩
  obtain ⟨y, -, hy⟩ := h x
  rw [F.boundary_eq_image] at hy
  obtain ⟨⟨t, s⟩, -, -⟩ := hy
  exact isEmptyElim s

end PointFilling

namespace PointStateSpace

/-- The lattice of a connected surface is spanned by the vectors of the connected manifolds. -/
theorem lattice_eq_span_connected (p : ℕ) (A : ℂˣ) [ConnectedSpace S.surface.carrier]
    (P : BandedPoints S) :
    lattice p A P = Submodule.span (integralRing p A)
      {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ mk p A F = v} := by
  simp only [lattice, PointFilling.noClosedComponent_iff_connectedSpace]

end PointStateSpace

end WRT
