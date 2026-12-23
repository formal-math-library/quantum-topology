/-
Pieces with a boundary group of finite index.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.BoundaryPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.Structure

/-!
# Pieces that are interval bundles

A piece with a boundary group of finite index has either two components of the boundary, each
with the whole group, which is then an orientable surface group, or one, with a group of index
two; then the transports of the piece pair to zero on it, so that the group of the piece is a
nonorientable surface group.

## Main results

* `LowDimensionalTopology.IsPiece.exists_label_bundle`: the two cases at labels.
* `LowDimensionalTopology.IsPiece.exists_surfaceGroup_of_forall_joined`: one component, crosscaps.
* `LowDimensionalTopology.IsPiece.exists_surfaceGroup_of_bijective`: two components, handles.
-/

open Set Topology Function Subgroup
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign LowDimensionalTopology.IBundle
open Manifold3 (tetrahedraSpace)
open NormalSurfaces (tetraList)
open Canon (manifoldBoundary)

noncomputable section

namespace LowDimensionalTopology

/-- A group with an isomorphism to a one-relator group is presented by its generators. -/
theorem exists_presentation_of_mulEquiv {G : Type*} [Group G] {α : Type*} {r : FreeGroup α}
    (e : G ≃* PresentedGroup {r}) :
    ∃ π : FreeGroup α →* G, Surjective π ∧ π.ker = normalClosure {r} :=
  ⟨e.symm.toMonoidHom.comp (PresentedGroup.mk _),
    e.symm.surjective.comp (PresentedGroup.mk_surjective _),
    (Subgroup.ext fun u => by simp : _ = (PresentedGroup.mk {r}).ker).trans
      (QuotientGroup.ker_mk' _)⟩

namespace IsPiece

variable {x : PieceInput} (hx : IsPiece x)

include hx in
/-- The boundary is locally path connected. -/
theorem locallyPathConnectedSpace_boundary :
    LocallyPathConnectedSpace (manifoldBoundary 3 x.space) := by
  have := hx.compactSpace
  have := hx.isOrientableManifold.1.t2Space
  exact (hx.isOrientableManifold.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace

include hx in
/-- Points of one component are joined. -/
theorem joined_of_mem_connectedComponent {p q : manifoldBoundary 3 x.space}
    (h : q ∈ connectedComponent p) : Joined p q := by
  have := hx.locallyPathConnectedSpace_boundary
  rwa [← pathComponent_eq_connectedComponent] at h

include hx in
/-- Points of one component are joined on the sides. -/
theorem joined_boundaryEquiv {p q : manifoldBoundary 3 x.space}
    (h : q ∈ connectedComponent p) : Joined (hx.boundaryEquiv p) (hx.boundaryEquiv q) :=
  (hx.joined_of_mem_connectedComponent h).map hx.boundaryEquiv.continuous

include hx in
/-- Joined points of the sides lie in one component. -/
theorem mem_connectedComponent_of_joined {p q : tetrahedraSpace x.sides} (h : Joined p q) :
    hx.boundaryEquiv.symm q ∈ connectedComponent (hx.boundaryEquiv.symm p) := by
  have := hx.locallyPathConnectedSpace_boundary
  rw [← pathComponent_eq_connectedComponent]
  exact h.map hx.boundaryEquiv.symm.continuous

include hx in
/-- **The two cases at labels**: all sides are joined to one, where the group has index two, or
to one of two, at both of which it is the whole group. -/
theorem exists_label_bundle (hfin : HasFiniteIndexBoundary x.space) :
    ∃ (v : ℕ) (hv : SameMember x.sides v v),
      ((∀ p, Joined (labelVertex hv) p) ∧
          (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.index = 2 ∧
          IsConnected (manifoldBoundary 3 x.space)) ∨
        Bijective (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)) ∧
          ∃ (w : ℕ) (hw : SameMember x.sides w w),
            ¬ Joined (labelVertex hv) (labelVertex hw) ∧
            (∀ p, Joined (labelVertex hv) p ∨ Joined (labelVertex hw) p) ∧
            Bijective (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hw)) := by
  have := hx.compactSpace
  have := hx.connectedSpace
  have hMo := hx.isOrientableManifold
  have hM := hx.isIrreducible
  obtain ⟨a, ha⟩ := hfin
  obtain ⟨v, hv, hva⟩ := hx.exists_label_mem_connectedComponent a
  obtain ⟨γ⟩ := hx.joined_of_mem_connectedComponent hva
  have hfinv : (FundamentalGroup.map (boundaryIncl x.space)
      (hx.boundaryPoint hv)).range.FiniteIndex :=
    ⟨by rw [index_range_eq_of_path γ]; exact ha.index_ne_zero⟩
  refine ⟨v, hv, ?_⟩
  by_cases hall : ∀ z, z ∈ connectedComponent (hx.boundaryPoint hv)
  · have hconn : IsConnected (manifoldBoundary 3 x.space) := by
      have : ConnectedSpace (manifoldBoundary 3 x.space) :=
        connectedSpace_iff_connectedComponent.2 ⟨hx.boundaryPoint hv,
          eq_univ_of_forall hall⟩
      exact isConnected_iff_connectedSpace.2 this
    refine Or.inl ⟨fun p => ?_,
      index_eq_two_of_connected hMo hM hx.isPi1Injective hx.isEmpty_sphere hfinv hconn, hconn⟩
    simpa using hx.joined_boundaryEquiv (hall (hx.boundaryEquiv.symm p))
  · obtain ⟨c, hc⟩ := not_forall.1 hall
    obtain ⟨w, hw, hwc⟩ := hx.exists_label_mem_connectedComponent c
    have hw' : hx.boundaryPoint hw ∉ connectedComponent (hx.boundaryPoint hv) := fun h => hc (by
      rw [connectedComponent_eq h, ← connectedComponent_eq hwc]
      exact mem_connectedComponent)
    obtain ⟨hbv, hbw, hcov⟩ := bijective_of_disconnected hMo hM hx.isPi1Injective
      hx.isEmpty_sphere hfinv hw'
    refine Or.inr ⟨hbv, w, hw, fun h => hw' (hx.mem_connectedComponent_of_joined h), fun p => ?_,
      hbw⟩
    refine (hcov (hx.boundaryEquiv.symm p)).imp ?_ ?_ <;>
      exact fun h => by simpa using hx.joined_boundaryEquiv h

include hx in
/-- **With two components the group is that of a surface with handles.** -/
theorem exists_surfaceGroup_of_bijective {v : ℕ} {hv : SameMember x.sides v v}
    (hb : Bijective (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv))) :
    ∃ g, g ≠ 0 ∧ Nonempty (FundamentalGroup x.space (hx.boundaryPoint hv : x.space) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  have := hx.compactSpace
  obtain ⟨g, hg, ⟨e⟩⟩ := exists_surfaceGroup_of_component hx.isOrientableManifold
    hx.isEmpty_sphere (hx.boundaryPoint hv)
  exact ⟨g, hg, ⟨(MulEquiv.ofBijective _ hb).symm.trans e⟩⟩

include hx in
/-- With one component the restrictions from the piece pair to zero. -/
theorem cupPairing_restrict_eq_zero {v : ℕ} {hv : SameMember x.sides v v}
    (hall : ∀ p, Joined (labelVertex hv) p)
    {l : ℕ → ℕ → FundamentalGroup (manifoldBoundary 3 x.space) (hx.boundaryPoint hv)}
    (hpair : ∀ σ τ, x.classPairing v σ τ = cupPairing (tetraList x.1) x.2.1 (sideList x.1) l
      (hx.boundaryHom σ _) (hx.boundaryHom τ _))
    (c e : FundamentalGroup x.space (hx.boundaryPoint hv : x.space) →* Multiplicative ℤ) :
    cupPairing (tetraList x.1) x.2.1 (sideList x.1) l
      (c.comp (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)))
      (e.comp (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv))) = 0 := by
  have := hx.pathConnectedSpace
  obtain ⟨ρ, rfl⟩ := exists_loopValueHom_eq c
  obtain ⟨ρ', rfl⟩ := exists_loopValueHom_eq e
  rw [← hx.boundaryHom_comap_sideInclusion, ← hx.boundaryHom_comap_sideInclusion, ← hpair,
    classPairing_eq_zero_of_forall hx hv hall]

include hx in
/-- **With one component the group is that of a surface with crosscaps**, two at least. -/
theorem exists_surfaceGroup_of_forall_joined {v : ℕ} {hv : SameMember x.sides v v}
    (hall : ∀ p, Joined (labelVertex hv) p)
    (hidx : (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.index = 2)
    (hconn : IsConnected (manifoldBoundary 3 x.space)) :
    ∃ k, 2 ≤ k ∧ Nonempty (FundamentalGroup x.space (hx.boundaryPoint hv : x.space) ≃*
      PresentedGroup {Port.SurfaceWord.squaresWord k}) := by
  have := hx.compactSpace
  have := hx.connectedSpace
  have hfin : (FundamentalGroup.map (boundaryIncl x.space)
      (hx.boundaryPoint hv)).range.FiniteIndex := ⟨by omega⟩
  refine (exists_surfaceGroup_of_index_two hx.isOrientableManifold hx.isIrreducible
    hx.isPi1Injective hx.isEmpty_sphere hfin hconn).resolve_left fun ⟨g, hg, ⟨e⟩⟩ => ?_
  obtain ⟨π, hπ, hker⟩ := exists_presentation_of_mulEquiv e
  obtain ⟨g₀, -, ⟨e₀⟩⟩ := exists_surfaceGroup_of_component hx.isOrientableManifold
    hx.isEmpty_sphere (hx.boundaryPoint hv)
  obtain ⟨π₀, hπ₀, hker₀⟩ := exists_presentation_of_mulEquiv e₀
  obtain ⟨l, hl, hpair, -, hnd, c₀, hc₀⟩ := hx.exists_boundaryLabelling hv
  let j := FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)
  let ι := MonoidHom.ofInjective (f := j) (hx.isPi1Injective _)
  refine false_of_index_two_orientable hπ hker hg hidx fun c d => ?_
  obtain ⟨φ, hφ⟩ := exists_isPrimitive_of_cupPairing_eq_zero hπ₀ hker₀
    hx.isSignedSurface.bounds hl ⟨c₀, hnd c₀ hc₀⟩
    (hx.cupPairing_restrict_eq_zero hall hpair c d)
  refine ⟨fun a => φ (ι.symm a), fun a b => ?_⟩
  have hι : ∀ a, j (ι.symm a) = a := fun a => MonoidHom.apply_ofInjective_symm _ a
  have h := hφ (ι.symm a) (ι.symm b)
  rw [← map_mul] at h
  simp only [cup, MonoidHom.comp_apply, j, hι] at h ⊢
  exact h

end IsPiece

end LowDimensionalTopology

end
