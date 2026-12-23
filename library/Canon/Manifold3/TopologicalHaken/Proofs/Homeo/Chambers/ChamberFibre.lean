/-
A chamber bounded by tori with a normalised core is a Seifert fibred piece or a solid torus.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSeifert
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SeifertDouble
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective

/-!
# The fibration of a chamber with a normalised core

A compact irreducible orientable 3-manifold bounded by tori is a solid torus or has injective
boundary tori, so it is a toral piece.  When a class of infinite order spans a normal subgroup and
lies in the group of one point of each boundary torus, it lies in all boundary groups, hence fixes
every plane, and the piece has a Seifert fibration.

## Main results

* `LowDimensionalTopology.Chambers.isToralPiece_or_solidTorus`
* `LowDimensionalTopology.Chambers.exists_chamberFibre`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon (IsIrreducible IsOrientableManifold manifoldBoundary)
open FundamentalGroup (peripheralSubgroupB)
open NormalSurfaces.TorusUniqueness (IsToralPiece isPi1Injective_manifoldBoundary_or_solidTorus)

namespace LowDimensionalTopology.Chambers

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]
  (hor : IsOrientableManifold 3 Q) (hirr : IsIrreducible Q)
  (hne : (manifoldBoundary 3 Q).Nonempty)
  (htor : ∀ y ∈ manifoldBoundary 3 Q,
    Nonempty (connectedComponentIn (manifoldBoundary 3 Q) y ≃ₜ Circle × Circle))
include hor hirr hne htor

/-- **An irreducible manifold bounded by tori is a toral piece or a solid torus.** -/
theorem isToralPiece_or_solidTorus :
    IsToralPiece Q ∨ Nonempty (Q ≃ₜ Canon.SolidTorus) := by
  obtain ⟨N, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  have hb : e '' manifoldBoundary 3 Q = manifoldBoundary 3 N := Canon.image_manifoldBoundary e
  have := (hor.of_homeomorph e).1.t2Space
  have := (hor.of_homeomorph e).1.secondCountable
  rcases isPi1Injective_manifoldBoundary_or_solidTorus (hirr.of_homeomorph e) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hb.superset hy
      obtain ⟨φ⟩ := htor x hx
      have hc := e.image_connectedComponentIn hx
      rw [hb] at hc
      exact ⟨((Homeomorph.setCongr hc).symm.trans (e.image _).symm).trans φ⟩ with hinj | hf
  · refine .inl ⟨inferInstance, inferInstance, hor, hirr, hne, htor, ?_⟩
    have := hinj.image e.symm
    rwa [← hb, ← image_comp, show e.symm ∘ e = id from funext e.symm_apply_apply, image_id] at this
  · exact .inr (hf.map e.trans)

/-- **A chamber with a normalised core is a Seifert fibred piece or a solid torus.** -/
theorem exists_chamberFibre {x₀ : Q} (c : FundamentalGroup Q x₀) (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hper : ∀ z : manifoldBoundary 3 Q, ∃ a ∈ connectedComponent z, ∃ γ : Path (a : Q) x₀,
      c ∈ peripheralSubgroupB (manifoldBoundary 3 Q) a γ) :
    (IsToralPiece Q ∧ Nonempty (Manifold3.SeifertFibration Q) ∧
      (∀ (z : manifoldBoundary 3 Q) (γ : Path (z : Q) x₀),
        c ∈ peripheralSubgroupB (manifoldBoundary 3 Q) z γ) ∧
      ∀ w : Canon.Piece x₀ (manifoldBoundary 3 Q), c • w = w) ∨
      Nonempty (Q ≃ₜ Canon.SolidTorus) := by
  refine (isToralPiece_or_solidTorus hor hirr hne htor).imp_left fun hQ => ?_
  have := (hor.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have hall : ∀ (z : manifoldBoundary 3 Q) (γ : Path (z : Q) x₀),
      c ∈ peripheralSubgroupB (manifoldBoundary 3 Q) z γ := fun z γ => by
    obtain ⟨a, ha, δ, hc⟩ := hper z
    refine mem_peripheralSubgroup_of_normal hn hc ?_ γ
    rw [← pathComponent_eq_connectedComponent] at ha
    exact ha.symm
  have hfix := smul_piece_eq_of_forall_mem hall
  exact ⟨hQ, nonempty_seifertFibration_of_normal hQ x₀ c hinf hn hfix, hall, hfix⟩

end LowDimensionalTopology.Chambers
