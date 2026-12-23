/-
A piece that is virtually boundary has at most two planes.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.BoundaryIndex
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Pieces
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Planes of a piece that is virtually boundary

A toral piece that is virtually boundary is a product of the torus with the interval or has
connected boundary with a group of index two.  So at most two planes lie over its boundary.

## Main results

* `LowDimensionalTopology.Chambers.eq_or_eq_of_isVirtuallyBoundary`: there are no three planes.
-/

noncomputable section

open Set Topology MulAction
open scoped unitInterval
open Canon (Piece manifoldBoundary)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- All planes of a product are the two over its ends. -/
theorem exists_two_of_product (hX : IsToralPiece X) (φ : X ≃ₜ (Circle × Circle) × I) :
    ∃ a b : Piece x₀ (manifoldBoundary 3 X), ∀ q, q = a ∨ q = b := by
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hbd : ∀ z, z ∈ manifoldBoundary 3 X ↔ (φ z).2 = 0 ∨ (φ z).2 = 1 := fun z => by
    rw [← Canon.mem_manifoldBoundary_torus_prod_interval_iff (φ z),
      ← Canon.image_manifoldBoundary φ, φ.injective.mem_set_image]
  let end_ : I → X := fun i => φ.symm (1, i)
  have hend : ∀ i, i = 0 ∨ i = 1 → end_ i ∈ manifoldBoundary 3 X := fun i hi => by
    rw [hbd]
    simpa [end_] using hi
  refine ⟨Piece.of (hend 0 (.inl rfl)) (qmk (PathConnectedSpace.somePath x₀ _)),
    Piece.of (hend 1 (.inr rfl)) (qmk (PathConnectedSpace.somePath x₀ _)), fun q => ?_⟩
  obtain ⟨z, hz, p, rfl⟩ := q.exists_of
  -- at one end the class differs by one of the torus
  have key : ∀ i (hi : i = 0 ∨ i = 1) (p₁ : Path.Homotopic.Quotient x₀ (end_ i)),
      (φ z).2 = i → Piece.of hz p = Piece.of (hend i hi) p₁ := fun i hi p₁ hzi => by
    obtain ⟨L, hL⟩ := Path.Homotopic.Quotient.mk_surjective (p₁.symm.trans p)
    let α : Path (1 : Circle × Circle) (φ z).1 :=
      ((L.map φ.continuous).cast (φ.apply_symm_apply (1, i)).symm rfl).map continuous_fst
    let L' : Path (end_ i) z :=
      ((α.prod (Path.refl i)).map φ.symm.continuous).cast rfl (by rw [← hzi]; simp)
    have hLL' : qmk L = qmk L' := by
      let M : Path ((1 : Circle × Circle), i) ((φ z).1, i) :=
        (L.map φ.continuous).cast (φ.apply_symm_apply (1, i)).symm (by rw [← hzi])
      have e1 : qmk M = qmk (α.prod (Path.refl i)) := by
        rw [← Path.Homotopic.prod_projLeft_projRight (qmk M)]
        conv_rhs => rw [← Path.Homotopic.prod_projLeft_projRight (qmk (α.prod (Path.refl i)))]
        congr 1
        exact Subsingleton.elim _ _
      have e2 := congrArg (fun r => (r.map (φ.symm : C((Circle × Circle) × I, X))).cast
        (rfl : end_ i = _) (by rw [← hzi]; simp : z = φ.symm ((φ z).1, i))) e1
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] at e2
      refine (congrArg qmk (Path.ext (funext fun t => ?_))).trans e2
      show L t = φ.symm (φ (L t))
      rw [φ.symm_apply_apply]
    have hp : p = p₁.trans (qmk L') := by
      rw [← hLL', hL, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    rw [hp]
    refine Piece.of_trans (hend i hi) hz p₁ L' fun t => ?_
    rw [hbd]
    show (φ (φ.symm (α t, i))).2 = 0 ∨ (φ (φ.symm (α t, i))).2 = 1
    simpa using hi
  rcases (hbd z).1 hz with h | h
  · exact .inl (key 0 (.inl rfl) _ h)
  · exact .inr (key 1 (.inr rfl) _ h)

/-- All planes over a connected boundary of index two are two. -/
theorem exists_two_of_index (hX : IsToralPiece X) (hc : IsConnected (manifoldBoundary 3 X))
    (hidx : ∀ a, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 X, X)) a).range.index = 2) :
    ∃ a b : Piece x₀ (manifoldBoundary 3 X), ∀ q, q = a ∨ q = b := by
  have := hX.connectedSpace
  have := hX.compactSpace
  have := hX.isOrientableManifold.1.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (hX.isOrientableManifold.1.isClosedTopologicalManifold_boundary
    (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : ConnectedSpace (manifoldBoundary 3 X) := isConnected_iff_connectedSpace.1 hc
  have : PathConnectedSpace (manifoldBoundary 3 X) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, hz⟩ := hX.boundary_nonempty
  obtain ⟨γ⟩ : Nonempty (Path x₀ z) := ⟨PathConnectedSpace.somePath _ _⟩
  set u := Piece.of hz (qmk γ)
  have horb : orbit (FundamentalGroup X x₀) u = univ := eq_univ_of_forall fun q => by
    obtain ⟨y, hy, p, rfl⟩ := q.exists_of
    let η := PathConnectedSpace.somePath (⟨z, hz⟩ : manifoldBoundary 3 X) ⟨y, hy⟩
    obtain ⟨k, hk⟩ := Canon.exists_loop_trans_eq
      ((qmk γ).trans (qmk (η.map continuous_subtype_val))) p
    refine ⟨k⁻¹, ?_⟩
    show k⁻¹ • u = _
    rw [← hk, ← Path.Homotopic.Quotient.trans_assoc,
      Piece.of_trans hz hy _ _ fun t => (η t).2, Piece.smul_of, inv_inv]
  have hcard : (orbit (FundamentalGroup X x₀) u).ncard = 2 := by
    rw [← index_stabilizer, show stabilizer (FundamentalGroup X x₀) u =
      Canon.CharacterVariety.pi1Image (manifoldBoundary 3 X) ⟨z, hz⟩ γ from
      Subgroup.ext fun g => mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g hz γ)]
    unfold Canon.CharacterVariety.pi1Image
    rw [MonoidHom.range_comp]
    exact (Subgroup.index_map_of_bijective
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.bijective _).trans (hidx ⟨z, hz⟩)
  rw [horb] at hcard
  obtain ⟨a, b, -, hab⟩ := ncard_eq_two.1 hcard
  exact ⟨a, b, fun q => hab.le (mem_univ q)⟩

/-- **A piece that is virtually boundary has no three planes.** -/
theorem eq_or_eq_of_isVirtuallyBoundary (hX : IsToralPiece X) (hvb : IsVirtuallyBoundary X)
    {u v : Piece x₀ (manifoldBoundary 3 X)} (huv : u ≠ v) (q : Piece x₀ (manifoldBoundary 3 X)) :
    q = u ∨ q = v := by
  obtain ⟨a, b, hab⟩ : ∃ a b : Piece x₀ (manifoldBoundary 3 X), ∀ q, q = a ∨ q = b := by
    rcases hvb.product_or_index_eq_two hX with h | ⟨hc, hidx⟩
    · exact h.elim fun φ => exists_two_of_product hX φ
    · exact exists_two_of_index hX hc hidx
  rcases hab u with rfl | rfl <;> rcases hab v with rfl | rfl <;> rcases hab q with rfl | rfl <;>
    simp_all

end LowDimensionalTopology.Chambers

end
