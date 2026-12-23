import Canon.Other.Proofs.Manifold.Surface.CombinatorialMap
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Combinatorial maps: two definitions agree

A `Canon.CombinatorialMap` is a connected `CombinatorialMap`: both consist of a finite set of darts,
the counterclockwise rotation about the vertices and the involution that exchanges the two darts of
an edge, and only the first one asks the two permutations to act transitively.  Vertices and edges
are the same cycles of darts.  The first one lists a face by the darts that have it on their right,
the second one by those that have it on their left, which are the opposite darts in the opposite
order.
-/

namespace Published3.Links

/-- The combinatorial map with the same darts, rotation and involution. -/
def toCombinatorialMap (m : Canon.CombinatorialMap) : CombinatorialMap where
  H := m.Dart
  rot := m.rotation
  opp := m.edgeFlip
  opp_opp := m.edgeFlip_edgeFlip
  opp_ne := m.edgeFlip_ne

/-- **The two kinds of combinatorial maps agree**: the first are those of the second on which the
rotation and the involution generate a group that is transitive on the darts. -/
def combinatorialMapEquiv : Canon.CombinatorialMap ≃ {Γ : CombinatorialMap //
    ∀ h h', ∃ g ∈ Subgroup.closure {Γ.rot, Γ.opp}, g h = h'} where
  toFun m := ⟨toCombinatorialMap m, m.connected⟩
  invFun Γ :=
    { Dart := Γ.1.H
      rotation := Γ.1.rot
      edgeFlip := Γ.1.opp
      edgeFlip_edgeFlip := Γ.1.opp_opp
      edgeFlip_ne := Γ.1.opp_ne
      connected := Γ.2 }
  left_inv _ := rfl
  right_inv _ := rfl

variable (m : Canon.CombinatorialMap)

/-- The two maps have the same edges. -/
theorem edge_toCombinatorialMap_eq_iff (d d' : m.Dart) :
    (toCombinatorialMap m).edge d = (toCombinatorialMap m).edge d' ↔ m.edgeOf d = m.edgeOf d' :=
  Iff.rfl

/-- Walking around a face on the left is walking backwards around the face on the right of the
opposite darts. -/
theorem facePerm_toCombinatorialMap :
    (toCombinatorialMap m).facePerm = m.edgeFlip * m.facePerm⁻¹ * m.edgeFlip⁻¹ := by
  have h : m.edgeFlip⁻¹ = m.edgeFlip :=
    Equiv.ext fun d => Equiv.Perm.inv_eq_iff_eq.2 (m.edgeFlip_edgeFlip d).symm
  rw [Canon.CombinatorialMap.facePerm, mul_inv_rev, h, ← mul_assoc,
    show m.edgeFlip * m.edgeFlip = 1 from Equiv.ext m.edgeFlip_edgeFlip, one_mul]
  rfl

/-- Two darts have the same face on their left exactly when the opposite darts have the same face
on their right. -/
theorem sameCycle_facePerm_toCombinatorialMap_iff (d d' : m.Dart) :
    (toCombinatorialMap m).facePerm.SameCycle d d' ↔
      m.faceOf (m.edgeFlip d) = m.faceOf (m.edgeFlip d') := by
  have h : ∀ x, m.edgeFlip⁻¹ x = m.edgeFlip x := fun x =>
    Equiv.Perm.inv_eq_iff_eq.2 (m.edgeFlip_edgeFlip x).symm
  have key : (m.edgeFlip * m.facePerm⁻¹ * m.edgeFlip⁻¹).SameCycle d d' ↔
      m.facePerm.SameCycle (m.edgeFlip d) (m.edgeFlip d') := by
    rw [Equiv.Perm.sameCycle_conj, h, h, Equiv.Perm.sameCycle_inv]
  rw [facePerm_toCombinatorialMap, Canon.CombinatorialMap.faceOf, Canon.CombinatorialMap.faceOf,
    Sum.inl_injective.eq_iff, Quotient.eq]
  exact key

end Published3.Links
