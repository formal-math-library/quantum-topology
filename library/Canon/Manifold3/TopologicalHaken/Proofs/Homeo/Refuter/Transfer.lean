/-
An isomorphism of the groups of two standard graphs comes from one of the graphs.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Transfer

/-!
# Transfer between standard graphs

An isomorphism of the groups of two standard graphs that keeps the parities is, up to one
conjugation, the isomorphism of an isomorphism of the graphs that keeps the small vertices and
the parities of the marked vertices.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardGraph.exists_iso_of_mulEquiv`.
-/

open LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Refuter.IsStandardGraph

variable {K K' V V' D D' : Type} [Group K] [Group K'] {Γ : GraphGroup K V D}
  {Γ' : GraphGroup K' V' D'} {χ : Γ.Group →* Multiplicative (ZMod 2)}
  {χ' : Γ'.Group →* Multiplicative (ZMod 2)} {X : ∀ v, MarkedVertex ↥(Γ.grp v)}
  {X' : ∀ v, MarkedVertex ↥(Γ'.grp v)} {small : Set V} {small' : Set V'} {endOf : D → ℕ}
  {endOf' : D' → ℕ}

/-- **An isomorphism that keeps the parity is one of the marked graphs followed by a
conjugation.** -/
theorem exists_iso_of_mulEquiv (h : IsStandardGraph Γ χ X small endOf)
    (h' : IsStandardGraph Γ' χ' X' small' endOf') (e : Γ.Group ≃* Γ'.Group)
    (he : ∀ g, χ' (e g) = χ g) :
    ∃ (I : GraphGroup.Iso Γ Γ') (x : V → Γ'.Group) (Φ : Γ.Group ≃* Γ'.Group) (p : V → Γ'.Group),
      (∀ v, v ∈ small ↔ I.vertexEquiv v ∈ small') ∧
      (∀ v, KeepsParity (X v) (X' (I.vertexEquiv v)) (I.grpEquiv v)) ∧
      (∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹) ∧
      p Γ.root = 1 ∧
      (∀ v a, Φ (Γ.vert v a) = p v * Γ'.vert _ (I.grpEquiv v a) * (p v)⁻¹) ∧
      (∀ d, Φ (Γ.dart d) = p (Γ.src d) * I.dartValue d * (p (Γ.tgt d))⁻¹) ∧
      ∀ g, Φ g = (x Γ.root)⁻¹ * e g * x Γ.root := by
  obtain ⟨I, x, Φ, p, hsmall, -, hev, -, hp, hΦv, hΦd, hΦ⟩ :=
    h.isRigidGraph.exists_iso_of_mulEquiv h'.isRigidGraph e fun g => by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, he]
  refine ⟨I, x, Φ, p, hsmall, fun v a => ?_, hev, hp, hΦv, hΦd, hΦ⟩
  rw [← h'.parity_eq, ← h.parity_eq, ← he, hev, map_mul, map_mul, map_inv,
    mul_comm (χ' (x v)), mul_inv_cancel_right]

end LowDimensionalTopology.Refuter.IsStandardGraph
