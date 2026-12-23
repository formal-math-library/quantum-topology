/-
Inverted pairs of odd involutions leave a standard graph one vertex without darts.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Code
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.InvertedPairs
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.NoNormalCyclic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossKinds

/-!
# Interval bundles against standard graphs

The group of an interval bundle over a closed surface has two odd involutions with a product that
all keep or invert.  In a standard graph the product leaves no dart, and at the one vertex, a
lattice or a vertical model, such involutions are equal.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardGraph.eq_of_normalized_pair`.
* `LowDimensionalTopology.Refuter.eq_of_normalized_pair_lattice`,
  `LowDimensionalTopology.Fibred.IsVerticalModel.eq_of_normalized_pair`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting

noncomputable section

namespace LowDimensionalTopology.Fibred

/-- **A vertical model has no pair of odd involutions with a product kept up to inversion.** -/
theorem IsVerticalModel.eq_of_normalized_pair {G : Type} [Group G] {X : MarkedVertex G}
    {c : VerticalCode} {e : c.Group ≃* G} (h : IsVerticalModel c X e) {r r' : G} (hr : r * r = 1)
    (hodd : X.parity r ≠ 1) (hr' : r' * r' = 1)
    (hn : ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹) : r = r' := by
  obtain ⟨s, rfl⟩ := e.surjective r
  obtain ⟨s', rfl⟩ := e.surjective r'
  rw [h.parity] at hodd
  refine congrArg e (h.valid.shape.eq_of_normalized_pair
    (e.injective (by rw [map_mul, map_one]; exact hr)) hodd
    (e.injective (by rw [map_mul, map_one]; exact hr')) fun x => ?_)
  simpa only [← map_mul, ← map_inv, e.injective.eq_iff] using hn (e x)

end LowDimensionalTopology.Fibred

namespace LowDimensionalTopology.Refuter

/-- A certified vertex has no pair of odd involutions with a product kept up to inversion. -/
theorem eq_of_normalized_pair_lattice {G J : Type} [Group G] [Finite J] {D : LatticeData G J}
    {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {χ : G →* Multiplicative (ZMod 2)}
    (hD : D.IsCertificate ρ χ.ker) (htf : ∀ g ∈ χ.ker, IsOfFinOrder g → g = 1) {r r' : G}
    (hodd : χ r ≠ 1) (hr' : r' * r' = 1) (hodd' : χ r' ≠ 1)
    (hn : ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹) : r = r' := by
  have hz : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
  have h1 : r * r' = 1 := hD.eq_one_of_zpowers_invariant htf
    (MonoidHom.mem_ker.2 (by rw [map_mul, hz _ _ hodd hodd'])) fun g _ z hzm => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hzm
      rw [← conj_zpow]
      rcases hn g with e | e <;> rw [e]
      exacts [⟨k, rfl⟩, ⟨-k, (inv_zpow' _ _).symm⟩]
  calc r = r * (r' * r') := by rw [hr', mul_one]
    _ = r' := by rw [← mul_assoc, h1, one_mul]

variable {K V D : Type} [Group K] {Γ : GraphGroup K V D}
  {χ : Γ.Group →* Multiplicative (ZMod 2)} {X : ∀ v, MarkedVertex ↥(Γ.grp v)}
  {small : Set V} {endOf : D → ℕ}

/-- **A standard graph has no pair of odd involutions with a product kept up to inversion**, when
its vertices, alone, have none. -/
theorem IsStandardGraph.eq_of_normalized_pair (h : IsStandardGraph Γ χ X small endOf)
    {r r' : Γ.Group} (hr : r * r = 1) (hodd : χ r ≠ 1) (hr' : r' * r' = 1) (hodd' : χ r' ≠ 1)
    (hn : ∀ x, x * (r * r') * x⁻¹ = r * r' ∨ x * (r * r') * x⁻¹ = (r * r')⁻¹)
    (hvertex : IsEmpty D → ∀ v, v ∉ small → ∀ a b : ↥(Γ.grp v), a * a = 1 → (X v).parity a ≠ 1 →
      b * b = 1 → (X v).parity b ≠ 1 →
      (∀ x, x * (a * b) * x⁻¹ = a * b ∨ x * (a * b) * x⁻¹ = (a * b)⁻¹) → a = b) : r = r' := by
  by_contra hne
  have hz : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
  have hD : IsEmpty D := h.isEmpty_darts_of_normalized (t := r * r')
    (by rw [map_mul, hz _ _ hodd hodd'])
    (fun e => hne (by
      calc r = r * (r' * r') := by rw [hr', mul_one]
        _ = r' := by rw [← mul_assoc, e, one_mul])) fun g _ => hn g
  obtain ⟨v, hv, -⟩ := exists_vert_bijective (Γ := Γ)
  have hns : v ∉ small := fun hs => by
    obtain ⟨dd, -⟩ := h.small_dart v hs
    exact hD.elim dd
  obtain ⟨a, rfl⟩ := hv.2 r
  obtain ⟨b, rfl⟩ := hv.2 r'
  rw [h.parity_eq] at hodd hodd'
  refine hne (congrArg (Γ.vert v) (hvertex hD v hns a b (hv.1 (by rw [map_mul, map_one, hr])) hodd
    (hv.1 (by rw [map_mul, map_one, hr'])) hodd' fun x => ?_))
  exact (hn (Γ.vert v x)).imp (fun e => hv.1 (by simpa using e)) fun e => hv.1 (by simpa using e)

end LowDimensionalTopology.Refuter
