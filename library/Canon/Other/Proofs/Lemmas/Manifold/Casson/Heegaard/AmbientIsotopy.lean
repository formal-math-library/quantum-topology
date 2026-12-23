import Canon.Other.Proofs.Lemmas.Manifold.Casson.IntersectionUnique
import Canon.Other.Proofs.Topology.SpecialUnitaryGroup

/-!
# Isotopies of tuples that keep the relator

An equivariant isotopy of all tuples that keeps the value of the relator of the surface and moves
only a compact set of irreducible tuples restricts to an equivariant isotopy of the
representations of the surface. Unlike the latter it extends to surfaces of higher genus.

## Main definitions

* `Canon.CassonHeegaard.IsAmbientIsotopy`

## Main results

* `Canon.CassonHeegaard.IsAmbientIsotopy.isEquivariantIsotopy`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- An isotopy of all tuples commuting with conjugation, keeping the value of the relator and
supported in a compact set of irreducible tuples. -/
structure IsAmbientIsotopy
    (Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) : Prop where
  /-- The family and its inverse extend smoothly to tuples of matrices. -/
  smooth : ∃ F G : ℝ → (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ,
    ContDiff ℝ ∞ (uncurry F) ∧ ContDiff ℝ ∞ (uncurry G) ∧
    ∀ t x, F t (entries x) = entries (Φ t x) ∧ G t (entries (Φ t x)) = entries x
  /-- Each member is a bijection. -/
  bijective : ∀ t, Bijective (Φ t)
  /-- It starts at the identity. -/
  zero : ∀ x, Φ 0 x = x
  /-- It keeps the value of the relator. -/
  relatorValue_map : ∀ t x, relatorValue (Φ t x) = relatorValue x
  /-- It commutes with conjugation. -/
  map_conjugate : ∀ t x k, Φ t (conjugate k x) = conjugate k (Φ t x)
  /-- Nothing moves outside a compact set of irreducible tuples. -/
  compactSupport : ∃ C : Set (SUTwoTuple (Fin g × Fin 2)), IsCompact C ∧
    (∀ x ∈ C, IsIrreducibleTuple x) ∧ ∀ t, ∀ x ∉ C, Φ t x = x

/-- The relator is continuous in the tuple. -/
theorem continuous_relatorValue : Continuous (relatorValue (g := g)) := by
  change Continuous fun x : SUTwoTuple (Fin g × Fin 2) =>
    FreeGroup.lift x (SurfaceWord.orientableWord g)
  induction SurfaceWord.orientableWord g using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of i => simpa using continuous_apply i
  | inv_of i h => simp only [map_inv]; exact h.inv
  | mul a b ha hb => simp only [map_mul]; exact ha.mul hb

namespace IsAmbientIsotopy

variable {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
  (hΦ : IsAmbientIsotopy Φ)
include hΦ

/-- Only irreducible tuples move, so irreducibility is kept. -/
theorem isIrreducibleTuple_iff (t : ℝ) (x : SUTwoTuple (Fin g × Fin 2)) :
    IsIrreducibleTuple (Φ t x) ↔ IsIrreducibleTuple x := by
  obtain ⟨C, -, hC, hfix⟩ := hΦ.compactSupport
  have hred : ∀ y, ¬ IsIrreducibleTuple y → Φ t y = y := fun y hy => hfix t y fun h => hy (hC y h)
  refine ⟨fun h => by_contra fun hx => hx (hred x hx ▸ h), fun h => by_contra fun hy => hy ?_⟩
  have e := (hΦ.bijective t).1 (hred _ hy)
  rwa [e]

/-- Its restriction to the representations of the surface is an equivariant isotopy. -/
theorem isEquivariantIsotopy : IsEquivariantIsotopy Φ where
  smooth := by
    obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
    exact ⟨F, G, hF, hG, fun t x _ => hFG t x⟩
  bijOn t := by
    refine ⟨fun x hx => ⟨(hΦ.relatorValue_map t x).trans hx.1,
      (hΦ.isIrreducibleTuple_iff t x).2 hx.2⟩, (hΦ.bijective t).1.injOn, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := (hΦ.bijective t).2 y
    exact ⟨x, ⟨(hΦ.relatorValue_map t x).symm.trans hy.1,
      (hΦ.isIrreducibleTuple_iff t x).1 hy.2⟩, rfl⟩
  zero x _ := hΦ.zero x
  compactSupport := by
    obtain ⟨C, hC, hirr, hfix⟩ := hΦ.compactSupport
    refine ⟨C ∩ relatorValue ⁻¹' {1}, fun x hx => ⟨hx.2, hirr x hx.1⟩,
      hC.inter_right (isClosed_singleton.preimage continuous_relatorValue),
      fun t x hx hxC => hfix t x fun h => hxC ⟨h, hx.1⟩⟩
  map_conjugate t x _ k := hΦ.map_conjugate t x k

end IsAmbientIsotopy

end Canon.CassonHeegaard

end
