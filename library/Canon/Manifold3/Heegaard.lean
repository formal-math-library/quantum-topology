/-
Heegaard splittings of a space into two handlebodies of the same genus.
-/
import Canon.Manifold3.Handlebody
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# Heegaard splittings

A Heegaard splitting of genus `g` of a Hausdorff space `M` is a pair of subsets that cover `M`,
each a handlebody of genus `g`, which meet exactly in the boundary surface of each. The common
boundary `H₁ ∩ H₂` is the Heegaard surface.

The definition is topological. Each piece is identified with the standard handlebody by a
homeomorphism, under which the intersection of the two pieces corresponds to the frontier of the
standard handlebody in `ℂ × ℝ`.

## Main definitions

* `Manifold3.IsHeegaardSplitting g H₁ H₂`: the pair `(H₁, H₂)` is a Heegaard splitting of
  genus `g` of the ambient space.
-/

namespace Manifold3

/-- The subsets `H₁` and `H₂` of the Hausdorff space `M` form a Heegaard splitting of genus `g`:
they cover `M`, and each of them has a homeomorphism onto the standard handlebody of genus `g`
under which its points lying in the other subset are exactly the points sent to the boundary
surface of the standard handlebody. So `M` is the union of two handlebodies of genus `g` glued
along their whole boundaries, and `H₁ ∩ H₂` is the Heegaard surface.

See more: ozsvath-szabo-holomorphic-disks p.5 ; sarkar-wang-algorithm-heegaard-floer p.2
Convention: the pair is ordered and the pieces are handlebodies up to homeomorphism; on an oriented manifold the Heegaard surface is oriented as the boundary of the first piece, so the source's `∂U₀ = Σ = −∂U₁` is the order of the pair and no further condition; smoothness of the Heegaard surface is not asked. -/
structure IsHeegaardSplitting {M : Type*} [TopologicalSpace M] [T2Space M] (g : ℕ)
    (H₁ H₂ : Set M) : Prop where
  /-- The two pieces cover the space. -/
  union_eq_univ : H₁ ∪ H₂ = Set.univ
  /-- The first piece is a handlebody of genus `g` whose boundary surface is `H₁ ∩ H₂`. -/
  exists_homeomorph_fst : ∃ e : H₁ ≃ₜ handlebody g,
    ∀ x : H₁, (x : M) ∈ H₂ ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)
  /-- The second piece is a handlebody of genus `g` whose boundary surface is `H₁ ∩ H₂`. -/
  exists_homeomorph_snd : ∃ e : H₂ ≃ₜ handlebody g,
    ∀ x : H₂, (x : M) ∈ H₁ ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)

end Manifold3
