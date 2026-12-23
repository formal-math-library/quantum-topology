/-
Sets of tuples that domains beside a closed set keep, and gates of a part of a surface.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Kept tuples

Let a family of circles lie on a surface, and let the other curves avoid a closed set `K` that holds
the basepoint.  A set of tuples is *kept* off `K` if domains without negative coefficients that
vanish at the basepoint do not lead out of it along the family, and domains that vanish at finitely
many corners lead neither into nor out of it.  Examples are the tuples with a point in each window
of a frame and the tuples with as many points as possible in a part of the surface that the circles
enter and leave through a gate.

## Main definitions

* `RefinedNotions.KeepsTuples a w K C R`: domains off `K` keep the set `R`.
* `RefinedNotions.KeepsWindows a w K C W r`: domains and diffeotopies off `K` keep the tuples with a
  point in each of the sets `W`.
* `RefinedNotions.IsGate a i₀ T ψ O p q`: a segment through which the circles enter a set `T`.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Domains beside the circles `a` whose other curves avoid `K` *keep* the set `R` of tuples: those
without negative coefficients that vanish at `w` do not lead out of it, and those that vanish on `C`
have both ends in `R` or none. -/
structure KeepsTuples (a : Fin d → Circle → S) (w : S) (K C : Set S)
    (R : Set (SymmetricProductSpace S d)) : Prop where
  mem_of_nonneg : ∀ {B : Set S} {f : S → ℤ} {x x' : SymmetricProductSpace S d}, IsClosed B →
    Disjoint K B →
    (∀ u ∈ (circleSet a ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet a ∪ B)ᶜ u, f v = f u) →
    (∀ u ∉ circleSet a ∪ B, 0 ≤ f u) → f w = 0 → HasEdgeJumps f a B x x' →
    (∀ p ∈ SymmetricProductSpace.points x, p ∈ B) →
    (∀ p ∈ SymmetricProductSpace.points x', p ∈ B) → x ∈ R → x' ∈ R
  mem_iff : ∀ {B : Set S} {f : S → ℤ} {x x' : SymmetricProductSpace S d}, IsClosed B →
    Disjoint K B →
    (∀ u ∈ (circleSet a ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet a ∪ B)ᶜ u, f v = f u) →
    (∀ p ∈ C, f p = 0) → HasEdgeJumps f a B x x' →
    (∀ p ∈ SymmetricProductSpace.points x, p ∈ B) →
    (∀ p ∈ SymmetricProductSpace.points x', p ∈ B) → (x' ∈ R ↔ x ∈ R)

/-- Larger sets and more corners keep the same tuples. -/
theorem KeepsTuples.mono {a : Fin d → Circle → S} {w : S} {K K' C C' : Set S}
    {R : Set (SymmetricProductSpace S d)} (h : KeepsTuples a w K C R) (hK : K ⊆ K') (hC : C ⊆ C') :
    KeepsTuples a w K' C' R :=
  ⟨fun hB hd => h.mem_of_nonneg hB (hd.mono_left hK),
    fun hB hd hf h0 => h.mem_iff hB (hd.mono_left hK) hf fun p hp => h0 p (hC hp)⟩

/-- The circles `a` *keep the windows* `W` off the set `K` with the finitely many corners `C`: for
each of the parts `r` of the family, domains beside the circles keep the tuples with a point in each
of the sets, and so do diffeotopies that fix the points of `K` and keep the circles. -/
structure KeepsWindows {κ ι : Type*} [Preorder ι] (a : Fin d → Circle → S) (w : S) (K C : Set S)
    (W : κ → Set S) (r : ι →o (Set κ)ᵒᵈ) : Prop where
  basepoint_mem : w ∈ K
  finite : C.Finite
  subset : C ⊆ K
  disjoint : Disjoint C (circleSet a)
  keepsTuples : ∀ i, KeepsTuples a w K C {x | ∀ j : (OrderDual.ofDual (r i) : Set κ),
    ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j}
  map_mem_iff : ∀ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K,
    (∀ t k, Φ.map t '' range (a k) = range (a k)) → ∀ p ∈ circleSet a, ∀ j,
      Φ.map 1 p ∈ W j ↔ p ∈ W j

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The real segment from `p` to `q` of the disc `ψ` is a *gate* of the set `T` for the circles `a`:
they cross it transversely, the set lies above it in the disc, and off the gate no circle enters or
leaves the set.  The circle `a i₀` misses the set. -/
structure IsGate (a : Fin d → Circle → S) (i₀ : Fin d) (T : Set S) (ψ : ℂ → S) (O : Set ℂ)
    (p q : ℝ) : Prop where
  isDisc : BP.IsDisc ψ O
  le : p ≤ q
  mem : ∀ t ∈ Icc p q, (t : ℂ) ∈ O
  left_notMem : ψ p ∉ circleSet a
  right_notMem : ψ q ∉ circleSet a
  transverse : ∀ k θ, ∀ t ∈ Icc p q, a k (Circle.exp θ) = ψ t →
    signedArea (velocity (a k) (Circle.exp θ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ t (1 : ℂ)) ≠ 0
  mem_iff : ∀ z ∈ O, ψ z ∈ T ↔ 0 < z.im
  disjoint : Disjoint T (range (a i₀))
  eventually : ∀ k θ, (∀ t ∈ Icc p q, a k (Circle.exp θ) ≠ ψ t) →
    ∀ᶠ θ' in 𝓝 θ, a k (Circle.exp θ') ∈ T ↔ a k (Circle.exp θ) ∈ T

end RefinedNotions
