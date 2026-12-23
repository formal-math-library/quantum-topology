import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.TQFT.UnorientedBordism
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Manifolds and bordisms as elements of the spaces of bordisms

When a closed manifold thickened by an interval, or a bordism cut out between two times, is a
given element of the bordisms in one direction, and when an element in fewer directions is the
iterated loop at the empty manifold of one in more directions.

## Main definitions

* `Canon.Bordism.IsThickening`, `Canon.Bordism.IsEmbeddedBordism`, `Canon.Bordism.IsLoopingOf`.
-/

open Set
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {d m : ℕ} {k₁ : Fin 1 → ℕ}

/-- `v` is the closed manifold `M`, embedded in `ℝ^∞` by `e`, times the interval of `v`: the
object that `M` is in the category of bordisms.


-/
def IsThickening (v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0) (M : ClosedManifold d)
    (e : M.carrier → ℕ → ℝ) : Prop :=
  (∃ N : ℕ, (∀ x j, N ≤ j → e x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞
        fun x (j : Fin N) ↦ e x j) ∧
    v.part 0 = {p | timeParam p ∈ v.intervals.box ∧ p.1.1 ∈ range e}

/-- The bordism `W` is the part of `v` between the lower third point of its first interval and the
upper third point of its last, its incoming boundary being parametrised by `e₀` in the slice at the
lower and its outgoing boundary by `e₁` in the slice at the upper of these times.


-/
def IsEmbeddedBordism {M N : ClosedManifold d} (v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0)
    (W : UnorientedBordism M N) (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) : Prop :=
  let I := v.intervals 0
  let s : TopologicalSimplex 0 := stdSimplex.vertex 0
  let c₀ := (2 * I.lo 0 s + I.hi 0 s) / 3
  let c₁ := (I.lo (Fin.last (k₁ 0)) s + 2 * I.hi (Fin.last (k₁ 0)) s) / 3
  ∃ ι : W.carrier → (ℕ → ℝ) × ℝ,
    (∃ R : ℕ, (∀ w j, R ≤ j → (ι w).1 j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
        fun w ↦ ((fun j : Fin R ↦ (ι w).1 j), (ι w).2)) ∧
    range ι = {q | q.2 ∈ Icc c₀ c₁ ∧
      ∃ p ∈ v.part 0, p.1.1 = q.1 ∧ p.1.2 0 = q.2} ∧
    (∀ x, ι (W.inCollar (x, 0)) = (e₀ x, c₀)) ∧
    ∀ y, ι (W.outCollar (y, 0)) = (e₁ y, c₁)

variable {D r l : ℕ} {k' : Fin r → ℕ} {K : Fin (d + r) → ℕ}

/-- Read the first `d` of `d + r` times as further coordinates of `ℝ^∞`, put in front. -/
def prependTimes (d : ℕ) (p : Ambient (d + r)) : Ambient r :=
  (fun j ↦ if h : j < d then p.2 (Fin.castAdd r ⟨j, h⟩) else p.1 (j - d),
    fun i ↦ p.2 (Fin.natAdd d i))

/-- The source's map `u` on `d`-fold loops at the empty manifold, for bordisms of any dimension
`D` in any number of directions: `w` has two intervals in each of its first `d` directions and its
manifold avoids both, so that it is an iterated morphism from the empty manifold to itself, and
`v` is `w` with these intervals forgotten and these times read as coordinates of the ambient space.
The first interval is read as `(a₀, b₀]` and the last as `[a₁, b₁)`, closed in the open box as in
the source's Section 4.3; as the time is submersive over them, avoiding them is the same as having
empty faces over their interiors.


-/
def IsLoopingOf (v : BordismFamilyOfDim D r m k' l) (w : BordismFamilyOfDim D (d + r) m K l) :
    Prop :=
  (∀ i, ∃ h : k' i = K (Fin.natAdd d i), ∀ j s,
      (v.intervals i).lo j s = (w.intervals (Fin.natAdd d i)).lo (Fin.cast (by rw [h]) j) s ∧
        (v.intervals i).hi j s = (w.intervals (Fin.natAdd d i)).hi (Fin.cast (by rw [h]) j) s) ∧
    (∀ β, ∀ p ∈ w.part β, ∀ (i : Fin d) (j : Fin (K (Fin.castAdd r i) + 1)),
      p.1.2 (Fin.castAdd r i) ∉ Icc ((w.intervals (Fin.castAdd r i)).lo j p.2)
        ((w.intervals (Fin.castAdd r i)).hi j p.2)) ∧
    (∀ β, v.part β = (fun p : Point (d + r) l ↦ (prependTimes d p.1, p.2)) '' w.part β) ∧
    ∀ i : Fin d, K (Fin.castAdd r i) = 1

end Canon.Bordism
