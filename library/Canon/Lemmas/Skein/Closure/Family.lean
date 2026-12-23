/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.Closure.Interface
import Canon.Lemmas.QuantumTrace.Boundary.Leading

/-!
# The plus normal tangles of a glued space of triangles which come from its closures

Let `S` be the glued space of a labelling `side₀` of the sides of finitely many ideal
triangles.  For every family `num` of numbers on the boundary sides with an even sum we fix one
closure pattern `Surface.ClosurePattern.ofNum num` with these numbers, that is one matching of
the strands.  Given, for every closure pattern `P`, a family of stated tangles `x P c` of the
closure of `S` with edge numbers `k P c`, a stated tangle `X` of `S` is a *member* of type `ν`
(`Surface.ClosurePattern.IsMember`) if for some `num` and some `c`, with `P = ofNum num`:

* the numbers `k P c` are the edge numbers of a closure (`Surface.ClosurePattern.IsClosed`);
* the bands of `X` are the part in `S` of the bands of `x P c`;
* on every boundary side every end of `X` with the state `+` is higher than every end with the
  state `-`;
* `X` is plus normal of type `ν` (`Skein.IsPlusNormal`), and the total numbers of `ν` on the
  edges of `S` are those of `k P c`.

## Main definitions

* `Surface.ClosurePattern.ofNum`: the chosen closure pattern with given numbers of strands.
* `Surface.ClosurePattern.IsMember`: the members.
-/

universe u t w

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E}

/-- The chosen closure pattern with the numbers `num` of strands on the boundary sides: the
matching is a chosen involution without fixed points of the set of the strands, which has an
even number of elements. -/
def ofNum [Finite F] (num : BoundarySide side₀ → ℕ)
    (h : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b)))) : ClosurePattern side₀ where
  num := num
  partner := (exists_involutive_ne h).choose
  partner_partner := (exists_involutive_ne h).choose_spec.1
  partner_ne := (exists_involutive_ne h).choose_spec.2

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- The stated tangle `X` of the glued space of the labelling `side₀` is a *member* of type `ν`
of the family which comes from the stated tangles `x P c`, with the edge numbers `k P c`, of the
closures of the glued space: for some numbers `num` of strands and some `c`, with the chosen
pattern `P = ofNum num`, the numbers `k P c` are the edge numbers of a closure, the bands of `X`
are the part of the bands of `x P c` in the glued space, on every boundary side the ends of `X`
with the state `+` are higher than those with the state `-`, and `X` is plus normal of type
`ν`, with the total numbers of `k P c` on the old edges. -/
def IsMember (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (χ : F → ModelTriangle.{u} → IdealRealization side₀) {ι : ClosurePattern side₀ → Type w}
    (x : ∀ P : ClosurePattern side₀, ι P →
      Skein.StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
    (k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ)
    (X : Skein.StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ) : Prop :=
  ∃ (num : BoundarySide side₀ → ℕ) (h : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b))))
    (c : ι (ofNum num h)),
    (ofNum num h).IsClosed (fun e => (k _ c e : ℤ)) ∧
    X.1.1 = Prod.map (ofNum num h).incl (id : ℝ → ℝ) ⁻¹' (x _ c).1.1 ∧
    (∀ b : BoundarySide side₀, ∀ p ∈ X.1.2 1, ∀ q ∈ X.1.2 (-1), p.1 ∈ sideSet b →
      q.1 ∈ sideSet b → q.2 < p.2) ∧
    Skein.IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X ν ∧
    ∀ e, (ν e).1 + (ν e).2 = k _ c (Label.old e)

end ClosurePattern

end Surface
