/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.ClosedNumbers
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Skein.Closure.Family
import Canon.Lemmas.Skein.SortedStates

/-!
# A member of the family of a glued space is determined by its type

Let `S` be the glued space of a labelling `side₀` of the sides of finitely many ideal
triangles, and let stated tangles `x P c` with edge numbers `k P c` be given in the closures of
`S`, the edge numbers determining `c`.  Two members of the same type `ν` of the family which
comes from them (`Surface.ClosurePattern.IsMember`) are equal: the total numbers of `ν` on the
boundary sides are the numbers of strands of the closure pattern, so both members come from the
same closure; there the edge numbers of a closure are determined by their values on the edges
of `S`, which are the total numbers of `ν`, so both members have the same bands; and their
states are sorted on every boundary side, with the state sums given by `ν`.

## Main statements

* `Surface.ClosurePattern.IsMember.eq`: two members of the same type are equal.
* `Surface.ClosurePattern.IsMember.of_sorted`: the sorted parts of the closed tangles of closure
  type are members.
-/

universe u t w

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [Finite F]
  [hs₀ : Fact (SideLeTwo side₀)]

/-- **A member is determined by its type.**  Let the edge numbers `k P c` determine `c`, for
every closure pattern `P`.  Then two members of the same type `ν` of the family which comes
from the stated tangles `x P c` of the closures are equal. -/
theorem IsMember.eq {hsurj : ∀ e, ∃ f k, side₀ f k = e}
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {ι : ClosurePattern side₀ → Type w}
    {x : ∀ P : ClosurePattern side₀, ι P →
      StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    {k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ} (hk : ∀ P, Function.Injective (k P))
    {X X' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {ν : E → ℕ × ℕ}
    (h : IsMember hsurj χ x k X ν) (h' : IsMember hsurj χ x k X' ν) : X = X' := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  obtain ⟨num, hev, c, hcl, hB, hs, hpn, htot⟩ := h
  obtain ⟨num', hev', c', hcl', hB', hs', hpn', htot'⟩ := h'
  -- the numbers of strands are the total numbers of the type on the boundary sides
  have hnum : num = num' := by
    funext b
    have h1 : ((k _ c (Label.old (side₀ b.1.1 b.1.2)) : ℕ) : ℤ) = (num b : ℕ) := hcl.1 b
    have h2 : ((k _ c' (Label.old (side₀ b.1.1 b.1.2)) : ℕ) : ℤ) = (num' b : ℕ) := hcl'.1 b
    have h3 := htot (side₀ b.1.1 b.1.2)
    have h4 := htot' (side₀ b.1.1 b.1.2)
    omega
  subst hnum
  -- the edge numbers of the two closed tangles agree
  have hc : c = c' := by
    apply hk
    have h1 := IsClosed.eq_of_old _ hcl hcl' fun e => by
      change ((k _ c (Label.old e) : ℕ) : ℤ) = (k _ c' (Label.old e) : ℕ)
      rw [← htot e, ← htot' e]
    funext e
    exact_mod_cast congrFun h1 e
  subst hc
  -- the states are sorted, with the state sums of the type
  refine StatedTangle.eq_of_sorted (hB.trans hB'.symm)
    (C := fun b : BoundarySide side₀ => sideSet b) boundary_eq_iUnion_sideSet.subset
    (fun b => ?_) hs hs'
  rw [← edgeSet_ofSide_side hsurj b,
    hpn.stateSum_edgeSet hχ (isBoundaryEdge_ofSide_side hsurj b),
    hpn'.stateSum_edgeSet hχ (isBoundaryEdge_ofSide_side hsurj b)]

/-- **The sorted parts of the closed tangles of closure type are members.**  Let `x P c`, for
the chosen pattern `P` with the numbers `num`, be plus normal of type `(k P c, 0)` in the
closure, with the edge numbers of a closure.  Then every stated tangle of the glued space whose
bands are the part of the bands of `x P c`, and whose states are sorted on every boundary side,
is a member of the family. -/
theorem IsMember.of_sorted {hsurj : ∀ e, ∃ f k, side₀ f k = e}
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {ι : ClosurePattern side₀ → Type w}
    {x : ∀ P : ClosurePattern side₀, ι P →
      StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    {k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ} {num : BoundarySide side₀ → ℕ}
    (h : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b)))) (c : ι (ofNum num h))
    {χ' : (ofNum num h).Face → ModelTriangle.{u} → IdealRealization (ofNum num h).side}
    (hχ' : ((ofNum num h).triangulation hsurj).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ')
    (hc : IsPlusNormal ((ofNum num h).triangulation hsurj) χ' (x _ c) fun e => (k _ c e, 0))
    (hcl : (ofNum num h).IsClosed fun e => (k _ c e : ℤ))
    {X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hX : X.1.1 = Prod.map (ofNum num h).incl (id : ℝ → ℝ) ⁻¹' (x _ c).1.1)
    (hs : ∀ b : BoundarySide side₀, ∀ p ∈ X.1.2 1, ∀ q ∈ X.1.2 (-1), p.1 ∈ sideSet b →
      q.1 ∈ sideSet b → q.2 < p.2) :
    ∃ ν : E → ℕ × ℕ, IsMember hsurj χ x k X ν := by
  obtain ⟨ν₁, hν₁, htot, -⟩ :=
    (ofNum num h).exists_isPlusNormal_of_eq_preimage_incl hsurj hχ' hχ hc hX
  exact ⟨ν₁, num, h, c, hcl, hX, hs, hν₁, fun e => by rw [htot e, add_zero]⟩

end ClosurePattern

end Surface
