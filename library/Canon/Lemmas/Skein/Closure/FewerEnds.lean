/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.ClosedNumbers
import Canon.Lemmas.Skein.Closure.PartCount

/-!
# A plus normal tangle of the closure under the numbers of the fans: closed, or fewer ends

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`, and let `U` be a plus normal stated tangle of the closure of
type `(k, 0)` whose edge numbers `k` are at most the numbers of strands of the fans on the
sides of the triangles of the fans.  A tangle `X` of `S` whose bands are the part of the bands
of `U` in `S` has at most `num b` ends over every boundary side `b`.  Either it has `num b` ends
over every `b`, and then `k` are the edge numbers of a closure, or it has fewer ends than the
sum of the numbers `num b`.

## Main statements

* `Surface.ClosurePattern.endCount_sideSet_le`: at most `num b` ends over the boundary side `b`.
* `Surface.ClosurePattern.isClosed_or_endCount_lt`: closed, or fewer ends.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  (P : ClosurePattern side₀) [Finite F]

omit hs₀ [Finite F] in
/-- Edge numbers under the numbers of strands of the fans are at most `num b` on the boundary
side `b`. -/
theorem old_le_num_of_le {k : P.Label → ℕ}
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i) (b : BoundarySide side₀) :
    k (Label.old (side₀ b.1.1 b.1.2)) ≤ P.num b := by
  have h := hle ⟨b, 0⟩ 2
  rwa [side_inr, earSide_zero_two, earNum_zero_two] at h

/-- **At most `num b` ends over the boundary side `b`.**  Let `U` be a plus normal stated tangle
of the closure of type `(k, 0)`, with `k` at most the numbers of strands of the fans on the
sides of the triangles of the fans.  A tangle of the surface whose bands are the preimage of the
bands of `U` has `k (old b)` ends, at most `num b`, over the boundary side `b`. -/
theorem endCount_sideSet_le (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ')
    {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)} {k : P.Label → ℕ}
    (hU : IsPlusNormal (P.triangulation hsurj) χ' U fun e => (k e, 0))
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i) {L : Type*}
    {X : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) L}
    (hX : X.1.1 = Prod.map P.incl id ⁻¹' U.1.1) (b : BoundarySide side₀) :
    X.endCount (sideSet b) = k (Label.old (side₀ b.1.1 b.1.2)) ∧
      X.endCount (sideSet b) ≤ P.num b := by
  have h := P.endCount_sideSet_of_eq_preimage_incl hsurj hχ' hU hX b
  rw [add_zero] at h
  exact ⟨h, h ▸ P.old_le_num_of_le hle b⟩

/-- **Closed, or fewer ends.**  Let `U` be a plus normal stated tangle of the closure of type
`(k, 0)`, with `k` at most the numbers of strands of the fans on the sides of the triangles of
the fans, and `X` a tangle of the surface whose bands are the preimage of the bands of `U`.
Then `k` are the edge numbers of a closure, or `X` has fewer ends than the sum of the numbers
`num b` of the pattern. -/
theorem isClosed_or_endCount_lt [Fintype (BoundarySide side₀)]
    (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ')
    {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)} {k : P.Label → ℕ}
    (hU : IsPlusNormal (P.triangulation hsurj) χ' U fun e => (k e, 0))
    (hle : ∀ y i, k (P.side (Sum.inr y) i) ≤ P.earNum y i) {L : Type*}
    {X : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) L}
    (hX : X.1.1 = Prod.map P.incl id ⁻¹' U.1.1) :
    P.IsClosed (fun e => (k e : ℤ)) ∨ X.endCount univ < ∑ b, P.num b := by
  by_cases hb : ∀ b : BoundarySide side₀, k (Label.old (side₀ b.1.1 b.1.2)) = P.num b
  · exact Or.inl (P.isClosed_of_isPlusNormal hsurj hU hle hb)
  · right
    rw [not_forall] at hb
    obtain ⟨b₀, hb₀⟩ := hb
    rw [← sum_endCount_sideSet X]
    refine Finset.sum_lt_sum (fun b _ => (P.endCount_sideSet_le hsurj hχ' hU hle hX b).2)
      ⟨b₀, Finset.mem_univ _, ?_⟩
    rw [(P.endCount_sideSet_le hsurj hχ' hU hle hX b₀).1]
    exact lt_of_le_of_ne (P.old_le_num_of_le hle b₀) hb₀

end ClosurePattern

end Surface
