/-
The standard generators of the fundamental group of the standard handlebody.
-/
import Canon.Lemmas.Manifold3.HandlebodyCrossing

/-!
# The standard generators of the fundamental group of a handlebody

The standard handlebody `Manifold3.handlebody g` is the product `P × I` of the disc with `g`
holes `P = Manifold3.discWithHoles g` and the unit interval. Its holes lie in a row, about the
points `0, 1, …, g - 1` of the real axis, and the disc with `g` holes is a disc with `g` handles,
the handle of index `i` going around the hole about `i`.

This file fixes a base point of the handlebody and, for each hole, a loop at the base point that
runs once around this hole, counterclockwise, and around no other hole. The classes of these
loops are the standard generators of the fundamental group.

## Main definitions

* `Manifold3.handlebodyBasePoint g`: the base point.
* `Manifold3.handleLoop g i`: the loop around the hole of index `i`.
* `Manifold3.handleGenerator g i`: its class in the fundamental group.
-/

namespace Manifold3

/-- The base point of the standard handlebody of genus `g`: the point `-i/2` of the disc with
holes, below the row of the holes, at the height `0` of the unit interval. -/
noncomputable def handlebodyBasePoint (g : ℕ) : handlebody g :=
  ⟨(⟨0, -(1 / 2)⟩, 0), base_mem_handlebody g⟩

/-- The loop of the standard handlebody around its hole of index `i`, at the height `0` of the
unit interval. It is made of five straight pieces in the disc with holes: from the base point
`-i/2` to the right along the line `y = -1/2` to the point `i + 3/8 - i/2`, up beside the hole
to `i + 3/8 + i/2`, to the left over the hole to `i - 3/8 + i/2`, down beside the hole to
`i - 3/8 - i/2`, and back along the line `y = -1/2` to the base point. (In the formulas the
letter `i` before a fraction is the index of the hole, a real number, and the last `i` is the
imaginary unit.) So it is the boundary of a rectangle that contains the hole about `i` and
meets no other hole, run counterclockwise, with a tail to the base point. -/
noncomputable def handleLoop (g : ℕ) (i : Fin g) :
    Path (handlebodyBasePoint g) (handlebodyBasePoint g) :=
  (((((Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) (⟨i + 3 / 8, -(1 / 2)⟩, 0)).subtypeMk
      fun t => handlebodyCut_subset g (outSegment_mem_handlebodyCut i.2 (by norm_num) t)).trans
    ((Path.segment ((⟨i + 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ)) (⟨i + 3 / 8, 1 / 2⟩, 0)).subtypeMk
      fun t => handlebodyCut_subset g
        (rightSegment_mem_handlebodyCut i.2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) t))).trans
    ((Path.segment ((⟨i + 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ)) (⟨i - 3 / 8, 1 / 2⟩, 0)).subtypeMk
      fun t => handlebodyColumn_subset g i
        (overSegment_mem_handlebodyColumn i.2 (by norm_num) (by norm_num) t))).trans
    ((Path.segment ((⟨i - 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ)) (⟨i - 3 / 8, -(1 / 2)⟩, 0)).subtypeMk
      fun t => handlebodyCut_subset g
        (leftSegment_mem_handlebodyCut i.2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) t))).trans
    ((Path.segment ((⟨i - 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ)) (⟨0, -(1 / 2)⟩, 0)).subtypeMk
      fun t => handlebodyCut_subset g (backSegment_mem_handlebodyCut i.2 (by norm_num) t))

/-- The standard generators `a₁, …, a_g` of the fundamental group of the handlebody `H = P × I`,
where `P` is a closed disc without the interiors of `g` disjoint discs: the handlebody is
`Manifold3.handlebody g`, the base point is `Manifold3.handlebodyBasePoint g`, and the
generator of index `i` is the class of the loop `Manifold3.handleLoop g i`, which runs once
around the hole of index `i`, counterclockwise, and around no other hole; so it crosses the
handle of index `i` exactly once. The source takes `g` positive; for `g = 0` there is no hole and
no generator.

See more: bullock-characters p.5; bullock-characters p.5
Convention: the handles are numbered from left to right by the holes about 0, 1, …, g - 1, where the source counts from 1, and each loop runs counterclockwise around its hole; the source fixes both by a drawing. -/
noncomputable def handleGenerator (g : ℕ) (i : Fin g) :
    FundamentalGroup (handlebody g) (handlebodyBasePoint g) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (handleLoop g i))

end Manifold3
