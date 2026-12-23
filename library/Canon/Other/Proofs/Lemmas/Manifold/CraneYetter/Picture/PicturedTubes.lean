import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Ends
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Link
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling

/-!
# Tubes along the picture

The tubes of the link of a picture are, in a block, the ribbon tubes of its arcs; along a side,
upright cylinders round the strands in the coordinates of the side; round a left side at the
height at which its pair is joined, the tube of the meridian in the coordinates of the arch.

## Main definitions

* `Canon.CraneYetter.IsPicturedTubes`: such tubes of a link.
-/

open Set Real

noncomputable section

namespace Canon.CraneYetter

open ChainMail Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type*} [DecidableEq σ]

/-- The point of the tube of the `m`-th strand at a side, at the length `s` of the way, with the
point `e` of its cross section. -/
def strandPoint (L L' : List (σ × Bool)) (dir : Fin 4 → Bool) (x : σ × Bool) (m : Fin 4) (s : ℝ)
    (e : ℂ) : E :=
  sideCurve L L' x !₂[(strandPlace m).1 + (strandShift (sideForward dir x m) e).1, s,
    (strandPlace m).2 + (strandShift (sideForward dir x m) e).2]

/-- The lengths of a side along which it carries strands. -/
def strandSpan (L' : List (σ × Bool)) : Set ℝ :=
  Ioo (45 / 2) (2 * archHeight L' - stepStart L'.length)

/-- Tubes along the picture of blocks with the given arcs and sides: `ring c` is the component of
the meridian of a pair and `comp` that of a strand. -/
structure IsPicturedTubes (L L' : List (σ × Bool)) (dir : Fin 4 → Bool) {ν : Type*} (place : ν → ℕ)
    (B : ν → BlockArcs) (side : ν → Fin 5 → σ × Bool) (K : Link)
    (tube : Fin K.numComponents → ℝ × ℂ → E) (ring : σ → Fin K.numComponents)
    (comp : (σ × Bool) × Fin 4 → Fin K.numComponents) : Prop where
  isOpenTubeFamily : K.IsOpenTubeFamily tube
  injective_ring : Function.Injective ring
  ring_tube : ∀ c (b : Circle) (e : ℂ), ‖e‖ ≤ 1 →
    onSolidTorus (tube (ring c)) (b, e) =
      archCoord L' (L'.idxOf (c, true)) (((1 + e.re / 3 : ℝ) : ℂ) * b, e.im / 3)
  comp_notMem : ∀ z, comp z ∉ range ring
  side_tube : ∀ x m, ∀ s ∈ strandSpan L', ∀ e : ℂ, ‖e‖ ≤ 1 →
    ∃ b : Circle, onSolidTorus (tube (comp (x, m))) (b, e) = strandPoint L L' dir x m s e
  block_tube : ∀ ξ a, ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ e : ℂ, ‖e‖ ≤ 1 →
    ∃ b : Circle,
      onSolidTorus (tube (comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2))) (b, e) =
        blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e)
  cover : ∀ j, j ∉ range ring → ∀ (b : Circle) (e : ℂ), ‖e‖ ≤ 1 →
    (∃ x m, comp (x, m) = j ∧
      ∃ s ∈ strandSpan L', onSolidTorus (tube j) (b, e) = strandPoint L L' dir x m s e) ∨
    ∃ ξ a, comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j ∧
      ∃ s ∈ Ioo (-1 : ℝ) 2,
        onSolidTorus (tube j) (b, e) = blockShift (place ξ) + ribbonTube ((B ξ).arc a) (s, e)

end Canon.CraneYetter

end
