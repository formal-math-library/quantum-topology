import Canon.Other.Proofs.Knot.Diagram.PicturePiece

/-!
# Reflecting a picture in a rim

A reflection in a rim takes the picture over the open disc to the outside of the closed disc by a
map of space over one of the plane. It keeps the order of heights over each point and reverses the
orientation of the plane at the crossings, and near every end on the rim it carries the strand
onto itself run backwards, so that the reflected picture continues the picture inside smoothly.

## Main definitions

* `Canon.Link.RimMirror`: such a map, for a link and a disc.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Link

/-- A reflection of the picture of a link over a disc in the rim: a map of the plane and a rise
in height, defined round the picture over the closed disc. -/
structure RimMirror (L : Link) (c : ℝ × ℝ) (r : ℝ) where
  /-- The map of the plane. -/
  plane : ℝ × ℝ → ℝ × ℝ
  /-- The change of height over each point. -/
  rise : ℝ × ℝ → ℝ
  smoothAt : ∀ i s, L.shadow i s ∈ roundDisc c r →
    ContDiffAt ℝ ∞ plane (L.shadow i s) ∧ ContDiffAt ℝ ∞ rise (L.shadow i s)
  notMem_disc : ∀ i s, L.shadow i s ∈ openRoundDisc c r → plane (L.shadow i s) ∉ roundDisc c r
  injOn : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow j t ∈ openRoundDisc c r →
    plane (L.shadow i s) = plane (L.shadow j t) → L.shadow i s = L.shadow j t
  immersed : ∀ i s, L.shadow i s ∈ openRoundDisc c r →
    fderiv ℝ plane (L.shadow i s) (deriv (L.shadow i) s) ≠ 0
  reverses : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow i s = L.shadow j t →
    0 < planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) →
    planeCross (fderiv ℝ plane (L.shadow i s) (deriv (L.shadow i) s))
      (fderiv ℝ plane (L.shadow i s) (deriv (L.shadow j) t)) < 0
  reflects : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
    ∃ τ : ℝ → ℝ, τ s = s ∧ ContDiffAt ℝ ∞ τ s ∧ deriv τ s < 0 ∧ ∀ᶠ u in 𝓝 s,
      plane (L.shadow i u) = L.shadow i (τ u) ∧
        L.curve i u 2 + rise (L.shadow i u) = L.curve i (τ u) 2

namespace RimMirror

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The map of space over the map of the plane. -/
def spaceMap (M : L.RimMirror c r) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(M.plane (x 0, x 1)).1, (M.plane (x 0, x 1)).2, x 2 + M.rise (x 0, x 1)]

/-- The link is reflected outside a disc: there it is the reflection of the picture inside, run
backwards. -/
structure IsReflected (M : L.RimMirror c r) (L' : Link) : Prop where
  mem_iff : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∉ roundDisc c r →
    (x ∈ L'.image ↔
      ∃ i s, L.shadow i s ∈ openRoundDisc c r ∧ M.spaceMap (L.curve i s) = x)
  backwards : ∀ i s, L.shadow i s ∈ openRoundDisc c r →
    ∀ j t, L'.curve j t = M.spaceMap (L.curve i s) →
      ∃ a : ℝ, a < 0 ∧ deriv (fun u => M.spaceMap (L.curve i u)) s = a • deriv (L'.curve j) t

end RimMirror

end Canon.Link

end
