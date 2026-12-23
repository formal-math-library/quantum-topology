/-
Pictures in a box at the wall.
-/
import Canon.Lemmas.Skein.SLnCounit.WallBlocks

/-!
# Pictures in a box

A picture in a box at the wall has its framings towards the first coordinate, is straight near
its vertices and its ends, and is vertical at its ends, which have given heights and directions.

## Main definitions

* `Skein.SLnCounit.wallVertex`: the vertex next to the wall in the box.
* `Skein.SLnCounit.IsBoxPicture`: such a picture.
-/

open Set RibbonGraphB
open scoped Topology

noncomputable section

namespace Skein.SLnCounit

/-- The vertex next to the wall, in the box of size `r`. -/
def wallVertex (r : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 1 / 2 - r)

/-- **A picture in the box of size `r`** with the oriented framed points `F`, the vertices `V` and
the ends of heights `a` with the directions `k`. -/
structure IsBoxPicture (r ρ : ℝ) (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (V : Set (ℝ × ℝ × ℝ)) {m : ℕ} (a : Fin m → ℝ) (k : Fin m → Bool) : Prop where
  /-- The ends are numbered by increasing height. -/
  strictMono : StrictMono a
  /-- They are inside the box. -/
  abs_lt : ∀ j, |a j| < ρ
  /-- The only possible vertex. -/
  vertices_subset : V ⊆ {wallVertex r}
  /-- The framings point towards the first coordinate. -/
  framing : ∀ z ∈ F, SameFrame z.2.1 z.2.2 z.2.1 (1, 0, 0)
  /-- At the ends the picture is vertical, in the given directions. -/
  end_vel : ∀ j, ∀ z ∈ F, z.1 = wallEnd r (a j) →
    z.2.1.1 = 0 ∧ z.2.1.2.1 = 0 ∧ 0 < outward (k j) * z.2.1.2.2
  /-- Near the vertices and ends the picture lies on finitely many lines through them. -/
  straight : ∀ p ∈ V ∪ range (fun j => wallEnd r (a j)),
    ∃ S : Set (ℝ × ℝ × ℝ), S.Finite ∧ (0 : ℝ × ℝ × ℝ) ∉ S ∧
      ∀ᶠ q in 𝓝 p, ∀ z ∈ F, z.1 = q → ∃ w ∈ S, cross (q - p) w = 0

end Skein.SLnCounit

end
