import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic

/-!
# Coordinates for sliding a mouth across a sub-disc

Coordinates are `(z, x)` with `z = y + t i`, and `x` has the sign of the height. In a finger chart
a core is a cylinder, the squares are rays and the sheet is a set of levels. A slide chart extends
this along the part of one square between the bottom, the edge and the top arc of the sheet there:
the sheet does not depend on `t`, the squares are rays leaning left, the sutures are lines, and a
translation of `y` takes the finger beyond the top arc.

## Main definitions

* `Canon.Sutured.Frame.IsFingerChart`
* `Canon.Sutured.Frame.IsSlideBox`, `Canon.Sutured.Frame.IsSlideChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The box of a finger: `|z| ≤ 4`, `|x| ≤ 1`. -/
def fingerBox : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 4 ∧ |p.2| ≤ 1}

/-- Coordinates of the finger of the core `i`: squares on the rays of `M`, sheet in the levels
`Lv`. -/
structure Frame.IsFingerChart (F : Frame O P) (φ : N → ℂ) (i : Fin F.card) (M : Finset ℂ)
    (Lv : Finset ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  isLevelChart : IsLevelChart P.height e
  box_subset : fingerBox ⊆ e.source
  norm_ray : ∀ v ∈ M, ‖v‖ = 1
  levels : (Lv : Set ℝ) ⊆ Ioo 0 (1 / 2)
  core_iff : ∀ p ∈ fingerBox, 0 ≤ p.2 →
    (0 ≤ F.core i (e p) ↔ ‖p.1‖ ≤ 1) ∧ (F.core i (e p) = 0 ↔ ‖p.1‖ = 1)
  core_neg : ∀ j ≠ i, ∀ p ∈ fingerBox, 0 ≤ p.2 → F.core j (e p) < 0
  mouth_subset : ∀ x, P.height x = 0 → 0 ≤ F.core i x → x ∈ e '' fingerBox
  sections_subset : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x = 1 → x ∈ e '' fingerBox
  sheet_iff : ∀ p ∈ fingerBox, 0 ≤ p.2 → (φ (e p) = 1 ↔ p.2 ∈ Lv)
  /-- Different levels cross the core at different heights. -/
  height_inj : ∀ p ∈ fingerBox, ∀ q ∈ fingerBox, ‖p.1‖ ≤ 1 → ‖q.1‖ ≤ 1 → p.2 ∈ Lv → q.2 ∈ Lv →
    P.height (e p) = P.height (e q) → p.2 = q.2
  /-- The sheet crosses each level in one direction. -/
  climbs : ∃ s : ℝ → ℝ, ∀ p ∈ fingerBox, p.2 ∈ Lv →
    0 < s p.2 * deriv (fun x => (φ (e (p.1, x))).im) p.2
  disc_iff : ∀ p ∈ fingerBox, 0 ≤ p.2 →
    (e p ∈ discSet P F.core F.disc ↔ 1 ≤ ‖p.1‖ ∧ p.1 / (‖p.1‖ : ℂ) ∈ M)
  off_sutures : ∀ p ∈ fingerBox, p.2 = 0 → P.sign (e p) ≠ 0

/-- The box of a slide: `|y| ≤ Λ`, `|t| ≤ 3`, `|x| ≤ 1`. -/
def slideBox (Λ : ℝ) : Set (ℂ × ℝ) := {p | |p.1.re| ≤ Λ ∧ |p.1.im| ≤ 3 ∧ |p.2| ≤ 1}

/-- The box of a slide is compact. -/
theorem isCompact_slideBox (Λ : ℝ) : IsCompact (slideBox Λ) := by
  have : slideBox Λ = (Icc (-Λ) Λ ×ℂ Icc (-3) 3) ×ˢ Icc (-1) 1 := by
    ext p
    simp [slideBox, Complex.mem_reProdIm, abs_le, and_assoc]
  rw [this]
  exact (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc

/-- Coordinates of a slide of the core `i` across a sub-disc: the sheet is `g (x, y) = 0`, its top
arc is `x = a y`, the squares are the rays `y = -m t`, the sutures are the lines `y = c`, and the
translation by `L x` takes the finger beyond the top arc. The core may cross the sheet also outside
the box. -/
structure Frame.IsSlideBox (F : Frame O P) (φ : N → ℂ) (i : Fin F.card) (Λ : ℝ) (A : ℂ ≃L[ℝ] ℂ)
    (M : Finset ℝ) (Lv : Finset ℝ) (top r : ℝ) (C : Finset ℝ) (g : ℝ × ℝ → ℝ) (a L : ℝ → ℝ)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  isLevelChart : IsLevelChart P.height e
  box_subset : slideBox Λ ⊆ e.source
  slopes : ∀ m ∈ M, 0 < m ∧ 4 * m < Λ
  core_small : ∀ z, ‖A z‖ ≤ 1 → |z.re| < 1 / 4 ∧ |z.im| < 1
  core_iff : ∀ p ∈ slideBox Λ, 0 ≤ p.2 →
    (0 ≤ F.core i (e p) ↔ ‖A p.1‖ ≤ 1) ∧ (F.core i (e p) = 0 ↔ ‖A p.1‖ = 1)
  core_neg : ∀ j ≠ i, ∀ p ∈ slideBox Λ, 0 ≤ p.2 → F.core j (e p) < 0
  mouth_subset : ∀ x, P.height x = 0 → 0 ≤ F.core i x → x ∈ e '' slideBox Λ
  disc_iff : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (e p ∈ discSet P F.core F.disc ↔
    1 ≤ ‖A p.1‖ ∧ 0 < p.1.im ∧ ∃ m ∈ M, p.1.re = -m * p.1.im)
  contDiff_sheet : ContDiff ℝ ∞ g
  sheet_iff : ∀ p ∈ slideBox Λ, 0 ≤ p.2 → (φ (e p) = 1 ↔ g (p.2, p.1.re) = 0)
  regular : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) Λ, g (x, y) = 0 → fderiv ℝ g (x, y) ≠ 0
  transverse : ∀ y ∈ Icc (-Λ) Λ, g (0, y) = 0 → deriv (fun y => g (0, y)) y ≠ 0
  /-- Left of `y = 1` the sheet is the levels, which lie up to the top one. -/
  levels : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-Λ) 1, g (x, y) = 0 ↔ x ∈ Lv
  /-- The sheet crosses each level in one direction. -/
  climbs : ∃ s : ℝ → ℝ, ∀ p ∈ slideBox Λ, p.1.re ≤ 1 → p.2 ∈ Lv →
    0 < s p.2 * deriv (fun x => (φ (e (p.1, x))).im) p.2
  top_mem : top ∈ Lv ∧ ∀ x ∈ Lv, 0 < x ∧ x ≤ top ∧ top < 1 / 2
  suture_iff : ∀ p ∈ slideBox Λ, p.2 = 0 → (P.sign (e p) = 0 ↔ p.1.re ∈ C)
  sutures_between : ∀ c ∈ C, 1 < c ∧ c < r
  contDiff_top : ContDiff ℝ ∞ a
  antitone_top : Antitone a
  top_left : ∀ y ≤ 1, a y = top
  top_edge : 1 < r ∧ a r = 0 ∧ ∀ y, r < y → a y < 0
  contDiff_profile : ContDiff ℝ ∞ L
  profile_mem : ∀ x, L x ∈ Icc 0 (Λ - 1) ∧ (3 / 4 ≤ x → L x = 0)
  /-- The finger, translated, lies beyond the top arc and off the sheet. -/
  clear : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, |y - L x| ≤ 1 / 2 → g (x, y) ≠ 0 ∧ a y < x
  /-- Between the top arc and the translated finger there is no other sheet. -/
  top_iff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y, -Λ ≤ y → y ≤ L x + 1 / 2 → a y ≤ x →
    (g (x, y) = 0 ↔ x = a y)

/-- A slide box that holds all cross-sections of its core, so that the top level is the highest. -/
structure Frame.IsSlideChart (F : Frame O P) (φ : N → ℂ) (i : Fin F.card) (Λ : ℝ) (A : ℂ ≃L[ℝ] ℂ)
    (M : Finset ℝ) (Lv : Finset ℝ) (top r : ℝ) (C : Finset ℝ) (g : ℝ × ℝ → ℝ) (a L : ℝ → ℝ)
    (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop
    extends F.IsSlideBox φ i Λ A M Lv top r C g a L e where
  sections_subset : ∀ x, 0 ≤ P.height x → 0 ≤ F.core i x → φ x = 1 → x ∈ e '' slideBox Λ

end Canon.Sutured

end
