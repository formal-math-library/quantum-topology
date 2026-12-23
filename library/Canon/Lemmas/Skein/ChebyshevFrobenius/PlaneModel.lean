/-
The model of a crossing of two bands at the height zero, over the plane.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Round

/-!
# The plane model of a crossing

Two bands `b₁`, `b₂` which cross in a ball `φ : ℝ³ → M` as the two strands of the standard
crossing are seen from the plane as follows.  The first band is laid along the line `y = 1/2`,
the second along the line `x = 1/2`, both with the half-width `1/32`, and the plane is read modulo
the lattice of the integer vectors.  The square `|x - 1/2|, |y - 1/2| ≤ 5/16`, the window, is sent
into the plane `Z = 0` of the ball by `(x, y) ↦ φ (8 (x - 1/2), 8 (y - 1/2), 0)`; off the window,
the strip along `y = 1/2` is sent onto the first band by `(x, y) ↦ b₁ (S₁ x, 32 e₁ (y - 1/2))`
and the strip along `x = 1/2` onto the second band by `(x, y) ↦ b₂ (S₂ y, 32 e₂ (x - 1/2))`, for
reparametrisations `S₁`, `S₂` of the two cores.  Where the bands are flat in the ball the three
formulas agree.  The two smoothings of the crossing are the images of staircases of the plane
(`Canon.Lemmas.Skein.ChebyshevFrobenius.Staircase`).

## Main definitions

* `Skein.KCF.offHalf`: the signed distance from the nearest half-integer.
* `Skein.KCF.planeModel`: the model map.
* `Skein.KCF.planeDomain`: the closed region of the plane made of the windows and of the two
  strips of half-width `1/32`; the model map is injective on it modulo the lattice.
* `Skein.KCF.planeRegion`: the open region of the plane made of the open windows and of the open
  strips; the model map is an immersion at its points.
-/

noncomputable section

namespace Skein.KCF

/-- The signed distance of a real number from the nearest half-integer. -/
def offHalf (x : ℝ) : ℝ :=
  x - 1 / 2 - round (x - 1 / 2)

/-- The model at the height zero of a crossing of the bands `b₁` and `b₂` in the ball `φ`, over
the plane.  With `x'`, `y'` the signed distances of the two coordinates from the nearest
half-integers: on the window `|x'|, |y'| ≤ 5/16` it is `φ (8 x', 8 y', 0)`; elsewhere it is the
point `b₁ (S₁ x, 32 e₁ y')` of the first band where `|y'| < |x'|`, and the point
`b₂ (S₂ y, 32 e₂ x')` of the second band otherwise. -/
def planeModel {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (b₁ b₂ : ℝ × ℝ → M)
    (S₁ S₂ : ℝ → ℝ) (e₁ e₂ : ℝ) (q : ℝ × ℝ) : M :=
  if |offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16 then
    φ !₂[8 * offHalf q.1, 8 * offHalf q.2, 0]
  else if |offHalf q.2| < |offHalf q.1| then b₁ (S₁ q.1, 32 * e₁ * offHalf q.2)
  else b₂ (S₂ q.2, 32 * e₂ * offHalf q.1)

/-- The closed region of the plane covered by the model of the two bands and of the ball: the
windows `|x'|, |y'| ≤ 5/16` and the strips `|y'| ≤ 1/32`, `|x'| ≤ 1/32` along the two lines, for
the signed distances `x'`, `y'` of the coordinates from the nearest half-integers. -/
def planeDomain : Set (ℝ × ℝ) :=
  {q | (|offHalf q.1| ≤ 5 / 16 ∧ |offHalf q.2| ≤ 5 / 16) ∨ |offHalf q.2| ≤ 1 / 32 ∨
    |offHalf q.1| ≤ 1 / 32}

/-- The open region of the plane on which the plane model is studied: the open windows
`|x'|, |y'| < 5/16` and the open strips `|y'| < 1/32`, `|x'| < 1/32` along the two lines, for the
signed distances `x'`, `y'` of the coordinates from the nearest half-integers. -/
def planeRegion : Set (ℝ × ℝ) :=
  {q | (|offHalf q.1| < 5 / 16 ∧ |offHalf q.2| < 5 / 16) ∨ |offHalf q.2| < 1 / 32 ∨
    |offHalf q.1| < 1 / 32}

/-- The open region lies in the closed one. -/
theorem planeRegion_subset_planeDomain : planeRegion ⊆ planeDomain := by
  rintro q (⟨h1, h2⟩ | h | h)
  · exact Or.inl ⟨h1.le, h2.le⟩
  · exact Or.inr (Or.inl h.le)
  · exact Or.inr (Or.inr h.le)

end Skein.KCF
