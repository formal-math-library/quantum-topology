/-
The rotation of space that carries the cube of ribbon diagrams into the box of tangles.
-/
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.Tangle.FramedCarried
import Canon.Lemmas.Tangle.FramedClass
import Canon.Lemmas.Tangle.EndRays

/-!
# From the cube of ribbon diagrams to the box of tangles

A ribbon diagram over the square lives in the cube `[0, 1]³` with coordinates `(x, y, t)`: the
height is `t`, the tensor product juxtaposes along `y`, and the viewer looks from large `x`. A
tangle lives in a box `[0, w] × [-1, 1] × [0, h]` with coordinates `(x, y, z)`: the height is `z`,
the tensor product juxtaposes along `x`, and the blackboard framing `(0, -1, 0)` points to the
viewer. The rotation `(x, y, t) ↦ (y, 1 / 2 - x, t)` carries the first convention to the second.

## Main definitions

* `RibbonGraphB.toBox`, `RibbonGraphB.toBoxL`: the rotation and its linear part.
* `RibbonGraphB.ofBox`, `RibbonGraphB.ofBoxL`: the inverse rotation and its linear part.

The boundaries whose points are end points of tangles are the centred ones,
`RibbonGraphB.Boundary.IsCentred` (in `Canon.Lemmas.RibbonGraph.Centred`).
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The linear part of the rotation `toBox`: `(u, v, w) ↦ (v, -u, w)`. -/
def toBoxL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The linear part of the rotation `ofBox`: `(u, v, w) ↦ (-v, u, w)`. -/
def ofBoxL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The linear part of the rotation into the box, in coordinates. -/
@[simp] theorem toBoxL_apply (v : ℝ × ℝ × ℝ) : toBoxL v = (v.2.1, -v.1, v.2.2) := rfl

/-- The linear part of the rotation back to the cube, in coordinates. -/
@[simp] theorem ofBoxL_apply (v : ℝ × ℝ × ℝ) : ofBoxL v = (-v.2.1, v.1, v.2.2) := rfl

/-- The two linear rotations are inverse to each other. -/
@[simp] theorem ofBoxL_toBoxL (v : ℝ × ℝ × ℝ) : ofBoxL (toBoxL v) = v := by
  simp

/-- The two linear rotations are inverse to each other, in the other order. -/
@[simp] theorem toBoxL_ofBoxL (v : ℝ × ℝ × ℝ) : toBoxL (ofBoxL v) = v := by
  simp

/-- The linear part of the rotation into the box is injective. -/
theorem toBoxL_injective : Function.Injective toBoxL :=
  Function.LeftInverse.injective ofBoxL_toBoxL

/-- The rotation of space that carries the cube of ribbon diagrams into the box of tangles:
`(x, y, t) ↦ (y, 1 / 2 - x, t)`. -/
def toBox (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1, 1 / 2 - p.1, p.2.2)

/-- The rotation of space that carries the box of tangles back to the cube of ribbon diagrams:
`(x, y, z) ↦ (1 / 2 - y, x, z)`. -/
def ofBox (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - p.2.1, p.1, p.2.2)

/-- The rotation back to the cube undoes the rotation into the box. -/
@[simp] theorem ofBox_toBox (p : ℝ × ℝ × ℝ) : ofBox (toBox p) = p := by
  simp [ofBox, toBox]

/-- The rotation into the box undoes the rotation back to the cube. -/
@[simp] theorem toBox_ofBox (p : ℝ × ℝ × ℝ) : toBox (ofBox p) = p := by
  simp [ofBox, toBox]

/-- The rotation into the box is injective. -/
theorem toBox_injective : Function.Injective toBox :=
  Function.LeftInverse.injective ofBox_toBox

/-- The rotation into the box is its linear part followed by a translation. -/
theorem toBox_eq (p : ℝ × ℝ × ℝ) : toBox p = toBoxL p + (0, 1 / 2, 0) := by
  simp [toBox, sub_eq_neg_add]

/-- The rotation back to the cube is its linear part followed by a translation. -/
theorem ofBox_eq (p : ℝ × ℝ × ℝ) : ofBox p = ofBoxL p + (1 / 2, 0, 0) := by
  simp [ofBox, sub_eq_neg_add]

/-- The rotation into the box is smooth. -/
theorem contDiff_toBox : ContDiff ℝ ∞ toBox := by
  have : toBox = fun p => toBoxL p + (0, 1 / 2, 0) := funext toBox_eq
  rw [this]
  exact toBoxL.contDiff.add contDiff_const

/-- The rotation back to the cube is smooth. -/
theorem contDiff_ofBox : ContDiff ℝ ∞ ofBox := by
  have : ofBox = fun p => ofBoxL p + (1 / 2, 0, 0) := funext ofBox_eq
  rw [this]
  exact ofBoxL.contDiff.add contDiff_const

/-- The derivative of the rotation into the box is its linear part. -/
theorem hasFDerivAt_toBox (p : ℝ × ℝ × ℝ) : HasFDerivAt toBox toBoxL p := by
  have : toBox = fun p => toBoxL p + (0, 1 / 2, 0) := funext toBox_eq
  rw [this]
  exact toBoxL.hasFDerivAt.add_const _

/-- The derivative of the rotation back to the cube is its linear part. -/
theorem hasFDerivAt_ofBox (p : ℝ × ℝ × ℝ) : HasFDerivAt ofBox ofBoxL p := by
  have : ofBox = fun p => ofBoxL p + (1 / 2, 0, 0) := funext ofBox_eq
  rw [this]
  exact ofBoxL.hasFDerivAt.add_const _

/-- The derivative of the rotation into the box is its linear part. -/
@[simp] theorem fderiv_toBox (p : ℝ × ℝ × ℝ) : fderiv ℝ toBox p = toBoxL :=
  (hasFDerivAt_toBox p).fderiv

/-- The derivative of the rotation back to the cube is its linear part. -/
@[simp] theorem fderiv_ofBox (p : ℝ × ℝ × ℝ) : fderiv ℝ ofBox p = ofBoxL :=
  (hasFDerivAt_ofBox p).fderiv

/-- The velocity of the image of a curve under the rotation. -/
theorem deriv_toBox_comp {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => toBox (γ s)) s = toBoxL (deriv γ s) :=
  ((hasFDerivAt_toBox (γ s)).comp_hasDerivAt s hγ.hasDerivAt).deriv

/-- The rotation carries the open cube of ribbon diagrams into the open box of width and
height `1`. -/
theorem toBox_mem_openBox {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : toBox p ∈ TangleB.openBox 1 1 := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
  simp only [toBox]
  exact ⟨h3, h4, by linarith, by linarith, h5, h6⟩

/-- A point of the centre line of the bottom or top face of the cube is carried to a point of
the end lines of the box of width and height `1`. -/
theorem toBox_mem_endLines {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (top : Bool) :
    toBox (1 / 2, y, level top) ∈ TangleB.endLines 1 1 := by
  refine ⟨hy.1, hy.2, by simp [toBox], ?_⟩
  cases top
  · exact Or.inl (by simp [toBox, level])
  · exact Or.inr (by simp [toBox, level])

variable {C : Type*}

/-- The rotated positions of the points of two boundaries, on the bottom and top faces, form a
finite set. -/
theorem Boundary.finite_endPoints (A B : Boundary C) :
    {q : ℝ × ℝ × ℝ | ∃ top, ∃ p ∈ (if top then B else A).pts,
      q = toBox (p.1.1, p.1.2, level top)}.Finite := by
  refine ((A.finite.image fun p => toBox (p.1.1, p.1.2, level false)).union
    (B.finite.image fun p => toBox (p.1.1, p.1.2, level true))).subset ?_
  rintro q ⟨top, p, hp, rfl⟩
  cases top
  · exact Or.inl ⟨p, hp, rfl⟩
  · exact Or.inr ⟨p, hp, rfl⟩

end RibbonGraphB

end
