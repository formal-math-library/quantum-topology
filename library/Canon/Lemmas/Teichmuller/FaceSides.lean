/-
A glued side of a developed face lies on the half-line from `0` to `∞`.
-/
import Canon.Lemmas.QuantumTrace.Classical.FaceSide
import Canon.Lemmas.Teichmuller.ShearRigidity
import Canon.Teichmuller.Shear

/-!
# Glued sides of developed faces

For shear parameters `x` of a map `dev`, let two lifted faces agree along a common edge, the
side `k` of the first and the side `k'` of the second.  A Möbius transformation that puts the
first developed face in normal form at the corner `k` carries the second one onto the ideal
triangle with vertices `0`, `x e`, `∞`, so that it carries the side `k` of the first face into
the half-line from `0` to `∞`: this is the hypothesis of the statements on the sides of a face
in normal form (`Teichmuller.IsStandardFace.re_eq_zero_iff` and the statements next to it).

## Main statements

* `Teichmuller.IsShearCoordinates.range_smul_dev_eq_shearedTriangle`: the second face, for any
  normal form of the first at the corner `k`.
* `Teichmuller.IsShearCoordinates.re_smul_dev_eq_zero`: the side `k` of the first face goes into
  the half-line from `0` to `∞`.
-/

open UpperHalfPlane Topology Surface
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S]
  {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ} {f f' : F} {k k' : Fin 3}
  {J J' : idealTriangle → X}

/-- If two lifted faces agree along a common edge, the side `k` of the first and the side `k'`
of the second, then a Möbius transformation that carries the second developed face onto a set
carries the side `k` of the first developed face into this set. -/
theorem smul_dev_mem_of_add_two_eq_zero (hne : (f, k) ≠ (f', k'))
    (hs : T.side f k = T.side f' k')
    (hJJ' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {g : SL(2, ℝ)} {D : Set ℍ} (hr : Set.range (fun y => g • dev (J' y)) = D)
    {y : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) = 0) : g • dev (J y) ∈ D := by
  obtain ⟨s, -, rfl⟩ := exists_eq_sidePoint hy
  rw [hJJ' _ _ (sidePoint_add_two k s) (sidePoint_add_two k' (flipParam s))
    (faceMap_sidePoint_eq T hne hs s), ← hr]
  exact Set.mem_range_self _

namespace IsShearCoordinates

variable [TopologicalSpace X] {x : E → ℝ}

/-- A lifted face is developed continuously. -/
theorem continuous_smul_dev (hx : IsShearCoordinates T π dev x) (hJ : IsFaceLift T π f J)
    (g : SL(2, ℝ)) : Continuous fun y => g • dev (J y) :=
  (continuous_const_smul g).comp (hx.2.1.1.comp hJ.1)

/-- For shear parameters `x`, let two lifted faces agree along a common edge, the side `k` of
the first and the side `k'` of the second.  Any Möbius transformation that puts the first
developed face in normal form at the corner `k` carries the second developed face onto the
ideal triangle with vertices `0`, `x e`, `∞`, where `e` is the edge. -/
theorem range_smul_dev_eq_shearedTriangle (hx : IsShearCoordinates T π dev x)
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') (hJ : IsFaceLift T π f J)
    (hJ' : IsFaceLift T π f' J')
    (hJJ' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {g : SL(2, ℝ)} (hg : IsStandardFace (fun y => g • dev (J y)) k) :
    Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k)) := by
  obtain ⟨g₀, hg₀, hr₀⟩ := hx.2.2.2.2.2 f f' k k' hne hs J J' hJ hJ' hJJ'
  rw [← hr₀]
  exact congrArg Set.range (funext fun y => IsStandardFace.smul_eq_smul hg hg₀ _)

/-- For shear parameters `x`, let two lifted faces agree along a common edge, the side `k` of
the first and the side `k'` of the second.  A Möbius transformation that puts the first
developed face in normal form at the corner `k` carries its side `k` into the half-line from
`0` to `∞`. -/
theorem re_smul_dev_eq_zero (hx : IsShearCoordinates T π dev x)
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') (hJ : IsFaceLift T π f J)
    (hJ' : IsFaceLift T π f' J')
    (hJJ' : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y')
    {g : SL(2, ℝ)} (hg : IsStandardFace (fun y => g • dev (J y)) k) (y : idealTriangle)
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) : (g • dev (J y)).re = 0 :=
  re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle (hx.2.2.1 _)
    (hg.2.1 ▸ Set.mem_range_self y)
    (smul_dev_mem_of_add_two_eq_zero hne hs hJJ'
      (hx.range_smul_dev_eq_shearedTriangle hne hs hJ hJ' hJJ' hg) hy)

end IsShearCoordinates

end Teichmuller
