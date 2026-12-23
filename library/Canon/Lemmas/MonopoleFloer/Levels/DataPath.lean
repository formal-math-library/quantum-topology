/-
Smooth families of data of monopole Floer theory on one three-manifold, and their complexes.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.MonopoleFloer.Levels.Datum

/-!
# Paths of data

The frame of a three-manifold, which stands for its metric, and the perturbation of the monopole
equations by a one-form depend smoothly on a parameter, and the field of the spin-c structure has
the same components in all frames.  At each time small further perturbations give regular data, and
so complexes with levels.  Most families have one parameter, the time, but some have more of them.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath`: these families.
* `FurtherProofs.MonopoleKnot.DataPath.datum`: the datum at one time.
* `FurtherProofs.MonopoleKnot.DataPath.transfer`: pairs at different times.
* `FurtherProofs.MonopoleKnot.DataPath.levelAt`: the levels of a pair at different times.
* `FurtherProofs.MonopoleKnot.DataPath.complexes P κ c m N R t δ`: the complexes at the time `t`
  in degrees up to `m t` for further perturbations smaller than `δ`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.datum_eq`: equal data.
-/

open scoped ContDiff Manifold Matrix Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A smooth family of frames and one-forms on a closed three-manifold, with a spin-c structure
whose field has constant components in the frames.  The parameters are the points of `V`; if `V` is
not given, they are times, and the family is a path. -/
structure DataPath (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] (V : Type := ℝ) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  /-- The frames. -/
  frame : V → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y
  isLocalFrameOn (t : V) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (frame t) univ
  contMDiff_frame (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : V × Y => frameMatrix (isLocalFrameOn 0) (frame p.1) p.2 i j
  /-- The components of the field. -/
  direction : Y → Fin 3 → ℝ
  contMDiff_direction : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ direction
  direction_ne_zero (y : Y) : direction y ≠ 0
  /-- The components of the one-forms. -/
  form : V → Y → Fin 3 → ℝ
  contMDiff_form : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => form p.1 p.2
  isTame (t : V) : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsTame (isLocalFrameOn t) (fun y => ∑ k, direction y k • frame t k y) fun _ => (form t, 0)

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- The datum at the time `t`. -/
def datum (t : V) : SliceDatum where
  Slice := Y
  frame := P.frame t
  isLocalFrameOn := P.isLocalFrameOn t
  field y := ∑ k, P.direction y k • P.frame t k y
  contMDiff_field := .sum_section fun k _ =>
    (contMDiff_pi_space.1 P.contMDiff_direction k).smul_section
      (contMDiffOn_univ.1 ((P.isLocalFrameOn t).contMDiffOn k))
  field_ne_zero y h := P.direction_ne_zero y <| funext <| Fintype.linearIndependent_iff.1
    ((P.isLocalFrameOn t).linearIndependent (mem_univ y)) _ h
  perturbation _ := (P.form t, 0)
  isTame := P.isTame t

/-- The pair `x` at the time `s` as a pair at the time `t`: the one-form stays the same. -/
def transfer (s t : V) (x : MonopoleFloer.Field Y) : MonopoleFloer.Field Y :=
  (fun y => frameMatrix (P.isLocalFrameOn s) (P.frame t) y *ᵥ x.1 y, x.2)

variable {P} in
/-- Data with equal frames, directions and one-forms are equal. -/
theorem datum_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {P' : DataPath Y W} {s : V}
    {t : W} (h : P.frame s = P'.frame t) (hd : P.direction = P'.direction)
    (hf : P.form s = P'.form t) : P.datum s = P'.datum t := by
  unfold datum
  congr 1
  · rw [h, hd]
  · rw [hf]

end Family

variable (P : DataPath Y)

/-- The level at the time `t` of the pair `x` at the time `s` and the integer `m`; the levels have
the factor `κ t` and the constant `c t`. -/
def levelAt (κ c : ℝ → ℝ) (s : ℝ) (x : MonopoleFloer.Field Y) (m : ℤ) (t : ℝ) : ℝ :=
  κ t * (P.datum t).value (P.transfer s t x) m + c t

/-- The complexes of the data at the time `t` with further perturbations that are smaller than `δ`,
in degrees up to `m t`; the levels have the factor `κ t` and the constant `c t`. -/
def complexes (κ c : ℝ → ℝ) (m : ℝ → ℤ) (N : ℕ) (R : Type*) [CommRing R] (t δ : ℝ) :
    Set (LevelComplex N R) :=
  (P.datum t).complexes (κ t) (c t) (m t) N R δ

theorem monotone_complexes (κ c : ℝ → ℝ) (m : ℝ → ℤ) (N : ℕ) (R : Type*) [CommRing R] (t : ℝ) :
    Monotone (P.complexes κ c m N R t) :=
  (P.datum t).monotone_complexes (κ t) (c t) (m t) N R

end DataPath

end FurtherProofs.MonopoleKnot
