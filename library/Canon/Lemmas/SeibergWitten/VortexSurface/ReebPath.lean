/-
The monopole data of a contact form, and changes of them in thin tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Canon.Lemmas.MonopoleFloer.Levels.Opposite
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Monopole data of contact forms

A contact form has a metric in which the Reeb field `v` has length one, and the monopole equations
are perturbed by `r v`, for large `r`. Their “from” complexes have levels that are nearly the
energies of the monopoles. We compare the data of a contact form with those of one that differs from
it only in thin tubes around closed orbits.

## Main definitions

* `SeibergWitten.VortexSurface.IsReebPath P o α v`: the data of the contact form `α`.
* `SeibergWitten.VortexSurface.IsZeroEnergy P α v c`: the energy of the connection zero.
* `SeibergWitten.VortexSurface.reebComplexes P N c r δ`: the complexes.
* `SeibergWitten.VortexSurface.IsThinChange`: data that differ only in thin tubes.
-/

open EmbeddedContact.Flat Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The map `g` to the unit quaternions is homotopic to the constant map. -/
def IsUnitHomotopic (g : Y → ℍ[ℝ]) : Prop :=
  ∃ K : ℝ × Y → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧ (∀ p, ‖K p‖ = 1) ∧
    (∀ y, K (0, y) = 1) ∧ ∀ y, K (1, y) = g y

variable [CompactSpace Y] [T2Space Y]

/-- The metric is that of the contact form `α` at all times, and the perturbation at the time `r` is
`r` times the Reeb field. -/
structure IsReebPath (P : DataPath Y) (o : Manifold.Orientation (𝓡 3) Y)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v : Y → Fin 3 → ℝ) : Prop where
  frame_eq (t : ℝ) : P.frame t = P.frame 0
  isReebFrame : IsReebFrame o (P.isLocalFrameOn 0) α v
  form_eq (t : ℝ) (y : Y) : P.form t y = t • v y

/-- The energy of the connection zero is `c`. -/
def IsZeroEnergy (P : DataPath Y) (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (v : Y → Fin 3 → ℝ) (c : ℝ) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, P.direction y k • P.frame 0 k y
  ∃ W : Y → Fin 3 → ℝ, (∀ U : Set Y, IsOpen U → ∀ x,
      LargeField.IsVacuum (P.isLocalFrameOn 0) u v Uᶜ x →
        ∀ y ∈ U, starCurvature (P.isLocalFrameOn 0) u x.1 y = W y) ∧
    VortexLine.energy (P.isLocalFrameOn 0) u (fun y k => α y fun _ => P.frame 0 k y) W 0 = c

/-- The data `P'` of the contact form `α'` differ from the data `P` of `α` only in the tubes `Ψ i`
of radius `δ`, after the frame is turned by `k` and the field of the spin-c structure by `g`. -/
structure IsThinChange {ι : Type*} (Ψ : ι → ℝ × ℂ → Y) (k g : Y → ℍ[ℝ]) (C δ : ℝ)
    (P P' : DataPath Y) (α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ)
    (v v' : Y → Fin 3 → ℝ) : Prop where
  isFrameChange : IsFrameChange Ψ C δ (turnedFrame k (P.frame 0)) (P'.frame 0) α α'
    (fun y => imVec (star (k y) * imQ (v y) * k y)) v'
  imQ_direction (y : Y) :
    imQ (P'.direction y) = star (k y * g y) * imQ (P.direction y) * (k y * g y)

/-- The complexes of “from” monopole Floer cohomology at the time `r`, where the opposite data have
degrees up to `r`.  If `c` is the energy of the connection zero, the levels are nearly the
energies. -/
def reebComplexes [ConnectedSpace Y] (P : DataPath Y) (N : ℕ) (c r δ : ℝ) :
    Set (LevelComplex N ℤ) :=
  P.opposite.complexes (fun r => (Real.pi * r)⁻¹) (fun _ => c) (⌊·⌋) N ℤ r δ

/-- The energy of the pair `x`, if that of the connection zero is `c`. -/
def reebEnergy (P : DataPath Y) (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (c : ℝ)
    (x : MonopoleFloer.Field Y) : ℝ :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, P.direction y k • P.frame 0 k y
  VortexLine.energy (P.isLocalFrameOn 0) u (fun y k => α y fun _ => P.frame 0 k y)
    (starCurvature (P.isLocalFrameOn 0) u 0) x + c

end SeibergWitten.VortexSurface
