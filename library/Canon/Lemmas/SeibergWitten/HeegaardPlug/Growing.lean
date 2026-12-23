/-
Paths of exact fields with a bound for the growth of their periods.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuum
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel

/-!
# The growth of the periods of exact fields

Along a path of exact fields `F s` the integrals of the one-forms over closed orbits change. If the
derivative of the form in `s` lies between zero and `m s` times the form on the field `F s`, they
grow, at the rate `m s` at most. The levels of monopoles for large multiples of the fields do so too.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros`: the zeros cost no energy.
* `SeibergWitten.HeegaardPlug.IsGrowing`: these paths.
* `SeibergWitten.HeegaardPlug.IsFieldPath`: the monopole equations for the multiples of a field.
* `SeibergWitten.HeegaardPlug.ExactField.IsZeroEnergy`: the energy of the connection zero.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The one-form is positive on the field off the zeros, and it has the same zeros, which are
isolated. Up to exact forms with bounded differences the one-form is nearly as large on the field as
a multiple of the length of the field. -/
structure ExactField.HasMildZeros (F : ExactField o) : Prop where
  density_pos (x : M) (hx : F.field x ≠ 0) : 0 < F.density x
  form_eq_zero (x : M) (hx : F.field x = 0) : F.form x = 0
  exists_volume_le :
    letI : MeasurableSpace M := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∃ C p : ℝ, 2 < p ∧ ∀ ε > 0,
      (frameVolume F.frame).real {x | √(F.field x ⬝ᵥ F.field x) ≤ ε} ≤ C * ε ^ p
  exists_energy : ∃ K k : ℝ, 0 < k ∧ ∀ ε > 0, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
      let l (v : Fin 3 → ℝ) : ℝ := F.form x (fun _ => F.vector v x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (F.vector v x))
      |l v| ≤ K ∧ k * √(F.field x ⬝ᵥ F.field x) - ε ≤ l (F.field x)

/-- The exact fields `F s` depend smoothly on `s`. Near the zeros the one-form stays the same, and
the frame is multiplied by constants. Along the field `F s` the one-form grows, at the rate `m s` at
most. -/
structure IsGrowing (F : ℝ → ExactField o) (m : ℝ → ℝ) : Prop where
  contMDiff_frame (i j : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × M => frameMatrix (F 0).isFrame (F p.1).frame p.2 i j
  contMDiff_form (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : ℝ × M => (F p.1).form p.2 fun _ => (F 0).frame i p.2
  hasMildZeros : (F 0).HasMildZeros
  eventually_eq (x : M) (hx : (F 0).field x = 0) : ∃ μ : ℝ → ℝ, ∀ᶠ y in 𝓝 x, ∀ s,
    (F s).form y = (F 0).form y ∧ ∀ i, (F s).frame i y = μ s • (F 0).frame i y
  density_pos (s : ℝ) (x : M) (hx : (F 0).field x ≠ 0) : 0 < (F s).density x
  continuous_rate : Continuous m
  deriv_mem_Icc (s : ℝ) (x : M) :
    deriv (fun t => (F t).form x fun _ => (F s).vector ((F s).field x) x) s ∈
      Icc 0 (m s * (F s).density x)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The energy of the connection zero is `c`, if the spin-c structure is that of the field with the
components `n`. This is the integral of the one-form over the curvature of the vacua, less that of
the connection zero. -/
def ExactField.IsZeroEnergy (F : ExactField o) (n : M → Fin 3 → ℝ) (c : ℝ) : Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  let u (x : M) : TangentSpace (𝓡 3) x := F.vector (n x) x
  ∃ A τ, LargeField.IsVacuumData F.isFrame u F.field A τ ∧ Integrable A (frameVolume F.frame) ∧
    VortexLine.energy F.isFrame u (fun x k => F.form x fun _ => F.frame k x) A 0 = c

/-- The metric is that of the exact field `F` at all times, and the perturbation at the time `r` is
`r` times the field. -/
structure IsFieldPath [CompactSpace M] [T2Space M] (P : DataPath M) (F : ExactField o) : Prop where
  frame_eq (t : ℝ) : P.frame t = F.frame
  form_eq (t : ℝ) (x : M) : P.form t x = t • F.field x

end SeibergWitten.HeegaardPlug
