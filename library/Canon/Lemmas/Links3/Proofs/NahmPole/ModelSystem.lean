/-
The linearised Kapustin–Witten equations at a Nahm pole, as the model system.
-/
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values
import Canon.Published3.Gauge.HalfSpaceLinearization

/-!
# The model system at a Nahm pole

The operator of the linearised equations at the Nahm pole of the half-space has the values of a
two-form and two scalars.  For one-forms with values in a Lie algebra their eight components are
those of the model system, up to signs and order.

## Main results

* `Published3.Links.NahmPole.nahmPoleLinearization_eq_modelSystem`: the components.
* `Published3.Links.NahmPole.nahmPoleLinearization_eq_zero_iff`: the solutions.
-/

open Matrix KapustinWitten

namespace Published3.Links.NahmPole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {inc : V →L[ℝ] 𝔸} {c : Fin 3 → V →ₗ[ℝ] V} {t : Fin 3 → 𝔸}
  {a p : Coord → Fin 4 → V} {z : Coord}

/-- The jet of a one-form with values in `V`. -/
theorem jet_comp (ha : DifferentiableAt ℝ a z) : jet (fun w => inc ∘ a w) z =
    (inc ∘ a z, fun μ ν => inc (fderiv ℝ a z (Pi.single μ 1) ν)) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h : HasFDerivAt (fun v => inc (a v ν)) (inc ∘L .proj ν ∘L fderiv ℝ a z) z :=
    inc.hasFDerivAt.comp z (hasFDerivAt_pi'.1 ha.hasFDerivAt ν)
  exact congrArg (· (Pi.single μ 1)) h.fderiv

/-- **The linearisation at the Nahm pole is the model system**: for one-forms with values in a
subspace `V` of the algebra, on which `c i` is the commutator with `t i`, its values are those of
the system, written as a two-form and two scalars. -/
theorem nahmPoleLinearization_eq_modelSystem (hc : ∀ i X, inc (c i X) = t i * inc X - inc X * t i)
    (ha : DifferentiableAt ℝ a z) (hp : DifferentiableAt ℝ p z) :
    Published3.KapustinWitten.nahmPoleLinearization t (fun w => inc ∘ a w) (fun w => inc ∘ p w) z =
      blockValue (mapPair inc.toLinearMap (_root_.NahmPole.modelSystem c (z 3)⁻¹
        (_root_.NahmPole.blocks (a z) (p z)) fun μ => _root_.NahmPole.blocks
          (fderiv ℝ a z (Pi.single μ 1)) (fderiv ℝ p z (Pi.single μ 1)))) := by
  have hpole : Published3.KapustinWitten.nahmPole t (fun _ => 1) z =
      (z 3)⁻¹ • ![t 0, t 1, t 2, 0] := by
    funext μ
    fin_cases μ <;>
      simp [Published3.KapustinWitten.nahmPole, Fin.snoc, Fin.castLT, Matrix.one_apply]
  rw [← valueBlock_linearization_pole inc.toLinearMap hc, blockValue_valueBlock fun μ ν =>
      ((linearization_mem ⊤ (fun _ _ _ _ => trivial) 1 0 (fun _ => trivial) (fun _ => trivial)
        (fun _ => ⟨trivial, trivial⟩) fun _ _ => ⟨trivial, trivial⟩).1 μ ν).1,
    Published3.KapustinWitten.nahmPoleLinearization,
    Published3.KapustinWitten.halfSpaceLinearization, jet_comp ha, jet_comp hp, hpole]
  rfl

/-- The linearised equations at the Nahm pole and the model system have the same solutions. -/
theorem nahmPoleLinearization_eq_zero_iff (hinc : Function.Injective inc)
    (hc : ∀ i X, inc (c i X) = t i * inc X - inc X * t i)
    (ha : DifferentiableAt ℝ a z) (hp : DifferentiableAt ℝ p z) :
    Published3.KapustinWitten.nahmPoleLinearization t (fun w => inc ∘ a w) (fun w => inc ∘ p w) z =
        0 ↔
      _root_.NahmPole.modelSystem c (z 3)⁻¹ (_root_.NahmPole.blocks (a z) (p z))
        (fun μ => _root_.NahmPole.blocks (fderiv ℝ a z (Pi.single μ 1))
          (fderiv ℝ p z (Pi.single μ 1))) = 0 := by
  rw [nahmPoleLinearization_eq_modelSystem hc ha hp]
  have h : Function.Injective (blockValue ∘ₗ mapPair inc.toLinearMap : _ →ₗ[ℝ] Target 𝔸) :=
    (Function.LeftInverse.injective valueBlock_blockValue).comp
      (hinc.comp_left.prodMap hinc.comp_left)
  exact map_eq_zero_iff _ h

end Published3.Links.NahmPole
