import Canon.Lemmas.SeibergWitten.Cylinder.Linearisation
import Canon.Lemmas.SeibergWitten.Cylinder.ModelLinear
import Canon.SeibergWitten.Linearization

/-!
# The linearised Seiberg-Witten equations in flat coordinates

The proofs about flat necks write the linearised equations at the translation invariant solution,
the spinor `2 h` with gauge field zero, in the coordinates of flat three-space: the Dirac equation,
the gauge slice and the three curvature equations.  The official linearised operator with gauge
fixing is given by these expressions, up to the sign of the curvature equations and the factor `-2`
of the slice, and by the gauge direction of the function of a triple.

## Main result

* `Published3.Links.FlatLinearization.linearization_eq`
-/

open MeasureTheory Set Quaternion Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FlatLinearization

open SeibergWitten Cylinder

/-- **The linearised equations in flat coordinates.**  On flat three-space with the direction of the
first coordinate the official linearised operator at the spinor `2 h` and the gauge field zero takes
a triple `(φ, b, f)` of class `L²_1` to the linearised equations of the proofs for `(φ, b)`: the
Dirac equation, minus the curvature equations and `-2` times the slice.  The function `f` adds its
gauge direction. -/
theorem linearization_eq (h : ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) isLocalFrameOn_stdFrame)) :
    linearization isLocalFrameOn_stdFrame (stdFrame 0) (fun _ => ((2 * h : ℝ) : ℍ[ℝ])) 0 J =
      ((fun x =>
        let P := linearised h ((J.1 x).1.1, (J.1 x).1.2.1)
          fun i => (((J.1 x).2 i).1, ((J.1 x).2 i).2.1)
        (P.1 + imQ (Pi.single 0 (2 * h * (J.1 x).1.2.2)),
          fun k => -![P.2.imI, P.2.imJ, P.2.imK] k + 2 * ((J.1 x).2 k).2.2, -2 * P.2.re) :
        (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
          Filter.Germ (ae (frameVolume stdFrame)) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨h1, h2, h3⟩ := stdFrame_flat x
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  change linearizationSymbol isLocalFrameOn_stdFrame (stdFrame 0) x _ _ (J.1 x) = _
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, direction_stdFrame, h2,
      h3, clifford, spinorSMul, Fin.sum_univ_three]
    apply Quaternion.ext
    · rw [re_add]
      simp [q₀, q₁, q₂, q₃, linearised]
      ring
    · rw [imI_add]
      simp [q₀, q₁, q₂, q₃, linearised]
      ring
    · rw [imJ_add]
      simp [q₀, q₁, q₂, q₃, linearised]
      ring
    · rw [imK_add]
      simp [q₀, q₁, q₂, q₃, linearised]
      ring
  · fin_cases k <;>
      simp [linearizationSymbol, linearizationForm, direction_stdFrame, h1, linearised,
        quadraticPolar, quadratic, spinorInner, spinorSMul, clifford, q₀, q₁, q₂, q₃] <;> ring
  · simp [linearizationSymbol, linearizationFunction, direction_stdFrame, h1, frameDivergence,
      linearised, spinorInner, spinorSMul, q₀, q₁, q₂, q₃, Fin.sum_univ_three]
    ring

end Published3.Links.FlatLinearization
