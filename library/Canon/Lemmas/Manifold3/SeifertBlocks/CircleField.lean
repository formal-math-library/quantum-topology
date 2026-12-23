import Canon.Lemmas.Manifold3.SeifertBlocks.Action

/-!
# The generator of the circle action of Seifert blocks

The velocities of the orbits form a vector field; in a solid torus it is the velocity of the linear
motion.

## Main results

* `Manifold3.SeifertBlocks.circleField`: the generator.
* `Manifold3.SeifertBlocks.circleField_torus`: its value in a solid torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The generator of the circle action. -/
def circleField (B : SeifertBlocks o α β a b) (x : M) : TangentSpace (𝓡 3) x :=
  mfderiv 𝓘(ℝ) (𝓡 3) (fun s => B.circleAction s x) 0 (1 : ℝ)

variable (B : SeifertBlocks o α β a b)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a curve that is the image of a curve in the model space. -/
theorem mfderiv_comp_one {T : ℝ × ℂ → M} {c : ℝ → ℝ × ℂ} {c' q : ℝ × ℂ}
    (hc : HasDerivAt c c' 0) (hq : c 0 = q)
    (hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T q) :
    (mfderiv 𝓘(ℝ) (𝓡 3) (T ∘ c) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T q c' := by
  subst hq
  have h := mfderiv_comp_apply (0 : ℝ) hT hc.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  rw [hc.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  refine h.trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (c 0)) (one_smul ℝ c')

/-- In a solid torus the generator is the velocity of the linear motion. -/
theorem circleField_torus (i : Fin 3) (p : ℝ × ℂ) :
    B.circleField (B.torus i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p
      ((-(β i : ℝ), ((b i : ℝ) : ℂ) * Complex.I * p.2) : ℝ × ℂ) := by
  have hc : (fun s => B.circleAction s (B.torus i p)) =
      B.torus i ∘ fun s => torusShift β b i s p :=
    funext fun s => B.circleAction_torus s i p
  have hd : HasDerivAt (fun s : ℝ => torusShift β b i s p)
      ((-(β i : ℝ), ((b i : ℝ) : ℂ) * Complex.I * p.2) : ℝ × ℂ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => p.1 - (β i : ℝ) * s) (-(β i : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (β i : ℝ)).const_sub p.1
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (((b i : ℝ) * s : ℝ) * Complex.I) * p.2)
        (((b i : ℝ) : ℂ) * Complex.I * p.2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (b i : ℝ)).ofReal_comp).mul_const
        Complex.I).cexp.mul_const p.2
    exact h1.prodMk h2
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p :=
    (B.contMDiff_torus i).mdifferentiableAt (by simp)
  rw [circleField, hc]
  exact mfderiv_comp_one hd (by simp [torusShift]) hp

end Manifold3.SeifertBlocks

end
