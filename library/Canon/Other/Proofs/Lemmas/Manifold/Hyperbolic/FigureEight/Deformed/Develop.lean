import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Deformed.Holonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.LocalHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Regular

/-!
# The deformed developing maps of the figure-eight group

For `|b| ≤ 1/6` the developing map of the pair of `b` is a local homeomorphism, continuous in the
parameter and the point together; at `b = 0` it is the identity.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Deformed.pair_zero`
* `Canon.UpperHalfSpace3.FigureEight.Deformed.continuous_developing`
-/

noncomputable section

open Set Topology

namespace Canon.UpperHalfSpace3.FigureEight.Deformed

open EisensteinInt

/-- The modulus is one at `b = 0`. -/
theorem modulus_zero : modulus 0 = 1 := by norm_num [modulus]

/-- At `b = 0` Riley's parameter is `-ω`. -/
theorem root_zero : root 0 = -omegaComplex := by
  apply Complex.ext <;> simp [root, modulus_zero, omegaComplex] <;> norm_num

/-- At `b = 0` the pair is that of the complete structure. -/
theorem pair_zero : pair 0 = Parameters.regular := by
  simp [pair, Parameters.regular, eigen, root_zero]

/-- The range of parameters. -/
abbrev parameters : Set ℝ := Icc (-(1 / 6)) (1 / 6)

/-- The modulus is at most four on the parameters. -/
theorem modulus_le_four {b : ℝ} (hb : b ∈ parameters) : modulus b ≤ 4 :=
  (modulus_le (abs_le.2 ⟨hb.1, hb.2⟩)).trans (by norm_num)

/-- The parameter functions depend continuously on the parameter. -/
theorem continuous_eigen_root :
    (Continuous fun c : parameters => eigen c) ∧ (Continuous fun c : parameters => (eigen c)⁻¹) ∧
      Continuous fun c : parameters => root c := by
  have hm : Continuous fun c : parameters => eigen c := by unfold eigen; fun_prop
  refine ⟨hm, hm.inv₀ fun c => eigen_ne_zero _, ?_⟩
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun c : parameters => ((modulus c / 2, -(√(modulus c * (4 - modulus c)) / 2)) : ℝ × ℝ))
    (by unfold modulus; fun_prop)

/-- The pairs of the parameters are Riley pairs. -/
theorem isRiley_pair_parameters (c : parameters) : (pair c).IsRiley :=
  isRiley_pair (modulus_le_four c.2)

/-- The developing maps are continuous in the parameter and the point together. -/
theorem continuous_developing :
    Continuous fun z : parameters × UpperHalfSpace3 => (pair z.1).developing z.2 :=
  Parameters.continuous_developing_family (Q := fun c : parameters => pair c)
    isRiley_pair_parameters continuous_eigen_root.1 continuous_eigen_root.2.2

end Canon.UpperHalfSpace3.FigureEight.Deformed

end
