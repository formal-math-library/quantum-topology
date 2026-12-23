import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Develop

/-!
# The regular shapes

The pair of the eigenvalue one and Riley's parameter `-ω` is positive, and its developing map is
the identity.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.holonomy_regular`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.developing_regular`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

/-- The pair of the complete structure. -/
def regular : Parameters := ⟨1, -omegaComplex⟩

/-- The regular pair is positive, and both shapes are `1 + ω`. -/
theorem isPositive_regular : regular.IsPositive := by
  have hw := omegaComplex_mul_self
  have h2 : regular.secondShape = 1 + omegaComplex := by simp [regular, secondShape]; ring
  have hne : omegaComplex ≠ 0 := fun h => by simp [h] at hw
  have h1 : regular.firstShape = 1 + omegaComplex := by
    rw [firstShape, h2]
    simp only [regular]
    have hinv : omegaComplex⁻¹ = -1 - omegaComplex :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hw)
    simp [div_eq_mul_inv, inv_neg, hinv, add_comm]
  have him : 0 < (1 + omegaComplex).im := by simp [omegaComplex]
  refine ⟨⟨one_ne_zero, neg_ne_zero.2 hne, ?_⟩, h1 ▸ him, h2 ▸ him⟩
  simp [regular, coefficient]
  linear_combination hw

/-- The regular cusps are those of the two regular tetrahedra. -/
theorem cusp_regular (i : Fin 2) (k : Fin 4) : regular.cusp i k = toComplex ∘ vertex i k := by
  have hw : omegaComplex * omegaComplex = -1 - omegaComplex := omegaComplex_mul_self
  have hne : omegaComplex ≠ 0 := fun h => by simp [h] at hw
  funext a
  fin_cases i <;> fin_cases k <;> fin_cases a <;>
    simp [cusp, originImage, regular, vertex, toComplex_apply] <;> field_simp <;> grind

/-- The regular pairings. -/
theorem pairing_regular (f : Fin 4) : regular.pairing f = toSL (pairingMatrix f) := by
  have hX : toSL meridian = regular.meridianMatrix := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun a c => ?_
    rw [toSL_apply, isPositive_regular.coe_meridianMatrix]
    fin_cases a <;> fin_cases c <;> simp [meridian, translation, regular]
  have hY : toSL secondMeridian = regular.secondMeridianMatrix := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun a c => ?_
    rw [toSL_apply, isPositive_regular.coe_secondMeridianMatrix]
    fin_cases a <;> fin_cases c <;> simp [secondMeridian, regular, toComplex_apply]
  fin_cases f <;> simp [pairing, pairingMatrix, hX, hY]

/-- The regular representation is the inclusion. -/
theorem holonomy_regular : regular.holonomy = figureEightGroup.subtype := by
  refine MonoidHom.eq_of_eqOn_dense closure_groupPairing ?_
  rintro _ ⟨f, rfl⟩
  rw [holonomy_groupPairing isPositive_regular.toIsRiley, pairingIsometry, pairing_regular]
  rfl

/-- The regular developing map is the identity. -/
theorem developing_regular : regular.developing = id := by
  have hP := isPositive_regular.toIsRiley
  have hshift : ∀ i, regular.shift i = fun _ _ => 0 := fun i => by
    have hc : Complex.normSq regular.corner = 1 ∧ Complex.normSq regular.secondShape = 1 ∧
        Complex.normSq regular.root = 1 := by
      have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [regular, corner, secondShape, Complex.normSq_apply, omegaComplex] <;> linarith
    funext j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [shift, hc.1, hc.2.1, hc.2.2] <;>
      simp [regular]
  funext x
  obtain ⟨⟨γ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  have hcell : regular.cellPoint i u = develop i u := by
    rw [cellPoint, hshift, weightTwist_zero hu.mem_stdSimplex]
    refine formPoint_eq_of_eq_smul (Real.sqrt_pos.2 hu.pos.1) ?_
    rw [toHermitian_develop i hu, smul_inv_smul₀ (Real.sqrt_pos.2 hu.pos.1).ne', tileForm, nullSum]
    simp only [cusp_regular, nullForm]
  rw [developing_smul_develop hP _ i hu, holonomy_regular, hcell]
  rfl

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
