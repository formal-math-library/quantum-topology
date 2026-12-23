/-
The star of a positive invariant form of degree two is its star operator.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.StandardStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StarAt

/-!
# The star of a positive invariant form

The matrix of the standard form is its standard matrix, so its star is the standard star.  A
positive invariant form of degree two has a unitary frame and the star is natural, so its star is
carried to the standard one by that frame.

* `HodgeRiemann.Form.star_standardForm`: the star of the standard form.
* `HodgeRiemann.Form.isStarAt_star`: the star of a positive invariant form.
-/

open Finset

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

theorem twoCoeff_standardForm (a b : Coord d) :
    twoCoeff (standardForm d) a b = standardMatrix a b := by
  have hone : ∀ c : Coord d, contract a (coordForm c) = if c = a then (1 : Form d) else 0 :=
    fun c => by
      have h := contract_coordForm_mul a c (1 : Form d)
      simpa using h
  have hb : ∀ c e : Coord d, contract b (contract a (coordForm c * coordForm e)) ∅ =
      (if c = a ∧ e = b then (1 : ℝ) else 0) - if e = a ∧ c = b then 1 else 0 := fun c e => by
    have hb1 : ∀ x : Coord d, contract b (coordForm x) = if x = b then (1 : Form d) else 0 :=
      fun x => by simpa using contract_coordForm_mul b x (1 : Form d)
    have h1 : (1 : Form d) ∅ = 1 := by rw [← monomial_empty, monomial_apply, if_pos rfl]
    have hsub : ∀ f g : Form d, (f - g) ∅ = f ∅ - g ∅ := fun f g => rfl
    have hev : ∀ (q : Prop) [Decidable q] (f : Form d),
        (if q then f else 0) ∅ = if q then f ∅ else 0 := fun q _ f => by split_ifs <;> rfl
    rw [contract_coordForm_mul, hone e, map_sub, mul_ite, mul_one, mul_zero,
      apply_ite (contract b), apply_ite (contract b), map_zero, hb1 e, hb1 c, hsub, hev, hev, hev,
      hev, h1]
    simp only [ite_and]
  have hsum : twoCoeff (standardForm d) a b =
      (∑ j : Fin d, contract b (contract a
        (coordForm (toLex (j, (0 : Fin 2))) * coordForm (toLex (j, (1 : Fin 2))))) ∅) / 2 := by
    rw [twoCoeff, standardForm, map_sum, map_sum, sum_apply]
  rw [hsum]
  simp only [hb]
  obtain ⟨⟨i, p⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective a
  obtain ⟨⟨k, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective b
  rcases eq_or_ne i k with rfl | h
  · fin_cases p <;> fin_cases q <;> simp [standardMatrix]
    all_goals norm_num
  · fin_cases p <;> fin_cases q <;>
      simp [standardMatrix, h, ite_and]

theorem inverseCoeff_standardForm (a b : Coord d) :
    inverseCoeff (standardForm d) a b = -standardMatrix a b := by
  have hT : twoMatrix (standardForm d) = Matrix.of standardMatrix :=
    Matrix.ext twoCoeff_standardForm
  have h : ((-4 : ℝ) • Matrix.of (standardMatrix (d := d))) * twoMatrix (standardForm d) = 1 := by
    ext x y
    rw [hT, Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    obtain ⟨⟨i, p⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective x
    obtain ⟨⟨k, q⟩, rfl⟩ := (toLex : Fin d × Fin 2 ≃ Coord d).surjective y
    rw [← (toLex : Fin d × Fin 2 ≃ Coord d).sum_comp, Fintype.sum_prod_type, sum_eq_single i]
    · rcases eq_or_ne i k with rfl | h
      · fin_cases p <;> fin_cases q <;> simp [standardMatrix, Fin.sum_univ_two] <;> norm_num
      · simp [standardMatrix, h]
    · intro j _ hj
      simp [standardMatrix, hj.symm]
    · simp
  rw [inverseCoeff, Matrix.inv_eq_left_inv h]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

/-- The star of the standard form is the standard star. -/
theorem star_standardForm : star (standardForm d) = stdStar d := by
  refine LinearMap.ext fun f => ?_
  rw [star_apply, ← reflection_J_eq_stdStar]
  have hA : twoCoeff (standardForm d) = standardMatrix :=
    funext fun a => funext fun b => twoCoeff_standardForm a b
  have hP : inverseCoeff (standardForm d) = fun a b => -standardMatrix a b :=
    funext fun a => funext fun b => inverseCoeff_standardForm a b
  rw [reflection, hA, hP]
  rfl

/-- The star of a positive invariant form of degree two is its star operator. -/
theorem isStarAt_star {w : Form d} (hw : w ∈ gr d 2) (hJ : J d w = w)
    (hpos : ∀ v : Fin d → ℂ, v ≠ 0 → 0 < top 1 (pullback
      ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) w)) :
    IsStarAt w (star w) := by
  obtain ⟨A, B, -, -, hAB, hframe⟩ := exists_unitaryFrame (w := fun _ => w) contDiff_const
    (fun _ => hw) (fun _ => hJ) (fun _ => hpos)
  let g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    Matrix.toLin'OfInv (hAB 0).2 (hAB 0).1
  have hg : g.toLinearMap = Matrix.toLin' (A 0) := LinearMap.ext fun v => rfl
  have hgs : g.toLinearMap ∘ₗ g.symm.toLinearMap = LinearMap.id := g.comp_symm
  have hstd : pullback (g.toLinearMap.restrictScalars ℝ) w = standardForm d := by
    rw [hg]
    exact hframe 0
  refine ⟨g, hstd, fun f => ?_⟩
  rw [← star_pullback hgs hw, hstd, star_standardForm]

end Form

end HodgeRiemann
