/-
A family of marked Fuchsian representations that is smooth on both kinds of slices and not jointly.
-/
import Canon.Lemmas.QuantisationTheory.SeparatelySmooth
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# Smooth slices are not smooth families

Conjugating a point of Teichmüller space by the translation `z ↦ z + σ τ / (σ² + τ²)` gives a
family with both kinds of slices smooth whose entries are not continuous in the two parameters
together, as soon as one generator does not fix infinity.

## Main result

* `QuantisationTheory.exists_smooth_slices_not_family`.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantisationTheory

/-- The translation by `s`, as an element of `SL(2, ℝ)`. -/
def translation (s : ℝ) : SL(2, ℝ) :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The inverse of a translation. -/
theorem translation_inv (s : ℝ) : (translation s)⁻¹ = translation (-s) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translation, Matrix.mul_apply, Fin.sum_univ_two]

/-- The entries of a matrix conjugated by the translation by `s`. -/
theorem translation_conj_apply (M : SL(2, ℝ)) (s : ℝ) :
    (translation s * M * (translation s)⁻¹).1 =
      !![M.1 0 0 + s * M.1 1 0, M.1 0 1 + s * (M.1 1 1 - M.1 0 0) - s ^ 2 * M.1 1 0;
        M.1 1 0, M.1 1 1 - s * M.1 1 0] := by
  rw [translation_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  conv_lhs => rw [Matrix.eta_fin_two M.1]
  simp only [translation, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- If all conjugates of `h` are points of Teichmüller space and a generator does not fix
infinity, some family has smooth slices and is no smooth family. -/
theorem exists_smooth_slices_not_family {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hconj : ∀ a : SL(2, ℝ), IsTeichmullerPoint ((MulAut.conj a).toMonoidHom.comp h))
    {x : Fin g × Fin 2} (hx : (markedGenerator h x).1 1 0 ≠ 0) :
    ∃ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ),
      (∀ σ, IsSmoothMarkingCurve (Γ σ)) ∧ (∀ τ, IsSmoothMarkingCurve fun σ => Γ σ τ) ∧
        ¬ IsSmoothMarkingFamily Γ := by
  let f : ℝ → ℝ → ℝ := fun σ τ => σ * τ / (σ ^ 2 + τ ^ 2)
  have hf : ∀ a, ContDiff ℝ ∞ (f a) ∧ ContDiff ℝ ∞ fun σ => f σ a := fun a => by
    have h := contDiff_separately a
    exact ⟨Complex.reCLM.contDiff.comp h.1, Complex.reCLM.contDiff.comp h.2⟩
  let Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun σ τ =>
    (MulAut.conj (translation (f σ τ))).toMonoidHom.comp h
  have hent : ∀ σ τ y, (markedGenerator (Γ σ τ) y).1 =
      (translation (f σ τ) * markedGenerator h y * (translation (f σ τ))⁻¹).1 := fun _ _ _ => rfl
  have hs : ∀ (y : Fin g × Fin 2) (i j : Fin 2) {e : ℝ → ℝ}, ContDiff ℝ ∞ e →
      ContDiff ℝ ∞ fun t =>
        (translation (e t) * markedGenerator h y * (translation (e t))⁻¹).1 i j := by
    intro y i j e he
    simp only [translation_conj_apply]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine ⟨Γ, fun σ => ⟨fun τ => hconj _, fun y i j => ?_⟩,
    fun τ => ⟨fun σ => hconj _, fun y i j => ?_⟩, fun hΓ => ?_⟩
  · simp only [hent]
    exact hs y i j (hf σ).1
  · simp only [hent]
    exact hs y i j (hf τ).2
  · refine not_continuous_separately ?_
    have hc := (hΓ.2.2 x 0 0).continuous
    simp only [hent, translation_conj_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one] at hc
    have h2 : Continuous fun z : ℝ × ℝ => (((markedGenerator h x).1 0 0 +
        f z.1 z.2 * (markedGenerator h x).1 1 0 - (markedGenerator h x).1 0 0) /
          (markedGenerator h x).1 1 0 : ℝ) := (hc.sub continuous_const).div_const _
    refine (Complex.continuous_ofReal.comp h2).congr fun z => ?_
    simp [f, hx]

end QuantisationTheory

end
