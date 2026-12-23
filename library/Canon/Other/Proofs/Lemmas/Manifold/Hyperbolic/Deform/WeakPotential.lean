import Canon.Other.Proofs.Lemmas.Analysis.WeakPoincareLemma
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.WeakConstancy

/-!
# Potentials of weakly closed forms of degree one

The upper half-space is convex, so a locally integrable form of degree one on it that is closed in
the weak sense is the weak derivative of a locally integrable form of degree zero.

## Main results

* `Canon.EquivariantForm.IsWeakPrimitive.exists_weakPrimitive`
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Canon.EquivariantForm

/-- The upper half-space is convex. -/
theorem convex_upperHalf : Convex ℝ upperHalf :=
  convex_halfSpace_gt ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).toLinearMap.isLinear) 0

/-- A weakly closed form of degree one on the upper half-space has a weak primitive. -/
theorem IsWeakPrimitive.exists_weakPrimitive {θ : Form 1}
    (h : IsWeakPrimitive upperHalf (0 : Form 2) θ) :
    ∃ F : Form 0, IsWeakPrimitive upperHalf θ F := by
  let toLin := (ContinuousAlternatingMap.ofSubsingleton ℝ Space Sl2 (0 : Fin 1)).symm
  set L : Space → Space →L[ℝ] Sl2 := fun v => toLin (θ v) with hL
  have hap : ∀ v X, θ v ![X] = L v X := fun v X => by
    conv_lhs => rw [← (ContinuousAlternatingMap.ofSubsingleton ℝ Space Sl2
      (0 : Fin 1)).apply_symm_apply (θ v)]
    rfl
  have hclosed : ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ upperHalf →
      ∀ a b, ∫ v, fderiv ℝ φ v a • L v b = ∫ v, fderiv ℝ φ v b • L v a := by
    intro φ hφ hc hs a b
    have e := h.2 φ hφ hc hs ![a, b]
    have e₀ : (![a, b] : Fin 2 → Space) ∘ (0 : Fin 2).succAbove = ![b] :=
      funext fun i => by fin_cases i; rfl
    have e₁ : (![a, b] : Fin 2 → Space) ∘ (1 : Fin 2).succAbove = ![a] :=
      funext fun i => by fin_cases i; rfl
    rw [Fin.sum_univ_two, e₀, e₁] at e
    simp only [hap] at e
    simp at e
    exact (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans e.symm)).symm
  obtain ⟨F, hF, hder⟩ := exists_weakPotential (μ := (volume : Measure Space)) (L := L)
    isOpen_upperHalf convex_upperHalf (fun b => by simpa only [hap] using h.1 ![b]) hclosed
  refine ⟨fun v => ContinuousAlternatingMap.constOfIsEmpty ℝ Space (Fin 0) (F v),
    fun _ => hF, fun φ hφ hc hs u => ?_⟩
  rw [Fin.sum_univ_one, show u = ![u 0] from funext fun i => by fin_cases i; rfl]
  simp only [hap, Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero]
  exact hder φ hφ hc hs (u 0)

end Canon.EquivariantForm

end
