/-
Products of closed two-forms are closed.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.EdgeFormRules
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.GroupTheory.Perm.Option

/-!
# Products of closed two-forms are closed

For differentiable alternating bilinear forms with vanishing cyclic derivative, the derivative of
their product along a vector, on the other vectors, is the sum of the derivatives along these with
the first vector in their places.  With the first vector along the parameter of a family this is
the divergence formula of Stokes' theorem for the flux form.

## Main results

* `Manifold3.KKT.edgeForm_closed`
* `Manifold3.KKT.fderiv_edgeForm_parameter`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Manifold3.KKT

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The variation of one factor along a vector, with the other factors unchanged. -/
def formVariation (p : H → H) (T : Finset H) (β : H → M → M → ℝ) (β' : H → M → M → M → ℝ)
    (z : Option H → M) (h : H) : ℝ :=
  β' h (z none) (z (some h)) (z (some (p h))) *
    ∏ h' ∈ T.erase h, β h' (z (some h')) (z (some (p h')))

omit [NormedAddCommGroup M] [NormedSpace ℝ M] in
/-- The alternating sum of the variations of one factor vanishes. -/
theorem sum_formVariation_eq_zero (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (β : H → M → M → ℝ) (β' : H → M → M → M → ℝ) (z : Option H → M) {h : H} (hh : h ∈ T)
    (hcyc : ∀ a u v, β' h a u v + β' h u v a + β' h v a u = 0) :
    ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      formVariation p T β β' (z ∘ τ) h = 0 := by
  have hne : h ≠ p h := fun e => (hT h).1 hh (e ▸ hh)
  have hrest : ∀ h' ∈ T.erase h, h' ≠ h ∧ h' ≠ p h ∧ p h' ≠ h ∧ p h' ≠ p h := by
    intro h' hh'
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh'
    exact ⟨h1, fun e => (hT h).1 hh (e ▸ h2), fun e => (hT h').1 h2 (e ▸ hh),
      fun e => h1 (hp.injective e)⟩
  set R : Equiv.Perm (Option H) → ℝ := fun τ => ∏ h' ∈ T.erase h,
    β h' (z (τ (some h'))) (z (τ (some (p h')))) with hR
  have hRcongr : ∀ (τ c : Equiv.Perm (Option H)), (∀ h', h' ≠ h → h' ≠ p h →
      c (some h') = some h') → R (τ * c) = R τ := fun τ c hc => by
    refine Finset.prod_congr rfl fun h' hh' => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hrest h' hh'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc _ h1 h2, hc _ h3 h4]
  set a : Equiv.Perm (Option H) → ℝ := fun τ =>
    β' h (z (τ none)) (z (τ (some h))) (z (τ (some (p h)))) with ha
  set c : Equiv.Perm (Option H) :=
    Equiv.swap (some h) (some (p h)) * Equiv.swap none (some h) with hc
  have hcfix : ∀ h', h' ≠ h → h' ≠ p h → c (some h') = some h' := fun h' e1 e2 => by
    simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, e1, e2]
  have hc0 : c none = some (p h) := by simp [hc, Equiv.Perm.mul_apply]
  have hc1 : c (some h) = none := by
    simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have hc2 : c (some (p h)) = some h := by
    simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, Ne.symm hne]
  have hsign : Equiv.Perm.sign c = 1 := by
    simp [hc, hne]
  have hshift : ∀ d : Equiv.Perm (Option H),
      ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (a τ * R τ) =
        ∑ τ, ((Equiv.Perm.sign (τ * d) : ℤ) : ℝ) * (a (τ * d) * R (τ * d)) := fun d =>
    (Fintype.sum_equiv (Equiv.mulRight d) _ _ fun _ => rfl).symm
  have e := hshift c
  have e' := hshift (c * c)
  have hsum : ∀ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (a τ * R τ) +
      ((Equiv.Perm.sign (τ * c) : ℤ) : ℝ) * (a (τ * c) * R (τ * c)) +
      ((Equiv.Perm.sign (τ * (c * c)) : ℤ) : ℝ) * (a (τ * (c * c)) * R (τ * (c * c))) = 0 := by
    intro τ
    have hR2 : R (τ * (c * c)) = R τ := by
      rw [← mul_assoc, hRcongr _ _ hcfix, hRcongr _ _ hcfix]
    rw [hR2, hRcongr _ _ hcfix]
    simp only [map_mul, hsign, mul_one, ha, Equiv.Perm.mul_apply, hc0, hc1, hc2]
    have := hcyc (z (τ none)) (z (τ (some h))) (z (τ (some (p h))))
    linear_combination (((Equiv.Perm.sign τ : ℤ) : ℝ) * R τ) * this
  have htot := Finset.sum_eq_zero (s := Finset.univ) fun τ _ => hsum τ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← e, ← e'] at htot
  simp only [formVariation, Function.comp_apply]
  simp only [ha, hR] at htot
  linarith

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- The bilinear forms at a point, as forms for `edgeForm`. -/
def formsAt (β : H → M → M →L[ℝ] M →L[ℝ] ℝ) (x : M) (h : H) : M →ₗ[ℝ] M →ₗ[ℝ] ℝ :=
  (β h x).toLinearMap₁₂

omit [Fintype H] [DecidableEq H] in
@[simp]
theorem formsAt_apply (β : H → M → M →L[ℝ] M →L[ℝ] ℝ) (x : M) (h : H) (u v : M) :
    formsAt β x h u v = β h x u v :=
  rfl

/-- The derivative of the product along a vector. -/
theorem fderiv_edgeForm {β : H → M → M →L[ℝ] M →L[ℝ] ℝ} {x : M}
    (hβ : ∀ h ∈ T, DifferentiableAt ℝ (β h) x) (a : M) (w : H → M) :
    fderiv ℝ (fun y => edgeForm hp hT (formsAt β y) w) x a =
      ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ h ∈ T,
        formVariation p T (fun h u v => β h x u v) (fun h b u v => fderiv ℝ (β h) x b u v)
          (fun o => o.elim a fun h => w (σ h)) h := by
  have hfac : ∀ h ∈ T, ∀ u v : M, HasFDerivAt (fun y => β h y u v)
      (((fderiv ℝ (β h) x).flip u).flip v) x := fun h hh u v =>
    (((hβ h hh).hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
      (hasFDerivAt_const v x)).congr_fderiv (by ext; simp)
  have hd : HasFDerivAt (fun y => edgeForm hp hT (formsAt β y) w)
      (∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∑ h ∈ T,
        (∏ h' ∈ T.erase h, β h' x (w (σ h')) (w (σ (p h')))) •
          ((fderiv ℝ (β h) x).flip (w (σ h))).flip (w (σ (p h)))) x := by
    simp only [edgeForm_apply, formsAt_apply]
    exact HasFDerivAt.fun_sum fun σ _ => (HasFDerivAt.finsetProd fun h hh =>
      hfac h hh (w (σ h)) (w (σ (p h)))).const_mul _
  rw [hd.fderiv]
  simp [formVariation, mul_comm]

/-- **Closedness.** -/
theorem edgeForm_closed {β : H → M → M →L[ℝ] M →L[ℝ] ℝ} {x : M}
    (hβ : ∀ h ∈ T, DifferentiableAt ℝ (β h) x)
    (hcl : ∀ h ∈ T, ∀ a u v, fderiv ℝ (β h) x a u v + fderiv ℝ (β h) x u v a +
      fderiv ℝ (β h) x v a u = 0) (a : M) (w : H → M) :
    fderiv ℝ (fun y => edgeForm hp hT (formsAt β y) w) x a =
      ∑ j, fderiv ℝ (fun y => edgeForm hp hT (formsAt β y) (Function.update w j a)) x (w j) := by
  simp only [fderiv_edgeForm hp hT hβ]
  set z : Option H → M := fun o => o.elim a w with hz
  set b : H → M → M → ℝ := fun h u v => β h x u v with hb
  set b' : H → M → M → M → ℝ := fun h c u v => fderiv ℝ (β h) x c u v with hb'
  have key : ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ h ∈ T, formVariation p T b b' (z ∘ τ) h = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun h hh => sum_formVariation_eq_zero hp hT b b' z hh (hcl h hh)
  rw [← Equiv.Perm.decomposeOption.symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option] at key
  have hnone : ∀ σ : Equiv.Perm H, z ∘ (Equiv.Perm.decomposeOption.symm (none, σ)) =
      fun o => o.elim a fun h => w (σ h) := fun σ => by
    funext o
    cases o <;> simp [hz]
  have hsome : ∀ (j : H) (σ : Equiv.Perm H),
      z ∘ (Equiv.Perm.decomposeOption.symm (some j, σ)) =
        fun o => o.elim (w j) fun h => Function.update w j a (σ h) := fun j σ => by
    funext o
    cases o with
    | none => simp [hz]
    | some h =>
      rcases eq_or_ne (σ h) j with e | e
      · simp [hz, e]
      · simp [hz, e, Equiv.swap_apply_of_ne_of_ne, Function.update_of_ne]
  have hsign : ∀ (j : H) (σ : Equiv.Perm H),
      Equiv.Perm.sign (Equiv.Perm.decomposeOption.symm (some j, σ)) = -Equiv.Perm.sign σ :=
    fun j σ => by
      rw [Equiv.Perm.decomposeOption_symm_apply, map_mul, Equiv.optionCongr_sign,
        Equiv.Perm.sign_swap (Option.some_ne_none j).symm, neg_one_mul]
  simp only [hnone, hsome, hsign, Equiv.Perm.decomposeOption_symm_sign, neg_mul, Units.val_neg,
    Int.cast_neg, Finset.sum_neg_distrib] at key
  exact add_neg_eq_zero.1 key

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the parameter is the divergence of the coefficients of the flux form. -/
theorem fderiv_edgeForm_parameter {β : H → ℝ × E → (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ}
    {x : ℝ × E} (hβ : ∀ h ∈ T, DifferentiableAt ℝ (β h) x)
    (hcl : ∀ h ∈ T, ∀ a u v, fderiv ℝ (β h) x a u v + fderiv ℝ (β h) x u v a +
      fderiv ℝ (β h) x v a u = 0) (w : H → E) :
    fderiv ℝ (fun y => edgeForm hp hT (formsAt β y) fun b => ((0 : ℝ), w b)) x (1, 0) =
      ∑ j, fderiv ℝ (fun y => edgeForm hp hT (formsAt β y)
        (Function.update (fun b => ((0 : ℝ), w b)) j ((1 : ℝ), (0 : E)))) x (0, w j) :=
  edgeForm_closed hp hT hβ hcl _ _

end Manifold3.KKT

end
