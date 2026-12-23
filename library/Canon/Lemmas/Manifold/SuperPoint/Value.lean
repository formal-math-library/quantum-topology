import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.SuperPoint.Evaluation
import Canon.Lemmas.Manifold.SuperPoint.Evaluation.Basic
import Canon.Manifold.DeRham

/-!
# The value of a smooth form at a point with odd parameters

The value of a smooth form at a point `(φ, D)` over `x₀` of the odd tangent bundle is the sum of
the values of any monomials whose sum is the form near `x₀`.  It is linear, natural in the
algebra, multiplied by the `k`-th power of a scalar commuting with everything when `D` is, and
changed by `c` times the value of the exterior derivative under the odd translation
`φ ↦ φ + c D`.

## Main results

* `Manifold.SuperPoint.formValue_eq`: the value is that of any representing monomials.
* `Manifold.SuperPoint.formValue_translate`: the effect of an odd translation.
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ}

/-- The value at the point `(φ, D)` over `x₀` of a smooth form: that of chosen monomials with
sum the form near `x₀`. -/
def formValue (x₀ : M) (φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A)
    (η : smoothForms I M k) : A :=
  ∑ s, evalMonomial φ D ((exists_eventually_eq_sum_monomial I x₀ η.2).choose s)
    ((exists_eventually_eq_sum_monomial I x₀ η.2).choose_spec.choose s)

variable {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M} {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A}
  {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A} (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
  (hx : ∀ f, ε (φ f) = f x₀) (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g)
  (hc : ∀ f g, Commute (φ f) (D g)) (ha : ∀ f g, D f * D g = -(D g * D f))

include hN hx hD hc ha

/-- **The value is that of any representing monomials.** -/
theorem formValue_eq (η : smoothForms I M k) {S : Type*} [Fintype S]
    (f : S → C^∞⟮I, M; ℝ⟯) (g : S → Fin k → C^∞⟮I, M; ℝ⟯)
    (h : ∀ᶠ y in 𝓝 x₀, ∀ v : Fin k → TangentSpace I y,
      η.1 y v = ∑ s, f s y * diffWedge I (g s) y v) :
    formValue x₀ φ D η = ∑ s, evalMonomial φ D (f s) (g s) := by
  refine sub_eq_zero.1 ?_
  unfold formValue
  set hη := exists_eventually_eq_sum_monomial I x₀ η.2
  have key := sum_evalMonomial_eq_zero hN hx hD hc ha (Sum.elim hη.choose fun s => -f s)
    (Sum.elim hη.choose_spec.choose g) (by
      filter_upwards [hη.choose_spec.choose_spec, h] with y h1 h2 v
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ContMDiffMap.coe_neg, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, ← h1 v, ← h2 v, add_neg_cancel])
  rw [Fintype.sum_sum_type] at key
  simpa [sub_eq_add_neg, evalMonomial, Finset.sum_neg_distrib] using key

/-- The value depends only on the form near `x₀`. -/
theorem formValue_congr {η η' : smoothForms I M k}
    (h : ∀ᶠ y in 𝓝 x₀, η.1 y = η'.1 y) : formValue x₀ φ D η = formValue x₀ φ D η' := by
  obtain ⟨f, g, hfg⟩ := exists_eventually_eq_sum_monomial I x₀ η'.2
  rw [formValue_eq hN hx hD hc ha η' f g hfg, formValue_eq hN hx hD hc ha η f g]
  filter_upwards [h, hfg] with y h1 h2 v
  rw [h1]
  exact h2 v

/-- The value commutes with multiplication by real numbers. -/
theorem formValue_smul (a : ℝ) (η : smoothForms I M k) :
    formValue x₀ φ D (a • η) = a • formValue x₀ φ D η := by
  obtain ⟨f, g, hfg⟩ := exists_eventually_eq_sum_monomial I x₀ η.2
  rw [formValue_eq hN hx hD hc ha η f g hfg,
    formValue_eq hN hx hD hc ha (a • η) (fun s => a • f s) g, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalMonomial, evalMonomial, map_smul, smul_mul_assoc]
  · filter_upwards [hfg] with y h1 v
    show a * η.1 y v = _
    rw [h1 v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = a * f s y * _
    rw [mul_assoc]

/-- **Odd translation**: the value changes by `c` times the value of the exterior derivative. -/
theorem formValue_translate (φ' : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) {c : A} (hεc : ε c = 0)
    (hφ' : ∀ f, φ' f = φ f + c * D f) (hD' : ∀ f g, D (f * g) = D f * φ' g + φ' f * D g)
    (hc' : ∀ f g, Commute (φ' f) (D g)) (η : smoothForms I M k) :
    formValue x₀ φ' D η = formValue x₀ φ D η +
      c * formValue x₀ φ D ⟨extDeriv I η.1, η.2.extDeriv⟩ := by
  obtain ⟨f, g, hfg⟩ := exists_eventually_eq_sum_monomial I x₀ η.2
  have hx' : ∀ h, ε (φ' h) = h x₀ := fun h => by
    rw [hφ', map_add, map_mul, hεc, zero_mul, add_zero, hx]
  rw [formValue_eq hN hx hD hc ha η f g hfg, formValue_eq hN hx' hD' hc' ha η f g hfg,
    formValue_eq hN hx hD hc ha ⟨extDeriv I η.1, η.2.extDeriv⟩ (fun _ => 1)
      (fun s => Fin.cons (f s) (g s)), Finset.mul_sum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun s _ => evalMonomial_translate φ φ' D c (hφ' (f s)) (g s)
  · let m : _ → smoothForms I M k := fun s =>
      ⟨_, (isSmoothForm_diffWedge (g s)).real_fun_smul (f s)⟩
    have hsum : ∀ y v, (∑ s, m s).1 y v = ∑ s, f s y * diffWedge I (g s) y v := fun y v => by
      let ev : smoothForms I M k →+ ℝ :=
        { toFun := fun ζ => ζ.1 y v, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev _ _
    have heq : ∀ᶠ y in 𝓝 x₀, η.1 y = (∑ s, m s).1 y := by
      filter_upwards [hfg] with y h1
      exact ContinuousAlternatingMap.ext fun v => (h1 v).trans (hsum y v).symm
    filter_upwards [heq.eventually_nhds] with y hy v
    show extDeriv I η.1 y v = _
    rw [extDeriv_congr_of_eventuallyEq hy]
    show extDerivLinear I M k (∑ s, m s) y v = _
    let ev : ((x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) →+ ℝ :=
      { toFun := fun ζ => ζ y v, map_zero' := rfl, map_add' := fun _ _ => rfl }
    rw [map_sum]
    refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    show extDeriv I (fun y => f s y • diffWedge I (g s) y) y v = _
    rw [extDeriv_smul_diffWedge, ContMDiffMap.coe_one, Pi.one_apply, one_mul]

end Manifold.SuperPoint

end
