import Canon.Lemmas.Published5.SchwartzAction.TorusValue

/-!
# The two commuting actions of Laurent polynomials on the entire vectors

The Laurent polynomials in the exponentials of `s` times the generators of a Weyl system act on its
entire vectors, and the actions for `s = 1` and `s = 1 / ħ` commute.

## Main results

* `Published5.SchwartzAction.exists_torusAction`: the action of the Laurent polynomials.
* `Published5.SchwartzAction.commute_torusAction`: the two actions commute.
-/

open Complex FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped Real

noncomputable section

namespace Published5.SchwartzAction

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*} [Fintype ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {ħ : ℝ}

/-- The bilinear form at multiples of two exponents. -/
theorem complexForm_smul_intCast
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (s t : ℝ) (m n : ι → ℤ) :
    complexForm M (fun i => s * -(I * m i)) (fun i => t * -(I * n i)) =
      -(s * t * (π * ħ * ω m n)) := by
  rw [← hM]
  simp only [complexForm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  linear_combination (s * t * m e * n f * M e f : ℂ) * I_mul_I

/-- Laurent polynomials in the exponentials `exp (s x i)` act on the entire vectors. -/
theorem exists_torusAction
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (h0 : W 0 = 1) {s : ℝ} {χ : R →+* ℂ} (hχ : χ q = cexp (π * (s ^ 2 * ħ : ℝ) * I)) :
    ∃ θ : Skein.QuantumTorus R q ω →+* Module.End ℂ (entireVectors W),
      ∀ A x, (θ A x : H) = torusValue χ (fun v => extendedOrbit W x fun i => s * v i) A := by
  let _ : Algebra R (Module.End ℂ (entireVectors W)) := Algebra.compHom _ χ
  have hsmul (r : R) (T : Module.End ℂ (entireVectors W)) : r • T = χ r • T := rfl
  let θ := lift (q := q) (ω := ω) (fun m => complexOperator hW fun i => s * -(I * m i))
    (fun m n => by
      rw [complexOperator_mul, hsmul, map_zpow_eq_exp hχ, complexForm_smul_intCast hM]
      congr 2
      · push_cast
        ring
      · funext i
        simp only [Pi.add_apply]
        push_cast
        ring)
    (by
      rw [← complexOperator_zero hW h0]
      exact congrArg _ (funext fun i => by simp))
  refine ⟨θ, fun A x => ?_⟩
  have hA : A ∈ Submodule.span R (Set.range (e q ω)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    rw [torusValue_e]
    exact congrArg (fun T : Module.End ℂ (entireVectors W) => (T x : H)) (lift_e _ _ _ m)
  | zero => rw [map_zero, map_zero]; rfl
  | add A B _ _ h1 h2 => rw [map_add, map_add, ← h1, ← h2]; rfl
  | smul r A _ h =>
    rw [torusValue_smul, ← h]
    exact congrArg (fun T : Module.End ℂ (entireVectors W) => (T x : H)) (map_smul θ r A)

/-- The actions with `s = 1` and `s = 1 / ħ` commute. -/
theorem commute_torusAction (hħ : ħ ≠ 0) (hω : ∀ a b, ω b a = -ω a b)
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    {χ χ' : R →+* ℂ} {θ θ' : Skein.QuantumTorus R q ω →+* Module.End ℂ (entireVectors W)}
    (hθ : ∀ A x, (θ A x : H) = torusValue χ (fun v => extendedOrbit W x v) A)
    (hθ' : ∀ A x, (θ' A x : H) =
      torusValue χ' (fun v => extendedOrbit W x fun i => (ħ⁻¹ : ℝ) * v i) A)
    (A B : Skein.QuantumTorus R q ω) : Commute (θ A) (θ' B) := by
  have h1 (r : R) (A : Skein.QuantumTorus R q ω) : θ (r • A) = χ r • θ A :=
    LinearMap.ext fun x => Subtype.ext <| by
      rw [hθ, torusValue_smul, ← hθ]
      rfl
  have h2 (r : R) (A : Skein.QuantumTorus R q ω) : θ' (r • A) = χ' r • θ' A :=
    LinearMap.ext fun x => Subtype.ext <| by
      rw [hθ', torusValue_smul, ← hθ']
      rfl
  have hspan (C : Skein.QuantumTorus R q ω) : C ∈ Submodule.span R (Set.range (e q ω)) := by
    rw [span_e]
    exact Submodule.mem_top
  have hA := hspan A
  have hB := hspan B
  induction hA using Submodule.span_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add A A' _ _ h h' => rw [map_add]; exact h.add_left h'
  | smul r A _ h => rw [h1]; exact h.smul_left _
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    induction hB using Submodule.span_induction with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add B B' _ _ h h' => rw [map_add]; exact h.add_right h'
    | smul r B _ h => rw [h2]; exact h.smul_right _
    | mem _ h =>
      obtain ⟨n, rfl⟩ := h
      have e1 : θ (e q ω m) = complexOperator hW fun i => (1 : ℝ) * -(I * m i) :=
        LinearMap.ext fun x => Subtype.ext <| by
          rw [hθ, torusValue_e]
          simp only [ofReal_one, one_mul]
          rfl
      have e2 : θ' (e q ω n) = complexOperator hW fun i => (ħ⁻¹ : ℝ) * -(I * n i) :=
        LinearMap.ext fun x => Subtype.ext <| by
          rw [hθ', torusValue_e]
          rfl
      rw [e1, e2, commute_iff_eq, complexOperator_mul, complexOperator_mul,
        complexForm_smul_intCast hM, complexForm_smul_intCast hM, hω m n, add_comm]
      congr 1
      have h3 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨ω m n, ?_⟩
      push_cast
      field_simp
      ring

end Published5.SchwartzAction
