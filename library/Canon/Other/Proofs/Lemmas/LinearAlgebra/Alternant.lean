import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Alternants on the torus

The determinant of the powers `x j ^ γ i`: antisymmetry in `γ`, Pieri's rule for the sum of the
`x j` and of their inverses, and density of the points where the alternant of `a - 1, …, 0` does
not vanish.

## Main definitions

* `Canon.alternant`, `Canon.staircaseWeight`, `Canon.weylDimension`

## Main results

* `Canon.sum_coe_zpow_mul_alternant`
* `Canon.eq_of_mul_alternant_eq`
-/

open Filter
open scoped Topology

namespace Canon

variable {a : ℕ}

/-- The alternant of the exponents `γ` at a point of the torus. -/
noncomputable def alternant (γ : Fin a → ℤ) (x : Fin a → Circle) : ℂ :=
  (Matrix.of fun i j => (x j : ℂ) ^ γ i).det

/-- The exponents `a - 1, …, 0`. -/
def staircaseWeight (a : ℕ) : Fin a → ℤ := fun i => (a : ℤ) - 1 - i

/-- Weyl's dimension formula, for all exponents. -/
noncomputable def weylDimension (γ : Fin a → ℤ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin a × Fin a => p.1 < p.2),
    ((γ p.1 - γ p.2 : ℤ) : ℂ) / ((staircaseWeight a p.1 - staircaseWeight a p.2 : ℤ) : ℂ)

theorem alternant_eq_sum (γ : Fin a → ℤ) (x : Fin a → Circle) :
    alternant γ x = ∑ σ : Equiv.Perm (Fin a), (σ.sign : ℂ) * ∏ i, (x i : ℂ) ^ γ (σ i) :=
  (Matrix.det_apply' _).trans (by simp)

theorem alternant_comp_perm (γ : Fin a → ℤ) (π : Equiv.Perm (Fin a)) (x : Fin a → Circle) :
    alternant (γ ∘ π) x = (π.sign : ℂ) * alternant γ x :=
  Matrix.det_permute π (Matrix.of fun i j => (x j : ℂ) ^ γ i)

theorem alternant_eq_zero {γ : Fin a → ℤ} {i j : Fin a} (h : i ≠ j) (he : γ i = γ j)
    (x : Fin a → Circle) : alternant γ x = 0 :=
  Matrix.det_zero_of_row_eq h (funext fun k => by simp [he])

/-- Pieri's rule: multiplication by the sum of the `x j ^ e` adds `e` to one exponent. -/
theorem sum_coe_zpow_mul_alternant (e : ℤ) (γ : Fin a → ℤ) (x : Fin a → Circle) :
    (∑ j, (x j : ℂ) ^ e) * alternant γ x = ∑ i, alternant (γ + Pi.single i e) x := by
  simp only [alternant_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (γ := Fin a) (α := Equiv.Perm (Fin a))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm]
  congr 1
  simp only [Pi.add_apply, zpow_add₀ (Circle.coe_ne_zero _), Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single (f := fun i => (x i : ℂ) ^ (Pi.single (σ k) e : Fin a → ℤ) (σ i)) k
    (fun i _ hi => by rw [Pi.single_eq_of_ne (σ.injective.ne hi), zpow_zero]) (by simp),
    Pi.single_eq_same, mul_comm]

theorem alternant_staircaseWeight_ne_zero {x : Fin a → Circle} (hx : Function.Injective x) :
    alternant (staircaseWeight a) x ≠ 0 := by
  have e : (Matrix.of fun i j => (x j : ℂ) ^ staircaseWeight a i) =
      ((Matrix.vandermonde fun j => (x j : ℂ)).transpose).submatrix Fin.revPerm id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id, Fin.revPerm_apply]
    rw [← zpow_natCast]
    congr 1
    simp only [staircaseWeight, Fin.val_rev]
    omega
  rw [alternant, e, Matrix.det_permute, Matrix.det_transpose]
  refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) ?_
  exact Matrix.det_vandermonde_ne_zero_iff.2 (Circle.coe_injective.comp hx)

/-- Continuous functions on the torus that agree after multiplication by the alternant of the
staircaseWeight are equal. -/
theorem eq_of_mul_alternant_eq {f g : (Fin a → Circle) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x * alternant (staircaseWeight a) x = g x * alternant (staircaseWeight a) x) :
    f = g := by
  funext x
  let p : ℝ → Fin a → Circle := fun t j => x j * Circle.exp (t * (j + 1))
  have hp : Continuous p := continuous_pi fun j => continuous_const.mul
    (Circle.exp.continuous.comp (continuous_id.mul continuous_const))
  have hp0 : p 0 = x := funext fun j => by simp [p]
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Function.Injective (p t) := by
    have hpair : ∀ i j : Fin a, ∀ᶠ t in 𝓝[≠] (0 : ℝ), p t i = p t j → i = j := by
      intro i j
      rcases eq_or_ne i j with hij | hij
      · exact .of_forall fun _ _ => hij
      by_cases hx : x i = x j
      · have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| * ((a : ℝ) + 1) < 1 := by
          refine eventually_nhdsWithin_of_eventually_nhds ?_
          exact (continuous_abs.mul continuous_const).continuousAt.eventually_lt
            continuousAt_const (by simp)
        filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0 heq
        simp only [p, hx, mul_right_inj] at heq
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 heq
        have hd : |(i : ℝ) - j| ≤ a + 1 := by
          have h1 : (i : ℝ) ≤ a := by exact_mod_cast i.2.le
          have h2 : (j : ℝ) ≤ a := by exact_mod_cast j.2.le
          rw [abs_le]
          constructor <;>
            linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), Nat.cast_nonneg (α := ℝ) (j : ℕ)]
        have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 := by
          rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, show (k : ℝ) * (2 * Real.pi) = t * (i - j) by
            linarith, abs_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (abs_nonneg t)) ht
        have hk0 : k = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          nlinarith [Real.two_le_pi]
        rw [hk0, Int.cast_zero, zero_mul, add_zero,
          mul_right_inj' (Set.mem_compl_singleton_iff.1 ht0),
          add_left_inj, Nat.cast_inj] at hk
        exact Fin.ext hk
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        have : ∀ᶠ t in 𝓝 (0 : ℝ), p t i ≠ p t j :=
          (isOpen_ne_fun ((continuous_apply i).comp hp) ((continuous_apply j).comp hp)).mem_nhds
            (show p 0 i ≠ p 0 j by rw [hp0]; exact hx)
        exact this.mono fun t ht he => absurd he ht
    exact (eventually_all.2 fun i => eventually_all.2 (hpair i)).mono fun t ht i j => ht i j
  have he : (fun t => f (p t)) =ᶠ[𝓝[≠] (0 : ℝ)] fun t => g (p t) :=
    hev.mono fun t ht => mul_right_cancel₀ (alternant_staircaseWeight_ne_zero ht) (h (p t))
  rw [← hp0]
  exact tendsto_nhds_unique
    (((hf.comp hp).tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' he)
    (((hg.comp hp).tendsto 0).mono_left nhdsWithin_le_nhds)

end Canon
