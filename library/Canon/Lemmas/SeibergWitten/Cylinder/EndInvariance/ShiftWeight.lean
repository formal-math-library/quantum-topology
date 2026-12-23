/-
The weight of the shift which makes a nearby one-form dual to the field.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.Manifold.FrameVolumeFinite

/-!
# The weight of the shift at a nearby class

Let `θ` have the value one on the unit vector `n` where the cut-off `ρ` is one and at least one
half where it is not zero, and let `L` be a small one-form.  In the frame moved along `n` by the
weight `-(ρ / (1 + ρ (n · θ + n · L - 1))) L` the form `θ + L` has the components of `θ` where
`ρ` is one.  The weight and its derivatives are bounded by `L` and its derivatives, uniformly on
a manifold which need not be compact.

## Main definitions

* `SeibergWitten.Cylinder.shiftWeight`: the weight.

## Main results

* `SeibergWitten.Cylinder.one_add_dotProduct_shiftWeight_pos`: the shift is invertible.
* `SeibergWitten.Cylinder.shiftWeight_apply_of_eq_one`: the components of the moved form.
* `SeibergWitten.Cylinder.exists_bound_shiftWeight`: the bounds.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The weight which takes `θ + L` back to `θ` along `n` where `ρ` is one. -/
def shiftWeight {M : Type*} (n θ : M → Fin 3 → ℝ) (ρ : M → ℝ) (L : M → Fin 3 → ℝ) (x : M) :
    Fin 3 → ℝ :=
  (-(ρ x / (1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1)))) • L x

variable {M : Type*} {n θ L : M → Fin 3 → ℝ} {ρ : M → ℝ} {x : M}

/-- The denominator of the weight is at least a quarter. -/
theorem le_shiftDenominator (hρ : ρ x ∈ Icc (0 : ℝ) 1)
    (hθ : ρ x ≠ 0 → 1 / 2 ≤ n x ⬝ᵥ θ x) (hL : |n x ⬝ᵥ L x| ≤ 1 / 4) :
    1 / 4 ≤ 1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1) := by
  rcases eq_or_ne (ρ x) 0 with h | h
  · rw [h]
    norm_num
  · nlinarith [hθ h, (abs_le.1 hL).1, hρ.1, hρ.2]

/-- **The shift by the weight is invertible.** -/
theorem one_add_dotProduct_shiftWeight_pos (hρ : ρ x ∈ Icc (0 : ℝ) 1)
    (hθ : ρ x ≠ 0 → 1 / 2 ≤ n x ⬝ᵥ θ x) (hL : |n x ⬝ᵥ L x| ≤ 1 / 4) :
    0 < 1 + n x ⬝ᵥ shiftWeight n θ ρ L x := by
  have hD := le_shiftDenominator hρ hθ hL
  have hne : 1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1) ≠ 0 := by linarith
  rw [shiftWeight, dotProduct_smul, smul_eq_mul,
    show 1 + -(ρ x / (1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1))) * (n x ⬝ᵥ L x) =
      (1 + ρ x * (n x ⬝ᵥ θ x - 1)) / (1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1)) by
      rw [eq_div_iff hne, add_mul, neg_mul, mul_comm (ρ x / _) (n x ⬝ᵥ L x), neg_mul, mul_assoc,
        div_mul_cancel₀ _ hne]
      ring]
  refine div_pos ?_ (by linarith)
  rcases eq_or_ne (ρ x) 0 with h | h
  · rw [h]
    norm_num
  · nlinarith [hθ h, hρ.1, hρ.2]

/-- **The moved form**: where the cut-off is one and `n` has length one for `θ`, the moved field
`e i + w i n` has the value `θ i` on `θ + L`. -/
theorem shiftWeight_apply_of_eq_one (hρ : ρ x = 1) (h1 : n x ⬝ᵥ θ x = 1)
    (hL : |n x ⬝ᵥ L x| ≤ 1 / 4) (i : Fin 3) :
    θ x i + L x i + shiftWeight n θ ρ L x i * (n x ⬝ᵥ (θ x + L x)) = θ x i := by
  have hne : 1 + n x ⬝ᵥ L x ≠ 0 := by linarith [(abs_le.1 hL).1]
  have hD : 1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1) = 1 + n x ⬝ᵥ L x := by
    rw [hρ, h1]
    ring
  simp only [shiftWeight, hD, Pi.smul_apply, smul_eq_mul, dotProduct_add]
  rw [hρ, h1]
  rw [show -(1 / (1 + n x ⬝ᵥ L x)) * L x i * (1 + n x ⬝ᵥ L x) =
    -(1 / (1 + n x ⬝ᵥ L x) * (1 + n x ⬝ᵥ L x)) * L x i by ring, one_div_mul_cancel hne]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The weight is smooth. -/
theorem contMDiff_shiftWeight (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hθs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ) (hρs : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hLs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ L) (hρ : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hθ : ∀ x, ρ x ≠ 0 → 1 / 2 ≤ n x ⬝ᵥ θ x) (hL : ∀ x, |n x ⬝ᵥ L x| ≤ 1 / 4) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (shiftWeight n θ ρ L) := by
  have hdot : ∀ {a : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ContMDiff I 𝓘(ℝ) ∞ fun x => n x ⬝ᵥ a x := fun ha => by
    simp only [dotProduct]
    exact contMDiff_finsetSum fun i _ =>
      (contMDiff_pi_space.1 hn i).mul (contMDiff_pi_space.1 ha i)
  have hD : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 + ρ x * (n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1) :=
    contMDiff_const.add (hρs.mul (((hdot hθs).add (hdot hLs)).sub contMDiff_const))
  exact ((hρs.div₀ hD fun x => by
    linarith [le_shiftDenominator (hρ x) (hθ x) (hL x)]).neg).smul hLs

/-- **The weight is as small as the form**, with its derivatives. -/
theorem exists_bound_shiftWeight {B : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n θ L : M → Fin 3 → ℝ} {ρ : M → ℝ} {δ : ℝ},
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n → ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ →
      ContMDiff I 𝓘(ℝ) ∞ ρ → ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ L →
      (∀ x, ρ x ∈ Icc (0 : ℝ) 1) → (∀ x, ρ x ≠ 0 → 1 / 2 ≤ n x ⬝ᵥ θ x) →
      (∀ x, |n x ⬝ᵥ L x| ≤ 1 / 4) → δ ≤ 1 → (∀ x i, |L x i| ≤ δ) →
      (∀ x i k, |frameDeriv e k (fun y => L y i) x| ≤ δ) → (∀ x i, |n x i| ≤ 1) →
      (∀ x i k, |frameDeriv e k (fun y => n y i) x| ≤ B) →
      (∀ x k, |frameDeriv e k ρ x| ≤ B) → (∀ x, |n x ⬝ᵥ θ x| ≤ B) →
      (∀ x k, |frameDeriv e k (fun y => n y ⬝ᵥ θ y) x| ≤ B) →
      ∀ x i, |shiftWeight n θ ρ L x i| ≤ C * δ ∧
        ∀ k, |frameDeriv e k (fun y => shiftWeight n θ ρ L y i) x| ≤ C * δ := by
  set B' := max B 1
  set C := 4 * (B' + 4 * (B' * (B' + 2) + 7 * B')) + 4
  have hB1 : 1 ≤ B' := le_max_right _ _
  refine ⟨C, by positivity, ?_⟩
  intro n θ L ρ δ hn hθs hρs hLs hρ hθ hL hδ hLδ hdL hn1 hdn hdρ hnθ hdnθ x i
  have hB : ∀ {r : ℝ}, r ≤ B → r ≤ B' := fun h => h.trans (le_max_left _ _)
  set D : M → ℝ := fun y => 1 + ρ y * (n y ⬝ᵥ θ y + n y ⬝ᵥ L y - 1) with hDdef
  set q : M → ℝ := fun y => ρ y / D y with hqdef
  have hD4 : ∀ y, 1 / 4 ≤ D y := fun y => le_shiftDenominator (hρ y) (hθ y) (hL y)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hLδ x 0)
  have hq4 : |q x| ≤ 4 := by
    rw [hqdef, abs_div, abs_of_nonneg (hρ x).1, abs_of_pos (by linarith [hD4 x] : 0 < D x),
      div_le_iff₀ (by linarith [hD4 x])]
    linarith [(hρ x).2, hD4 x]
  have hw : shiftWeight n θ ρ L = fun y => (-q y) • L y := rfl
  have hdot : ∀ {a : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ContMDiff I 𝓘(ℝ) ∞ fun x => n x ⬝ᵥ a x := fun ha => by
    simp only [dotProduct]
    exact contMDiff_finsetSum fun i _ =>
      (contMDiff_pi_space.1 hn i).mul (contMDiff_pi_space.1 ha i)
  have hsum : ContMDiff I 𝓘(ℝ) ∞ fun y => n y ⬝ᵥ θ y + n y ⬝ᵥ L y - 1 :=
    ((hdot hθs).add (hdot hLs)).sub contMDiff_const
  have hDs : ContMDiff I 𝓘(ℝ) ∞ D := contMDiff_const.add (hρs.mul hsum)
  have hqs : ContMDiff I 𝓘(ℝ) ∞ q := hρs.div₀ hDs fun y => by linarith [hD4 y]
  have hval : |shiftWeight n θ ρ L x i| ≤ 4 * δ := by
    rw [hw]
    show |(-q x) * L x i| ≤ _
    rw [abs_mul, abs_neg]
    exact mul_le_mul hq4 (hLδ x i) (abs_nonneg _) (by norm_num)
  refine ⟨hval.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hδ0),
    fun k => ?_⟩
  have hmd : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → MDifferentiableAt I 𝓘(ℝ) f x := fun hf =>
    hf.mdifferentiableAt (by simp)
  have hni := fun j => hmd (contMDiff_pi_space.1 hn j)
  have hLi := fun j => hmd (contMDiff_pi_space.1 hLs j)
  -- the derivative of `n · L`
  have hdnL : |frameDeriv e k (fun y => n y ⬝ᵥ L y) x| ≤ 6 * B' := by
    simp only [dotProduct, Fin.sum_univ_three]
    have h01 : MDifferentiableAt I 𝓘(ℝ) (fun y => n y 0 * L y 0 + n y 1 * L y 1) x :=
      ((hni 0).mul (hLi 0)).add ((hni 1).mul (hLi 1))
    have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y => n y 2 * L y 2) x := (hni 2).mul (hLi 2)
    have h0' : MDifferentiableAt I 𝓘(ℝ) (fun y => n y 0 * L y 0) x := (hni 0).mul (hLi 0)
    have h1' : MDifferentiableAt I 𝓘(ℝ) (fun y => n y 1 * L y 1) x := (hni 1).mul (hLi 1)
    rw [frameDeriv_fun_add e k h01 h2, frameDeriv_fun_add e k h0' h1',
      frameDeriv_fun_mul e k (hni 0) (hLi 0), frameDeriv_fun_mul e k (hni 1) (hLi 1),
      frameDeriv_fun_mul e k (hni 2) (hLi 2)]
    have ht : ∀ j, |n x j * frameDeriv e k (fun y => L y j) x +
        frameDeriv e k (fun y => n y j) x * L x j| ≤ 2 * B' := fun j => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 : |n x j| * |frameDeriv e k (fun y => L y j) x| ≤ 1 :=
        (mul_le_mul (hn1 x j) ((hdL x j k).trans hδ) (abs_nonneg _) zero_le_one).trans
          (mul_one _).le
      have a2 : |frameDeriv e k (fun y => n y j) x| * |L x j| ≤ B' :=
        (mul_le_mul (hB (hdn x j k)) ((hLδ x j).trans hδ) (abs_nonneg _) (by linarith)).trans
          (mul_one _).le
      linarith
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [ht 0, ht 1, ht 2]
  -- the derivative of the denominator
  have hdD : |frameDeriv e k D x| ≤ B' * (B' + 2) + 7 * B' := by
    have hsm := hmd hsum
    have hsum' : |frameDeriv e k (fun y => n y ⬝ᵥ θ y + n y ⬝ᵥ L y - 1) x| ≤ 7 * B' := by
      have e1 : (fun y => n y ⬝ᵥ θ y + n y ⬝ᵥ L y - 1) =
          fun y => (n y ⬝ᵥ θ y + n y ⬝ᵥ L y) + (-1) := funext fun y => by ring
      have hadd : MDifferentiableAt I 𝓘(ℝ) (fun y => n y ⬝ᵥ θ y + n y ⬝ᵥ L y) x :=
        (hmd (hdot hθs)).add (hmd (hdot hLs))
      rw [e1, frameDeriv_fun_add e k hadd mdifferentiableAt_const, frameDeriv_fun_const,
        add_zero, frameDeriv_fun_add e k (hmd (hdot hθs)) (hmd (hdot hLs))]
      refine (abs_add_le _ _).trans ?_
      linarith [hB (hdnθ x k)]
    have hprod : MDifferentiableAt I 𝓘(ℝ)
        (fun y => ρ y * (n y ⬝ᵥ θ y + n y ⬝ᵥ L y - 1)) x := (hmd hρs).mul hsm
    rw [hDdef, frameDeriv_fun_add e k mdifferentiableAt_const hprod, frameDeriv_fun_const,
      zero_add, frameDeriv_fun_mul e k (hmd hρs) hsm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hρ x).1]
    have a1 := mul_le_mul (hρ x).2 hsum' (abs_nonneg _) zero_le_one
    have a2 : |frameDeriv e k ρ x| * |n x ⬝ᵥ θ x + n x ⬝ᵥ L x - 1| ≤ B' * (B' + 2) := by
      refine mul_le_mul (hB (hdρ x k)) ?_ (abs_nonneg _) (by linarith)
      have b1 := abs_le.1 (hB (hnθ x))
      have b2 := abs_le.1 (hL x)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  -- the derivative of the quotient
  have hdq : |frameDeriv e k q x| ≤ 4 * (B' + 4 * (B' * (B' + 2) + 7 * B')) := by
    have e1 : (fun y => q y * D y) = ρ := funext fun y =>
      div_mul_cancel₀ _ (by linarith [hD4 y])
    have h := frameDeriv_fun_mul e k (hmd hqs) (hmd hDs)
    rw [e1] at h
    have hkey : |frameDeriv e k q x * D x| ≤ B' + 4 * (B' * (B' + 2) + 7 * B') := by
      have : frameDeriv e k q x * D x = frameDeriv e k ρ x - q x * frameDeriv e k D x := by
        linarith
      rw [this]
      refine (abs_sub _ _).trans (add_le_add (hB (hdρ x k)) ?_)
      rw [abs_mul]
      exact mul_le_mul hq4 hdD (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_pos (by linarith [hD4 x] : 0 < D x)] at hkey
    nlinarith [hD4 x, abs_nonneg (frameDeriv e k q x)]
  have hfun : (fun y => shiftWeight n θ ρ L y i) = fun y => (-q y) * L y i := rfl
  have hneg : MDifferentiableAt I 𝓘(ℝ) (fun y => -q y) x := (hmd hqs).neg
  have hdneg : frameDeriv e k (fun y => -q y) x = -frameDeriv e k q x :=
    frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) (hmd hqs)
  rw [hfun, frameDeriv_fun_mul e k hneg (hLi i), hdneg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg]
  have a1 := mul_le_mul hq4 (hdL x i k) (abs_nonneg _) (by norm_num)
  have a2 := mul_le_mul hdq (hLδ x i) (abs_nonneg _) (by positivity)
  refine (add_le_add a1 a2).trans (le_of_eq ?_)
  ring

end SeibergWitten.Cylinder

end
