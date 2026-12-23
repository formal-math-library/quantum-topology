/-
The one-form of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames

/-!
# The one-form of a handle

On three-space there is a one-form whose derivative, as a vector field, has its only zero at the
origin. Near a ray from the origin this field is the one of a given profile, and far from the origin
it is linear.

## Main result

* `SeibergWitten.HeegaardPlug.exists_handleForm`
-/

open Manifold Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function with compact support which is one near zero and decreases away from zero. -/
private theorem exists_cutoff : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 1) ∧
    (∀ s, |s| ≤ 1 → ψ s = 1) ∧ (∀ s, 2 ≤ |s| → ψ s = 0) ∧
      ∀ s, deriv (fun s => s * ψ s) s ≤ 1 := by
  have h0 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (4 - s ^ 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun s => Real.smoothTransition (4 - s ^ 2), h0, fun s => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun s hs => Real.smoothTransition.one_of_one_le ?_,
    fun s hs => Real.smoothTransition.zero_of_nonpos ?_, fun s => ?_⟩
  · have := sq_le_sq₀ (abs_nonneg s) zero_le_one |>.2 hs
    rw [sq_abs] at this
    linarith
  · have := sq_le_sq₀ zero_le_two (abs_nonneg s) |>.2 hs
    rw [sq_abs] at this
    linarith
  · have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 - s ^ 2))
        (4 - s ^ 2) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 4 - s ^ 2) (-(2 * s)) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_sub 4
    have h3 := (hasDerivAt_id s).mul (h1.comp s h2)
    rw [show (fun s => s * Real.smoothTransition (4 - s ^ 2)) =
      (id * (Real.smoothTransition ∘ fun s => 4 - s ^ 2)) from rfl, h3.deriv]
    have h4 := Real.smoothTransition.monotone.deriv_nonneg (x := 4 - s ^ 2)
    have h5 := Real.smoothTransition.le_one (4 - s ^ 2)
    simp only [Function.comp_apply, id]
    nlinarith [mul_nonneg h4 (sq_nonneg s)]

/-- The product of functions of the coordinates. -/
private def product (A B C : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A (p 0) * B (p 1) * C (p 2)

private theorem contDiff_product {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) : ContDiff ℝ ∞ (product A B C) :=
  have h {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :=
    hg.comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  ((h hA 0).mul (h hB 1)).mul (h hC 2)

private theorem fderiv_product {A B C : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hC : ContDiff ℝ ∞ C) (p v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (product A B C) p v =
      deriv A (p 0) * B (p 1) * C (p 2) * v 0 + A (p 0) * deriv B (p 1) * C (p 2) * v 1 +
        A (p 0) * B (p 1) * deriv C (p 2) * v 2 := by
  have h {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :=
    (hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  refine (congrArg (· v) (((h hA 0).mul (h hB 1)).mul (h hC 2)).fderiv).trans ?_
  simp
  ring

/-- The one-form with given coefficients. -/
private theorem exists_form {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ α : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) α ∧
      (∀ p, ∀ v : EuclideanSpace ℝ (Fin 3), α p (fun _ => v) = ∑ i, a i p * v i) ∧
      ∀ p, ∀ i j : Fin 3, extDeriv (𝓡 3) α p ![EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single j (1 : ℝ)] = fderiv ℝ (a j) p (EuclideanSpace.single i 1) -
          fderiv ℝ (a i) p (EuclideanSpace.single j 1) := by
  let α (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
      (∑ i, a i p • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
  have h1 (p v : EuclideanSpace ℝ (Fin 3)) : α p (fun _ => v) = ∑ i, a i p * v i := by
    simp [α]
  have h2 : ContDiff ℝ ∞ α :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (0 : Fin 1)).contDiff.comp (ContDiff.sum fun i _ => (ha i).smul contDiff_const)
  have h3 (j : Fin 3) : (fun p => α p ![EuclideanSpace.single j (1 : ℝ)]) = a j :=
    funext fun p => (congrArg (α p) (funext fun k => by fin_cases k; rfl)).trans ((h1 p _).trans
      (by simp))
  refine ⟨α, (isSmoothForm_self_iff α).2 h2, h1, fun p i j => ?_⟩
  rw [← h3 i, ← h3 j]
  exact extDeriv_oneForm_apply (h2.differentiable (by simp) p) _ _

/-- A form whose derivative is linear far from the axis, with the derivative as a vector field. -/
private theorem exists_productForm {M N f g : ℝ → ℝ} (hM : ContDiff ℝ ∞ M) (hN : ContDiff ℝ ∞ N)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ α : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 3) α ∧
      (∀ p, ∀ v : EuclideanSpace ℝ (Fin 3), α p (fun _ => v) =
        (p 1 * p 2 / 2 + M (p 0) * f (p 1) * f (p 2)) * v 0 - p 0 * p 2 / 2 * v 1 +
          N (p 0) * f (p 1) * g (p 2) * v 2) ∧
      ∀ p, ∀ j : Fin 3, extDeriv (𝓡 3) α p ![EuclideanSpace.single (j + 1) (1 : ℝ),
        EuclideanSpace.single (j + 2) (1 : ℝ)] =
          ![p 0 / 2 + N (p 0) * deriv f (p 1) * g (p 2),
            p 1 / 2 + M (p 0) * f (p 1) * deriv f (p 2) - deriv N (p 0) * f (p 1) * g (p 2),
            -p 2 - M (p 0) * deriv f (p 1) * f (p 2)] j := by
  have h₀ : ContDiff ℝ ∞ fun t : ℝ => -t / 2 := by fun_prop
  have h₁ := contDiff_product (contDiff_const (c := 2⁻¹)) contDiff_id contDiff_id
  have h₂ := contDiff_product hM hf hf
  obtain ⟨α, hα, h1, h2⟩ := exists_form (a := ![product (fun _ => 2⁻¹) id id + product M f f,
    product (fun t => -t / 2) (fun _ => 1) id, product N f g]) (by
      intro i
      fin_cases i
      exacts [h₁.add h₂, contDiff_product h₀ contDiff_const contDiff_id, contDiff_product hN hf hg])
  refine ⟨α, hα, fun p v => (h1 p v).trans ?_, fun p j => (h2 p _ _).trans ?_⟩
  · simp [Fin.sum_univ_three, product]
    ring
  · have h₃ := fderiv_add (h₁.differentiable (by simp) p) (h₂.differentiable (by simp) p)
    fin_cases j <;>
    simp [h₃, fderiv_product, h₀, hM, hN, hf, hg, contDiff_const, contDiff_id] <;>
    ring

/-- A quadratic function that increases along a field which is linear far from the origin. -/
private theorem exists_increasing {u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ} (hu : Continuous u)
    {ρ κ : ℝ} (hκ : 0 < κ) (hρ : ∀ p, ρ ≤ ‖p‖ → 0 ≤ p 1 * u p 1 - p 2 * u p 2)
    (h1 : ∀ p, |p 0| ≤ 1 → p 1 ^ 2 / 2 + p 2 ^ 2 ≤ p 1 * u p 1 - p 2 * u p 2)
    (h2 : ∀ p, 1 ≤ |p 0| → κ ≤ p 0 * u p 0) (h0 : ∀ p, p 0 ≠ 0 → 0 < p 0 * u p 0) :
    ∃ A, 0 < A ∧ ∀ p, p ≠ 0 → 0 < A * (p 0 * u p 0) + (p 1 * u p 1 - p 2 * u p 2) := by
  have h3 (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i * u p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul ((continuous_apply i).comp hu)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    ρ).exists_bound_of_continuousOn ((h3 1).sub (h3 2)).continuousOn
  have hC0 : 0 < |C| + 1 := by positivity
  refine ⟨(|C| + 1) / κ, div_pos hC0 hκ, fun p hp => ?_⟩
  rcases le_total |p 0| 1 with h4 | h4
  · by_cases h5 : p 0 = 0
    · rw [h5, zero_mul, mul_zero, zero_add]
      refine lt_of_lt_of_le (lt_of_le_of_ne (by positivity) fun h6 => hp ?_) (h1 p h4)
      have h7 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      have h8 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      ext j
      fin_cases j
      exacts [h5, h7, h8]
    · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hC0 hκ) (h0 p h5))
        ((by positivity : 0 ≤ p 1 ^ 2 / 2 + p 2 ^ 2).trans (h1 p h4))
  · have h5 : |C| + 1 ≤ (|C| + 1) / κ * (p 0 * u p 0) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      exact mul_le_mul_of_nonneg_left (h2 p h4) hC0.le
    rcases le_total ρ ‖p‖ with h6 | h6
    · linarith [hρ p h6]
    · have h7 : -C ≤ p 1 * u p 1 - p 2 * u p 2 :=
        (abs_le.1 (hC p (mem_closedBall_zero_iff.2 h6))).1
      linarith [le_abs_self C]

section Profile

variable {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m)

include h

private theorem apply_zero : k 0 = 0 := by
  have := h.odd 0
  rw [neg_zero] at this
  linarith

private theorem monotone_length : Monotone k :=
  monotone_of_deriv_nonneg (h.contDiff_length.differentiable (by simp))
    fun t => (h.deriv_mem_Icc t).1

private theorem apply_le_one (t : ℝ) : k t ≤ 1 :=
  (monotone_length h (le_max_left t (l - 1))).trans_eq (h.eq_of_le _ (le_max_right _ _)).1

private theorem deriv_le (t : ℝ) : deriv k t ≤ 1 / 4 := by
  rcases (apply_le_one h t).lt_or_eq with h1 | h1
  · exact (h.deriv_mem_Icc t).2.trans_eq (by rw [h.rate_eq_one t h1])
  · rw [IsLocalMax.deriv_eq_zero (.of_forall fun s => h1 ▸ apply_le_one h s)]
    norm_num

private theorem apply_le (t : ℝ) (ht : 0 ≤ t) : k t ≤ t / 2 := by
  have h1 := image_sub_le_mul_sub_of_deriv_le (h.contDiff_length.differentiable (by simp))
    (deriv_le h) ht
  rw [apply_zero h] at h1
  linarith

/-- The first component of the field has the sign of the time. -/
private theorem abs_mul_le {t w : ℝ} (hw : w ≤ 1) :
    |t| * k |t| ≤ t * (t / 2 + (k t - t / 2) * w) := by
  have h1 : 0 ≤ (|t| / 2 - k |t|) * (1 - w) :=
    mul_nonneg (sub_nonneg.2 (apply_le h _ (abs_nonneg t))) (sub_nonneg.2 hw)
  have h2 := mul_nonneg (abs_nonneg t) h1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h2 ⊢
    linarith
  · rw [abs_of_nonpos ht, h.odd] at h2 ⊢
    linarith

end Profile

/-- **The one-form of a handle.** -/
theorem exists_handleForm {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) :
    ∃ (α : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) (ρ : ℝ), IsSmoothForm (𝓡 3) α ∧
      (∀ p j, extDeriv (𝓡 3) α p ![EuclideanSpace.single (j + 1) (1 : ℝ),
        EuclideanSpace.single (j + 2) (1 : ℝ)] = u p j) ∧
      (∀ q ∈ rayDomain l 1, u (spacePoint q) =
        ![k q.1.re, (m q.1.re - deriv k q.1.re) * q.1.im, -(m q.1.re * q.2)]) ∧
      (∀ p, 0 < p 0 → 0 < u p 0) ∧
      (∃ A, 0 < A ∧ ∀ p, p ≠ 0 → 0 < A * (p 0 * u p 0) + (p 1 * u p 1 - p 2 * u p 2)) ∧
      (∀ p, p 1 = 0 → u p 1 = 0) ∧ (∀ p, p 2 = 0 → u p 2 = 0) ∧
      ∀ p, ρ ≤ ‖p‖ → u p = ![p 0 / 2, p 1 / 2, -p 2] ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
        α p (fun _ => v) = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2 := by
  obtain ⟨ψ, hψ, h01, h1, h0, hd⟩ := exists_cutoff
  set c : ℝ := |l| + 2
  have hc : 0 < c := by positivity
  have hχ : ContDiff ℝ ∞ fun t => ψ (t / c) := hψ.comp (contDiff_id.div_const c)
  have hM : ContDiff ℝ ∞ fun t => ψ (t / c) * (m t - 1) :=
    hχ.mul (h.contDiff_rate.sub contDiff_const)
  have hN : ContDiff ℝ ∞ fun t => ψ (t / c) * (k t - t / 2) :=
    hχ.mul (h.contDiff_length.sub (contDiff_id.div_const 2))
  have hf : ContDiff ℝ ∞ fun s => s * ψ s := contDiff_id.mul hψ
  obtain ⟨α, hα, hv, hu⟩ := exists_productForm hM hN hf hψ
  have hχ1 {t : ℝ} (ht : |t| < c) : ψ (t / c) = 1 :=
    h1 _ (by rw [abs_div, abs_of_pos hc]; exact (div_le_one hc).2 ht.le)
  have hχ0 {t : ℝ} (ht : 2 * c < |t|) : ψ (t / c) = 0 :=
    h0 _ (by rw [abs_div, abs_of_pos hc]; exact (le_div_iff₀ hc).2 ht.le)
  have hN1 {t : ℝ} (ht : |t| < c) :
      deriv (fun t => ψ (t / c) * (k t - t / 2)) t = deriv k t - 1 / 2 := by
    have h2 : (fun t => ψ (t / c) * (k t - t / 2)) =ᶠ[𝓝 t] fun t => k t - t / 2 := by
      filter_upwards [(continuous_abs.tendsto t).eventually_lt_const ht] with s hs
      rw [hχ1 hs, one_mul]
    rw [h2.deriv_eq, deriv_fun_sub (h.contDiff_length.differentiable (by simp) t) (by fun_prop)]
    simp
  have hN0 {t : ℝ} (ht : 2 * c < |t|) : deriv (fun t => ψ (t / c) * (k t - t / 2)) t = 0 := by
    have h2 : (fun t => ψ (t / c) * (k t - t / 2)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_abs.tendsto t).eventually_const_lt ht] with s hs
      rw [hχ0 hs, zero_mul]
    rw [h2.deriv_eq, deriv_const]
  have hf1 {t : ℝ} (ht : |t| < 1) : deriv (fun s => s * ψ s) t = 1 := by
    have h2 : (fun s => s * ψ s) =ᶠ[𝓝 t] id := by
      filter_upwards [(continuous_abs.tendsto t).eventually_lt_const ht] with s hs
      rw [h1 s hs.le, mul_one, id]
    rw [h2.deriv_eq, deriv_id]
  have hf0 {t : ℝ} (ht : 2 < |t|) : deriv (fun s => s * ψ s) t = 0 := by
    have h2 : (fun s => s * ψ s) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(continuous_abs.tendsto t).eventually_const_lt ht] with s hs
      rw [h0 s hs.le, mul_zero]
    rw [h2.deriv_eq, deriv_const]
  have hw (p : EuclideanSpace ℝ (Fin 3)) :
      ψ (p 0 / c) * (deriv (fun s => s * ψ s) (p 1) * ψ (p 2)) ≤ 1 := by
    have h2 := mul_nonneg (h01 (p 0 / c)).1 (h01 (p 2)).1
    have h3 := mul_le_one₀ (h01 (p 0 / c)).2 (h01 (p 2)).1 (h01 (p 2)).2
    rw [mul_left_comm]
    exact (mul_le_of_le_one_left h2 (hd _)).trans h3
  have e (p : EuclideanSpace ℝ (Fin 3)) : p 0 / 2 + ψ (p 0 / c) * (k (p 0) - p 0 / 2) *
      deriv (fun s => s * ψ s) (p 1) * ψ (p 2) = p 0 / 2 + (k (p 0) - p 0 / 2) *
        (ψ (p 0 / c) * (deriv (fun s => s * ψ s) (p 1) * ψ (p 2))) := by
    ring
  obtain ⟨u, hu₀⟩ : ∃ u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ, ∀ p j, extDeriv (𝓡 3) α p
      ![EuclideanSpace.single (j + 1) (1 : ℝ), EuclideanSpace.single (j + 2) (1 : ℝ)] = u p j :=
    ⟨_, fun _ _ => rfl⟩
  have hu' (p : EuclideanSpace ℝ (Fin 3)) : u p = _ :=
    funext fun j => (hu₀ p j).symm.trans (hu p j)
  have hfar (p : EuclideanSpace ℝ (Fin 3)) (hp : 2 * c + 5 ≤ ‖p‖) :
      u p = ![p 0 / 2, p 1 / 2, -p 2] ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
        α p (fun _ => v) = -(p 2 * (p 0 * v 1 - p 1 * v 0)) / 2 := by
    rw [hu']
    have h2 : 2 * c < |p 0| ∨ 2 < |p 1| ∨ 2 < |p 2| := by
      by_contra! h2
      have h3 := EuclideanSpace.norm_sq_eq p
      simp only [Fin.sum_univ_three, Real.norm_eq_abs] at h3
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
    rcases h2 with h2 | h2 | h2
    · simp only [hv, hχ0 h2, hN0 h2, zero_mul, add_zero, sub_zero, true_and]
      exact fun v => by ring
    all_goals
      simp only [hv, h0 _ h2.le, hf0 h2, zero_mul, mul_zero, add_zero, sub_zero, true_and]
      exact fun v => by ring

  have hle (p : EuclideanSpace ℝ (Fin 3)) : |p 0| * k |p 0| ≤ p 0 * u p 0 := by
    rw [hu']
    exact (abs_mul_le h (hw p)).trans_eq (congrArg (p 0 * ·) (e p).symm)
  have hpos (p : EuclideanSpace ℝ (Fin 3)) (hp : p 0 ≠ 0) : 0 < p 0 * u p 0 :=
    (mul_pos (abs_pos.2 hp) (h.pos _ (abs_pos.2 hp))).trans_le (hle p)
  refine ⟨α, u, 2 * c + 5, hα, hu₀, fun q hq => ?_,
    fun p hp => (pos_iff_pos_of_mul_pos (hpos p hp.ne')).1 hp, ?_, fun p hp => ?_,
    fun p hp => ?_, hfar⟩
  · obtain ⟨h2, h3, h4⟩ : |q.1.re| < c ∧ |q.1.im| < 1 ∧ |q.2| < 1 := by
      rcases hq with hq | ⟨⟨h2, h3⟩, h4⟩
      · have h2 : ‖q.1‖ < 1 := by
          have : ‖q.1‖ ^ 2 < 1 := by linarith [mem_ofPred.1 hq, sq_nonneg q.2]
          rwa [sq_lt_one_iff_abs_lt_one, abs_norm] at this
        refine ⟨(Complex.abs_re_le_norm _).trans_lt (h2.trans ?_),
          (Complex.abs_im_le_norm _).trans_lt h2, (sq_lt_one_iff_abs_lt_one _).1 ?_⟩
        · linarith [abs_nonneg l]
        · linarith [mem_ofPred.1 hq, sq_nonneg ‖q.1‖]
      · exact ⟨by rw [abs_of_pos h2]; linarith [le_abs_self l], h4⟩
    have h5 : spacePoint q 0 = q.1.re ∧ spacePoint q 1 = q.1.im ∧ spacePoint q 2 = q.2 :=
      ⟨rfl, rfl, rfl⟩
    simp only [hu', h5, hχ1 h2, hN1 h2, hf1 h3, hf1 h4, h1 _ h3.le, h1 _ h4.le]
    congr! 1
    · ring
    · congr! 1
      · ring
      · congr! 1
        ring
  · refine exists_increasing (ρ := 2 * c + 5) ?_ (h.pos 1 one_pos) (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => ?_) hpos
    · refine continuous_pi fun j => ?_
      simp only [← hu₀]
      exact (contDiff_twoForm hα.extDeriv _ _).continuous
    · rw [(hfar p hp).1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · have h2 : |p 0| < c := hp.trans_lt (by linarith [abs_nonneg l])
      have h3 : m (p 0) = 1 := h.rate_eq_one _ (((monotone_length h (le_abs_self _)).trans
        (apply_le h _ (abs_nonneg _))).trans_lt (by linarith))
      have h4 : 0 ≤ (1 / 2 - deriv k (p 0)) * (p 1 ^ 2 * (ψ (p 1) * ψ (p 2))) :=
        mul_nonneg (by linarith [deriv_le h (p 0)])
          (mul_nonneg (sq_nonneg _) (mul_nonneg (h01 _).1 (h01 _).1))
      simp only [hu', hN1 h2, h3, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      linarith
    · refine le_trans ?_ (hle p)
      have h2 := monotone_length h hp
      nlinarith [h.pos 1 one_pos]
  · simp [hu', hp]
  · simp [hu', hp]

end SeibergWitten.HeegaardPlug
