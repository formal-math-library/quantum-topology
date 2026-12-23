/-
Functions that grow along an exact field, and are made slower where they are large.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slow growth

Where a function grows along an exact field, but the metric cannot be changed, the function itself
can be made slower, such that it changes little across the field.

## Main results

* `exists_contDiff_slope`: functions with a given slope far from the origin.
* `SeibergWitten.HeegaardPlug.ExactField.exists_isPositiveAt_comp`: slower functions, for faster
  fields.
-/

open Manifold Set
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix

noncomputable section

/-- An increasing function that is the identity near the origin, and has a given slope far from
it. -/
theorem exists_contDiff_slope {k : ℝ} (hk : k ∈ Ioc 0 1) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ s, |s| ≤ 1 / 4 → Φ s = s) ∧ (∀ s, deriv Φ s ∈ Ioc 0 1) ∧
      ∀ s, 1 / 2 ≤ |s| → deriv Φ s = k := by
  let g (s : ℝ) : ℝ := k + (1 - k) * Real.smoothTransition ((1 / 4 - s ^ 2) * (16 / 3))
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).mul
      contDiff_const)))
  have h1 (s : ℝ) : HasDerivAt (fun s => ∫ t in 0..s, g t) (g s) s :=
    (hg.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h2 : deriv (fun s => ∫ t in 0..s, g t) = g := funext fun s => (h1 s).deriv
  refine ⟨fun s => ∫ t in 0..s, g t, contDiff_infty_iff_deriv.2 ⟨fun s => (h1 s).differentiableAt,
    by rwa [h2]⟩, fun s hs => ?_, fun s => ?_, fun s hs => ?_⟩
  · have h3 : EqOn g 1 (uIcc 0 s) := fun t ht => by
      have h3 : |t| ≤ 1 / 4 := by
        have := abs_sub_left_of_mem_uIcc ht
        simp only [sub_zero] at this
        exact this.trans hs
      have h4 : t ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg t]
      simp only [g, Pi.one_apply]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    simp [intervalIntegral.integral_congr h3]
  · rw [h2]
    have h3 := Real.smoothTransition.nonneg ((1 / 4 - s ^ 2) * (16 / 3))
    have h4 := Real.smoothTransition.le_one ((1 / 4 - s ^ 2) * (16 / 3))
    exact ⟨add_pos_of_pos_of_nonneg hk.1 (mul_nonneg (sub_nonneg.2 hk.2) h3), by
      simp only [g]; nlinarith [hk.2]⟩
  · rw [h2]
    have h3 : 1 / 4 ≤ s ^ 2 := by
      rw [← sq_abs]
      nlinarith
    simp only [g]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o} {f : M → ℝ} {x : M}

/-- The derivatives of a function of a function. -/
theorem gradient_comp (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {Φ : ℝ → ℝ} (hΦ : Differentiable ℝ Φ)
    (x : M) : N.gradient (Φ ∘ f) x = deriv Φ (f x) • N.gradient f x := by
  have h1 := (hΦ (f x)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x
    (hf.mdifferentiable (by simp) x).hasMFDerivAt
  funext k
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (N.frame k x)) h1.mfderiv).trans
    (mul_comm _ _)

/-- **A function that grows along a field**, and changes little across it where it is small, can be
made slower where it is large, such that it changes little across the field there, too. Elsewhere
the field is made fast enough. -/
theorem exists_isPositiveAt_comp [T2Space M] [CompactSpace M] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {K : ℝ} (hK : 0 < K) {E D U : Set M} (hE : IsClosed E) (hD : IsClosed D) (hU : IsOpen U)
    (h1 : ∀ x ∈ E ∩ U, IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x))
    (h2 : ∀ x ∈ E \ U, 0 < N.gradient f x ⬝ᵥ N.field x)
    (h3 : ∀ x ∈ (D ∩ E) \ U, |f x| < 1 → let η := N.gradient f x; let u := N.field x
      (η ⬝ᵥ η) * (u ⬝ᵥ u) - (η ⬝ᵥ u) ^ 2 < 4 * K * (η ⬝ᵥ u) * (u ⬝ᵥ u)) :
    ∃ (Φ : ℝ → ℝ) (Λ : M → ℝ), ContDiff ℝ ∞ Φ ∧ (∀ s, |s| ≤ 1 / 4 → Φ s = s) ∧
      (∀ s, deriv Φ s ∈ Ioc 0 1) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Λ ∧ (∀ x, 1 ≤ Λ x) ∧
      (∀ x ∈ D, Λ x = 1) ∧ ∀ Λ' : M → ℝ, (∀ x, Λ x ≤ Λ' x) → ∀ N' : ExactField o,
        N'.field = N.field → (∀ k x, N'.frame k x =
          N.frame k x + ((Λ' x - 1) * N.field x k) • N.vector (N.field x) x) →
        ∀ x ∈ E, IsPositiveAt (N'.field x) (N'.gradient (Φ ∘ f) x) (K • N'.field x) := by
  have hG : Continuous N.field := N.contMDiff.continuous
  have hη : Continuous (N.gradient f) := continuous_gradient hf
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hG0 {x : M} (hx : x ∈ E \ U) : 0 < N.field x ⬝ᵥ N.field x := (h0 _).lt_of_ne fun h => by
    have h3 := h2 x hx
    rw [dotProduct_self_eq_zero.1 h.symm, dotProduct_zero] at h3
    exact h3.false
  -- the slope
  let Z : Set M := ((D ∩ E) \ U) ∩ {x | 1 ≤ |f x|}
  have hZ : IsClosed Z := ((hD.inter hE).sdiff hU).inter
    (isClosed_le continuous_const hf.continuous.abs)
  have hZE {x : M} (hx : x ∈ Z) : x ∈ E \ U := ⟨hx.1.1.2, hx.1.2⟩
  obtain ⟨C, hC⟩ := hZ.isCompact.exists_bound_of_continuousOn
    (f := fun x => (N.gradient f x ⬝ᵥ N.gradient f x) / (4 * K * (N.gradient f x ⬝ᵥ N.field x))) (by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    have h3 := h2 x (hZE hx)
    positivity)
  have hC0 : 0 < |C| + 1 := by positivity
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦk⟩ := exists_contDiff_slope (k := (|C| + 1)⁻¹)
    ⟨inv_pos.2 hC0, inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])⟩
  have hΦf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ ∘ f) := hΦ.contMDiff.comp hf
  have hη' : Continuous (N.gradient (Φ ∘ f)) := continuous_gradient hΦf
  have h4 (x : M) := gradient_comp (N := N) hf (hΦ.differentiable (by simp)) x
  -- the inequality for the slower function
  let V : Set M := {x | (N.gradient (Φ ∘ f) x ⬝ᵥ N.gradient (Φ ∘ f) x) * (N.field x ⬝ᵥ N.field x) -
    (N.gradient (Φ ∘ f) x ⬝ᵥ N.field x) ^ 2 <
      4 * K * (N.gradient (Φ ∘ f) x ⬝ᵥ N.field x) * (N.field x ⬝ᵥ N.field x)}
  have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
  have h5 {η u : Fin 3 → ℝ} : 0 ≤ (η ⬝ᵥ η) * (u ⬝ᵥ u) - (η ⬝ᵥ u) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ η u
    simp only [dotProduct, sq] at this ⊢
    linarith
  have h6 {η u : Fin 3 → ℝ} {k : ℝ} : ((k • η) ⬝ᵥ (k • η)) * (u ⬝ᵥ u) - ((k • η) ⬝ᵥ u) ^ 2 =
      k * (k * ((η ⬝ᵥ η) * (u ⬝ᵥ u) - (η ⬝ᵥ u) ^ 2)) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have h7 {η u : Fin 3 → ℝ} {k : ℝ} : 4 * K * ((k • η) ⬝ᵥ u) * (u ⬝ᵥ u) =
      k * (4 * K * (η ⬝ᵥ u) * (u ⬝ᵥ u)) := by
    simp only [smul_dotProduct, smul_eq_mul]
    ring
  have h8 : D ∩ E ⊆ U ∪ V := fun x hx => by
    by_cases hxU : x ∈ U
    · exact .inl hxU
    refine .inr ?_
    have h9 : x ∈ E \ U := ⟨hx.2, hxU⟩
    change (_ : ℝ) - _ < _
    rw [h4, h6, h7]
    refine mul_lt_mul_of_pos_left ?_ (hΦ1 _).1
    obtain h10 | h10 := lt_or_ge |f x| 1
    · exact (mul_le_of_le_one_left h5 (hΦ1 _).2).trans_lt (h3 x ⟨hx, hxU⟩ h10)
    · rw [hΦk _ (by linarith)]
      have h11 := (le_abs_self _).trans ((hC x ⟨⟨hx, hxU⟩, h10⟩).trans (le_abs_self C))
      have h12 := h2 x h9
      have h13 := hG0 h9
      rw [div_le_iff₀ (by positivity)] at h11
      rw [inv_mul_lt_iff₀ hC0]
      nlinarith [mul_le_mul_of_nonneg_right h11 h13.le, sq_nonneg (N.gradient f x ⬝ᵥ N.field x),
        mul_pos (mul_pos hK h12) h13]
  obtain ⟨Λ, hΛ, hΛ1, hΛD, h9⟩ := exists_isPositiveAt (N := N) hΦf hK hE hD (hU.union hV) h8
    (fun x hx => by
      rw [isPositiveAt_smul_iff hK]
      obtain hxU | hxV := hx.2
      · rw [h4, h6, h7]
        have h9 := (isPositiveAt_smul_iff hK).1 (h1 x ⟨hx.1, hxU⟩)
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h5 (hΦ1 _).2).trans (by linarith))
          (hΦ1 _).1.le
      · exact le_of_lt hxV) fun x hx => by
      rw [h4, smul_dotProduct]
      exact mul_pos (hΦ1 _).1 (h2 x ⟨hx.1, fun h => hx.2 (.inl h)⟩)
  exact ⟨Φ, Λ, hΦ, hΦ0, hΦ1, hΛ, hΛ1, hΛD, h9⟩

end SeibergWitten.HeegaardPlug.ExactField
