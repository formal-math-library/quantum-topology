/-
The entropy of functions supported where finitely many pieces of bounded geometry cover.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.Transfer

/-!
# The gain of entropy from large scalar curvature

Let `χ_i² ` be a partition of unity near the support of `v`, at most `P` of them nonzero at a
point, with `Σ |dχ_i|² ≤ A R / 16`, `R ≍ 1/τ_i` on the `i`th piece and a logarithmic Sobolev
bound at the scale `min τ_i (τ / A)` for each `χ_i v`. Then at the scale `τ` the entropy of `v`
gains half of `τ` times the least scalar curvature on its support, up to a constant.

* `Riemannian.Global.sum_gradInner_mul`: the gradients of `χ_i w` for `Σ χ_i² = 1`.
* `Riemannian.Surgery.le_entropySq_of_pieces`: the bound.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}

/-- The gradients of `χ_i w` when `Σ χ_i² = 1` near the point. -/
theorem sum_gradInner_mul {ι : Type*} [Fintype ι] {χ : ι → Space n → ℝ} {w : Space n → ℝ}
    (hχ : ∀ i, DifferentiableAt ℝ (χ i) y) (hw : DifferentiableAt ℝ w y)
    (h1 : (fun z => ∑ i, χ i z ^ 2) =ᶠ[𝓝 y] fun _ => 1) :
    ∑ i, gradInner g (fun z => χ i z * w z) (fun z => χ i z * w z) y =
      gradInner g w w y + w y ^ 2 * ∑ i, gradInner g (χ i) (χ i) y := by
  have h0 : ∀ a, ∑ i, χ i y * pd a (χ i) y = 0 := fun a => by
    have h := pd_congr h1 a
    have hd : ∀ i, DifferentiableAt ℝ (fun z => χ i z ^ 2) y := fun i => (hχ i).pow 2
    rw [pd_const, pd, fderiv_fun_sum (fun i _ => hd i), _root_.sum_apply] at h
    have e : ∀ i, fderiv ℝ (fun z => χ i z ^ 2) y (vec a) = 2 * (χ i y * pd a (χ i) y) := by
      intro i
      rw [show (fun z => χ i z ^ 2) = fun z => χ i z * χ i z from funext fun z => pow_two _,
        ← pd, pd_mul (hχ i) (hχ i)]
      ring
    simp only [e, ← Finset.mul_sum] at h
    linarith
  have h2 : ∑ i, χ i y ^ 2 = 1 := h1.self_of_nhds
  simp only [gradInner, pd_mul (hχ _) hw, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), Finset.sum_comm (s := (Finset.univ : Finset ι)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), Finset.sum_comm (s := (Finset.univ : Finset ι)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ i, ginv g a b y * ((pd a (χ i) y * w y + χ i y * pd a w y) *
        (pd b (χ i) y * w y + χ i y * pd b w y))
      = ginv g a b y * pd a w y * pd b w y * (∑ i, χ i y ^ 2) +
          ginv g a b y * w y * pd b w y * (∑ i, χ i y * pd a (χ i) y) +
          ginv g a b y * w y * pd a w y * (∑ i, χ i y * pd b (χ i) y) +
          ∑ i, w y ^ 2 * (ginv g a b y * (pd a (χ i) y * pd b (χ i) y)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [h0 a, h0 b, h2]
        ring

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The gradients of `χ_i w` when `Σ χ_i² = 1` near the point. -/
theorem sum_gradInner_mul {ι : Type*} [Fintype ι] {χ : ι → M → ℝ}
    (hχ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i)) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) {x : M}
    (h1 : (fun z => ∑ i, χ i z ^ 2) =ᶠ[𝓝 x] fun _ => 1) :
    ∑ i, gradInner g (fun z => χ i z * w z) (fun z => χ i z * w z) x =
      gradInner g w w x + w x ^ 2 * ∑ i, gradInner g (χ i) (χ i) x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ c.symm) (chartPt x) := fun hf =>
    Coord.differentiableAt_of_contDiffOn c.open_target
      (contDiffOn_comp_symm (chart_mem_atlas _ x) hf) hy
  have h1' : ∀ᶠ z in 𝓝 (c.symm (chartPt x)), ∑ i, χ i z ^ 2 = 1 := by rwa [hl]
  have h := Coord.sum_gradInner_mul (g := chartG g x) (χ := fun i => χ i ∘ c.symm)
    (fun i => hd (hχ i)) (hd hw) ((c.symm.continuousAt hy).eventually h1')
  rw [show (w ∘ c.symm) (chartPt x) = w x by rw [Function.comp_apply, hl]] at h
  exact h

end Global

namespace Surgery

/-- The sum of `negMulLog` over a decomposition is at least that of the total. -/
theorem negMulLog_sum_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.negMulLog (a i) := by
  rcases (Finset.sum_nonneg ha).eq_or_lt with h | h
  · rw [← h, Real.negMulLog_zero]
    exact Finset.sum_nonneg fun i hi => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg ha).1 h.symm i hi, Real.negMulLog_zero]
  · rw [Real.negMulLog, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
    rcases (ha i hi).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log h0 (Finset.single_le_sum ha hi)) (ha i hi)

/-- At most `P` nonzero cutoffs give `Σ negMulLog χ² ≤ P`. -/
theorem sum_negMulLog_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {P : ℕ}
    (hP : (Finset.univ.filter fun i => a i ≠ 0).card ≤ P) :
    ∑ i, Real.negMulLog (a i ^ 2) ≤ P := by
  have h : ∀ i, Real.negMulLog (a i ^ 2) ≤ if a i ≠ 0 then 1 else 0 := fun i => by
    split_ifs with hi
    · linarith [Real.negMulLog_le_one_sub_self (sq_nonneg (a i)), sq_nonneg (a i)]
    · simp [not_not.1 hi]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_boole]
  exact_mod_cast hP

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- One piece keeps `3/4` of `τ ∫ R w²`. -/
theorem le_entropySq_piece {τ τ₀ C b B : ℝ} (hτ₀ : 0 < τ₀) (hτp : 0 < τ) (hb : 0 < b) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w)
    (hR : ∀ x, w x ≠ 0 → b ≤ τ₀ * Global.scal g x ∧ τ₀ * Global.scal g x ≤ B)
    (hC : -C * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
        Global.entropySq g (min τ₀ τ) w) :
    3 / 4 * τ * (∫ x, Global.scal g x * w x ^ 2 ∂(Riemannian.volumeMeasure g))
      - (C + B + (n : ℝ) / 2 * |1 + Real.log (b / (2 * (n + 1)))|) *
          (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g))
      + Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
      Global.entropySq g τ w := by
  set μ := Riemannian.volumeMeasure g
  have hIw := Global.integrable_of_continuous g (f := fun x => w x ^ 2) (hw.continuous.pow 2)
  have hIR := Global.integrable_of_continuous g (f := fun x => Global.scal g x * w x ^ 2)
    ((Global.contMDiff_scal g).continuous.mul (hw.continuous.pow 2))
  have hIA := Global.integrable_of_continuous g (f := fun x => Global.gradInner g w w x)
    (Global.contMDiff_gradInner g hw hw).continuous
  set m := ∫ x, w x ^ 2 ∂μ
  set S := ∫ x, Global.scal g x * w x ^ 2 ∂μ
  have hm : 0 ≤ m := integral_nonneg fun x => sq_nonneg _
  have hA : 0 ≤ ∫ x, Global.gradInner g w w x ∂μ :=
    integral_nonneg (Global.gradInner_self_nonneg g w)
  have hsum : ∫ x, (4 * Global.gradInner g w w x + Global.scal g x * w x ^ 2) ∂μ =
      4 * (∫ x, Global.gradInner g w w x ∂μ) + S := by
    rw [integral_add (hIA.const_mul 4) hIR, integral_const_mul]
  have hS : b * m ≤ τ₀ * S ∧ τ₀ * S ≤ B * m := by
    refine ⟨?_, ?_⟩ <;> rw [← integral_const_mul, ← integral_const_mul]
    · refine integral_mono (hIw.const_mul _) (hIR.const_mul _) fun x => ?_
      rcases eq_or_ne (w x) 0 with h | h
      · simp [h]
      · have := mul_le_mul_of_nonneg_right (hR x h).1 (sq_nonneg (w x))
        linarith
    · refine integral_mono (hIR.const_mul _) (hIw.const_mul _) fun x => ?_
      rcases eq_or_ne (w x) 0 with h | h
      · simp [h]
      · have := mul_le_mul_of_nonneg_right (hR x h).2 (sq_nonneg (w x))
        linarith
  rcases lt_or_ge τ τ₀ with hlt | hτ
  · rw [min_eq_right hlt.le] at hC
    have h0 : 0 ≤ (n : ℝ) / 2 * |1 + Real.log (b / (2 * (n + 1)))| * m :=
      mul_nonneg (by positivity) hm
    have hS0 : 0 ≤ S := nonneg_of_mul_nonneg_right ((mul_nonneg hb.le hm).trans hS.1) hτ₀
    have := mul_le_mul_of_nonneg_right hlt.le hS0
    have := mul_nonneg hτp.le hS0
    linarith [hS.2]
  rw [min_eq_left hτ] at hC
  set θ := b / (2 * ((n : ℝ) + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  -- the logarithm is absorbed by a quarter of `τ R`
  have hlog : (n : ℝ) / 2 * Real.log (τ / τ₀) * m ≤
      τ * S / 4 + (n : ℝ) / 2 * |1 + Real.log θ| * m := by
    have hr : 0 < τ / τ₀ := div_pos hτp hτ₀
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hθ0 hr)
    rw [Real.log_mul hθ0.ne' hr.ne'] at h1
    have h2 : Real.log (τ / τ₀) ≤ θ * (τ / τ₀) + |1 + Real.log θ| := by
      linarith [neg_abs_le (1 + Real.log θ)]
    have h3 : (n : ℝ) / 2 * (θ * (τ / τ₀)) * m ≤ τ * S / 4 := by
      have h4 : τ / τ₀ * (b * m) ≤ τ * S := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hτ₀]
        calc τ * (b * m) ≤ τ * (τ₀ * S) := mul_le_mul_of_nonneg_left hS.1 hτp.le
          _ = τ * S * τ₀ := by ring
      have h5 : (n : ℝ) / 2 * θ ≤ b / 4 := by
        rw [hθ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hb.le]
      calc (n : ℝ) / 2 * (θ * (τ / τ₀)) * m = (n : ℝ) / 2 * θ * ((τ / τ₀) * m) := by ring
        _ ≤ b / 4 * ((τ / τ₀) * m) :=
            mul_le_mul_of_nonneg_right h5 (mul_nonneg hr.le hm)
        _ = τ / τ₀ * (b * m) / 4 := by ring
        _ ≤ _ := by linarith
    calc (n : ℝ) / 2 * Real.log (τ / τ₀) * m
        ≤ (n : ℝ) / 2 * (θ * (τ / τ₀) + |1 + Real.log θ|) * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hm
      _ ≤ _ := by linarith
  rw [Global.entropySq_eq g τ₀ hw, hsum, Real.log_mul (by positivity) hτ₀.ne'] at hC
  rw [Global.entropySq_eq g τ hw, hsum, Real.log_mul (by positivity) hτp.ne']
  rw [Real.log_div hτp.ne' hτ₀.ne'] at hlog
  have hA' := mul_le_mul_of_nonneg_right hτ hA
  linarith [hS.2]

/-- **The gain from large scalar curvature.** The constant depends only on `n` and the bounds. -/
theorem le_entropySq_of_pieces {ι : Type*} [Fintype ι] {τ K C b B A : ℝ} {P : ℕ} (hb : 0 < b)
    (hτ : 0 < τ) (hA : 1 ≤ A) {v : M → ℝ} {χ : ι → M → ℝ} {σ : ι → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hχ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i))
    (h1 : ∀ x ∈ tsupport v, (fun z => ∑ i, χ i z ^ 2) =ᶠ[𝓝 x] fun _ => 1)
    (hmult : ∀ x ∈ tsupport v, (Finset.univ.filter fun i => χ i x ≠ 0).card ≤ P)
    (hgrad : ∀ x ∈ tsupport v, 16 * ∑ i, Global.gradInner g (χ i) (χ i) x ≤ A * Global.scal g x)
    (hσ : ∀ i, 0 < σ i)
    (hR : ∀ i x, χ i x * v x ≠ 0 → b ≤ σ i * Global.scal g x ∧ σ i * Global.scal g x ≤ B)
    (hC : ∀ i, -C * (∫ x, (χ i x * v x) ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, (χ i x * v x) ^ 2 ∂(Riemannian.volumeMeasure g)) ≤
        Global.entropySq g (min (σ i) (τ / A)) fun x => χ i x * v x)
    (hK : ∀ x, v x ≠ 0 → K ≤ Global.scal g x) :
    (τ * K / 2 -
        (C + B + (n : ℝ) / 2 * |1 + Real.log (b / (2 * (n + 1)))| + P + (n : ℝ) / 2 * Real.log A)) *
        (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
      Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v := by
  set μ := Riemannian.volumeMeasure g
  have hw : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => χ i x * v x := fun i => (hχ i).smul hv
  have hA0 : 0 < A := one_pos.trans_le hA
  set t := τ / A with ht_def
  have ht : 0 < t := div_pos hτ hA0
  have hi := fun i => le_entropySq_piece g (hσ i) ht hb (hw i) (hR i) (hC i)
  have hIw : ∀ i, Integrable (fun x => (χ i x * v x) ^ 2) μ := fun i =>
    Global.integrable_of_continuous g ((hw i).continuous.pow 2)
  have hscal := (Global.contMDiff_scal g).continuous
  have hIS : ∀ i, Integrable (fun x => Global.scal g x * (χ i x * v x) ^ 2) μ := fun i =>
    Global.integrable_of_continuous g (hscal.mul ((hw i).continuous.pow 2))
  have hsq : ∀ x, ∑ i, (χ i x * v x) ^ 2 = v x ^ 2 := fun x => by
    by_cases hx : x ∈ tsupport v
    · simp only [mul_pow, ← Finset.sum_mul]
      rw [show ∑ i, χ i x ^ 2 = 1 from (h1 x hx).self_of_nhds, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hm : ∑ i, ∫ x, (χ i x * v x) ^ 2 ∂μ = ∫ x, v x ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hIw i]
    simp only [hsq]
  have hS : ∑ i, ∫ x, Global.scal g x * (χ i x * v x) ^ 2 ∂μ =
      ∫ x, Global.scal g x * v x ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun i _ => hIS i]
    simp only [← Finset.mul_sum, hsq]
  -- the localisation
  have hloc : ∑ i, Global.entropySq g t (fun x => χ i x * v x) ≤ Global.entropySq g t v +
      (τ / 4 * (∫ x, Global.scal g x * v x ^ 2 ∂μ) + P * ∫ x, v x ^ 2 ∂μ) := by
    have hI1 := Global.integrable_of_continuous g (f := fun x => Global.scal g x * v x ^ 2)
      (hscal.mul (hv.continuous.pow 2))
    have hI2 := Global.integrable_of_continuous g (f := fun x => v x ^ 2) (hv.continuous.pow 2)
    have hI3 : Integrable (fun x => τ / 4 * (Global.scal g x * v x ^ 2) + P * v x ^ 2) μ :=
      (hI1.const_mul _).add (hI2.const_mul _)
    simp only [Global.entropySq]
    rw [← integral_finsetSum _ fun i _ => Global.integrable_entropySqDensity g t (hw i),
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hI1.const_mul _) (hI2.const_mul _),
      ← integral_add (Global.integrable_entropySqDensity g t hv) hI3]
    refine integral_mono (integrable_finsetSum _ fun i _ =>
      Global.integrable_entropySqDensity g t (hw i))
      ((Global.integrable_entropySqDensity g t hv).add hI3)
      fun x => ?_
    by_cases hx : x ∈ tsupport v
    · have h2 : ∑ i, χ i x ^ 2 = 1 := (h1 x hx).self_of_nhds
      have hg := Global.sum_gradInner_mul g hχ hv (h1 x hx)
      have hN : ∑ i, Real.negMulLog ((χ i x * v x) ^ 2) =
          v x ^ 2 * (∑ i, Real.negMulLog (χ i x ^ 2)) + Real.negMulLog (v x ^ 2) := by
        simp only [mul_pow, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, h2, one_mul]
      simp only [Global.entropySqDensity, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hN, hg, hsq]
      have e1 := mul_le_mul_of_nonneg_left (hgrad x hx) (mul_nonneg ht.le (sq_nonneg (v x)))
      have e3 : t * v x ^ 2 * (A * Global.scal g x) = τ * (Global.scal g x * v x ^ 2) := by
        rw [ht_def]
        field_simp
      have e2 := mul_le_mul_of_nonneg_left (sum_negMulLog_le (hmult x hx)) (sq_nonneg (v x))
      linarith
    · have h0 : v =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      have h0' : ∀ i, (fun z => χ i z * v z) =ᶠ[𝓝 x] fun _ => 0 := fun i =>
        h0.mono fun z hz => by simp [hz]
      simp [Global.entropySqDensity, h0.self_of_nhds, gradInner_eq_zero_of_eventuallyEq g h0,
        fun i => gradInner_eq_zero_of_eventuallyEq g (h0' i)]
  have hall := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm, hS]
    at hall
  simp only [show Riemannian.volumeMeasure g = μ from rfl] at hall ⊢
  have hent := negMulLog_sum_le Finset.univ
    fun i (_ : i ∈ Finset.univ) => integral_nonneg (μ := μ) fun x => sq_nonneg (χ i x * v x)
  rw [hm] at hent
  have hKS : K * (∫ x, v x ^ 2 ∂μ) ≤ ∫ x, Global.scal g x * v x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (Global.integrable_of_continuous g
        (continuous_const.mul (hv.continuous.pow 2)))
      (Global.integrable_of_continuous g (hscal.mul (hv.continuous.pow 2))) fun x => ?_
    rcases eq_or_ne (v x) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hK x h) (sq_nonneg _)
  have hS0 : 0 ≤ ∫ x, Global.scal g x * v x ^ 2 ∂μ := integral_nonneg fun x => by
    rcases eq_or_ne (v x) 0 with h | h
    · simp [h]
    · refine mul_nonneg (nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => Global.gradInner_self_nonneg g (χ i) x)).trans
          (hgrad x (subset_tsupport v h))) hA0) (sq_nonneg _)
  have hA' : 0 ≤ ∫ x, Global.gradInner g v v x ∂μ :=
    integral_nonneg (Global.gradInner_self_nonneg g v)
  have hsum : ∫ x, (4 * Global.gradInner g v v x + Global.scal g x * v x ^ 2) ∂μ =
      4 * (∫ x, Global.gradInner g v v x ∂μ) + ∫ x, Global.scal g x * v x ^ 2 ∂μ := by
    rw [integral_add ((Global.integrable_of_continuous g
      (f := fun x => Global.gradInner g v v x) (Global.contMDiff_gradInner g hv hv).continuous).const_mul 4)
      (Global.integrable_of_continuous g (f := fun x => Global.scal g x * v x ^ 2)
        (hscal.mul (hv.continuous.pow 2))), integral_const_mul]
  have htle : t ≤ τ := div_le_self hτ.le hA
  have hlog : Real.log (4 * Real.pi * τ) = Real.log (4 * Real.pi * t) + Real.log A := by
    rw [← Real.log_mul (by positivity) hA0.ne', ht_def]
    congr 1
    field_simp
  have e4 := Global.entropySq_eq g t hv
  have e5 := Global.entropySq_eq g τ hv
  rw [hsum] at e4 e5
  rw [hlog] at e5
  simp only [show Riemannian.volumeMeasure g = μ from rfl] at e4 e5
  have h4 := mul_le_mul_of_nonneg_right htle hA'
  have h5 := mul_le_mul_of_nonneg_right htle hS0
  have := mul_le_mul_of_nonneg_left hKS hτ.le
  linarith

end Surgery

end Riemannian
