/-
Norms over parts of charts with bounded geometry.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Charts
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Operators
import Canon.Lemmas.TopologicalTheories.Excision.CovariantNorm.Volume

/-!
# Parts of charts with bounded geometry

Over a part of a chart on which the metric and the connection are bounded with all derivatives the
norm of `L²_k` with partial derivatives, in the frame of the chart, is comparable with the integrals
of the lengths of the covariant derivatives over the bifold.

## Main definition

* `FarTopology.Excision.CovariantNorm.IsTame`: parts of charts with bounded geometry.

## Main results

* `FarTopology.Excision.CovariantNorm.IsTame.exists_lintegral_le`
* `FarTopology.Excision.CovariantNorm.IsTame.exists_normSq_le_lintegral`
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb
open InstantonFloer (christoffel tensorLengthSq iterCovDeriv)

noncomputable section

namespace FarTopology.Excision.CovariantNorm

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S} {P : BifoldBundle A} {g : BifoldMetric A} {B : FrameOneForm A}
  {i : A.Index} {D : Set (Coord 4)} {p : ℕ}

/-- The coefficients of the covariant derivative in a chart. -/
def coefficients (g : BifoldMetric A) (B : FrameOneForm A) (i : A.Index) (z : Coord 4) :
    (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) :=
  (chartForm B i z.ofLp, fun μ ν ρ => christoffel (chartGram g i) z.ofLp μ ν ρ)

/-- The metric and the connection are bounded with all derivatives over the part `D` of the
chart `i`, and the metric does not degenerate. -/
structure IsTame (g : BifoldMetric A) (B : FrameOneForm A) (i : A.Index) (D : Set (Coord 4)) :
    Prop where
  measurableSet : MeasurableSet D
  subset : D ⊆ A.domain i
  exists_bound (j : ℕ) : ∃ c : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (coefficients g B i) z‖ ≤ c
  exists_isCompact : ∃ K ⊆ A.domain i, IsCompact K ∧ ∀ z ∈ D, ∃ y ∈ K, g.gram i z = g.gram i y

/-- The norm of order zero is the square mean. -/
theorem normSq_zero_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Set (Coord 4))
    (v : Coord 4 → F) : normSq 0 0 D v = ∫⁻ z in D, ‖v z‖ₑ ^ 2 := by
  simp only [SobolevLimits.normSq_zero, zero_add, Finset.range_one, Finset.sum_singleton,
    ← ofReal_norm, norm_iteratedFDeriv_zero]

/-- The square of the norm of a tensor is at most the sum of the squares of its components. -/
theorem sq_norm_le_sum_sq {q : ℕ} (v : Tensor q) : ‖v‖ ^ 2 ≤ ∑ idx, ∑ s, v idx s ^ 2 := by
  have h0 : 0 ≤ ∑ idx, ∑ s, v idx s ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ‖v‖ ≤ √(∑ idx, ∑ s, v idx s ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun idx =>
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => Real.abs_le_sqrt
        ((Finset.single_le_sum (f := fun s => v idx s ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ s)).trans (Finset.single_le_sum (f := fun idx => ∑ s, v idx s ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ idx)))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (Real.sq_sqrt h0)

/-- The sum of the squares of the components of a tensor. -/
theorem sum_sq_le_sq_norm {q : ℕ} (v : Tensor q) :
    ∑ idx, ∑ s, v idx s ^ 2 ≤ 4 ^ q * 3 * ‖v‖ ^ 2 := by
  have h (idx : Fin q → Fin 4) (s : Fin 3) : v idx s ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((norm_le_pi_norm (v idx) s).trans (norm_le_pi_norm v idx)) 2
  refine (Finset.sum_le_sum fun idx _ => Finset.sum_le_sum fun s _ => h idx s).trans_eq ?_
  simp
  ring

/-- The length of tensors is bounded by their norm over a tame part of a chart. -/
theorem IsTame.exists_length_le (h : IsTame g B i D) (q : ℕ) : ∃ C : NNReal, ∀ z ∈ D,
    ∀ v : Tensor q,
      chartDensity g i z * ENNReal.ofReal (tensorLengthSq (g.gram i z) v) ≤ C * ‖v‖ₑ ^ 2 := by
  obtain ⟨K, hK, hKc, hKD⟩ := h.exists_isCompact
  have hK' : IsCompact (WithLp.ofLp '' K : Set InstantonFloer.Coord) :=
    hKc.image (PiLp.continuous_ofLp 2 _)
  obtain ⟨C, hC0, hC⟩ := InstantonFloer.exists_tensorLengthSq_le_sum_sq (q := q)
    (contDiffOn_chartGram g i) (fun x hx => g.posDef_gram i _ hx) hK' (by
      rintro _ ⟨y, hy, rfl⟩
      exact hK hy)
  obtain ⟨c, hc⟩ := hKc.exists_bound_of_continuousOn (f := fun z => √(g.gram i z).det)
    (Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
        (g.contDiffOn_gram i μ ν).continuousOn.mono hK)))
  refine ⟨(c * (C * (4 ^ q * 3))).toNNReal, fun z hz v => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hKD z hz
  have h1 := (hC _ ⟨y, hy, rfl⟩ v).trans (mul_le_mul_of_nonneg_left (sum_sq_le_sq_norm v) hC0)
  have h2 := (Real.norm_of_nonneg (Real.sqrt_nonneg _)).ge.trans (hc y hy)
  have hc0 : 0 ≤ c := (Real.sqrt_nonneg _).trans h2
  rw [chartDensity, hzy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul h2 h1
    (InstantonFloer.tensorLengthSq_nonneg (g.posDef_gram i y (hK hy)) v) hc0).trans_eq (by ring))

/-- The norm of tensors is bounded by their length over a tame part of a chart. -/
theorem IsTame.exists_le_length (h : IsTame g B i D) (q : ℕ) : ∃ C : NNReal, ∀ z ∈ D,
    ∀ v : Tensor q,
      ‖v‖ₑ ^ 2 ≤ C * (chartDensity g i z * ENNReal.ofReal (tensorLengthSq (g.gram i z) v)) := by
  obtain ⟨K, hK, hKc, hKD⟩ := h.exists_isCompact
  have hK' : IsCompact (WithLp.ofLp '' K : Set InstantonFloer.Coord) :=
    hKc.image (PiLp.continuous_ofLp 2 _)
  obtain ⟨C, hC0, hC⟩ := InstantonFloer.exists_sum_sq_le_tensorLengthSq (q := q)
    (contDiffOn_chartGram g i) (fun x hx => g.posDef_gram i _ hx) hK' (by
      rintro _ ⟨y, hy, rfl⟩
      exact hK hy)
  have hd {y : Coord 4} (hy : y ∈ K) : 0 < √(g.gram i y).det :=
    Real.sqrt_pos.2 (g.posDef_gram i y (hK hy)).det_pos
  obtain ⟨c, hc⟩ := hKc.exists_bound_of_continuousOn (f := fun z => (√(g.gram i z).det)⁻¹)
    ((Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
        (g.contDiffOn_gram i μ ν).continuousOn.mono hK))).inv₀ fun y hy => (hd hy).ne')
  refine ⟨(C * c).toNNReal, fun z hz v => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hKD z hz
  have h1 := (sq_norm_le_sum_sq v).trans (hC _ ⟨y, hy, rfl⟩ v)
  have h2 := (le_abs_self _).trans (hc y hy)
  have hc0 : 0 ≤ c := (inv_nonneg.2 (Real.sqrt_nonneg _)).trans h2
  have h3 : 1 ≤ c * √(g.gram i y).det := (inv_le_iff_one_le_mul₀ (hd hy)).1 h2
  have h4 := InstantonFloer.tensorLengthSq_nonneg (g.posDef_gram i y (hK hy)) v
  rw [chartDensity, hzy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
  calc C * tensorLengthSq (g.gram i y) v ≤
        C * tensorLengthSq (g.gram i y) v * (c * √(g.gram i y).det) :=
        le_mul_of_one_le_right (mul_nonneg hC0 h4) h3
    _ = _ := by ring

section Norms

variable (h : IsTame g B i D) (hB : P.IsConnection B)
include h hB

/-- **The norms with partial derivatives** over a tame part of a chart are bounded by those with
covariant derivatives. -/
theorem IsTame.exists_normSq_le (p k : ℕ) : ∃ C : NNReal,
    ∀ a : A.Index → Coord 4 → (Fin p → Fin 4) → End3, IsTensor P a →
      normSq 0 k D (fun z => chartTensor a i z.ofLp) ≤ C * ∑ l ∈ Finset.range (k + 1),
        ∫⁻ z in D, chartDensity g i z * ENNReal.ofReal (chartEnergy g B l a i z) := by
  choose C hC using fun l : ℕ => h.exists_le_length (p + l)
  obtain ⟨c, hc⟩ := exists_normSq_le_sum (isOpen_chartDomain i) (contDiffOn_chartGram g i)
    (fun x hx => g.posDef_gram i _ hx) (contDiffOn_chartForm hB i) (C := D)
      (fun z hz => h.subset hz) h.measurableSet h.exists_bound p k 0
  refine ⟨c * ∑ l ∈ Finset.range (k + 1), C l, fun a ha => ?_⟩
  refine (hc _ (contDiffOn_chartTensor ha i)).trans ?_
  push_cast
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  refine (congrArg (fun l => normSq 0 0 D fun z : Coord 4 => iterCovDeriv (chartGram g i)
    (chartForm B i) (chartTensor a i) l z.ofLp) (zero_add l)).trans_le ?_
  rw [normSq_zero_zero,
    ← lintegral_const_mul' _ _ (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.coe_ne_top)]
  refine setLIntegral_mono' h.measurableSet fun z hz => (hC l z hz _).trans ?_
  exact mul_le_mul_left
    (Finset.single_le_sum (f := fun l => (C l : ℝ≥0∞)) (fun _ _ => zero_le) hl) _

/-- **The norms with covariant derivatives** over a tame part of a chart are bounded by those with
partial derivatives. -/
theorem IsTame.exists_le_normSq (p l : ℕ) : ∃ C : NNReal,
    ∀ a : A.Index → Coord 4 → (Fin p → Fin 4) → End3, IsTensor P a →
      ∫⁻ z in D, chartDensity g i z * ENNReal.ofReal (chartEnergy g B l a i z) ≤
        C * normSq 0 l D fun z => chartTensor a i z.ofLp := by
  obtain ⟨C, hC⟩ := h.exists_length_le (p + l)
  obtain ⟨c, hc⟩ := exists_normSq_iterCovDeriv_le (isOpen_chartDomain i) (contDiffOn_chartGram g i)
    (fun x hx => g.posDef_gram i _ hx) (contDiffOn_chartForm hB i) (C := D)
      (fun z hz => h.subset hz) h.measurableSet h.exists_bound p l 0
  refine ⟨C * c, fun a ha => ?_⟩
  refine (setLIntegral_mono' h.measurableSet fun z hz => hC z hz _).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), ← normSq_zero_zero, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right ((hc _ (contDiffOn_chartTensor ha i)).trans_eq (by rw [zero_add])) _

variable [IsManifold (𝓡 4) ∞ W] [LindelofSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
include ho hA

/-- The integral of the length over the image of a tame part of a chart. -/
theorem IsTame.exists_lintegral_le (p l : ℕ) : ∃ C : NNReal,
    ∀ a : A.Index → Coord 4 → (Fin p → Fin 4) → End3, IsTensor P a →
      ∫⁻ x in A.chart i '' D ∩ Sᶜ, covDerivLengthSq g B l a x ∂riemannianVolume g ≤
        C * normSq 0 l D fun z => chartTensor a i z.ofLp := by
  obtain ⟨C, hC⟩ := h.exists_le_normSq hB p l
  refine ⟨C, fun a ha => ?_⟩
  refine (lintegral_image_le g ho hA h.measurableSet h.subset
    (continuousOn_covDerivLengthSq g hB ha l)).trans (le_trans ?_ (hC a ha))
  rw [← lintegral_inter_isFree (A.axes i)]
  refine (setLIntegral_mono' (h.measurableSet.inter
    (GaugeAnalysis.isOpen_setOf_isFree _).measurableSet) fun z hz => ?_).trans
      (lintegral_mono_set inter_subset_left)
  rw [covDerivLengthSq_chart g hB ha l ⟨h.subset hz.1, hz.2⟩]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (div_le_self ?_ ?_)) _
  · exact InstantonFloer.tensorLengthSq_nonneg (g.posDef_gram i z (h.subset hz.1)) _
  · exact_mod_cast p.factorial_pos

/-- The norm over a tame part of a chart and the integrals of the lengths over the bifold. -/
theorem IsTame.exists_normSq_le_lintegral (p k : ℕ) : ∃ C : NNReal,
    ∀ a : A.Index → Coord 4 → (Fin p → Fin 4) → End3, IsTensor P a →
      normSq 0 k D (fun z => chartTensor a i z.ofLp) ≤ C * ∑ l ∈ Finset.range (k + 1),
        ∫⁻ x in Sᶜ, covDerivLengthSq g B l a x ∂riemannianVolume g := by
  obtain ⟨C, hC⟩ := h.exists_normSq_le hB p k
  refine ⟨C * (p.factorial * 2 ^ 4), fun a ha => (hC a ha).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := lintegral_le_mul g ho hA h.measurableSet h.subset
    (continuousOn_covDerivLengthSq g hB ha l)
  push_cast
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_inter_isFree (A.axes i)]
  refine (setLIntegral_mono' (h.measurableSet.inter
    (GaugeAnalysis.isOpen_setOf_isFree _).measurableSet) fun z hz => ?_).trans
      (lintegral_mono_set inter_subset_left)
  rw [covDerivLengthSq_chart g hB ha l ⟨h.subset hz.1, hz.2⟩, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact (congrArg ENNReal.ofReal (mul_div_cancel₀ _ (by positivity)).symm).le

end Norms

end FarTopology.Excision.CovariantNorm
