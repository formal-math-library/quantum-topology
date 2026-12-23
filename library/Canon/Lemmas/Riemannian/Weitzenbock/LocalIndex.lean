/-
The local index formula for an operator read in finitely many charts of Dirac frame data.
-/
import Canon.Lemmas.Analysis.HeatTrace.Atlas
import Canon.Lemmas.Riemannian.Weitzenbock.ChartKernels

/-!
# The local index formula

A regular graded operator read in finitely many charts of smooth Dirac frame data in dimension
four, with weights by which the squared norm of a section is the sum of integrals over compact
sets of the charts, has kernels of finite dimension, and the difference of their dimensions is the
weighted integral of the density made from the twisting curvature and the curvature of the frame.
-/

open Finset Set MeasureTheory Filter CliffordFour
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Riemannian

namespace Weitzenbock

/-- Charts `F j` in which `T` is read, with compact sets `K j` and weights `χ j` by which squared
norms are sums of integrals. -/
structure IsReadingAtlas {J E W S : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] (T : Module.End ℝ S) (read : J → S →ₗ[ℝ] E → W)
    (F : J → DiracFrame (Fin 4) E W) (γ : Fin 4 → W →L[ℝ] W) (m χ : J → E → ℝ)
    (K : J → Set E) (μ : Measure E) : Prop where
  /-- The operator is read in each chart. -/
  chart : ∀ j, IsSmoothReading T (read j) (F j) γ (m j) μ
  /-- The sets are compact. -/
  isCompact : ∀ j, IsCompact (K j)
  /-- They lie in the charts. -/
  subset : ∀ j, K j ⊆ (F j).domain
  /-- The weights are continuous on them. -/
  continuousOn_weight : ∀ j, ContinuousOn (χ j) (K j)
  /-- The weights are not negative. -/
  weight_nonneg : ∀ j, ∀ y ∈ K j, 0 ≤ χ j y
  /-- The squared norm of a section is the sum of the weighted integrals of its readings. -/
  norm_sq : ∀ s, ‖s‖ ^ 2 = ∑ j, ∫ y in K j, χ j y * m j y * ‖read j s y‖ ^ 2 ∂μ

variable {J E S P M : Type*} {W : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {T : Module.End ℝ S} {read : J → S →ₗ[ℝ] E → W} {F : J → DiracFrame (Fin 4) E W}
  {γ : Fin 4 → W →L[ℝ] W} {m χ : J → E → ℝ} {K : J → Set E} {μ : Measure E}
  [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P}
  {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S}

namespace IsReadingAtlas

variable (h : IsReadingAtlas T read F γ m χ K μ)
include h

omit [FiniteDimensional ℝ E] [BorelSpace E] [FiniteDimensional ℝ W] [μ.IsAddRightInvariant]
  [IsFiniteMeasureOnCompacts μ] in
/-- The reading of a section is continuous on the compact set of its chart. -/
theorem continuousOn_read (j : J) (s : S) : ContinuousOn (read j s) (K j) :=
  ((h.chart j).continuousOn_read s).mono (h.subset j)

omit [FiniteDimensional ℝ E] [μ.IsAddRightInvariant] in
/-- The coordinates of the delta functions along a unit element of a half have squared integral
one. -/
theorem sum_integral_deltaCoord (hgr : HeatTrace.IsGradedOperator D D' T iP iM) {a : P}
    (ha : ‖a‖ = 1) :
    ∑ j, ∫ y in K j, χ j y * m j y * ∑ k, ‖deltaCoord (read j) iP a y k‖ ^ 2 ∂μ = 1 := by
  have hint : ∀ j s, IntegrableOn (fun y => χ j y * m j y * ‖read j s y‖ ^ 2) (K j) μ := fun j s =>
    (((h.continuousOn_weight j).mul (((h.chart j).continuousOn_density).mono (h.subset j))).mul
      ((h.continuousOn_read j s).norm.pow 2)).integrableOn_compact (h.isCompact j)
  calc ∑ j, ∫ y in K j, χ j y * m j y * ∑ k, ‖deltaCoord (read j) iP a y k‖ ^ 2 ∂μ
      = ∑ j, ∫ y in K j, 2⁻¹ * (χ j y * m j y * ‖read j (iP a) y‖ ^ 2
          + χ j y * m j y * ‖read j (iP (Complex.I • a)) y‖ ^ 2) ∂μ := by
        refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [sum_norm_deltaCoord_sq]
        ring
    _ = 2⁻¹ * (‖iP a‖ ^ 2 + ‖iP (Complex.I • a)‖ ^ 2) := by
        simp only [integral_const_mul, fun j => integral_add (hint j (iP a))
          (hint j (iP (Complex.I • a))), ← Finset.mul_sum, Finset.sum_add_distrib, h.norm_sq]
    _ = 1 := by
        rw [hgr.norm_plus, hgr.norm_plus, norm_smul, ha, Complex.norm_I]
        norm_num

/-- **The local index formula.**  The kernels are finite dimensional and the difference of their
dimensions is the weighted integral of the density. -/
theorem finrank_ker_sub_eq_sum_integral [Nontrivial W] (hdim : Module.finrank ℝ E = 4)
    (hcl : IsClifford γ) (hskew : ∀ a u v, ⟪γ a u, v⟫_ℝ = -⟪u, γ a v⟫_ℝ)
    (hgr : HeatTrace.IsGradedOperator D D' T iP iM) (hT : SpectralFlow.RegularOperator T)
    {ε : W →L[ℝ] W} (hε : ∀ a, ε * γ a = -(γ a * ε))
    (hεc : ∀ X, (∀ a, Commute X (γ a)) → Commute ε X)
    (hεP : ∀ j a, ∀ y ∈ (F j).domain, ε (read j (iP a) y) = read j (iP a) y)
    (hεM : ∀ j b, ∀ y ∈ (F j).domain, ε (read j (iM b) y) = -read j (iM b) y) :
    Module.Finite ℂ (LinearMap.ker D) ∧ Module.Finite ℂ (LinearMap.ker D') ∧
      (Module.finrank ℂ (LinearMap.ker D) : ℝ) - Module.finrank ℂ (LinearMap.ker D') =
        ∑ j, ∫ y in K j, χ j y * m j y * frameDensity ε γ (F j) y ∂μ := by
  obtain ⟨κ, φ, eig, hφ, hφe, heig, hpar⟩ := hgr.exists_eigenbasis hT
  obtain ⟨κ', ψ, eig', hψ, hψe, heig', hpar'⟩ := hgr.swap.exists_eigenbasis hT
  choose u r u' r' A B hA hu hB hlim using fun j => (h.chart j).exists_kernelPair hdim hcl hskew hgr
    hε hεc (hεP j) (hεM j) (h.isCompact j) (h.subset j) hφ hφe heig hψ hψe heig'
  let : MeasurableSpace J := ⊤
  have : MeasurableSingletonClass J := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set A' := ∑ j, A j
  have hA' : ∀ j, A j ≤ A' := fun j => Finset.single_le_sum (fun i _ => hA i) (mem_univ j)
  have hA0 : 0 ≤ A' := Finset.sum_nonneg fun j _ => hA j
  have hsq : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero)).mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine HeatTrace.finrank_ker_sub_eq_sum_integral (n := Fin (Module.finrank ℝ W))
    (n' := Fin (Module.finrank ℝ W)) h.isCompact (w := fun j y => χ j y * m j y)
    (fun j => (h.continuousOn_weight j).mul (((h.chart j).continuousOn_density).mono (h.subset j)))
    (fun j y hy => mul_nonneg (h.weight_nonneg j y hy)
      ((h.chart j).density_pos y (h.subset j hy)).le)
    hgr.adjoint hφ hφe hpar heig hψ hψe hpar' heig'
    (c := fun i j y k => deltaCoord (read j) iP (φ i) y k)
    (fun i j k => ?_) (fun i => h.sum_integral_deltaCoord hgr (hφ.1 i))
    (c' := fun i j y k => deltaCoord (read j) iM (ψ i) y k)
    (fun i j k => ?_) (fun i => ?_) (u := u) (r := r) (u' := u') (r' := r') one_pos
    (M := fun t => A' * (Real.sqrt t ^ 4)⁻¹) (R := fun t => A' * Real.sqrt t ^ 3)
    (fun j y hy k t ht => ((hu j y hy k t ht).1 A' (hA' j)).1)
    (fun j y hy k t ht => ((hu j y hy k t ht).1 A' (hA' j)).2)
    (fun j y hy k t ht => (hu j y hy k t ht).2.1.trans
      (mul_le_mul_of_nonneg_right (hA' j) (by positivity)))
    (fun j y hy k t ht => (hu j y hy k t ht).2.2.trans
      (mul_le_mul_of_nonneg_right (hA' j) (by positivity)))
    (fun t _ => by positivity) (fun t _ => by positivity) ?_ ?_
    (δ := fun j y => frameDensity ε γ (F j) y) (B := ∑ j, |B j|)
    (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun t ht j y hy =>
      ((hB j y hy t ht).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (mem_univ j)))
    hlim
  · simp only [deltaCoord]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((h.continuousOn_read j _).inner continuousOn_const)).add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((h.continuousOn_read j _).inner continuousOn_const)))
  · simp only [deltaCoord]
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((h.continuousOn_read j _).inner continuousOn_const)).add (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((h.continuousOn_read j _).inner continuousOn_const)))
  · exact h.sum_integral_deltaCoord hgr.swap (hψ.1 i)
  · refine ((hsq.const_mul (A' * A')).congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h0 := (Real.sqrt_pos.2 ht).ne'
    field_simp
    rw [Real.sq_sqrt ht.le]
  · simpa using hid.mul ((hsq.pow 3).const_mul A')

end IsReadingAtlas

end Weitzenbock

end Riemannian
