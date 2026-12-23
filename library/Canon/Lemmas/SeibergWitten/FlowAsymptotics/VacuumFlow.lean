/-
The spectral flow against the functional, for pairs that are near a vacuum off a small set.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Flow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Pieces
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.VacuumGauge

/-!
# The flow against the functional

The spinor of a solution with a large perturbation has a length near `√r` and is nearly parallel,
off a set whose volume is bounded by the energy.  So the spectral flow from the pair zero to it is
the functional of its one-form, up to an error that is small against the energy.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_boundedFlow_sub_le_integral`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Matrix
open Set Manifold MeasureTheory Module MonopoleFloer
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot SpectralFlow
  SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- Integrals of functions bounded by a density. -/
private theorem integral_le_of_forall_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f P : X → ℝ} {C r : ℝ} (hf : Integrable f μ) (hP : ∀ x, 0 ≤ P x)
    (h : ∀ x, P x ≤ C * (r * f x + 1)) : ∫ x, P x ∂μ ≤ C * (r * ∫ x, f x ∂μ + μ.real univ) := by
  refine (integral_mono_of_nonneg (ae_of_all _ hP) (((hf.const_mul r).add
    (integrable_const 1)).const_mul C) (ae_of_all _ h)).trans_eq ?_
  rw [integral_const_mul]
  refine congrArg (C * ·) ((integral_add (hf.const_mul r) (integrable_const 1)).trans ?_)
  rw [integral_const_mul, integral_const, smul_eq_mul, mul_one]

/-- The constants of two bounds, one after the other. -/
private theorem le_mul_of_le_mul {A B C D F V W ρ : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hV : 0 ≤ V) (hVW : V ≤ W) (h : A ≤ C * (F + V)) (hB : B ≤ D * (ρ * (1 + A))) :
    B ≤ |D| * (1 + |C| * (1 + W)) * (ρ * (F + 1)) := by
  have h1 : A ≤ |C| * ((1 + W) * (F + 1)) := h.trans
    (mul_le_mul (le_abs_self C) (by nlinarith) (add_nonneg hF hV) (abs_nonneg C))
  calc B ≤ |D| * (ρ * (1 + A)) := hB.trans (mul_le_mul_of_nonneg_right (le_abs_self D)
        (mul_nonneg hρ (by linarith)))
    _ ≤ |D| * (ρ * ((1 + |C| * (1 + W)) * (F + 1))) := by
      gcongr
      linarith
    _ = _ := by ring

/-- **The flow against the functional** for pairs near a vacuum off few small cells. -/
theorem exists_abs_boundedFlow_sub_le_integral {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C r₀ : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ r ≥ r₀, ∀ q (ht : IsTame e'.isFrame u q) x (hx : IsSmoothField x) f,
        IsVacuumDensity e'.isFrame u K r x f →
        (∀ v, ‖perturbationOperator (he := e'.isFrame) ht.smooth hx v‖ ≤ K * ‖v‖) →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z (sliceOperator (he := e'.isFrame) (hu ▸ hn) ht.smooth hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T -
            chernSimonsDirac e'.isFrame u (x.1, 0)| ≤
              C * (√r * (r * ∫ y, f y ∂frameVolume e'.toFun + 1)) := by
  have hN1 (e' : InstantonFloer.Closed.OrientedFrame o) (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu0 : ∀ x, u x ≠ 0) (hu : direction e'.isFrame u = n) (y : M) :
      imQ (n y) * imQ (n y) = -1 := imQ_mul_self_of_dotProduct_self (by
    rw [← hu, dotProduct, Fin.sum_univ_three]
    simpa only [← sq] using direction_sq_add_sq_add_sq e'.isFrame u (hu0 y))
  by_cases hn1 : ∀ y, imQ (n y) * imQ (n y) = -1
  swap
  · exact ⟨0, 0, fun e' _ u _ hu0 hu => (hn1 (hN1 e' u hu0 hu)).elim⟩
  obtain ⟨C₁, h1⟩ := exists_mem_gaugeGroup_of_isVacuumDensity e.isFrame hn hn1 K
  set L := max K 1
  have hL : 1 ≤ L := le_max_right K 1
  have hKL : K ≤ L := le_max_left K 1
  set K' := max C₁ (L * (1 + L))
  have hLK : 1 + L ≤ K' := (le_mul_of_one_le_left (by linarith) hL).trans (le_max_right _ _)
  have hKK : K ≤ K' := hKL.trans (by linarith)
  obtain ⟨C₂, h2⟩ := exists_abs_boundedFlow_sub_le_of_mem_gaugeGroup e hn K'
  have := isFiniteMeasure_frameVolume e.isFrame
  set ν := ENNReal.ofReal ((Fintype.card (Fin 3)).factorial • K ^ Fintype.card (Fin 3)) •
    frameVolume e.toFun
  have : IsFiniteMeasure ν := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨|C₂| * (1 + |C₁| * (1 + ν.real univ)), max 1 (C₂ ^ 2),
    fun e' hc u hus hu0 hu h0 r hr q ht x hx f hf hq Z₀ Z hZ₀ hZ T hT hTZ => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hρ : C₂ ≤ √r := (le_abs_self _).trans (Real.abs_le_sqrt ((le_max_right _ _).trans hr))
  have hf0 (y : M) : 0 ≤ r * f y := mul_nonneg hr0.le (hf.nonneg y)
  have hf1 (y : M) : r * f y ≤ r * L := mul_le_mul_of_nonneg_left ((hf.le y).trans hKL) hr0.le
  obtain ⟨h, hh, h3, h4⟩ := h1 e'.toFun e'.isFrame hc u hu r hr1 x hx f hf
  have h5 := h2 e' ⟨fun y i j => (hc.matrix_le y i j).trans hKK,
    fun y i j => (hc.matrix_symm_le y i j).trans hKK,
    fun y i j k => (hc.structureFunction_le y i j k).trans hKK⟩ u hus hu0 hu h0 (√r) hρ q ht x hx
    (fun k y => ?_) (fun y => ?_) (fun v => (hq v).trans (by gcongr)) h hh
    (fun k y => (h3 k y).trans (by gcongr; exact le_max_left _ _)) Z₀ Z hZ₀ hZ T hT (hTZ.trans hKK)
  · have h6 := isFiniteMeasure_frameVolume e'.isFrame
    have hfi : Integrable f (frameVolume e'.toFun) :=
      integrable_frameVolume e'.isFrame hf.contMDiff.continuous
    have hV : (frameVolume e'.toFun).real univ ≤ ν.real univ :=
      ENNReal.toReal_mono (measure_ne_top ν univ)
        (frameVolume_le_smul e'.isFrame e.isFrame hc.matrix_symm_le univ)
    have h7 : ∀ y, 0 ≤ ∑ k, (|frameCurl e'.isFrame (fun k y => x.1 y k) k y| +
        ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ^ 2) +
          ‖x.2 y * imQ (n y) - √r • h y‖ ^ 2 := fun y => add_nonneg (Finset.sum_nonneg fun k _ =>
      add_nonneg (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    exact le_mul_of_le_mul (Real.sqrt_nonneg r) (integral_nonneg h7)
      (mul_nonneg hr0.le (integral_nonneg hf.nonneg)) measureReal_nonneg hV
      (integral_le_of_forall_le hfi h7 h4) h5
  · refine (hf.abs_frameCurl_le k y).trans ?_
    rw [Real.sq_sqrt hr0.le]
    refine (mul_le_mul hKL (by linarith [hf1 y] : r * f y + 1 ≤ (1 + L) * r)
      (by linarith [hf0 y]) (by linarith)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (Real.sqrt_nonneg r))
    rw [mul_pow, Real.sq_sqrt hr0.le]
    have h6 := abs_le.1 (hf.abs_sub_norm_sq_le y)
    have h7 : (1 + L) * r ≤ K' ^ 2 * r := mul_le_mul_of_nonneg_right
      (hLK.trans (le_self_pow₀ (by linarith) two_ne_zero)) hr0.le
    linarith [hf1 y]

end SeibergWitten.FlowAsymptotics
