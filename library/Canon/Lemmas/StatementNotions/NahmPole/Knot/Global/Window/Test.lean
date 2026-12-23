/-
Systems on test fields over a window.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Bounds

/-!
# Systems on test fields

A system with smooth coefficients on an open set and its formal adjoint send test fields there to
continuous fields with support in that of the test field, so their weighted squares are
integrable.  The zero order term of the conjugated system is such a coefficient above `y = 0`.

## Main results

* `KapustinWitten.contDiffOn_shiftedZero`: the coefficient is smooth above `y = 0`.
* `KapustinWitten.firstOrder_continuous`, `KapustinWitten.firstOrderAdj_continuous`: the images.
* `KapustinWitten.integral_weight_sq_le`: comparison of weights on a compact set.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U : Set Coord} {a : Fin 4 → Coord → X →L[ℝ] X} {β : Coord → X →L[ℝ] X} {ψ : Coord → X}

/-- A field vanishing off a closed set and continuous at its points is continuous, with support
there. -/
theorem continuous_of_isClosed_of_zero_off {Y : Type*} [NormedAddCommGroup Y] {S : Set Coord}
    (hS : IsClosed S)
    {h : Coord → Y} (h0 : ∀ z ∉ S, h z = 0) (hc : ∀ z ∈ S, ContinuousAt h z) : Continuous h :=
  continuous_of_tsupport fun z hz =>
    hc z (closure_minimal (fun y hy => by_contra fun hn => Function.mem_support.1 hy (h0 y hn))
      hS hz)

/-- The image of a test field under a system with continuous coefficients is continuous. -/
theorem firstOrder_continuous (hU : IsOpen U) (ha : ∀ μ, ContinuousOn (a μ) U)
    (hβ : ContinuousOn β U) (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) :
    Continuous (firstOrder a β ψ) ∧ ∀ z ∉ tsupport ψ, firstOrder a β ψ z = 0 := by
  have h0 : ∀ z ∉ tsupport ψ, firstOrder a β ψ z = 0 := fun z hz => by
    simp [firstOrder, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨continuous_of_isClosed_of_zero_off (isClosed_tsupport ψ) h0 fun z hz => ?_, h0⟩
  have hn := hU.mem_nhds (hψU hz)
  refine ContinuousAt.add ?_ ((hβ.continuousAt hn).clm_apply hψ.continuous.continuousAt)
  exact tendsto_finsetSum _ fun μ _ => ((ha μ).continuousAt hn).clm_apply
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt

variable [FiniteDimensional ℝ X]

/-- The image of a test field under the formal adjoint is continuous. -/
theorem firstOrderAdj_continuous (hU : IsOpen U) (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) U)
    (hβ : ContinuousOn β U) (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) :
    Continuous (firstOrderAdj a β ψ) ∧ ∀ z ∉ tsupport ψ, firstOrderAdj a β ψ z = 0 := by
  have hz0 : ∀ μ, ∀ z ∉ tsupport ψ,
      fderiv ℝ (fun x => DiracSystem.adjointMap X (a μ x) (ψ x)) z = 0 := fun μ z hz => by
    have he : (fun x => DiracSystem.adjointMap X (a μ x) (ψ x)) =ᶠ[𝓝 z] fun _ => (0 : X) :=
      eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz) fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport hy]
    rw [he.fderiv_eq]
    simp
  have h0 : ∀ z ∉ tsupport ψ, firstOrderAdj a β ψ z = 0 := fun z hz => by
    simp [firstOrderAdj, hz0 _ z hz, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨continuous_of_isClosed_of_zero_off (isClosed_tsupport ψ) h0 fun z hz => ?_, h0⟩
  have hn := hU.mem_nhds (hψU hz)
  refine ContinuousAt.sub ?_ (tendsto_finsetSum _ fun μ _ => ?_)
  · exact (((DiracSystem.adjointMap X).continuous.continuousAt).comp (hβ.continuousAt hn)).clm_apply
      hψ.continuous.continuousAt
  · have hd : ContDiffOn ℝ ∞ (fun x => DiracSystem.adjointMap X (a μ x) (ψ x)) U :=
      ((DiracSystem.adjointMap X).contDiff.comp_contDiffOn (ha μ)).clm_apply hψ.contDiffOn
    exact ((hd.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt hn).clm_apply
      continuousAt_const

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- A field supported in a compact set above `y = 0` has integrable weighted squares. -/
theorem integrable_weight_sq {S : Set Coord} (hS : IsCompact S) (hpos : ∀ z ∈ S, 0 < z 3)
    {h : Coord → X} (hc : Continuous h) (h0 : ∀ z ∉ S, h z = 0) (p : ℝ) :
    Integrable fun z => (z 3 ^ p * ‖h z‖) ^ 2 := by
  have hz : ∀ z ∉ S, (z 3 ^ p * ‖h z‖) ^ 2 = 0 := fun z hz => by simp [h0 z hz]
  refine (continuous_of_isClosed_of_zero_off hS.isClosed hz fun z hz' =>
    ?_).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hS hz)
  exact ((((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousAt).rpow_const
    (Or.inl (hpos z hz').ne')).mul hc.norm.continuousAt).pow 2

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- On a compact set above `y = 0` any weight bounds any other one. -/
theorem integral_weight_sq_le {B : Set Coord} (hB : IsCompact B) (hpos : ∀ z ∈ B, 0 < z 3)
    (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Coord → X, Continuous h → (∀ z ∉ B, h z = 0) →
      ∫ z, (z 3 ^ p * ‖h z‖) ^ 2 ≤ C * ∫ z, (z 3 ^ q * ‖h z‖) ^ 2 := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn
    ((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.rpow_const (p := p - q)
      fun z hz => Or.inl (hpos z hz).ne')
  refine ⟨M ^ 2, sq_nonneg _, fun h hc h0 => ?_⟩
  rw [← integral_const_mul]
  refine integral_mono (integrable_weight_sq hB hpos hc h0 p)
    ((integrable_weight_sq hB hpos hc h0 q).const_mul _) fun z => ?_
  by_cases hz : z ∈ B
  · have h1 : |z 3 ^ (p - q)| ≤ M := (Real.norm_eq_abs _).symm.le.trans (hM z hz)
    have h2 : z 3 ^ p = z 3 ^ (p - q) * z 3 ^ q := by
      rw [← Real.rpow_add (hpos z hz), sub_add_cancel]
    rw [h2, mul_assoc, mul_pow, ← sq_abs (z 3 ^ (p - q))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
  · simp [h0 z hz]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

/-- The zero order term of the conjugated system is smooth above `y = 0`. -/
theorem contDiffOn_shiftedZero {f : W → ℝ} (hf : IsInteriorSmooth f)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hφ : IsOrientedChart o φ) {i : P.ι}
    (hi : φ.source ⊆ P.baseSet i) {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
    (he : IsGaugedCoframe g φ G e u v) :
    ContDiffOn ℝ ∞ (shiftedZero g F f φ i e u v inc proj) (domain φ ∩ {z | 0 < z 3}) :=
  (he.contDiffOn_frameZero F (inc := inc) (proj := proj) hφ hi).add (ContDiffOn.sum fun μ _ =>
    (hf.contDiffOn_chartGrad hφ.1 μ).smul ((he.contDiffOn_frameSymbol μ).mono inter_subset_left))

end KapustinWitten

end
