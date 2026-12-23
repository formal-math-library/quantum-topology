import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Composition with a smooth map on continuous functions

For a compact space `K` the map `f ↦ φ ∘ f` on `C(K, E)` is as smooth as `φ`, and its derivative
at `f` multiplies a direction pointwise by the derivative of `φ` along `f`.
-/

open Set Metric Filter
open scoped Topology ContDiff

universe uK uE

namespace Port

variable {K : Type uK} [TopologicalSpace K] [CompactSpace K]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise application of continuous linear maps, as a bounded bilinear map. -/
noncomputable def pointwiseApply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (h : C(K, E)) =>
      (⟨fun k => A k (h k), A.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun A B h => by ext k; simp) (fun c A h => by ext k; simp)
      (fun A g h => by ext k; simp) (fun c A h => by ext k; simp))
    1 fun A h => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).2 fun k => ?_
      exact ((A k).le_opNorm_of_le (h.norm_coe_le_norm k)).trans
        (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg _))

/-- Pointwise application evaluated at a point. -/
@[simp]
theorem pointwiseApply_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(K, E →L[ℝ] F)) (h : C(K, E)) (k : K) : pointwiseApply A h k = A k (h k) :=
  rfl

/-- Postcomposition with a continuously differentiable map has as derivative pointwise application of the derivative. -/
theorem hasFDerivAt_postcomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F}
    {φ' : E → E →L[ℝ] F} (hφ' : ∀ y, HasFDerivAt φ (φ' y) y) (hc : Continuous φ')
    (f : C(K, E)) :
    HasFDerivAt
      (fun g : C(K, E) => ContinuousMap.comp
        (⟨φ, continuous_iff_continuousAt.2 fun y => (hφ' y).continuousAt⟩ : C(E, F)) g)
      (pointwiseApply ((⟨φ', hc⟩ : C(E, E →L[ℝ] F)).comp f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := mem_uniformity_dist.1
    ((isCompact_range f.continuous).uniformContinuousAt_of_continuousAt φ'
      (fun y _ => hc.continuousAt) (dist_mem_uniformity hε))
  filter_upwards [ball_mem_nhds (0 : C(K, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).2 fun k => ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.add_apply, pointwiseApply_apply]
  have hk : ‖h k‖ < δ := (h.norm_coe_le_norm k).trans_lt hh
  have hb : ∀ z ∈ ball (f k) δ, ‖φ' z - φ' (f k)‖ ≤ ε := fun z hz => by
    have := hδ' (a := f k) (b := z) (by rwa [dist_comm]) (mem_range_self k)
    rw [← dist_eq_norm]
    exact (le_of_lt (by simpa [dist_comm] using this))
  have := (convex_ball (f k) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hφ' z).hasFDerivWithinAt) hb (mem_ball_self hδ)
    (show f k + h k ∈ ball (f k) δ by simpa [mem_ball, dist_eq_norm] using hk)
  rw [add_sub_cancel_left] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm k) hε.le)

/-- Postcomposition with a map of class `C^n` is of class `C^n`. -/
theorem contDiff_postcomp_nat (n : ℕ) : ∀ {F : Type uE} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : C(E, F)), ContDiff ℝ n φ → ContDiff ℝ n fun g : C(K, E) => φ.comp g := by
  induction n with
  | zero =>
    intro F _ _ φ _
    exact contDiff_zero.2 φ.continuous_postcomp
  | succ n ih =>
    intro F _ _ φ hφ
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt] at hφ ⊢
    obtain ⟨φ', hφ'c, hφ'⟩ := hφ
    exact ⟨fun g => pointwiseApply ((⟨φ', hφ'c.continuous⟩ : C(E, E →L[ℝ] F)).comp g),
      ContDiff.comp (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n) (E := C(K, E →L[ℝ] F))
        (F := C(K, E) →L[ℝ] C(K, F)) pointwiseApply)
        (ih (⟨φ', hφ'c.continuous⟩ : C(E, E →L[ℝ] F)) hφ'c),
      fun g => hasFDerivAt_postcomp hφ' hφ'c.continuous g⟩

/-- Composition with a smooth map is smooth on continuous functions on a compact space. -/
theorem contDiff_postcomp {F : Type uE} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : C(E, F)}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ fun g : C(K, E) => φ.comp g :=
  contDiff_infty.2 fun n => contDiff_postcomp_nat n φ (contDiff_infty.1 hφ n)

end Port
