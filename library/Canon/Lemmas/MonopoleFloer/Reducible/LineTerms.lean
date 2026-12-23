/-
The terms of order zero along the trajectories between two eigenvectors of the Dirac operator.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm
import Canon.Lemmas.MonopoleFloer.Push.AlmostEigenspinors
import Canon.Lemmas.MonopoleFloer.Reducible.LineVariation
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms

/-!
# Terms along the trajectories in the plane of two eigenvectors

The trajectories between two eigenvectors of the Dirac operator of one connection run through the
unit vectors in the plane of the two.  These are a compact set, on which the terms of order zero of
the linearised equation are continuous.  So the terms along the trajectories depend continuously on
the trajectory, uniformly in the time.

## Main results

* `MonopoleFloer.exists_continuousOn_isPointTerm`: the terms on the unit vectors in the plane.
* `FurtherProofs.MonopoleKnot.SliceDatum.isPointTerm_termCongr`: terms on the sections over the
  slice.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_continuous_isPointTerm`: the terms along the
  trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory Filter UniformSpace FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open SeibergWitten (contMDiff_direction direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The unit vectors in the directions of `(1, exp ζ)` do not vary fast. -/
private theorem lipschitzWith_unitPair_exp :
    LipschitzWith 2 fun ζ : ℂ => unitPair (Complex.exp ζ) := by
  have h1 : Differentiable ℝ unitPair := contDiff_unitPair.differentiable (by simp)
  have h2 (ζ v : ℂ) : fderiv ℝ (fun ζ => unitPair (Complex.exp ζ)) ζ v =
      unitDeriv (Complex.exp ζ) (v * Complex.exp ζ) := by
    rw [← fderiv_unitPair]
    exact DFunLike.congr_fun ((h1 _).hasFDerivAt.comp ζ
      ((Complex.hasDerivAt_exp ζ).hasFDerivAt.restrictScalars ℝ)).fderiv v
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun ζ => (h1 _).comp ζ
    ((Complex.hasDerivAt_exp ζ).differentiableAt.restrictScalars ℝ)) fun ζ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
  rw [h2]
  set z := Complex.exp ζ
  have hN : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h3 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h4 : ‖unitPair z‖ ≤ 1 := by
    have h5 := norm_unitPair z
    exact max_le ((sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(unitPair z).2‖]))
      ((sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(unitPair z).1‖]))
  have h5 : ‖(√(1 + ‖z‖ ^ 2))⁻¹ • ((0 : ℂ), v * z)‖ ≤ ‖v‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _), norm_mul, inv_mul_le_iff₀ (Real.sqrt_pos.2 hN), mul_comm]
    gcongr
  have h6 : ‖(⟪z, v * z⟫ / (1 + ‖z‖ ^ 2)) • unitPair z‖ ≤ ‖v‖ := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg hN.le]
    refine (mul_le_of_le_one_right (by positivity) h4).trans ((div_le_iff₀ hN).2 ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg v]
  exact (norm_sub_le _ _).trans ((add_le_add h5 h6).trans_eq (two_mul _).symm)

/-- A continuous function on the unit vectors, along the directions of `(1, exp (δ t + ζ))`. -/
private theorem exists_continuous_of_continuousOn {V : Type*} [NormedAddCommGroup V]
    {G : ℂ × ℂ → V} (hG : ContinuousOn G {w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1}) (δ : ℝ) :
    ∃ b : ℂ → ℝ →ᵇ V, Continuous b ∧
      ∀ ζ t, b ζ t = G (unitPair (Complex.exp ((δ * t : ℝ) + ζ))) := by
  have hS : IsCompact {w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun w (hw : _ = _) => max_le ?_ ?_⟩)
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖w.2‖])
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖w.1‖])
  have h1 : UniformContinuous fun ζ : ℂ => G (unitPair (Complex.exp ζ)) :=
    (uniformContinuousOn_iff_restrict.1 (hS.uniformContinuousOn_of_continuous hG)).comp
      (lipschitzWith_unitPair_exp.uniformContinuous.subtype_mk fun ζ => norm_unitPair _)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hG
  refine ⟨fun ζ => .ofNormedAddCommGroup (fun t => G (unitPair (Complex.exp ((δ * t : ℝ) + ζ))))
    (h1.continuous.comp (by fun_prop)) C fun t => hC _ (norm_unitPair _),
      Metric.continuous_iff.2 fun ζ₀ ε hε => ?_, fun _ _ => rfl⟩
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuous_iff.1 h1 (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun ζ hζ => ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun t =>
    (h2 ?_).le).trans_lt (half_lt_self hε)⟩
  rwa [dist_add_left]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  {φ ψ : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hc : IsCriticalPoint he u q ⟨a, 0, φ⟩) (hc' : IsCriticalPoint he u q ⟨a, 0, ψ⟩)
  (hlt : rate he u q ⟨a, 0, ψ⟩ < rate he u q ⟨a, 0, φ⟩)

include hu hu0 hq hc hc' hlt

/-- **The terms at the unit vectors** in the plane of the two eigenvectors are continuous. -/
theorem exists_continuousOn_isPointTerm :
    ∃ B : ℂ × ℂ → Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair), ContinuousOn B {w | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1} ∧
        ∀ w : ℂ × ℂ, ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 →
          IsPointTerm hn q ⟨a, 0, spinorSum he u φ ψ w⟩ (B w) := by
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := hc.1.1.2
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := hc'.1.1.2
  have h1 (w : ℂ × ℂ) (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1) :
      IsConfiguration e ⟨a, 0, spinorSum he u φ ψ w⟩ := by
    refine ⟨⟨hc.1.1.1, contMDiff_spinorSum hn hφ hψ _⟩, le_rfl, ?_⟩
    have h := integral_inner_spinorSum hu hu0 hq hc hc' hlt w w
    simp only [real_inner_self_eq_norm_sq] at h
    rw [h, ← hw, Complex.add_re, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  choose! B hB using fun w hw => exists_isPointTerm hn hu hu0 hq (h1 w hw)
  refine ⟨B, continuousOn_iff_continuous_domRestrict.2 (continuous_iff_seqContinuous.2
    fun x w hx => ?_), hB⟩
  refine tendsto_of_isPointTerm hu hu0 hq (h1 w w.2) (.of_forall fun n => h1 _ (x n).2)
    ⟨fun m => ?_, tendsto_const_nhds⟩ (.of_forall fun n => hB _ (x n).2) (hB _ w.2)
  let G : ℂ × ℂ →ₗ[ℝ] FrameFields he ℍ[ℝ] :=
    { toFun := fun v => .mk he (spinorSum he u φ ψ v) (contMDiff_spinorSum hn hφ hψ v)
      map_add' := fun v w => FrameFields.ext' (map_add (spinorSum he u φ ψ) v w)
      map_smul' := fun c v => FrameFields.ext' (map_smul (spinorSum he u φ ψ) c v) }
  have h2 := ((spinorNorm he m).comp G).convexOn.locallyLipschitz.continuous
  have h3 := (h2.tendsto' 0 0 (map_zero _)).comp
    ((((continuous_subtype_val.tendsto w).comp hx).sub_const w.1).trans (by rw [sub_self]))
  exact h3.congr fun n => congrArg (fieldNorm e m)
    (Prod.ext (sub_self a).symm (map_sub (spinorSum he u φ ψ) _ _))

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MonopoleFloer

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {A : D.Slice → Fin 3 → ℝ} {φ ψ : D.Slice → ℍ[ℝ]}

/-- The terms of points, on the sections over the slice. -/
theorem isPointTerm_termCongr
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {c : BlownUp D.Slice} {B : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (h : MonopoleFloer.IsPointTerm hn D.perturbation c B) :
    D.IsPointTerm c (termCongr D.sectionEquiv B) := fun v => by
  obtain ⟨Q, -, hQ, -, hv⟩ := h
  refine ⟨Q v - freeOperator hn v, (hv v).symm, ?_⟩
  rw [← completionCongr_coe, termCongr_apply, hQ, completionCongr_coe, map_sub,
    sectionEquiv_freeOperator, sub_neg_eq_add, add_sub_cancel_right]

/-- **The terms of order zero along the trajectories** between two eigenvectors depend continuously
on the trajectory. -/
theorem exists_continuous_isPointTerm
    (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
    (hc' : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩)
    (hlt : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ <
      rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩) (δ : ℝ) :
    ∃ b : ℂ → ℝ →ᵇ D.ZeroTerm, Continuous b ∧ ∀ ζ t,
      D.IsPointTerm (linePath D.isLocalFrameOn D.field A φ ψ δ (Complex.exp ζ) t) (b ζ t) := by
  have hn := contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨B, hB, hB'⟩ := exists_continuousOn_isPointTerm D.contMDiff_field D.field_ne_zero D.isTame
    hn hc hc' hlt
  have h1 : ContinuousOn (fun w => termCongr D.sectionEquiv (B w))
      {w : ℂ × ℂ | ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1} := by fun_prop
  obtain ⟨b, hb, hb'⟩ := exists_continuous_of_continuousOn h1 δ
  refine ⟨b, hb, fun ζ t => ?_⟩
  have h2 : Real.exp (δ * t) • Complex.exp ζ = Complex.exp ((δ * t : ℝ) + ζ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.real_smul]
  exact (congrArg₂ D.IsPointTerm (congrArg (sumPoint D.isLocalFrameOn D.field A φ ψ) h2)
    (hb' ζ t)).mpr (isPointTerm_termCongr (hB' _ (norm_unitPair _)))

end FurtherProofs.MonopoleKnot.SliceDatum
