/-
Operators on paths determine the pairs at which they are the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators

/-!
# The pair of an operator on paths

An operator `1 + b R` on square integrable paths is the linearised Seiberg-Witten equation at most
at one pair: the terms of order zero are injective functions of the one-form and the spinor.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.denseRange`: the values of `R` are dense.
* `SeibergWitten.VortexSurface.IsPairOperator.eq_and_eq`: **the operator determines the pair.**
* `SeibergWitten.VortexSurface.IsPairOperator.eq_pair`: static pairs.
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Set SeibergWitten.VortexLine
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The terms of order zero determine the one-form and the spinor. -/
private theorem eq_zero_of_fieldTerm_eq_zero {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {a φ : ℍ[ℝ]}
    (h : ∀ V, fieldTerm (-1) n a φ V = 0) : a = 0 ∧ φ = 0 := by
  have h0 : imQ n ≠ 0 := fun h1 => by
    have h2 := imQ_mul_self_of_dotProduct_self hn
    simp [h1] at h2
  have h1 (p q : ℍ[ℝ]) : p * (φ * imQ n) +
      (1 / 2 : ℝ) • ((a.im - (-1 * a.re : ℝ)) * q * imQ n) = 0 :=
    congrArg WithLp.snd (h (WithLp.toLp 2 (p, q)))
  refine ⟨?_, by simpa [h0] using h1 1 0⟩
  simpa [h0, add_comm a.im] using h1 0 1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
    ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
include hι

variable [CompleteSpace H] {R : SquarePaths H →L[ℝ] SquarePaths H} {b : ℝ →ᵇ H →L[ℝ] H}
  {A φ A' φ' : ℝ → Y → ℍ[ℝ]} (h : IsPairOperator he u ι R b A φ)
include h

omit [CompactSpace Y] in
/-- The values of `R` are dense. -/
theorem IsPairOperator.denseRange : DenseRange R := by
  have h1 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : SpinorPair) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have h2 : ι (fun _ _ => 0) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hι _ _ h1 h1]
    simp
  have h3 : pathHessian he u (-1) A φ (fun _ _ => 0) = fun _ _ => 0 := by
    funext t y
    simp [pathHessian, ← symbolBilin_apply, pathDeriv, frameDeriv_fun_const, fieldTerm]
  have h4 : (LinearMap.range R.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    have h5 : adjoint R f = 0 := by
      refine ext_inner_right ℝ fun g => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact (Submodule.mem_orthogonal' _ _).1 hf _ ⟨g, rfl⟩
    have h6 := h.adjoint_apply_eq h1 (h5.trans h2.symm)
    rw [h3, h2] at h6
    have h7 : greenOperator (adjoint R) (adjointTerm b) f =
        f + fibreMul volume 2 (adjointTerm b) (adjoint R f) := rfl
    rwa [h7, h5, map_zero, add_zero] at h6
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h4

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
  (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
include hu hu0 hA hφ hA' hφ'

/-- **The operator determines the pair.** -/
theorem IsPairOperator.eq_and_eq (h' : IsPairOperator he u ι R b A' φ') : A = A' ∧ φ = φ' := by
  have h1 {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) (t : ℝ) (y : Y) :
      fieldTerm (-1) (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (W t y) = 0 := by
    let U : ℝ → Y → SpinorPair := fun t y =>
      fieldTerm (-1) (direction he u y) (A' t y - A t y) (φ' t y - φ t y) (W t y)
    have h2 : IsTestField univ U :=
      hW.of_eq_zero (contMDiff_fieldTerm hu hu0 (A := fun t y => A' t y - A t y)
        (φ := fun t y => φ' t y - φ t y) (hA'.sub hA) (hφ'.sub hφ) hW.1 (-1))
          fun t y h => by simp [U, fieldTerm, h]
    have h3 : ι U = 0 := by
      refine ((h.denseRange hι).dense_image R.continuous h.dense).eq_zero_of_inner_left ℝ ?_
      rintro _ ⟨f, ⟨V, hV, hf⟩, rfl⟩
      have h4 := hV.pathHessian (he := he) hu hu0 hA hφ 1
      have h5 := hV.pathHessian (he := he) hu hu0 hA' hφ' 1
      have h6 : ⟪ι W, ι (pathHessian he u 1 A φ V)⟫ = ⟪ι W, ι (pathHessian he u 1 A' φ' V)⟫ := by
        rw [← h.apply_eq hV hf, h'.apply_eq hV hf]
      have h7 {V' : ℝ → Y → SpinorPair} (hV' : IsTestField univ V') :
          Integrable (fun p : ℝ × Y => ⟪W p.1 p.2, V' p.1 p.2⟫) (volume.prod (frameVolume e)) :=
        (hW.bilin (innerSL ℝ) hV'.1).integrable he
      rw [hι _ _ hW h4, hι _ _ hW h5, eq_comm, ← sub_eq_zero, ← integral_sub (h7 h5) (h7 h4)] at h6
      rw [hf, hι _ _ h2 hV, ← h6]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [U, pathHessian_eq_add A φ A' φ', inner_fieldTerm, neg_neg, inner_add_right,
        add_sub_cancel_left]
    by_contra h4
    have h5 := h2.isCompactPath.pathMean_pos he fun h5 => h4 (congrFun₂ h5 t y)
    rw [← norm_eq_pathMean_of_inner hι h2, h3, norm_zero] at h5
    exact h5.false
  have h2 (t : ℝ) (y : Y) : A' t y - A t y = 0 ∧ φ' t y - φ t y = 0 := by
    refine eq_zero_of_fieldTerm_eq_zero (dotProduct_direction_self he u (hu0 y)) fun v => ?_
    let f : ContDiffBump t := ⟨1, 2, one_pos, one_lt_two⟩
    have h3 : IsTestField univ fun s (_ : Y) => f s • v :=
      ⟨(f.contDiff.smul contDiff_const).contMDiff.comp contMDiff_fst,
        (f.hasCompactSupport.isCompact.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun p hp => ⟨subset_tsupport f (left_ne_zero_of_smul hp), trivial⟩)
            ((isClosed_tsupport f).prod isClosed_univ)), subset_univ _⟩
    have h4 := h1 h3 t y
    rwa [f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_smul] at h4
  exact ⟨funext₂ fun t y => (sub_eq_zero.1 (h2 t y).1).symm,
    funext₂ fun t y => (sub_eq_zero.1 (h2 t y).2).symm⟩

omit h hA hφ hA' hφ' in
/-- **The operator determines a static pair.** -/
theorem IsPairOperator.eq_pair {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hy : IsSmoothField y) (h : IsPairOperator he u ι R b (fun _ z => imQ (x.1 z)) fun _ => x.2)
    (h' : IsPairOperator he u ι R b (fun _ z => imQ (y.1 z)) fun _ => y.2) : x = y := by
  have h1 {z : MonopoleFloer.Field Y} (hz : IsSmoothField z) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (z.1 p.2) :=
    imQCLM.contMDiff.comp (hz.1.comp contMDiff_snd)
  obtain ⟨h2, h3⟩ := h.eq_and_eq hι hu hu0 (h1 hx) (hx.2.comp contMDiff_snd) (h1 hy)
    (hy.2.comp contMDiff_snd) h'
  exact Prod.ext (funext fun z => Function.LeftInverse.injective imVec_imQ (congrFun₂ h2 0 z))
    (congrFun h3 0)

end SeibergWitten.VortexSurface
