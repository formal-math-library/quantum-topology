/-
The triples of lines in Coulomb gauge, value by value, and their norms.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic

/-!
# Triples of lines in Coulomb gauge

A line in Coulomb gauge is a path of sections.  The section at a time stands for the triple of a
function, a one-form and a spinor.  The components are smooth, move against those of the vector
field, and their norms give that of the section.

## Main results

* `MonopoleFloer.IsSmoothLine.exists_value`: the values of the vector field are smooth.
* `MonopoleFloer.IsSmoothLine.hasDerivAt_triple`: the derivatives of the components.
* `MonopoleFloer.coe_freeOperator`: the free operator on the section of a triple.
* `MonopoleFloer.norm_sq_extendedSection`: the norm of the section of a triple.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

variable {F : ℝ → Extended Y → Extended Y} {I : Set ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

/-- The values of the vector field along a smooth line. -/
theorem IsSmoothLine.exists_value (h : IsSmoothLine F I v) :
    ∃ w : ℝ → FrameFields e.isFrame SpinorPair,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(w t)) ∧
        ∀ t ∈ I, ⇑(w t) = extendedSection (F t (extendedSection.symm ⇑(v t))) := by
  have h1 : FarTopology.InstantonClosed.IsSmoothFamily fun t y => -deriv (fun s => v s y) t :=
    (contMDiff_timeDeriv h.isSmoothFamily).neg
  refine ⟨fun t => .mk e.isFrame _ (contMDiff_slice h1 t), h1, fun t ht => funext fun y => ?_⟩
  exact (congrArg Neg.neg (h.hasDerivAt t y ht).deriv).trans (neg_neg _)

/-- The components of a smooth line move against those of the vector field. -/
theorem IsSmoothLine.hasDerivAt_triple (h : IsSmoothLine F I v) {t : ℝ} (ht : t ∈ I) (y : Y) :
    HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).1 y)
        (-(F t (extendedSection.symm ⇑(v t))).1 y) t ∧
      HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).2.1 y)
        (-(F t (extendedSection.symm ⇑(v t))).2.1 y) t ∧
      HasDerivAt (fun s => (extendedSection.symm ⇑(v s)).2.2 y)
        (-(F t (extendedSection.symm ⇑(v t))).2.2 y) t := by
  have h1 := extendedValue.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt t y ht)
  rw [map_neg, extendedSection_eq] at h1
  have h2 : HasDerivAt (fun s => ((extendedSection.symm ⇑(v s)).1 y,
      (extendedSection.symm ⇑(v s)).2.1 y, (extendedSection.symm ⇑(v s)).2.2 y))
        (-((F t (extendedSection.symm ⇑(v t))).1 y, (F t (extendedSection.symm ⇑(v t))).2.1 y,
          (F t (extendedSection.symm ⇑(v t))).2.2 y)) t :=
    h1.congr_deriv (congrArg Neg.neg (extendedValue.symm_apply_apply _))
  have h3 := (ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h2
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h2,
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt t h3,
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt t h3⟩

/-- The triples of a smooth line are smooth. -/
theorem IsSmoothLine.isSmoothFamily_symm (h : IsSmoothLine F I v) :
    FarTopology.InstantonClosed.IsSmoothFamily (fun t => (extendedSection.symm ⇑(v t)).1) ∧
      IsSmoothFamily fun t => (extendedSection.symm ⇑(v t)).2 := by
  refine isSmoothFamily_extendedSection_iff.1 ?_
  simpa only [LinearEquiv.apply_symm_apply] using h.isSmoothFamily

variable {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The gradients of a smooth path are smooth. -/
theorem IsSmoothFamily.gradient {z : ℝ → Field Y} (hz : IsSmoothFamily z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {q : ℝ → Field Y → Field Y}
    (hq : ∀ z : ℝ → Field Y, IsSmoothFamily z → IsSmoothFamily fun t => q t (z t)) :
    IsSmoothFamily fun t => gradient e.isFrame u (q t) (z t) := by
  have h1 := isSmoothFamily_gradient e.isFrame hn hz
  have h2 := hq _ hz
  simp only [gradient_eq_add e.isFrame u (q _)]
  exact ⟨h1.1.add h2.1, h1.2.add h2.2⟩

/-- The free operator on the section of a triple. -/
theorem coe_freeOperator (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {v : FrameFields e.isFrame SpinorPair} {w : Extended Y} (hv : ⇑v = extendedSection w) :
    ⇑(freeOperator hn v) = -extendedSection (pairHessian e.isFrame u (fun _ => 0) 0 w) := by
  rw [← extendedSection.symm_apply_apply w, ← hv]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The square of the norm of a triple. -/
theorem norm_sq_extendedSection {w : FrameFields e.isFrame SpinorPair} {x : Extended Y}
    (h : ⇑w = extendedSection x) : ‖w‖ ^ 2 =
      ∫ y, (x.1 y ^ 2 + (‖x.2.2 y‖ ^ 2 + 1 / 4 * ∑ k, x.2.1 y k ^ 2)) ∂frameVolume e.toFun := by
  rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def, h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [inner_extendedSection, real_inner_self_eq_norm_sq]
  simp only [← sq]

/-- A triple is bounded by a pair of fields if it is so at each point. -/
theorem norm_le_fieldNorm_of_le {w : FrameFields e.isFrame SpinorPair} {x : Extended Y}
    (h : ⇑w = extendedSection x) {z : Field Y} (hz : IsSmoothField z)
    (hx : ∀ y, x.1 y ^ 2 + (‖x.2.2 y‖ ^ 2 + 1 / 4 * ∑ k, x.2.1 y k ^ 2) ≤
      ‖z.2 y‖ ^ 2 + ∑ k, z.1 y k ^ 2) : ‖w‖ ≤ fieldNorm e.toFun 0 z := by
  refine (sq_le_sq₀ (norm_nonneg w) (Real.sqrt_nonneg _)).1 ?_
  rw [norm_sq_extendedSection h]
  refine Eq.trans_ge (fieldNorm_zero_sq z) (integral_mono ?_ (integrable_frameVolume e.isFrame
    ((hz.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hz.1.continuous).pow 2))) hx)
  refine (FrameFields.integrable_inner w w).congr (ae_of_all _ fun y => ?_)
  beta_reduce
  rw [h, inner_extendedSection, real_inner_self_eq_norm_sq]
  simp only [← sq]

end MonopoleFloer
