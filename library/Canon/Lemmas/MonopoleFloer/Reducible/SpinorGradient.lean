/-
The gradient on the blow-up is smooth across its boundary.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient

/-!
# The gradient across the boundary of the blow-up

The spinor part of the gradient on the blow-up at `(a, r, φ)` is the gradient at `(a, r φ)` divided
by `r`.  It is the mean over the segment from `(a, 0)` to `(a, r φ)` of the derivative of the
gradient along `φ`.  So it depends smoothly on `(a, r, φ)`, also where `r` vanishes.

## Main results

* `MonopoleFloer.spinorGradient_eq_integral`: the mean.
* `MonopoleFloer.spinorGradient_neg`: the spinor part is even in `r`.
* `MonopoleFloer.contMDiff_spinorGradient_family`: smooth families.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- Derivatives of the gradient along spinors form smooth families. -/
private theorem isSmoothFamily_spinorDerivative {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {z w : P → Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) : IsSmoothFamily fun p =>
      fieldDerivative (gradient he u q) ![((0, (w p).2) : Field Y)] (z p) := by
  have h := isSmoothFamily_fieldDerivative (isSmoothMap_gradient (contMDiff_direction he u hu hu0)
    hq.smooth) (h := fun (_ : Fin 1) p => ((0, (w p).2) : Field Y))
      (fun _ => ⟨contMDiff_const, hw.2⟩) hz
  simpa only [Matrix.vec_single_eq_const] using h

/-- **The spinor part of the gradient on the blow-up** is the mean over the segment from the
reducible pair of the derivative of the gradient along the spinor. -/
theorem spinorGradient_eq_integral {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (h : IsSmoothField (a, φ)) (r : ℝ) (y : Y) : spinorGradient he u q ⟨a, r, φ⟩ y =
      ∫ s in (0 : ℝ)..1, (fieldDerivative (gradient he u q) ![((0, φ) : Field Y)]
        (a, (r * s) • φ)).2 y := by
  have hφ : IsSmoothField ((0, φ) : Field Y) := ⟨contMDiff_const, h.2⟩
  rcases eq_or_ne r 0 with rfl | hr
  · simp [spinorGradient_reducible, fieldDerivative_reducible_spinor hu hu0 hq h.1 h.2]
  have hG := isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth (he := he)
  have hx (s : ℝ) : ((a, 0) : Field Y) + s • (0, φ) = (a, s • φ) := by simp
  have hz : IsSmoothFamily fun s : ℝ => ((a, s • φ) : Field Y) := by
    simpa only [hx] using isSmoothFamily_add_smul
      (x := ((a, 0) : Field Y)) ⟨h.1, contMDiff_const⟩ hφ
  have hd (s : ℝ) : HasDerivAt (fun s => (gradient he u q (a, s • φ)).2 y)
      ((fieldDerivative (gradient he u q) ![((0, φ) : Field Y)] (a, s • φ)).2 y) s := by
    have h1 := (hG.hasDerivAt_line (x := (a, s • φ)) (isSmoothField_slice hz s) hφ y).2
    rw [← sub_self s] at h1
    refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [← add_smul]
  have hc := (contDiff_of_isSmoothFamily (isSmoothFamily_spinorDerivative hu hu0 hq hz
    (isSmoothFamily_const h)) y).2.continuous
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (fun s _ => hd s)
    (hc.intervalIntegrable _ _)
  have h2 : (gradient he u q (a, (0 : ℝ) • φ)).2 y = 0 := by
    rw [zero_smul, gradient_reducible_snd hu hu0 hq h.1, Pi.zero_apply]
  have h3 := gradient_blowDown_snd (he := he) (u := u) (q := q) (c := ⟨a, r, φ⟩) hr h.2 y
  refine smul_right_injective _ hr (h3.symm.trans ?_)
  have h4 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f := fun s =>
    (fieldDerivative (gradient he u q) ![((0, φ) : Field Y)] (a, s • φ)).2 y) r
  rw [mul_zero, mul_one, h1, h2, sub_zero] at h4
  exact h4.symm

/-- The spinor part of the gradient on the blow-up is even in the distance from the boundary. -/
theorem spinorGradient_neg {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]} (h : IsSmoothField (a, φ)) (r : ℝ) :
    spinorGradient he u q ⟨a, -r, φ⟩ = spinorGradient he u q ⟨a, r, φ⟩ := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [neg_zero]
  funext y
  have h1 : IsSmoothField ((a, r • φ) : Field Y) :=
    ⟨h.1, (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h.2⟩
  have h2 := gradient_gaugeField hq hu0 (contMDiff_direction he u hu hu0)
    (const_mem_gaugeGroup (z := -1) (by simp)) h1
  have h3 : gaugeField he u (fun _ => -1) (a, r • φ) = (a, -r • φ) :=
    Prod.ext (funext fun y => funext fun k => by simp [gaugeField, FrameHodge.frameDeriv_constant])
      (funext fun y => by simp [gaugeField, spinorSMul])
  have h4 := gradient_blowDown_snd (he := he) (u := u) (q := q) (c := ⟨a, r, φ⟩) hr h.2 y
  have h5 := gradient_blowDown_snd (he := he) (u := u) (q := q) (c := ⟨a, -r, φ⟩) (neg_ne_zero.2 hr)
    h.2 y
  have h6 : (gradient he u q (a, -r • φ)).2 y = -(gradient he u q (a, r • φ)).2 y := by
    rw [← h3, h2]
    simp [turnField, spinorSMul]
  refine smul_right_injective _ hr (neg_injective ?_)
  exact (neg_smul _ _).symm.trans (h5.symm.trans (h6.trans (congrArg Neg.neg h4)))

/-- **The spinor part of the gradient is smooth** across the boundary of the blow-up. -/
theorem contMDiff_spinorGradient_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {z : P → Field Y} (hz : IsSmoothFamily z) {r : P → ℝ}
    (hr : ContDiff ℝ ∞ r) : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : P × Y => spinorGradient he u q ⟨(z p.1).1, r p.1, (z p.1).2⟩ p.2 := by
  have h1 : IsSmoothFamily fun p : P × ℝ => (((z p.1).1, (r p.1 * p.2) • (z p.1).2) : Field Y) :=
    have h2 := isSmoothFamily_comp hz (contDiff_fst (𝕜 := ℝ) (E := P) (F := ℝ))
    ⟨h2.1, (isSmoothFamily_smul h2 ((hr.comp contDiff_fst).mul contDiff_snd)).2⟩
  have h2 : ContMDiff ((𝓘(ℝ, P).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
      fun p : (P × Y) × ℝ => ((p.1.1, p.2), p.1.2) :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk_space contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  refine (contMDiff_integral ((isSmoothFamily_spinorDerivative hu hu0 hq h1
    (isSmoothFamily_comp hz contDiff_fst)).2.comp h2)).congr fun p => ?_
  exact spinorGradient_eq_integral hu hu0 hq (isSmoothField_slice hz p.1) (r p.1) p.2

end MonopoleFloer
