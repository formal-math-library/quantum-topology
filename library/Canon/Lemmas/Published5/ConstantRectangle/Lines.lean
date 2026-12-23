/-
The constant rectangle at the common point of four lines of the plane.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality
import Canon.Lemmas.Published5.ConcurrentLines
import Canon.Lemmas.Published5.ConstantRectangle.NotRegular
import Canon.Lemmas.Published5.ConstantRectangle.Regular

/-!
# Constant rectangles between lines of the plane

Between four lines through the origin of the plane the constant maps to the origin are holomorphic
rectangles.  In the reversed order of the angles of the lines they are not regular; between lines at
30 degrees, in the order of their angles, they are.

## Main results

* `Published5.ConcurrentLines.exists_coordinate`: the tangent spaces of the lines.
* `Published5.ConcurrentLines.not_isRegularRectangle_lineClass`: the reversed order.
* `Published5.ConcurrentLines.not_isRegularRectangle_lineClass_neg`: the order of the angles, for
  the opposite of the complex structure.
* `Published5.ConcurrentLines.isRegularRectangle_lineClass`: the order of the angles.
-/

open scoped Manifold ContDiff Topology Real
open Complex Metric Set
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerAnalysis.TriangleModel

noncomputable section

namespace Published5.ConcurrentLines

/-- The points of a line, by their argument. -/
theorem mem_line_iff_im {θ : ℝ} {w : ℂ} : w ∈ line θ ↔ (cexp (-(θ * I)) * w).im = 0 := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, rfl⟩
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, ofReal_im]
  · intro h
    refine ⟨(cexp (-(θ * I)) * w).re, ?_⟩
    rw [show (((cexp (-(θ * I)) * w).re : ℝ) : ℂ) = cexp (-(θ * I)) * w from
      Complex.ext rfl (by rw [h, ofReal_im]), mul_right_comm, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]

/-- In a linear coordinate of the tangent space at the origin the tangent spaces of the lines are
the lines. -/
theorem exists_coordinate : ∃ L : (Fin 1 → ℂ) →L[ℝ] ℂ, Function.Bijective L ∧
    (∀ v, L (I • v) = I * L v) ∧ ∀ (θ : Fin 4 → ℝ) (i : Fin 4) (v : Fin 1 → ℂ),
      v ∈ tangentVectors (d := 1) (torus (lines θ i)) (pt 0) ↔ L v ∈ line (θ i) := by
  set Φ := ModuliTransport.realDiffeomorph (CoefficientDiffeomorph.plane ω) with hΦ
  have h0 : Φ (fun _ => 0) = pt 0 := CoefficientDiffeomorph.plane_apply ω _
  have hbij : Function.Bijective fun v : Fin 1 → ℂ => v 0 :=
    ⟨fun v w h => funext fun k => by rw [Subsingleton.elim k 0]; exact h,
      fun w => ⟨fun _ => w, rfl⟩⟩
  refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).comp
    (diffeoDeriv Φ.symm (pt 0)), hbij.comp ⟨ModuliTransport.mfderiv_injective Φ.symm (pt 0),
      ModuliTransport.mfderiv_surjective Φ.symm (pt 0)⟩, fun v => ?_, fun θ i v => ?_⟩
  · exact congrFun (ModuliTransport.mfderiv_real_smul_I
      ((CoefficientDiffeomorph.plane ω).symm.mdifferentiable (by simp) (pt 0)) v) 0
  · set T : Set (Fin 1 → ℂ) := {w | w 0 ∈ line (θ i)} with hT
    have hTΦ : Φ.symm.toHomeomorph '' torus (lines θ i) = T := by
      ext w
      have hw : Φ w = SymmetricProductSpace.mk w := CoefficientDiffeomorph.plane_apply ω w
      refine Iff.trans ⟨?_, fun h => ⟨Φ w, h, Φ.symm_apply_apply w⟩⟩
        (hw ▸ mk_mem_torus_single_iff (A := (line (θ i) : Set ℂ)) w)
      rintro ⟨x, hx, rfl⟩
      exact (Φ.apply_symm_apply x).symm ▸ hx
    have hlin : tangentVectors T (fun _ => 0) = T := by
      have e : T = {w | imCLM.comp (cexp (-(θ i * I)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0) w = 0} :=
        Set.ext fun w => mem_line_iff_im
      rw [e]
      exact Orientation.tangentVectors_line _ (map_zero _)
    have h1 := image_tangentVectors hTΦ (pt 0)
    rw [← h0, Φ.symm_apply_apply, hlin] at h1
    rw [← h0]
    refine Iff.trans ⟨fun hv => ?_, fun hv => ?_⟩ (Set.ext_iff.1 h1 _)
    · exact ⟨v, hv, rfl⟩
    · obtain ⟨v', hv', e⟩ := hv
      exact ModuliTransport.mfderiv_injective Φ.symm _ e ▸ hv'

/-- An angle of a line is determined up to half turns. -/
theorem mem_line_add_int_mul_pi {θ : ℝ} {w : ℂ} (k : ℤ) (h : w ∈ line θ) :
    w ∈ line (θ + k * π) := by
  obtain ⟨r, rfl⟩ := mem_line_iff.1 h
  refine mem_line_iff_im.2 ?_
  have e : -(((θ + k * π : ℝ) : ℂ) * I) + θ * I = ((-(k * π) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [mul_left_comm, ← Complex.exp_add, e, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    Real.sin_int_mul_pi, neg_zero, mul_zero]

variable {θ : Fin 4 → ℝ} {h : ℝ}

/-- The constant rectangle at the origin is holomorphic for every family of structures. -/
theorem const_mem_rectangleModuli (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ)
    (SymmetricProductSpace ℂ 1)) :
    (1, ContinuousMap.const _ (pt 0)) ∈ rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) J (lineClass θ) := by
  have hc : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (pt 0)) = fun _ => pt 0 :=
    funext fun z => by unfold diskExtension; split_ifs <;> rfl
  refine ⟨isWhitneyRectangle_lines θ one_pos, rfl, hc ▸ contMDiffOn_const, fun z _ => ?_⟩
  rw [hc, mfderiv_const]
  exact (map_zero (J 1 z (pt 0))).symm

/-- The constant rectangle is not regular when the lines, in a coordinate in which the structure is
the standard one, are in the reversed order of their angles. -/
theorem not_isRegularRectangle_of_strictAnti {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ)
    (SymmetricProductSpace ℂ 1)} {Λ : (Fin 1 → ℂ) →L[ℝ] ℂ} (hΛ : Function.Surjective Λ)
    (hJ : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v : Fin 1 → ℂ,
      Λ ((show (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) from J h (stripPoint p) (pt 0)) v) = I * Λ v)
    {η : Fin 4 → ℝ} (hη : StrictAnti η) (hπ : η 0 < η 3 + π)
    (hline : ∀ (i : Fin 4), ∀ v ∈ tangentVectors (d := 1) (torus (lines θ i)) (pt 0),
      Λ v ∈ line (η i)) :
    ¬ IsRegularRectangle J (lineClass θ) h (ContinuousMap.const _ (pt 0)) := by
  have h01 := hη (show (0 : Fin 4) < 1 by decide)
  have h12 := hη (show (1 : Fin 4) < 2 by decide)
  have h23 := hη (show (2 : Fin 4) < 3 by decide)
  refine not_isRegularRectangle_const (lineClass θ) hΛ hJ (α := η 0) (β := η 1)
    (γ := η 2 + (1 : ℤ) * π) (δ := η 3 + (2 : ℤ) * π) ?_ ?_ ?_
    (fun v hv => mem_line_iff_im.1 (hline 0 v hv)) (fun v hv => mem_line_iff_im.1 (hline 1 v hv))
    (fun v hv => mem_line_iff_im.1 (mem_line_add_int_mul_pi 1 (hline 2 v hv)))
    fun v hv => mem_line_iff_im.1 (mem_line_add_int_mul_pi 2 (hline 3 v hv))
  all_goals push_cast; constructor <;> linarith

/-- For the complex structure the constant rectangle is not regular when the lines are in the
reversed order of their angles. -/
theorem not_isRegularRectangle_lineClass (hθ : StrictAnti θ) (hπ : θ 0 < θ 3 + π) :
    ¬ IsRegularRectangle (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (lineClass θ) h (ContinuousMap.const _ (pt 0)) := by
  obtain ⟨L, hL, hLI, hline⟩ := exists_coordinate
  exact not_isRegularRectangle_of_strictAnti hL.2 (fun _ _ v => hLI v) hθ hπ
    fun i v hv => (hline θ i v).1 hv

/-- For the opposite of the complex structure it is not regular when the lines are in the order of
their angles. -/
theorem not_isRegularRectangle_lineClass_neg (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π) :
    ¬ IsRegularRectangle (fun _ _ x => -complexStructure (d := 1) (SymmetricProductSpace ℂ 1) x)
      (lineClass θ) h (ContinuousMap.const _ (pt 0)) := by
  obtain ⟨L, hL, hLI, hline⟩ := exists_coordinate
  refine not_isRegularRectangle_of_strictAnti (Λ := (conjCLE : ℂ →L[ℝ] ℂ).comp L)
    (η := fun i => -θ i) (conjCLE.surjective.comp hL.2) (fun _ _ v => ?_)
    (fun i j hij => neg_lt_neg (hθ hij)) (by linarith) fun i v hv => ?_
  · show starRingEnd ℂ (L (-(I • v))) = I * starRingEnd ℂ (L v)
    rw [map_neg, hLI, map_neg, map_mul, conj_I, neg_mul, neg_neg]
  · obtain ⟨r, hr⟩ := mem_line_iff.1 ((hline θ i v).1 hv)
    refine mem_line_iff.2 ⟨r, ?_⟩
    show starRingEnd ℂ (L v) = _
    rw [hr, map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
    simp

/-- **Lines at angles of 30 degrees.**  In the order of their angles the constant rectangle is
regular, for every height. -/
theorem isRegularRectangle_lineClass (hh : 0 < h) :
    IsRegularRectangle (fun _ _ => complexStructure (d := 1) (SymmetricProductSpace ℂ 1))
      (lineClass fun i => i * (π / 6)) h (ContinuousMap.const _ (pt 0)) := by
  obtain ⟨L, hL, hLI, hline⟩ := exists_coordinate
  set c : ℂ := cexp (-((π / 3 : ℝ) * I)) with hc
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  set E : (Fin 1 → ℂ) →ₗ[ℝ] (Fin 1 → ℂ) := LinearMap.pi fun _ => (c • L).toLinearMap with hE
  have hEb : Function.Bijective E := by
    refine ⟨fun v w e => hL.1 (mul_left_cancel₀ hc0 (congrFun e 0)), fun w => ?_⟩
    obtain ⟨v, hv⟩ := hL.2 (c⁻¹ * w 0)
    refine ⟨v, funext fun j => ?_⟩
    show c * L v = w j
    rw [hv, mul_inv_cancel_left₀ hc0, Subsingleton.elim j 0]
  set F := (LinearEquiv.ofBijective E hEb).toContinuousLinearEquiv.symm with hF
  have hEF : ∀ v, c * L (F v) = v 0 := fun v =>
    congrFun ((LinearEquiv.ofBijective E hEb).apply_symm_apply v) 0
  have key : ∀ (i : Fin 4) (n : ℕ) (κ : ℂ), (i : ℕ) = n →
      κ = cexp ((π / 3 - n * (π / 6) : ℝ) * I) → ∀ v,
        (F v ∈ tangentVectors (d := 1) (torus (lines (fun i => i * (π / 6)) i)) (pt 0) ↔
          (κ * v 0).im = 0) := by
    rintro i _ _ rfl rfl v
    have e : ((π / 3 - i * (π / 6) : ℝ) : ℂ) * I + -((π / 3 : ℝ) * I) =
        -((i * (π / 6) : ℝ) * I) := by
      push_cast
      ring
    rw [hline, mem_line_iff_im, ← hEF v, ← mul_assoc, hc, ← Complex.exp_add, e]
  have hπ := Real.pi_gt_three
  refine isRegularRectangle_const (F := F) (a := 1 / 6) (l := π / 3)
    (by rw [rectangleModuli_lineClass]; exact ⟨hh, rfl⟩) (fun p _ v => hEb.1 (funext fun j => ?_))
    (by linarith) (by linarith) (by linarith) (key 0 0 _ rfl ?_) (key 1 1 _ rfl ?_)
    (key 2 2 _ rfl ?_) (key 3 3 _ rfl ?_)
  · show c * L (I • F v) = c * L (F _)
    rw [hLI, hEF, mul_left_comm, hEF]
    rfl
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring
  · rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

end Published5.ConcurrentLines

end
