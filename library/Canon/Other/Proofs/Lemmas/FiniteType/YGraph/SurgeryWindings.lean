import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes
import Canon.Other.Proofs.Manifold.LensSpace.Manifold

/-!
# The windings of the curves of the standard Y-graph link

Each leaf winds once about its ellipse and not about the other curves, and each ellipse once
about its leaf and not about the other leaves.

## Main results

* `Canon.YGraphSurgery.exists_winding_curves`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.YGraphSurgery

open BorromeanTubes
open UnknotTube (V tube)
open LensGluing (phase)

/-! ### Winding numbers -/

/-- A periodic path in the circle has a winding number. -/
theorem exists_winding (f : C(ℝ, Circle)) (hf : f (2 * Real.pi) = f 0) :
    ∃ (k : ℤ) (L : C(ℝ, ℝ)), (∀ t, Circle.exp (L t) = f t) ∧
      L (2 * Real.pi) - L 0 = 2 * Real.pi * k := by
  obtain ⟨b, hb⟩ : ∃ b, Circle.exp b = f 0 := ⟨_, Circle.exp_arg _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 b hb
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (((congrFun hL _).trans hf).trans (congrFun hL 0).symm)
  exact ⟨m, L, congrFun hL, by rw [hm]; ring⟩

/-- Homotopic periodic paths in the circle have the same winding number. -/
theorem winding_of_homotopy (F : C(ℝ × ℝ, Circle)) (hF : ∀ r, F (2 * Real.pi, r) = F (0, r))
    {k : ℤ} (L : C(ℝ, ℝ)) (hL : ∀ t, Circle.exp (L t) = F (t, 0))
    (hd : L (2 * Real.pi) - L 0 = 2 * Real.pi * k) :
    ∃ L' : C(ℝ, ℝ), (∀ t, Circle.exp (L' t) = F (t, 1)) ∧
      L' (2 * Real.pi) - L' 0 = 2 * Real.pi * k := by
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0) (L 0) (hL 0)
  have hG' : ∀ p, Circle.exp (G p) = F p := congrFun hG
  refine ⟨⟨fun t => G (t, 1), by fun_prop⟩, fun t => hG' _, ?_⟩
  let u : ℝ → ℝ := fun r => G (2 * Real.pi, r) - G (0, r)
  have hu : ∀ r, Circle.exp (u r) = 1 := fun r => by
    simp only [u, Circle.exp_sub, hG', hF, div_self']
  have hconst := Circle.isCoveringMap_exp.const_of_comp (g := u) (by fun_prop)
    (fun s t => (hu s).trans (hu t).symm) 1 0
  let v : ℝ → ℝ := fun t => G (t, 0) - L t
  have hv : ∀ t, Circle.exp (v t) = 1 := fun t => by
    simp only [v, Circle.exp_sub, hG', hL, div_self']
  have hconst' := Circle.isCoveringMap_exp.const_of_comp (g := v) (by fun_prop)
    (fun s t => (hv s).trans (hv t).symm) (2 * Real.pi) 0
  show G (2 * Real.pi, 1) - G (0, 1) = _
  simp only [u] at hconst
  simp only [v] at hconst'
  linarith

theorem continuousAt_phase {z : ℂ} (hz : z ≠ 0) : ContinuousAt phase z :=
  (LensGluing.contMDiffAt_phase hz).continuousAt

/-- A loop in the plane that never points against a loop turning evenly winds like it. -/
theorem winding_of_re_pos (W : ℝ → ℂ) (hW : Continuous W) (hper : W (2 * Real.pi) = W 0)
    (k : ℤ) (c : ℝ) (hpos : ∀ t, 0 < (W t).re * Real.cos (k * t + c) +
      (W t).im * Real.sin (k * t + c)) :
    ∃ L : C(ℝ, ℝ), (∀ t, Circle.exp (L t) = phase (W t)) ∧
      L (2 * Real.pi) - L 0 = 2 * Real.pi * k := by
  let V' : ℝ → ℂ := fun t => W t * (Circle.exp (-((k : ℝ) * t + c)) : ℂ)
  have hre : ∀ t, 0 < (V' t).re := fun t => by
    refine lt_of_lt_of_eq (hpos t) ?_
    simp only [V', Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  have hVc : Continuous V' := hW.mul (continuous_subtype_val.comp
    (Circle.exp.continuous.comp (by fun_prop)))
  have harg : Continuous fun t => (V' t).arg := continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl (hre t)))).comp hVc.continuousAt
  refine ⟨⟨fun t => k * t + c + (V' t).arg, by fun_prop⟩, fun t => ?_, ?_⟩
  · have hW0 : W t ≠ 0 := fun h0 => (hre t).ne' (by simp [V', h0])
    have hmul : ∀ u : Circle, phase (W t * (u : ℂ)) = phase (W t) * u := fun u => by
      rw [mul_comm, LensGluing.phase_mul u hW0, mul_comm]
    show Circle.exp ((k : ℝ) * t + c + (V' t).arg) = _
    rw [Circle.exp_add]
    show _ * phase (V' t) = _
    simp only [V', hmul]
    rw [mul_comm (phase _), ← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      one_mul]
  · have e : V' (2 * Real.pi) = V' 0 := by
      simp only [V', hper]
      congr 2
      rw [show -((k : ℝ) * (2 * Real.pi) + c) = ((-k : ℤ) : ℝ) * (2 * Real.pi) + -c by
        push_cast; ring, Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul]
      simp
      rfl
    show (k : ℝ) * (2 * Real.pi) + c + (V' (2 * Real.pi)).arg -
      ((k : ℝ) * 0 + c + (V' 0).arg) = _
    rw [e]
    ring

/-! ### A map to the circle for each curve -/

/-- A plane vector that vanishes exactly on a curve of the standard surgery link. -/
def planeVector : Bool × Fin 3 → V → ℂ
  | (false, j), p => ⟨p j ^ 2 / 4 + p (j + 1) ^ 2 + p (j + 2) ^ 2 - 1, p (j + 2)⟩
  | (true, j), p => ⟨(p j - 2) ^ 2 + p (j + 1) ^ 2 + p (j + 2) ^ 2 - 1 / 4, 2 * p (j + 1)⟩

theorem continuous_planeVector (c : Bool × Fin 3) : Continuous (planeVector c) := by
  obtain ⟨b, j⟩ := c
  have h : ∀ f g : V → ℝ, Continuous f → Continuous g → Continuous fun p => (⟨f p, g p⟩ : ℂ) :=
    fun f g hf hg => Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  cases b <;> exact h _ _ (by fun_prop) (by fun_prop)

theorem mem_component_of_planeVector_eq_zero {c : Bool × Fin 3} {p : V}
    (h : planeVector c p = 0) : p ∈ yGraphComponent c := by
  obtain ⟨b, j⟩ := c
  cases b <;> simp [planeVector, Complex.ext_iff] at h <;> refine ⟨?_, h.2⟩ <;>
    simp [h.2] at h <;> linarith

/-! ### The windings of the standard curves -/

/-- The curve of the standard tube at angle `t`. -/
def curvePoint (c : Bool × Fin 3) (t : ℝ) : V := standardTubes c (Circle.exp t, 0)

theorem curvePoint_eq (c : Bool × Fin 3) (t : ℝ) :
    curvePoint c t = componentCentre c + componentMap c !₂[Real.cos t, Real.sin t, 0] := by
  simp only [curvePoint, standardTubes, affineTube, BorromeanTubes.squeeze_zero]
  congr 2
  ext i
  fin_cases i <;>
    simp [UnknotTube.tube, UnknotTube.tubeMap, UnknotTube.den, UnknotTube.point,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The winding of the curve `i` about the curve `k`, unless both are ellipses or they are the
same: leaves and their ellipses wind once, the others do not. -/
theorem exists_winding_curves (i k : Bool × Fin 3) (hb : i.1 = true ∨ k.1 = true) (hik : i ≠ k) :
    ∃ L : C(ℝ, ℝ), (∀ t, Circle.exp (L t) = phase (planeVector k (curvePoint i t))) ∧
      L (2 * Real.pi) - L 0 = 2 * Real.pi * ((if i.2 = k.2 then -1 else 0 : ℤ) : ℤ) := by
  have hc : Continuous fun t => planeVector k (curvePoint i t) := by
    refine (continuous_planeVector k).comp ?_
    exact (isLocalDiffeomorph_affineTube (by norm_num) _ _).contMDiff.continuous.comp
      (Circle.exp.continuous.prodMk continuous_const)
  have hper : planeVector k (curvePoint i (2 * Real.pi)) = planeVector k (curvePoint i 0) := by
    simp [curvePoint]
  obtain ⟨bi, a⟩ := i
  obtain ⟨bk, b⟩ := k
  have hcs := fun t => Real.sin_sq_add_cos_sq t
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    cases bi <;> cases bk <;> simp at hb hik
    · -- an ellipse about its leaf
      refine winding_of_re_pos _ hc hper (-1) Real.pi fun t => ?_
      have hx := Real.neg_one_le_cos t
      have hy := Real.cos_le_one t
      have := hcs t
      rw [curvePoint_eq]
      fin_cases a <;>
        simp [planeVector, componentCentre, componentMap, ellipseMap, Real.cos_add_pi,
          Real.sin_add_pi] <;>
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy))
          (show (0 : ℝ) ≤ 1 + Real.cos t by linarith), sq_nonneg (Real.cos t - 1 / 2)]
    · -- a leaf about its ellipse
      refine winding_of_re_pos _ hc hper (-1) (Real.pi / 2) fun t => ?_
      have hx := Real.neg_one_le_sin t
      have hy := Real.sin_le_one t
      have := hcs t
      rw [curvePoint_eq]
      fin_cases a <;>
        simp [planeVector, componentCentre, componentMap, leafMap, Real.cos_add_pi_div_two,
          Real.sin_add_pi_div_two] <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hy) (show (0 : ℝ) ≤ 1 + Real.sin t by linarith),
          sq_nonneg (Real.sin t), sq_nonneg (Real.cos t)]
  · rw [if_neg hab]
    have hre : ∀ t, 0 < (planeVector (bk, b) (curvePoint (bi, a) t)).re →
        0 < (planeVector (bk, b) (curvePoint (bi, a) t)).re * Real.cos ((0 : ℤ) * t + 0) +
          (planeVector (bk, b) (curvePoint (bi, a) t)).im * Real.sin ((0 : ℤ) * t + 0) :=
      fun t ht => by simpa using ht
    cases bi <;> cases bk <;> simp at hb <;> fin_cases a <;> fin_cases b <;> simp at hab
    all_goals
      refine winding_of_re_pos _ hc hper 0 0 fun t => hre t ?_
      have := hcs t
      rw [curvePoint_eq]
      simp [planeVector, componentCentre, componentMap, ellipseMap, leafMap]
      nlinarith [Real.neg_one_le_sin t, Real.sin_le_one t, Real.neg_one_le_cos t,
        Real.cos_le_one t, sq_nonneg (Real.cos t), sq_nonneg (Real.sin t)]

end Canon.YGraphSurgery

end
