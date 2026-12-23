/-
The cubic integral over the prism swept by a path of decorated triangles.
-/
import Canon.Lemmas.Ptolemy.Hexagon.EdgeEnds
import Canon.Lemmas.Ptolemy.Hexagon.Quadruple

/-!
# The cubic integral of the prism over a path of faces

The prism over a path of translations `g` and logarithms `L` consists of a cube for each edge and
a half cube for each triangle of the cap. By the formula of Polyakov and Wiegmann the integral of
the cubic density over a cube reduces to its faces: the far side gives the pairing of the edge
swept along the path, the two ends of the path give phases, the ends of the edge give the
hexagon form, and what is left where the logarithms vanish cancels against the cap.

## Main definitions

* `Ptolemy.facePrismIntegral`.

## Main results

* `Ptolemy.facePrismIntegral_eq`.
-/

noncomputable section

open MeasureTheory Matrix Finset SingularSubdivision CubeTriangulation
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

open Jet

variable {n : ℕ}

lemma integral_integral_sub {f h : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hh : Continuous (Function.uncurry h)) :
    ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (f u t - h u t) =
      (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f u t) -
        ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, h u t := by
  have hi : ∀ {f : ℝ → ℝ → ℂ}, Continuous (Function.uncurry f) → ∀ u,
      IntervalIntegrable (f u) volume 0 1 := fun hf u =>
    (hf.comp (Continuous.prodMk_right u)).intervalIntegrable _ _
  simp only [intervalIntegral.integral_sub (hi hf _) (hi hh _)]
  exact intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
      ).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh 0 1
      ).intervalIntegrable _ _)

lemma sum_zsmul_integral_integral {ι : Type*} [Fintype ι] (c : ι → ℤ) (f : ι → ℝ → ℝ → ℂ)
    (hf : ∀ i, Continuous (Function.uncurry (f i))) :
    ∑ i, c i • ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f i u t =
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ∑ i, c i • f i u t := by
  simp only [zsmul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u t => (c i : ℂ) * f i u t) (continuous_const.mul (hf i)) 0 1
      ).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show _ = ∫ t in (0 : ℝ)..1, ∑ i, (c i : ℂ) * f i u t
  exact (intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_const.mul ((hf i).comp (Continuous.prodMk_right u))).intervalIntegrable 0 1).symm

/-- The pairing of a function of `u` and one of `t`, integrated over the square. -/
lemma integral_integral_apply_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (T : Matrix (Fin n) (Fin n) ℂ →L[ℝ] V)
    {a k : ℝ → Matrix (Fin n) (Fin n) ℂ} (ha : Continuous a) (hk : Continuous k) :
    ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, T (a u * k t) =
      T ((∫ u in (0 : ℝ)..1, a u) * ∫ t in (0 : ℝ)..1, k t) := by
  have h : ∀ u, ∫ t in (0 : ℝ)..1, T (a u * k t) = T (a u * ∫ t in (0 : ℝ)..1, k t) := fun u =>
    (T.comp (ContinuousLinearMap.mul ℝ _ (a u))).intervalIntegral_comp_comm
      (hk.intervalIntegrable (μ := volume) 0 1)
  simp only [h]
  exact (T.comp ((ContinuousLinearMap.mul ℝ _).flip (∫ t in (0 : ℝ)..1, k t))
    ).intervalIntegral_comp_comm (ha.intervalIntegrable (μ := volume) 0 1)

variable (g : Family n 1) (L : ℝ → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L)

/-- The cubic density integrated over the prism over a path of faces. -/
def facePrismIntegral : ℂ :=
  ∑ e : Edge, e.sign • Cubic.cubeIntegral
      (Cubic.density (Gauge.traceCLM n) (prismCube g L hL e).val (prismCube g L hL e).inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2)) +
    ∑ j, capCoeff n j • ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      Cubic.density (Gauge.traceCLM n) (prismCap g j).val (prismCap g j).inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2) ![u, s, t]

/-- **The cubic integral of the prism over a path of faces**: the pairings of the swept edges,
less the change of the phase and the integrated hexagon form. -/
theorem facePrismIntegral_eq :
    facePrismIntegral g L hL =
      (∑ e : Edge, e.sign • ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Gauge.traceCLM n
          (deriv (fun r => edgeFactor (L u) e r) t * (edgeFactor (L u) e t)⁻¹ *
            ((g.val ![u] * edgeBase (L u) e)⁻¹ *
              deriv (fun r => g.val ![r] * edgeBase (L r) e) u))) -
        (facePhase (L 1) - facePhase (L 0)) -
        ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (-2 * faceForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (L r) ![a, b, c]) u,
              faceLog (L u) ![a, b, c]]) n +
            sideForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (L r) ![a, b, c]) u,
              faceLog (L u) ![a, b, c]]) n) := by
  set T := Gauge.traceCLM n
  have hT : ∀ a b, T (a * b) = T (b * a) := fun a b => Matrix.trace_mul_comm a b
  have hP : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x 1 • L (x 0) := contDiff_prismLog L hL
  set A : Edge → Family n 3 := fun e => Family.ofFun
    (fun x => g.val ![x 0] * edgeBase (x 1 • L (x 0)) e)
    ((g.contDiff.comp (contDiff_firstCoord (m := 2))).mul (contDiff_edgeBase hP e))
    fun x => by rw [det_mul, det_edgeBase, mul_one]; exact (g.toMap _).2
  set γ : Edge → Family n 3 := fun e => Family.ofFun
    (fun x => edgeFactor (x 1 • L (x 0)) e (x 2))
    (contDiff_edgeFactor hP (contDiff_apply ℝ ℝ 2) e) fun _ => det_edgeFactor _ _ _
  have hAv : ∀ e x, (A e).val x = g.val ![x 0] * edgeBase (x 1 • L (x 0)) e := fun _ _ => rfl
  have hγv : ∀ e x, (γ e).val x = edgeFactor (x 1 • L (x 0)) e (x 2) := fun _ _ => rfl
  have hval : ∀ e, (prismCube g L hL e).val = fun x => (A e).val x * (γ e).val x := fun e =>
    funext fun x => (Matrix.mul_assoc _ _ _).symm
  have hinv : ∀ e, (prismCube g L hL e).inv = fun x => (γ e).inv x * (A e).inv x := fun e =>
    funext fun x => by
      have h := ((A e).isInversePair.mul (γ e).isInversePair).mul_inv x
      have h' : (A e).val x * (γ e).val x = (prismCube g L hL e).val x := (congrFun (hval e) x).symm
      rw [h'] at h
      exact left_inv_eq_right_inv ((prismCube g L hL e).isInversePair.inv_mul x) h
  -- the cubes
  have hcube : ∀ e, Cubic.cubeIntegral (Cubic.density T (prismCube g L hL e).val
      (prismCube g L hL e).inv (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2)) =
      (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, 1, t] -
            Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, 0, t])) -
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 1 ![1, s, t] -
            Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 1 ![0, s, t])) -
        ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          Cubic.endTerm T (A e).val (A e).inv (γ e).val (γ e).inv ![u, s, 1] := fun e => by
    rw [hval, hinv]
    refine Cubic.integral_density_mul T (A e).isInversePair (γ e).isInversePair hT (fun x => ?_)
      (fun u s => by simp [hγv, edgeFactor_zero]) fun x => ?_
    · rw [Cubic.fderiv_apply_coordVec ((A e).isInversePair.differentiableAt x)]
      simp [hAv]
    · obtain ⟨k, _ | _⟩ := e
      · exact traceCLM_commutator_eq_zero (γ := (γ (k, false)).val)
          (fun y => isUnitriangular_edgeFactor_short _ k _) (γ (k, false)).isInversePair _ _ _ x
      · have h2 : ∀ i : Fin 3, i ≠ 2 →
            fderiv ℝ (fun y : Fin 3 → ℝ => y 2) x (Cubic.coordVec i) = 0 := fun i hi => by
          rw [(hasFDerivAt_apply (𝕜 := ℝ) 2 x).fderiv]
          simp [Cubic.coordVec, hi.symm]
        have h := commute_rightD_longSeg
          (L := fun y : Fin 3 → ℝ =>
            sideLog (y 1 • L (y 0)) (k.succAbove (0 : Fin 2)) (k.succAbove (1 : Fin 2)))
          (T := fun y : Fin 3 → ℝ => y 2) ((contDiff_sideLog _ _).comp hP) (contDiff_apply ℝ ℝ 2)
          (γ (k, true)).isInversePair.mul_inv (h2 0 (by decide)) (h2 1 (by decide))
        refine (congrArg T (congrArg (Cubic.rightD (γ (k, true)).val (γ (k, true)).inv
          (Cubic.coordVec 2) x * ·) h)).trans ?_
        rw [mul_zero, map_zero]
  -- continuity of the terms
  have hside : ∀ e i, Continuous (Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv i) :=
    fun e i => T.continuous.comp
      (((γ e).isInversePair.contDiff_rightD _).continuous.mul
        ((A e).isInversePair.contDiff_leftD _).continuous)
  have hend : ∀ e, Continuous (Cubic.endTerm T (A e).val (A e).inv (γ e).val (γ e).inv) := fun e =>
    (T.continuous.comp (((A e).isInversePair.contDiff_leftD _).continuous.mul
      ((γ e).isInversePair.contDiff_rightD _).continuous)).sub
      (T.continuous.comp (((A e).isInversePair.contDiff_leftD _).continuous.mul
        ((γ e).isInversePair.contDiff_rightD _).continuous))
  have hu : ∀ e c, Continuous (Function.uncurry fun u t =>
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, c, t]) := fun e c =>
    (hside e 0).comp (by fun_prop)
  have hs : ∀ e c, Continuous (Function.uncurry fun s t =>
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 1 ![c, s, t]) := fun e c =>
    (hside e 1).comp (by fun_prop)
  -- the sides
  have e0 : ∀ u c t r : ℝ, Function.update (![u, c, t] : Fin 3 → ℝ) 0 r = ![r, c, t] :=
    fun u c t r => by funext l; fin_cases l <;> simp
  have e1 : ∀ u c t r : ℝ, Function.update (![u, c, t] : Fin 3 → ℝ) 1 r = ![u, r, t] :=
    fun u c t r => by funext l; fin_cases l <;> simp
  have e2 : ∀ u c t r : ℝ, Function.update (![u, c, t] : Fin 3 → ℝ) 2 r = ![u, c, r] :=
    fun u c t r => by funext l; fin_cases l <;> simp
  have hside0 : ∀ e (u c t : ℝ),
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, c, t] =
        T (deriv (fun r => edgeFactor (c • L u) e r) t * (edgeFactor (c • L u) e t)⁻¹ *
          ((g.val ![u] * edgeBase (c • L u) e)⁻¹ *
            deriv (fun r => g.val ![r] * edgeBase (c • L r) e) u)) := fun e u c t => by
    rw [Cubic.sideTerm_eq_deriv T (A e).isInversePair (γ e).isInversePair, Family.inv_eq,
      Family.inv_eq]
    simp only [e0, e2, hAv, hγv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  have hfar : ∀ e, (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, 1, t]) =
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, T (deriv (fun r => edgeFactor (L u) e r) t *
        (edgeFactor (L u) e t)⁻¹ * ((g.val ![u] * edgeBase (L u) e)⁻¹ *
          deriv (fun r => g.val ![r] * edgeBase (L r) e) u)) := fun e => by
    simp only [hside0, one_smul]
  have hphase : ∀ e (c s t : ℝ),
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 1 ![c, s, t] =
        edgePhase (L c) e s t := fun e c s t => by
    rw [Cubic.sideTerm_eq_deriv T (A e).isInversePair (γ e).isInversePair, Family.inv_eq,
      Family.inv_eq, edgePhase]
    simp only [e1, e2, hAv, hγv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hd : DifferentiableAt ℝ (fun r : ℝ => edgeBase (r • L c) e) s :=
      ((contDiff_edgeBase (contDiff_id.smul contDiff_const) e).differentiable
        (by simp)).differentiableAt
    rw [deriv_const_mul _ hd, Matrix.mul_inv_rev, Matrix.mul_assoc ((edgeBase _ _)⁻¹),
      nonsing_inv_mul_cancel_left _ _ (show IsUnit (g.val ![c]).det from
        isUnit_iff_ne_zero.2 (ne_of_eq_of_ne (g.toMap ![c]).2 one_ne_zero))]
  -- where the logarithms vanish
  set a : ℝ → Matrix (Fin n) (Fin n) ℂ := fun u => (g.val ![u])⁻¹ * deriv (fun r => g.val ![r]) u
  set k : Edge → ℝ → Matrix (Fin n) (Fin n) ℂ := fun e t =>
    deriv (fun r => (segmentFamily (0 : FaceIndex n → ℂ) e).val ![r]) t *
      ((segmentFamily (0 : FaceIndex n → ℂ) e).val ![t])⁻¹
  have hlog : ∀ F : Family n 1, Continuous (fun u => (F.val ![u])⁻¹) ∧
      Continuous (fun u => deriv (fun r => F.val ![r]) u) := fun F => by
    constructor
    · simp only [← Family.inv_eq]
      exact F.contDiff_inv.continuous.comp (by fun_prop)
    · simp only [(F.hasDerivAt_vecCons _).deriv]
      exact ((F.contDiff.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have ha : Continuous a := (hlog g).1.mul (hlog g).2
  have hk : ∀ e, Continuous (k e) := fun e =>
    (hlog (segmentFamily (0 : FaceIndex n → ℂ) e)).2.mul
      (hlog (segmentFamily (0 : FaceIndex n → ℂ) e)).1
  have hzero : ∀ e, (∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      Cubic.sideTerm T (A e).val (A e).inv (γ e).val (γ e).inv 0 ![u, 0, t]) =
      T ((∫ u in (0 : ℝ)..1, a u) * pathDlog (cubeChain (segmentFamily 0 e).toMap)) := fun e => by
    rw [pathDlog_cubeChain, ← integral_integral_apply_mul T ha (hk e)]
    refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun t _ => ?_
    show _ = T (a u * k e t)
    rw [hside0]
    simp only [a, k, segmentFamily, val_edgeFamily, edgeMat, Matrix.cons_val_zero, zero_smul]
    have hγd : DifferentiableAt ℝ (fun r => edgeFactor (0 : FaceIndex n → ℂ) e r) t :=
      ((contDiff_edgeFactor contDiff_const contDiff_id e).differentiable
        (by simp)).differentiableAt
    rw [deriv_mul_const (g.hasDerivAt_vecCons u).differentiableAt, deriv_const_mul _ hγd,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [← Matrix.mul_assoc]
    rw [hT]
    simp only [← Matrix.mul_assoc]
    rw [hT]
    simp only [← Matrix.mul_assoc]
    rw [hT]
    simp only [← Matrix.mul_assoc]
  have hcap : ∀ j, (∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
      Cubic.density T (prismCap g j).val (prismCap g j).inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2) ![u, s, t]) =
      T ((∫ u in (0 : ℝ)..1, a u) *
        pathDlog (sbdry _ 1 (triangleChain (capTriangle n j).toMap))) := fun j =>
    integral_density_sweep g (capTriangle n j) (prismCap g j) fun x => rfl
  have hcancel : ∑ j, capCoeff n j •
      T ((∫ u in (0 : ℝ)..1, a u) * pathDlog (sbdry _ 1 (triangleChain (capTriangle n j).toMap))) =
      ∑ e : Edge, e.sign • T ((∫ u in (0 : ℝ)..1, a u) *
        pathDlog (cubeChain (segmentFamily (0 : FaceIndex n → ℂ) e).toMap)) := by
    simp only [← map_zsmul, ← mul_smul_comm, ← map_sum, ← Finset.mul_sum]
    exact congrArg (fun z => T ((∫ u in (0 : ℝ)..1, a u) * pathDlog z))
      (sbdry_capChain (n := n))
  -- the ends
  have hform : ∑ e : Edge, e.sign • (∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      Cubic.endTerm T (A e).val (A e).inv (γ e).val (γ e).inv ![u, s, 1]) =
      ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          (-2 * faceForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (L r) ![a, b, c]) u,
              faceLog (L u) ![a, b, c]]) n +
            sideForm (fun a b c => ![(s : ℂ) * deriv (fun r => faceLog (L r) ![a, b, c]) u,
              faceLog (L u) ![a, b, c]]) n) := by
    rw [sum_zsmul_integral_integral _
      (fun e u s => Cubic.endTerm T (A e).val (A e).inv (γ e).val (γ e).inv ![u, s, 1])
      fun e => (hend e).comp (by fun_prop)]
    exact intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun s _ =>
      sum_sign_smul_endTerm g L hL A γ hAv hγv u s
  rw [facePrismIntegral, show Gauge.traceCLM n = T from rfl]
  simp only [hcube, hcap, hcancel, integral_integral_sub (hu _ 1) (hu _ 0),
    integral_integral_sub (hs _ 1) (hs _ 0)]
  simp only [hfar, hzero, hphase, ← hform, facePhase, smul_sub, Finset.sum_sub_distrib]
  ring

end Ptolemy

end
