/-
Point singularities of anti-self-dual connections with values in the quaternions are removable.
-/
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.RemovableSingularity.Final
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellFill
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy
import Canon.Lemmas.WebFoams.Tetrahedral.Radial

/-!
# Removable singularities, in quaternions

An anti-self-dual connection form on a punctured ball of `ℝ⁴` with values in the imaginary
quaternions and finite energy is smooth over the centre in a gauge, which may be chosen radial.

## Main result

* `WebFoams.Tetrahedral.exists_radial_gaugeForm`: the theorem.
-/

open Set Metric MeasureTheory Filter Topology
open Gauge.CurvatureEstimates Gauge.RadialGauge Gauge.RemovableSingularity
open FurtherProofs.PropertyP
open FurtherProofs.PropertyP.Local (contDiffAt_gaugeForm exists_radialGauge formCurvature
  gaugeForm gaugeForm_apply)
open FurtherProofs.InstantonKnot.ThinCircle (gaugeForm_mul)
open scoped ContDiff Quaternion Matrix.Norms.L2Operator

noncomputable section

namespace WebFoams.Tetrahedral

/-- The coordinates of the imaginary part of a quaternion. -/
private def coord : ℍ[ℝ] →L[ℝ] Space 3 := su2Coord ∘L Quaternion.toMatrixCLM

private theorem su2Matrix_coord {q : ℍ[ℝ]} (hq : q.re = 0) :
    su2Matrix (coord q) = Quaternion.toMatrix q :=
  su2Matrix_su2Coord (Quaternion.toMatrix_mem_lieAlgebra hq)

private theorem re_lie {p q : ℍ[ℝ]} : (⁅p, q⁆ : ℍ[ℝ]).re = 0 := by
  rw [Ring.lie_def]
  simp [Quaternion.re_mul]
  ring

private theorem coord_lie {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) :
    su2Bracket.toCLM (coord p) (coord q) = coord ⁅p, q⁆ := su2Matrix.injective <| by
  rw [su2Matrix_bracket, su2Matrix_coord hp, su2Matrix_coord hq, su2Matrix_coord re_lie,
    Ring.lie_def, map_sub, map_mul, map_mul]

private theorem norm_coord {q : ℍ[ℝ]} (hq : q.re = 0) : ‖coord q‖ = ‖q‖ := by
  have h := congrArg norm (su2Matrix_coord hq)
  rw [su2Matrix.norm_map] at h
  rw [h]
  have h1 : ‖Quaternion.toMatrix q‖ * ‖Quaternion.toMatrix q‖ = ‖q‖ * ‖q‖ := by
    rw [← CStarRing.norm_star_mul_self, ← Quaternion.toMatrix_star, ← map_mul,
      Quaternion.star_mul_self, ← Quaternion.algebraMap_def, AlgHom.commutes, norm_algebraMap',
      Real.norm_of_nonneg Quaternion.normSq_nonneg, Quaternion.normSq_eq_norm_mul_self]
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h1

variable {U : Set (Space 4)} {A : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]} {x : Space 4}

private theorem re_formCurvature (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (h0 : ∀ x ∈ U, ∀ v, (A x v).re = 0) (hx : x ∈ U) (v w : Space 4) :
    (formCurvature A x v w).re = 0 := by
  have h1 (v w : Space 4) : (fderiv ℝ A x v w).re = 0 := by
    have h2 := ((hA.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h3 := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp x h2
    have h4 : (innerSL ℝ (1 : ℍ[ℝ])) ∘ (fun y => A y w) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => by simp [Quaternion.inner_def, h0 y hy]
    simpa [Quaternion.inner_def] using DFunLike.congr_fun
      (h3.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h4)) v
  simp [formCurvature, h1, re_lie]

private theorem curv_coord (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (h0 : ∀ x ∈ U, ∀ v, (A x v).re = 0) (hx : x ∈ U) (i j : Fin 4) :
    curv su2Bracket (fun i y => coord (A y (basisVec i))) i j x =
      coord (formCurvature A x (basisVec i) (basisVec j)) := by
  have h1 (i j : Fin 4) : pd i (fun y => coord (A y (basisVec j))) x =
      coord (fderiv ℝ A x (basisVec i) (basisVec j)) := by
    have h2 := coord.hasFDerivAt.comp x
      (((hA.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (basisVec j) x))
    refine (DFunLike.congr_fun h2.fderiv (basisVec i)).trans ?_
    simp
  rw [curv, formCurvature, map_add, map_sub, h1, h1, coord_lie (h0 x hx _) (h0 x hx _)]

/-- A skew array without self-dual part is minus its dual. -/
private theorem eq_neg_dualForm {F : Fin 4 → Fin 4 → Space 3} (hF : ∀ i j, F j i = -F i j)
    (h : ∀ i, selfDual F i = 0) (p q : Fin 4) : F p q = -dualForm F p q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dualForm_values hF
  have h7 (p q : Fin 4) : dualForm F q p = -dualForm F p q := by
    simp only [dualForm, ← Finset.sum_neg_distrib, ← neg_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (· • F i j) ?_
    unfold alternator
    ring
  have : IsAddTorsionFree (Space 3) := .of_module_rat _
  have h8 (p : Fin 4) : F p p = -dualForm F p p := by
    rw [self_eq_neg.1 (hF p p), self_eq_neg.1 (h7 p p), neg_zero]
  have h9 {p q : Fin 4} (h : F p q = -dualForm F p q) : F q p = -dualForm F q p := by
    rw [hF, h7, h]
  have e1 : F 0 1 = -F 2 3 := eq_neg_of_add_eq_zero_left (h 0)
  have e2 : F 0 2 = -F 3 1 := eq_neg_of_add_eq_zero_left (h 1)
  have e3 : F 0 3 = -F 1 2 := eq_neg_of_add_eq_zero_left (h 2)
  have f1 := h4.trans e1
  have f2 := h5.trans e2
  have f3 := h6.trans e3
  rw [← h1] at e1
  rw [← h2] at e2
  rw [← h3] at e3
  rw [← neg_eq_iff_eq_neg] at f1 f2 f3
  fin_cases p <;> fin_cases q
  exacts [h8 0, e1, e2, e3, h9 e1, h8 1, f3.symm, h9 f2.symm, h9 e2, h9 f3.symm, h8 2, f1.symm,
    h9 e3, f2.symm, h9 f1.symm, h8 3]

/-- **Removable singularities.**  An anti-self-dual connection form on a punctured ball with finite
energy is smooth over the centre in a radial gauge. -/
theorem exists_radial_gaugeForm {r : ℝ} (hr : 0 < r) (hA : ContDiffOn ℝ ∞ A (ball 0 r \ {0}))
    (h0 : ∀ x ∈ ball (0 : Space 4) r \ {0}, ∀ v, (A x v).re = 0)
    (hasd : ∀ x ∈ ball (0 : Space 4) r \ {0}, selfDualSq A x = 0)
    (hint : IntegrableOn (curvatureSq A) (ball 0 r \ {0})) :
    ∃ δ > 0, δ < r ∧ ∃ (u : Space 4 → ℍ[ℝ]) (B : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]),
      ContDiffOn ℝ ∞ u (ball 0 δ \ {0}) ∧ (∀ x ∈ ball (0 : Space 4) δ \ {0}, ‖u x‖ = 1) ∧
      ContDiffOn ℝ ∞ B (ball 0 δ) ∧ (∀ x ∈ ball (0 : Space 4) δ, B x x = 0 ∧ ∀ v, (B x v).re = 0) ∧
      ∀ x ∈ ball (0 : Space 4) δ \ {0}, gaugeForm u A x = B x := by
  have hU : IsOpen (ball (0 : Space 4) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set c : Fin 4 → Space 4 → Space 3 := fun i x => coord (A x (basisVec i)) with hc
  have hcs : ∀ i, ContDiffOn ℝ ∞ (c i) (ball 0 r \ {0}) := fun i =>
    coord.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have hcurv : ∀ x ∈ ball (0 : Space 4) r \ {0}, ∀ i j, curv su2Bracket c i j x =
      coord (formCurvature A x (basisVec i) (basisVec j)) := fun x hx i j =>
    curv_coord hU hA h0 hx i j
  obtain ⟨δ, hδ, hδr, u, b, hu, huU, hb, hbu⟩ := exists_gauge_extends_of_antiSelfDual
    (W := univ) isOpen_univ (G := fun i j _ => if i = j then 1 else 0)
    (H := fun i j _ => if i = j then 1 else 0) (ρ := fun _ => 1) (fun _ _ => contDiffOn_const)
    (fun _ _ => contDiffOn_const) contDiffOn_const (fun _ _ => one_ne_zero)
    (fun i j _ _ => by simp [eq_comm]) (fun x _ ξ hξ => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩)
    (fun x _ k p => by simp) (fun _ _ => rfl) rfl hr (subset_univ _) hcs
    (fun x hx p q => by
      simp only [mul_smul, ← Finset.smul_sum]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine eq_neg_dualForm (F := fun i j => curv su2Bracket c i j x)
        (fun i j => curv_swap j i x) (fun i => ?_) p q
      have h1 := pow_eq_zero_iff two_ne_zero |>.1 <| (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg _)).1 (hasd x hx) i (Finset.mem_univ i)
      simp only [selfDual, hcurv x hx, ← map_add]
      exact (congrArg coord (norm_eq_zero.1 h1)).trans (map_zero _))
    (hint.congr_fun (fun x hx => by
      rw [covNormSq_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      show _ = ‖curv su2Bracket c i j x‖ ^ 2
      rw [hcurv x hx, norm_coord (re_formCurvature hU hA h0 hx _ _)]) hU.measurableSet)
  have hV : IsOpen (ball (0 : Space 4) δ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set u₁ : Space 4 → ℍ[ℝ] := fun x => Quaternion.ofMatrixCLM (u x)
  have hu₁ : ContDiffOn ℝ ∞ u₁ (ball 0 δ \ {0}) :=
    Quaternion.ofMatrixCLM.contDiff.comp_contDiffOn hu
  have hu₁n (x : Space 4) (hx : x ∈ ball (0 : Space 4) δ \ {0}) : ‖u₁ x‖ = 1 :=
    Quaternion.norm_ofMatrixCLM (huU x hx)
  set B : Space 4 → Space 4 →L[ℝ] ℍ[ℝ] := fun x => ∑ i,
    (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).smulRight (Quaternion.ofMatrixCLM (su2Matrix (b i x)))
  have hB : ContDiffOn ℝ ∞ B (ball 0 δ) := ContDiffOn.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Space 4) ℍ[ℝ] (EuclideanSpace.proj i) ∘L
      Quaternion.ofMatrixCLM ∘L su2Matrix.toContinuousLinearMap).contDiff.comp_contDiffOn (hb i)
  have hB0 (x v : Space 4) : (B x v).re = 0 := by
    have h1 (w : Space 3) : (Quaternion.ofMatrixCLM (su2Matrix w)).re = 0 := by
      simp [Quaternion.ofMatrixCLM_parts, su2Matrix_apply, SU2Rep.su2Mat]
    simp [B, Fin.sum_univ_four, h1]
  have huB : ∀ x ∈ ball (0 : Space 4) δ \ {0}, gaugeForm u₁ A x = B x := fun x hx => by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => ?_)
    have h1 : u =ᶠ[𝓝 x] Quaternion.toMatrixCLM ∘ u₁ := eventually_of_mem (hV.mem_nhds hx)
      fun y hy => (Quaternion.toMatrix_ofMatrixCLM (huU y hy)).symm
    have h2 : fderiv ℝ u x (basisVec i) = Quaternion.toMatrix (fderiv ℝ u₁ x (basisVec i)) :=
      DFunLike.congr_fun ((Quaternion.toMatrixCLM.hasFDerivAt.comp x ((hu₁.differentiableOn
        (by simp)).differentiableAt (hV.mem_nhds hx)).hasFDerivAt).congr_of_eventuallyEq h1).fderiv
          (basisVec i)
    have h3 : Quaternion.toMatrix (gaugeForm u₁ A x (basisVec i)) = su2Matrix (b i x) := by
      rw [← hbu i x hx, transformed, h2,
        su2Matrix_coord (h0 x ⟨ball_subset_ball hδr.le hx.1, hx.2⟩ _), gaugeForm_apply, map_add,
        map_mul, map_mul, map_mul, ← star_eq_inv_of_norm (hu₁n x hx), Quaternion.toMatrix_star,
        Quaternion.toMatrix_ofMatrixCLM (huU x hx)]
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine ((Quaternion.ofMatrixCLM_toMatrix _).symm.trans
      (congrArg Quaternion.ofMatrixCLM h3)).trans ?_
    simp [B]
  obtain ⟨g, hg, hg1, hgr⟩ := exists_radialGauge hB fun x _ => hB0 x
  have hg0 (x : Space 4) (hx : x ∈ ball (0 : Space 4) δ) : g x ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hg1 x hx])
  have hgd (x : Space 4) (hx : x ∈ ball (0 : Space 4) δ) : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨δ, hδ, hδr, fun x => u₁ x * g x, gaugeForm g B, hu₁.mul (hg.mono sdiff_subset),
    fun x hx => by rw [norm_mul, hu₁n x hx, hg1 x hx.1, one_mul], fun x hx => ?_,
    fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact (contDiffAt_gaugeForm (hg.contDiffAt (isOpen_ball.mem_nhds hx)) (hg0 x hx)
      (hB.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  · exact norm_le_zero_iff.1 (hgr x hx x 0 fun y _ => by simp [formCurvature, Ring.lie_def])
  · exact re_gaugeForm (hB0 x) (hgd x hx) (eventually_of_mem (isOpen_ball.mem_nhds hx) hg1)
  · rw [gaugeForm_mul ((hu₁.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx))
      (hgd x hx.1) (norm_ne_zero_iff.1 (by simp [hu₁n x hx]))]
    exact ContinuousLinearMap.ext fun v => by rw [gaugeForm_apply g, huB x hx, gaugeForm_apply]

end WebFoams.Tetrahedral
