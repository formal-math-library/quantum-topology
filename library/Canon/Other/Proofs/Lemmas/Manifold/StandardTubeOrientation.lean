import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The standard tube in stereographic coordinates

In the coordinates `(t, x, y) ↦ (exp (i t), x + i y)` the standard tube, followed by stereographic
projection, is a local homeomorphism of `ℝ³` whose derivative at the origin is a cyclic
permutation of the axes; so it preserves orientation everywhere.
-/

noncomputable section

open Filter Topology Set Metric

namespace Canon

variable {n : ℕ}

/-- The class of a continuous locally injective map is the same at all points. -/
theorem hasLocalClass_iff_of_locally_injective
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hc : Continuous f)
    (hi : ∀ p, ∃ r > 0, InjOn f (ball p r))
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (p q : EuclideanSpace ℝ (Fin n)) : HasLocalClass f p F ↔ HasLocalClass f q F := by
  refine isPreconnected_univ.induction₂
    (fun a b ↦ HasLocalClass f a F ↔ HasLocalClass f b F) (fun a _ ↦ ?_)
    (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) (mem_univ p) (mem_univ q)
  obtain ⟨r, hr, hinj⟩ := hi a
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with b hb
  exact hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball a r).isPreconnected
    hc.continuousOn hinj (mem_ball_self hr) hb

/-- The standard tube in the coordinates `(t, x, y)` and the stereographic chart. -/
def standardTubeChart (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofSphereThree (standardTubeMap (Circle.exp (v 0), ⟨v 1, v 2⟩))

theorem sub_sqrt_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2 := by
  have h : Real.sqrt (v 2 ^ 2) < Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg (v 1)])
  rw [Real.sqrt_sq_eq_abs] at h
  linarith [le_abs_self (v 2)]

/-- The chart expression in closed form. -/
theorem standardTubeChart_eq (v : EuclideanSpace ℝ (Fin 3)) :
    standardTubeChart v = !₂[Real.cos (v 0) / (Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2),
      Real.sin (v 0) / (Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2),
      v 1 / (Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2)] := by
  have hs : (0 : ℝ) < Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hd := (sub_sqrt_pos v).ne'
  have e : 1 + Complex.normSq (⟨v 1, v 2⟩ : ℂ) = 1 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [Complex.normSq_mk]; ring
  have hne := hs.ne'
  ext i
  fin_cases i <;>
    simp [standardTubeChart, ofSphereThree, standardTubeMap, SphereThree.mk', e,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    field_simp
  all_goals rw [← add_assoc]; field_simp

theorem standardTubeMap_ne_northPole (p : Circle × ℂ) :
    standardTubeMap p ≠ SphereThree.northPole := fun h => by
  have h2 := axisRadiusSq_standardTubeMap_pos p
  simp [h, axisRadiusSq, SphereThree.northPole, SphereThree.mk'] at h2

theorem continuous_standardTubeChart : Continuous standardTubeChart := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      standardTubeMap (Circle.exp (v 0), ⟨v 1, v 2⟩) :=
    continuous_standardTubeMap.comp
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : EuclideanSpace ℝ (Fin 3) =>
          (v 1, v 2)) (by fun_prop)))
  exact continuousOn_ofSphereThree.comp_continuous h fun v => standardTubeMap_ne_northPole _

theorem locally_injective_standardTubeChart (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ r > 0, InjOn standardTubeChart (ball a r) := by
  refine ⟨Real.pi, Real.pi_pos, fun u hu v hv h => ?_⟩
  have h' := isOpenEmbedding_standardTubeMap.injective
    ((toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _)).symm.trans
      ((congrArg toSphereThree h).trans
        (toSphereThree_ofSphereThree (standardTubeMap_ne_northPole _))))
  simp only [Prod.mk.injEq, Complex.ext_iff] at h'
  obtain ⟨he, h1, h2⟩ := h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hb : ∀ x ∈ ball a Real.pi, |x 0 - a 0| < Real.pi := fun x hx => by
    refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx)
    simpa using PiLp.norm_apply_le (x - a) 0
  have hlt : |u 0 - v 0| < 2 * Real.pi := by
    have hu' := hb u hu
    have hv' := hb v hv
    rw [abs_lt] at hu' hv' ⊢
    constructor <;> linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    nlinarith [Real.two_pi_pos]
  subst hm0
  ext i
  fin_cases i
  · simpa using hm
  · exact h1
  · exact h2

/-- The cyclic permutation of the axes. -/
def axesCycle : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩ : Fin 3 ≃ Fin 3)).toContinuousLinearEquiv

theorem axesCycle_apply (v : EuclideanSpace ℝ (Fin 3)) :
    axesCycle v = !₂[v 2, v 0, v 1] := by
  ext i
  fin_cases i <;> rfl

theorem det_axesCycle :
    (axesCycle : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, axesCycle_apply]

theorem hasFDerivAt_standardTubeChart :
    HasFDerivAt standardTubeChart
      (axesCycle : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (p i) 0 :=
    fun i => (p i).hasFDerivAt
  have hR : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => 1 + v 1 ^ 2 + v 2 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    refine ((((hp 1).pow 2).const_add 1).add ((hp 2).pow 2)).congr_fderiv ?_
    ext v
    simp
  have hd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      (Real.sqrt (1 + v 1 ^ 2 + v 2 ^ 2) - v 2)⁻¹) (p 2) 0 := by
    refine (((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3))
      ((hR.sqrt (by simp)).sub (hp 2)))).congr_fderiv ?_
    ext v
    simp [p]
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i <;> simp only [standardTubeChart_eq, div_eq_mul_inv, Matrix.cons_val]
  · refine ((hp 0).cos.mul hd).congr_fderiv ?_
    ext v
    simp [p, axesCycle_apply]
  · refine ((hp 0).sin.mul hd).congr_fderiv ?_
    ext v
    simp [p, axesCycle_apply]
  · refine ((hp 1).mul hd).congr_fderiv ?_
    ext v
    simp [p, axesCycle_apply]

theorem isOrientationPreservingAt_standardTubeChart (v : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt standardTubeChart v := by
  rw [isOrientationPreservingAt_iff,
    hasLocalClass_iff_of_locally_injective continuous_standardTubeChart
      locally_injective_standardTubeChart v 0, ← isOrientationPreservingAt_iff,
    isOrientationPreservingAt_iff_det_pos hasFDerivAt_standardTubeChart
      (Eventually.of_forall fun _ => continuous_standardTubeChart.continuousAt), det_axesCycle]
  exact one_pos

end Canon
