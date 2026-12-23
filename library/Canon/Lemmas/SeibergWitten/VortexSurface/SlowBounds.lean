/-
Solutions of quadratic equations on a three-manifold with slow directions.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.NearbySolution
import Canon.Lemmas.SeibergWitten.VortexLine.QuadraticIteration
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart

/-!
# Quadratic equations with slow directions

Vortices along curves in a three-manifold move easily, so the linearised Seiberg-Witten equations
have an inverse with large norm. But it is large on slow values only, and the slow part of a product
of two variations is small if their fast parts are small. So there are solutions near an approximate
solution, with estimates for the fast part of the difference.

## Main definitions

* `SeibergWitten.VortexSurface.slowNorm`: the norm in which the slow part has a large weight.
* `SeibergWitten.VortexSurface.HasSlowBounds`: the estimates for the linearised equations.

## Main result

* `SeibergWitten.VortexSurface.HasSlowBounds.exists_add_eq_zero`: the solution.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FarTopology.InstantonClosed hiding imPart
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

section Values

variable {v m n : Fin 3 → ℝ}

/-- The quadratic part of the equations as a bilinear map of the values. -/
def quadraticBilin (n : Fin 3 → ℝ) : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  (LinearMap.mk₂ ℝ (pathQuadratic n)
    (fun V V' W => by
      simp only [pathQuadratic, WithLp.add_snd, WithLp.add_fst, add_mul, mul_add, star_add,
        ← WithLp.toLp_add, Prod.mk_add_mk]
      congr 2 <;> module)
    (fun c V W => by
      simp only [pathQuadratic, WithLp.smul_snd, WithLp.smul_fst, Quaternion.star_smul, add_mul,
        smul_mul_assoc, mul_smul_comm, ← WithLp.toLp_smul, Prod.smul_mk]
      exact congrArg _ (Prod.ext (by module) (by module)))
    (fun V W W' => by
      simp only [pathQuadratic, WithLp.add_snd, WithLp.add_fst, add_mul, mul_add, star_add,
        ← WithLp.toLp_add, Prod.mk_add_mk]
      congr 2 <;> module)
    (fun c V W => by
      simp only [pathQuadratic, WithLp.smul_snd, WithLp.smul_fst, Quaternion.star_smul, add_mul,
        smul_mul_assoc, mul_smul_comm, ← WithLp.toLp_smul, Prod.smul_mk]
      exact congrArg _ (Prod.ext (by module) (by module)))).toContinuousBilinearMap

theorem quadraticBilin_apply (n : Fin 3 → ℝ) (V W : SpinorPair) :
    quadraticBilin n V W = pathQuadratic n V W := rfl

theorem contMDiff_quadraticBilin {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair) ∞
      fun y => quadraticBilin (n y) := by
  refine contMDiff_clm_of_apply fun V => contMDiff_clm_of_apply fun W => ?_
  let A : ℍ[ℝ] →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
    { toFun := fun q => WithLp.toLp 2
        (-(1 / 4 : ℝ) • (V.snd * q * star W.snd + W.snd * q * star V.snd),
          (1 / 2 : ℝ) • ((V.fst * W.snd + W.fst * V.snd) * q))
      map_add' := fun q q' => by
        simp only [mul_add, add_mul, ← WithLp.toLp_add, Prod.mk_add_mk]
        exact congrArg _ (Prod.ext (by module) (by module))
      map_smul' := fun c q => by
        simp only [mul_smul_comm, smul_mul_assoc, ← WithLp.toLp_smul, Prod.smul_mk,
          RingHom.id_apply]
        exact congrArg _ (Prod.ext (by module) (by module)) }
  exact A.contMDiff.comp (imQCLM.contMDiff.comp hn)

variable (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m ≤ 1) (hn : n ⬝ᵥ n = 1) (V W : SpinorPair)

include hv hm hn

private theorem norm_slowPart_le : ‖slowPart v m n V‖ ≤ ‖V‖ := by
  simpa [slowHalf] using norm_slowHalf_le hv.le hm hn.le 1 V

omit hv hm in
/-- The size of the quadratic part. -/
theorem norm_pathQuadratic_le_mul : ‖pathQuadratic n V W‖ ≤ 2 * (‖V‖ * ‖W‖) := by
  have h0 (a b : ℍ[ℝ]) : ‖(WithLp.toLp 2 (a, b) : SpinorPair)‖ ≤ ‖a‖ + ‖b‖ := by
    have h := norm_add_le (WithLp.toLp 2 (a, 0) : SpinorPair) (WithLp.toLp 2 (0, b))
    rwa [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
      zero_add] at h
  have h1 := norm_add_le (V.snd * imQ n * star W.snd) (W.snd * imQ n * star V.snd)
  have h2 := norm_add_le (V.fst * W.snd) (W.fst * V.snd)
  have h5 : ‖(-(1 / 4) : ℝ)‖ = 1 / 4 ∧ ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  simp only [norm_mul, norm_star, norm_imQ hn, mul_one] at h1 h2
  refine (h0 _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_imQ hn, h5.1, h5.2]
  have h9 : 0 ≤ ‖V‖ * ‖W‖ := by positivity
  have h6 := mul_le_mul (WithLp.norm_snd_le _ V) (WithLp.norm_snd_le _ W) (norm_nonneg _)
    (norm_nonneg _)
  have h7 := mul_le_mul (WithLp.norm_fst_le _ V) (WithLp.norm_snd_le _ W) (norm_nonneg _)
    (norm_nonneg _)
  have h8 := mul_le_mul (WithLp.norm_fst_le _ W) (WithLp.norm_snd_le _ V) (norm_nonneg _)
    (norm_nonneg _)
  linarith

/-- The slow part of the quadratic part is small if one factor has a small fast part. -/
theorem norm_smul_slowValue_pathQuadratic_le {c : ℝ} (hc : c ∈ Icc 0 1) :
    ‖c • slowValue v m n (pathQuadratic n V W)‖ ≤
      2 * (‖V‖ * ‖W - c • slowPart v m n W‖ + ‖V - c • slowPart v m n V‖ * ‖W‖) := by
  have h1 (V : SpinorPair) : ‖c • (V - slowPart v m n V)‖ ≤ ‖V - c • slowPart v m n V‖ := by
    have h2 := norm_slowPart_le hv hm hn V
    have h3 := real_inner_le_norm V (slowPart v m n V)
    have h4 : ⟪V, slowPart v m n V⟫ ≤ ‖V‖ ^ 2 := by
      rw [sq]
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_smul, mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, mul_pow,
      real_inner_smul_right, Real.norm_of_nonneg hc.1]
    have h5 : 0 ≤ (1 - c) * c * (‖V‖ ^ 2 - ⟪V, slowPart v m n V⟫) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hc.2) hc.1) (sub_nonneg.2 h4)
    have h6 : 0 ≤ (1 - c) ^ 2 * ‖V‖ ^ 2 := by positivity
    linarith
  have h2 := norm_slowPart_le hv hm hn V
  have h3 := norm_slowPart_le hv hm hn W
  have h4 : c • slowValue v m n (pathQuadratic n V W) =
      pathQuadratic n (slowPart v m n V) (c • (W - slowPart v m n W)) +
        pathQuadratic n (c • (V - slowPart v m n V)) (slowPart v m n W) := by
    rw [slowValue_pathQuadratic hv hn, smul_add]
    simp only [← quadraticBilin_apply, map_smul, _root_.smul_apply]
  rw [h4, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_pathQuadratic_le_mul hn _ _).trans ?_)
    ((norm_pathQuadratic_le_mul hn _ _).trans ?_))
  · gcongr
    exact h1 W
  · gcongr
    exact h1 V

omit hv hm hn in
/-- The change of the extended Hessian if the variation `V` is added to a pair. -/
def shiftTerm (n : Fin 3 → ℝ) (V W : SpinorPair) : SpinorPair :=
  massTerm (V.snd * imQ n) W + WithLp.toLp 2 (0, V.fst * W.snd * imQ n)

omit hv hm in
theorem norm_shiftTerm_le : ‖shiftTerm n V W‖ ≤ 4 * (‖V‖ * ‖W‖) := by
  have h1 : ‖massTerm (V.snd * imQ n) W‖ = ‖V.snd‖ * ‖W‖ := by
    have h2 := norm_massTerm_sq (V.snd * imQ n) W
    rwa [norm_mul, norm_imQ hn, mul_one, ← mul_pow, sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h2
  refine (norm_add_le _ _).trans ?_
  rw [h1, WithLp.norm_toLp_snd, norm_mul, norm_mul, norm_imQ hn, mul_one]
  have h2 := mul_le_mul_of_nonneg_right (WithLp.norm_snd_le _ V) (norm_nonneg W)
  have h3 := mul_le_mul (WithLp.norm_fst_le _ V) (WithLp.norm_snd_le _ W) (norm_nonneg _)
    (norm_nonneg _)
  linarith [mul_nonneg (norm_nonneg V) (norm_nonneg W)]

omit hm hn in
/-- The slow part of the change of the extended Hessian is that of the quadratic part. -/
theorem slowValue_shiftTerm :
    slowValue v m n (shiftTerm n V W) = (2 : ℝ) • slowValue v m n (pathQuadratic n V W) := by
  have h1 : shiftTerm n V W = (2 : ℝ) • pathQuadratic n V W +
      WithLp.toLp 2 (((W.snd * star (V.snd * imQ n)).re : ℍ[ℝ]), 0) := by
    rw [shiftTerm, massTerm_apply, pathQuadratic, ← WithLp.toLp_smul, ← WithLp.toLp_add,
      ← WithLp.toLp_add]
    refine congrArg _ (Prod.ext ?_ ?_)
    · ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    · simp only [Prod.mk_add_mk, Prod.smul_mk, add_mul, smul_add, mul_assoc]
      module
  have h2 (r : ℝ) : slowValue v m n (WithLp.toLp 2 ((r : ℍ[ℝ]), 0)) = 0 := by
    have h3 : imQ v * (r : ℍ[ℝ]) * imQ v = -r := by
      rw [← Quaternion.coe_commutes, mul_assoc, imQ_mul_self_of_dotProduct_self hv, mul_neg_one]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change betaPart v v (r : ℍ[ℝ]) = 0
      rw [betaPart, h3, add_neg_cancel, smul_zero]
    · change betaPart m n 0 = 0
      simp [betaPart]
  rw [h1, (isLinearMap_slowValue _ _ _).map_add, (isLinearMap_slowValue _ _ _).map_smul, h2,
    add_zero]

end Values

variable {Y : Type*} [TopologicalSpace Y] (v m n : Y → Fin 3 → ℝ) (χ : Y → ℝ)

/-- The fields on the three-manifold that determine the slow parts: the field `v`, the tangent
planes `m`, the direction `n` and a cut-off function. -/
structure IsSlowFrame : Prop where
  continuous_field : Continuous v
  continuous_plane : Continuous m
  continuous_direction : Continuous n
  continuous_cutoff : Continuous χ
  dotProduct_field (y : Y) : v y ⬝ᵥ v y = 1
  dotProduct_plane_le (y : Y) : m y ⬝ᵥ m y ≤ 1
  dotProduct_direction (y : Y) : n y ⬝ᵥ n y = 1
  cutoff_mem (y : Y) : χ y ∈ Icc 0 1

/-- The fast part of a variation on the three-manifold. -/
def fastPart (V : Y → SpinorPair) (y : Y) : SpinorPair :=
  V y - χ y • slowPart (v y) (m y) (n y) (V y)

variable {v m n χ}

omit [TopologicalSpace Y] in
theorem fastPart_add (V W : Y → SpinorPair) :
    fastPart v m n χ (V + W) = fastPart v m n χ V + fastPart v m n χ W := by
  funext y
  simp only [fastPart, Pi.add_apply, (isLinearMap_slowPart _ _ _).map_add, smul_add]
  abel

omit [TopologicalSpace Y] in
theorem fastPart_smul (c : ℝ) (V : Y → SpinorPair) :
    fastPart v m n χ (c • V) = c • fastPart v m n χ V := by
  funext y
  simp only [fastPart, Pi.smul_apply, (isLinearMap_slowPart _ _ _).map_smul, smul_sub,
    smul_comm c (χ y)]

theorem IsSlowFrame.norm_fastPart_le (h : IsSlowFrame v m n χ) (V : Y → SpinorPair) (y : Y) :
    ‖fastPart v m n χ V y‖ ≤ 2 * ‖V y‖ := by
  have h1 : ‖χ y • slowPart (v y) (m y) (n y) (V y)‖ ≤ 1 * ‖V y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem y).1]
    exact mul_le_mul (h.cutoff_mem y).2 (norm_slowPart_le (h.dotProduct_field y)
      (h.dotProduct_plane_le y) (h.dotProduct_direction y) _) (norm_nonneg _) zero_le_one
  exact (norm_sub_le _ _).trans (by linarith)

theorem IsSlowFrame.continuous_fastPart (h : IsSlowFrame v m n χ) {V : Y → SpinorPair}
    (hV : Continuous V) : Continuous (fastPart v m n χ V) :=
  hV.sub (h.continuous_cutoff.smul (continuous_slowPart h.continuous_field h.continuous_plane
    h.continuous_direction hV))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v m n χ)

/-- The norm of a value of the linearised equations on the three-manifold. The fast part has the
weight `ε`. -/
def slowNorm (ε : ℝ) (F : Y → SpinorPair) : ℝ :=
  meanNorm e (fun y => χ y • slowValue (v y) (m y) (n y) (F y)) + ε * meanNorm e F

/-- **Estimates with slow directions** for an operator `D` on the three-manifold and its adjoint
`D'`. The width of the vortices is `l ^ (-8)`. -/
structure HasSlowBounds (c l : ℝ) (D D' : (Y → SpinorPair) → Y → SpinorPair) : Prop
    extends IsSlowFrame v m n χ where
  abs_inner_le (F U : Y → SpinorPair) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ F)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ U) :
    |∫ y, ⟪F y, U y⟫ ∂frameVolume e| ≤ c * slowNorm v m n χ e (l ^ 2)⁻¹ F * meanNorm e (D' U)
  l4Norm_sq_le (V : Y → SpinorPair) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
    l4Norm e V ^ 2 ≤ c * (l ^ 8 * meanNorm e V * (meanNorm e V + meanNorm e (D V)) +
      meanNorm e (D V) ^ 2)
  l4Norm_fastPart_le (V : Y → SpinorPair) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
    l4Norm e (fastPart v m n χ V) ≤ c * (meanNorm e V + meanNorm e (D V))

variable {v m n χ e}

theorem slowNorm_nonneg {ε : ℝ} (hε : 0 ≤ ε) (F : Y → SpinorPair) : 0 ≤ slowNorm v m n χ e ε F :=
  add_nonneg ENNReal.toReal_nonneg (mul_nonneg hε ENNReal.toReal_nonneg)

variable [CompactSpace Y]

section Quadratic

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

theorem IsSlowFrame.slowNorm_le (h : IsSlowFrame v m n χ) {F : Y → SpinorPair} (hF : Continuous F)
    {ε : ℝ} (hε : ε ≤ 1) : slowNorm v m n χ e ε F ≤ 2 * meanNorm e F := by
  have h1 := meanNorm_le_mul he (f := fun y => χ y • slowValue (v y) (m y) (n y) (F y)) hF
    zero_le_one fun y => by
      have h2 := norm_slowHalf_le (h.dotProduct_field y).le (h.dotProduct_plane_le y)
        (h.dotProduct_direction y).le (-1) (F y)
      rw [slowHalf, if_neg (by norm_num)] at h2
      rw [norm_smul, Real.norm_of_nonneg (h.cutoff_mem y).1]
      exact mul_le_mul (h.cutoff_mem y).2 h2 (norm_nonneg _) zero_le_one
  have h2 : 0 ≤ meanNorm e F := ENNReal.toReal_nonneg
  rw [slowNorm]
  nlinarith

/-- Bilinear terms are small if the fast parts are small. -/
theorem IsSlowFrame.slowNorm_le_of_norm_le (h : IsSlowFrame v m n χ) {V W F : Y → SpinorPair}
    (hV : Continuous V) (hW : Continuous W) {ε : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ y, ‖F y‖ ≤ 4 * (‖V y‖ * ‖W y‖)) (hF' : ∀ y, ‖χ y • slowValue (v y) (m y) (n y) (F y)‖ ≤
      4 * (‖V y‖ * ‖fastPart v m n χ W y‖ + ‖fastPart v m n χ V y‖ * ‖W y‖)) :
    slowNorm v m n χ e ε F ≤
      4 * (l4Norm e V * l4Norm e (fastPart v m n χ W) + l4Norm e (fastPart v m n χ V) * l4Norm e W +
        ε * (l4Norm e V * l4Norm e W)) := by
  have hV' := h.continuous_fastPart hV
  have hW' := h.continuous_fastPart hW
  have h1 := meanNorm_le_l4Norm_mul he hV hW zero_le_four hF
  have h2 : meanNorm e (fun y => χ y • slowValue (v y) (m y) (n y) (F y)) ≤
      4 * (l4Norm e V * l4Norm e (fastPart v m n χ W) +
        l4Norm e (fastPart v m n χ V) * l4Norm e W) := by
    refine (meanNorm_le_mul he (g := (fun y => ‖V y‖ * ‖fastPart v m n χ W y‖) +
      fun y => ‖fastPart v m n χ V y‖ * ‖W y‖) ((hV.norm.mul hW'.norm).add (hV'.norm.mul hW.norm))
        zero_le_four fun y => (hF' y).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
          zero_le_four)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_four)
    refine (meanNorm_add_le he (hV.norm.mul hW'.norm) (hV'.norm.mul hW.norm)).trans
      (add_le_add ?_ ?_)
    · exact (meanNorm_le_l4Norm_mul he hV hW' zero_le_one fun y => by simp).trans_eq (one_mul _)
    · exact (meanNorm_le_l4Norm_mul he hV' hW zero_le_one fun y => by simp).trans_eq (one_mul _)
  rw [slowNorm]
  linarith [mul_le_mul_of_nonneg_left h1 hε]

end Quadratic

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} [T2Space Y]
  {Z : Y → SpinorPair →L[ℝ] SpinorPair} {L : Module.End ℝ (FrameFields he SpinorPair)} {c l : ℝ}

/-- Symmetric operators with slow bounds have an inverse, with estimates. -/
theorem HasSlowBounds.surjective (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z)
    (hL : ∀ s, ⇑(L s) = systemApply sliceSymbol Z e ⇑s) (hLs : L.IsSymmetric)
    (h : HasSlowBounds v m n χ e c l (systemApply sliceSymbol Z e) (systemApply sliceSymbol Z e))
    (hc : 0 ≤ c) (V : FrameFields he SpinorPair) :
    Function.Surjective L ∧ ‖V‖ ≤ c * slowNorm v m n χ e (l ^ 2)⁻¹ (L V) := by
  have h1 (F U : FrameFields he SpinorPair) :
      |⟪F, U⟫| ≤ c * slowNorm v m n χ e (l ^ 2)⁻¹ F * ‖L U‖ := by
    rw [FrameFields.norm_eq, hL]
    exact h.abs_inner_le F U F.contMDiff U.contMDiff
  have h2 : Function.Surjective L := fun V => by
    have hσ := isCliffordSystem_sliceSymbol
    obtain ⟨W, hW, -⟩ := (solvableOperator_of_diracType hσ.skew hσ.clifford hZ hL
      hLs).exists_apply_sub_eq 0 (f := V) fun z hz => by
        have h3 := h1 z z
        rw [zero_smul] at hz
        rw [hz, norm_zero, mul_zero, abs_nonpos_iff, inner_self_eq_zero] at h3
        rw [h3, inner_zero_right]
    exact ⟨W, by simpa using hW⟩
  refine ⟨h2, ?_⟩
  obtain ⟨U, hU⟩ := h2 V
  have h3 := h1 (L V) U
  rw [hLs, hU, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h3
  obtain h4 | h4 := (norm_nonneg V).eq_or_lt
  · exact h4.symm.le.trans (mul_nonneg hc (slowNorm_nonneg (by positivity) _))
  · exact le_of_mul_le_mul_right h3 h4

/-- The estimates for the inverse of a symmetric operator with slow bounds. -/
theorem HasSlowBounds.l4Norm_le (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z)
    (hL : ∀ s, ⇑(L s) = systemApply sliceSymbol Z e ⇑s) (hLs : L.IsSymmetric)
    (h : HasSlowBounds v m n χ e c l (systemApply sliceSymbol Z e) (systemApply sliceSymbol Z e))
    (hc : 1 ≤ c) (hl : 1 ≤ l) (V : FrameFields he SpinorPair) :
    l4Norm e V ≤ 2 * c ^ 2 * l ^ 5 * slowNorm v m n χ e (l ^ 2)⁻¹ (L V) ∧
      l4Norm e (fastPart v m n χ V) ≤ 2 * c ^ 2 * l ^ 2 * slowNorm v m n χ e (l ^ 2)⁻¹ (L V) := by
  set M := slowNorm v m n χ e (l ^ 2)⁻¹ (L V) with hM
  have hM0 : 0 ≤ M := slowNorm_nonneg (by positivity) _
  have h2 : ‖V‖ ≤ c * M := (h.surjective hZ hL hLs (by positivity) V).2
  have h3 : ‖L V‖ ≤ l ^ 2 * M := by
    have h1 : (l ^ 2)⁻¹ * meanNorm e (L V) ≤ M := le_add_of_nonneg_left ENNReal.toReal_nonneg
    rwa [inv_mul_le_iff₀ (by positivity), ← FrameFields.norm_eq] at h1
  have h4 := h.l4Norm_sq_le V V.contMDiff
  have h5 := h.l4Norm_fastPart_le V V.contMDiff
  rw [← hL, ← FrameFields.norm_eq, ← FrameFields.norm_eq] at h4 h5
  constructor
  · refine (sq_le_sq₀ (l4Norm_nonneg _) (by positivity)).1 (h4.trans ?_)
    calc _ ≤ c * (l ^ 8 * (c * M) * (c * M + l ^ 2 * M) + (l ^ 2 * M) ^ 2) := by gcongr
      _ = c * M ^ 2 * (c ^ 2 * l ^ 8 + c * l ^ 10 + 1 * l ^ 4) := by ring
      _ ≤ c * M ^ 2 * (c ^ 2 * l ^ 10 + c ^ 2 * l ^ 10 + c ^ 2 * l ^ 10) := by
        gcongr
        · norm_num
        · exact le_self_pow₀ hc two_ne_zero
        · exact one_le_pow₀ hc
        · norm_num
      _ = 3 * (M ^ 2 * l ^ 10 * c ^ 3) := by ring
      _ ≤ 4 * (M ^ 2 * l ^ 10 * c ^ 4) := by
        gcongr
        · norm_num
        · norm_num
      _ = _ := by ring
  · calc _ ≤ c * (c * M + l ^ 2 * M) := h5.trans (by gcongr)
      _ = c ^ 2 * M * 1 + c * (l ^ 2 * M) := by ring
      _ ≤ c ^ 2 * M * l ^ 2 + c ^ 2 * (l ^ 2 * M) := by
        gcongr
        · exact one_le_pow₀ hl
        · exact le_self_pow₀ hc two_ne_zero
      _ = _ := by ring

variable (he) in
/-- The norm of variations in which the fast part has a large weight. -/
def IsSlowFrame.seminorm (h : IsSlowFrame v m n χ) (hl : 0 ≤ l) :
    Seminorm ℝ (FrameFields he SpinorPair) :=
  Seminorm.of (fun V => l ^ 4 * l4Norm e V + l ^ 7 * l4Norm e (fastPart v m n χ V))
    (fun V W => by
      have h1 := l4Norm_add_le he V.contMDiff.continuous W.contMDiff.continuous
      have h2 := l4Norm_add_le he (h.continuous_fastPart V.contMDiff.continuous)
        (h.continuous_fastPart W.contMDiff.continuous)
      rw [FrameFields.coe_add, fastPart_add]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ l ^ 4),
        mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ l ^ 7)])
    fun a V => by
      rw [FrameFields.coe_smul, fastPart_smul, l4Norm_smul, l4Norm_smul, Real.norm_eq_abs]
      ring

omit [T2Space Y] in
theorem IsSlowFrame.seminorm_apply (h : IsSlowFrame v m n χ) (hl : 0 ≤ l)
    (V : FrameFields he SpinorPair) : h.seminorm he hl V =
      l ^ 4 * l4Norm e V + l ^ 7 * l4Norm e (fastPart v m n χ V) := rfl

omit [T2Space Y] in
/-- Bilinear terms in the weighted norms. -/
theorem IsSlowFrame.slowNorm_le_seminorm (h : IsSlowFrame v m n χ) (hl : 1 ≤ l)
    (hl0 : 0 ≤ l) {V W : FrameFields he SpinorPair} {F : Y → SpinorPair}
    (hF : ∀ y, ‖F y‖ ≤ 4 * (‖V y‖ * ‖W y‖)) (hF' : ∀ y, ‖χ y • slowValue (v y) (m y) (n y) (F y)‖ ≤
      4 * (‖V y‖ * ‖fastPart v m n χ W y‖ + ‖fastPart v m n χ V y‖ * ‖W y‖)) :
    l ^ 10 * slowNorm v m n χ e (l ^ 2)⁻¹ F ≤
      4 * (h.seminorm he hl0 V * h.seminorm he hl0 W) := by
  have h1 := mul_le_mul_of_nonneg_left (h.slowNorm_le_of_norm_le he V.contMDiff.continuous
    W.contMDiff.continuous (ε := (l ^ 2)⁻¹) (by positivity) hF hF') (by positivity : 0 ≤ l ^ 10)
  have hV := l4Norm_nonneg (e := e) V
  have hV' := l4Norm_nonneg (e := e) (fastPart v m n χ V)
  have hW := l4Norm_nonneg (e := e) W
  have hW' := l4Norm_nonneg (e := e) (fastPart v m n χ W)
  have h5 (x : ℝ) (hx : 0 ≤ x) : l ^ 10 * x ≤ l ^ 11 * x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num)) hx
  have h6 := h5 _ (mul_nonneg hV hW')
  have h7 := h5 _ (mul_nonneg hV' hW)
  have h8 : l ^ 10 * (l ^ 2)⁻¹ = l ^ 8 := by
    field_simp
  have h9 := congrArg (· * (l4Norm e V * l4Norm e W)) h8
  have h10 : 0 ≤ l ^ 14 * (l4Norm e (fastPart v m n χ V) * l4Norm e (fastPart v m n χ W)) := by
    positivity
  simp only at h9
  rw [seminorm_apply, seminorm_apply]
  linarith

/-- Solutions of the linear equation. -/
theorem HasSlowBounds.exists_apply_eq (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z)
    (hL : ∀ s, ⇑(L s) = systemApply sliceSymbol Z e ⇑s) (hLs : L.IsSymmetric)
    (h : HasSlowBounds v m n χ e c l (systemApply sliceSymbol Z e) (systemApply sliceSymbol Z e))
    (hc : 1 ≤ c) (hl : 1 ≤ l) {f : FrameFields he SpinorPair} (hf : l ^ 8 * ‖f‖ ≤ c) :
    ∃ V : FrameFields he SpinorPair, L V = f ∧ l ^ 8 * ‖V‖ ≤ 2 * c ^ 2 ∧
      l ^ 4 * l4Norm e V ≤ 3 * c ^ 3 ∧ l ^ 8 * l4Norm e (fastPart v m n χ V) ≤ 3 * c ^ 3 := by
  have hc0 : 0 ≤ c := by linarith
  have hf0 := norm_nonneg f
  obtain ⟨V, hV⟩ := (h.surjective hZ hL hLs hc0 0).1 f
  have h0 := norm_nonneg V
  have h1 : l ^ 8 * ‖V‖ ≤ 2 * c ^ 2 := by
    have h1 := (h.surjective hZ hL hLs hc0 V).2
    have h2 := h.slowNorm_le he (ε := (l ^ 2)⁻¹) f.contMDiff.continuous
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
    rw [← FrameFields.norm_eq] at h2
    rw [hV] at h1
    calc l ^ 8 * ‖V‖ ≤ l ^ 8 * (c * (2 * ‖f‖)) := by gcongr; exact h1.trans (by gcongr)
      _ = 2 * c * (l ^ 8 * ‖f‖) := by ring
      _ ≤ 2 * c * c := by gcongr
      _ = _ := by ring
  have h4 := h.l4Norm_sq_le V V.contMDiff
  have h5 := h.l4Norm_fastPart_le V V.contMDiff
  rw [← hL, ← FrameFields.norm_eq, ← FrameFields.norm_eq, hV] at h4 h5
  refine ⟨V, hV, h1, (sq_le_sq₀ (mul_nonneg (by positivity) (l4Norm_nonneg _))
    (by positivity)).1 ?_, ?_⟩
  · have h6 : l ^ 8 * ‖f‖ ^ 2 ≤ c ^ 2 := by
      calc l ^ 8 * ‖f‖ ^ 2 = 1 * (l ^ 8 * ‖f‖ ^ 2) := (one_mul _).symm
        _ ≤ l ^ 8 * (l ^ 8 * ‖f‖ ^ 2) := by
          gcongr
          exact one_le_pow₀ hl
        _ = (l ^ 8 * ‖f‖) ^ 2 := by ring
        _ ≤ c ^ 2 := by gcongr
    calc (l ^ 4 * l4Norm e V) ^ 2 = l ^ 8 * l4Norm e V ^ 2 := by ring
      _ ≤ l ^ 8 * (c * (l ^ 8 * ‖V‖ * (‖V‖ + ‖f‖) + ‖f‖ ^ 2)) := by gcongr
      _ = c * (l ^ 8 * ‖V‖ * (l ^ 8 * ‖V‖ + l ^ 8 * ‖f‖) + l ^ 8 * ‖f‖ ^ 2) := by ring
      _ ≤ c * (2 * c ^ 2 * (2 * c ^ 2 + c) + c ^ 2) := by gcongr
      _ = 4 * c ^ 5 + 2 * c ^ 4 + c ^ 3 := by ring
      _ ≤ 4 * c ^ 6 + 2 * c ^ 6 + c ^ 6 := by
        gcongr <;> first | exact hc | norm_num
      _ ≤ _ := by
        have : 0 ≤ c ^ 6 := by positivity
        linarith
  · calc _ ≤ l ^ 8 * (c * (‖V‖ + ‖f‖)) := by gcongr
      _ = c * (l ^ 8 * ‖V‖ + l ^ 8 * ‖f‖) := by ring
      _ ≤ c * (2 * c ^ 2 + c) := by gcongr
      _ = 2 * c ^ 3 + c ^ 2 := by ring
      _ ≤ 2 * c ^ 3 + c ^ 3 := by
        gcongr
        norm_num
      _ = _ := by ring

/-- **Solutions of the quadratic equation with slow directions.** The extended Hessian at the
solution is injective. -/
theorem HasSlowBounds.exists_add_eq_zero [ConnectedSpace Y]
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z)
    (hL : ∀ s, ⇑(L s) = systemApply sliceSymbol Z e ⇑s) (hLs : L.IsSymmetric)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (h : HasSlowBounds v m n χ e c l (systemApply sliceSymbol Z e) (systemApply sliceSymbol Z e))
    (hc : 128 ≤ c) (hcl : c ^ 7 ≤ l) {f : FrameFields he SpinorPair} (hf : l ^ 8 * ‖f‖ ≤ c) :
    ∃ V : FrameFields he SpinorPair, (∀ y, L V y + pathQuadratic (n y) (V y) (V y) + f y = 0) ∧
      l ^ 8 * ‖V‖ ≤ c ^ 11 ∧ l ^ 4 * l4Norm e V ≤ c ^ 11 ∧
      l ^ 8 * l4Norm e (fastPart v m n χ V) ≤ c ^ 11 ∧ ∀ U : FrameFields he SpinorPair,
        (∀ y, L U y + shiftTerm (n y) (V y) (U y) = 0) → U = 0 := by
  have hc0 : 0 < c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hl1 : 1 ≤ l := (one_le_pow₀ hc1).trans hcl
  have hl0 : 0 ≤ l := by linarith
  obtain ⟨v₀, hv₀, a1, a2, a3⟩ := h.exists_apply_eq hZ hL hLs hc1 hl1 (f := -f)
    (by rwa [norm_neg])
  have hV0 (V : Y → SpinorPair) := l4Norm_nonneg (e := e) V
  set q := h.seminorm he hl0
  have hq (V : FrameFields he SpinorPair) :
      q V = l ^ 4 * l4Norm e V + l ^ 7 * l4Norm e (fastPart v m n χ V) := rfl
  -- the inverse, applied to bilinear terms
  have hβ (s t w : FrameFields he SpinorPair) (hw : ∀ y, ‖L w y‖ ≤ 4 * (‖s y‖ * ‖t y‖))
      (hw' : ∀ y, ‖χ y • slowValue (v y) (m y) (n y) (L w y)‖ ≤
        4 * (‖s y‖ * ‖fastPart v m n χ t y‖ + ‖fastPart v m n χ s y‖ * ‖t y‖)) :
      l ^ 10 * slowNorm v m n χ e (l ^ 2)⁻¹ (L w) ≤ 4 * (q s * q t) ∧
        c ^ 4 * q w ≤ q s * q t / 8 := by
    have h3 := h.slowNorm_le_seminorm hl1 hl0 hw hw'
    refine ⟨h3, ?_⟩
    obtain ⟨h1, h2⟩ := h.l4Norm_le hZ hL hLs hc1 hl1 w
    have h4 := apply_nonneg q w
    set M := slowNorm v m n χ e (l ^ 2)⁻¹ (L w)
    have h5 : l * q w ≤ 16 * c ^ 2 * (q s * q t) := by
      calc l * q w ≤ l * (l ^ 4 * (2 * c ^ 2 * l ^ 5 * M) + l ^ 7 * (2 * c ^ 2 * l ^ 2 * M)) := by
            rw [hq]
            gcongr
        _ = 4 * c ^ 2 * (l ^ 10 * M) := by ring
        _ ≤ 4 * c ^ 2 * (4 * (q s * q t)) := by gcongr
        _ = _ := by ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 128 * c ^ 6)
    calc 128 * c ^ 6 * (c ^ 4 * q w) ≤ c * c ^ 6 * (c ^ 4 * q w) := by gcongr
      _ = c ^ 4 * (c ^ 7 * q w) := by ring
      _ ≤ c ^ 4 * (l * q w) := by gcongr
      _ ≤ c ^ 4 * (16 * c ^ 2 * (q s * q t)) := by gcongr
      _ = _ := by ring
  have hβ' (s t w : FrameFields he SpinorPair)
      (hw : ∀ y, L w y = quadraticBilin (n y) (s y) (t y)) :=
    hβ s t w (fun y => by
      rw [hw, quadraticBilin_apply]
      exact (norm_pathQuadratic_le_mul (h.dotProduct_direction y) _ _).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) fun y => by
      rw [hw, quadraticBilin_apply]
      exact (norm_smul_slowValue_pathQuadratic_le (h.dotProduct_field y) (h.dotProduct_plane_le y)
        (h.dotProduct_direction y) _ _ (h.cutoff_mem y)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  obtain ⟨V, hV, hqV⟩ := exists_add_eq_zero_of_seminorm isCliffordSystem_sliceSymbol hZ
    (contMDiff_quadraticBilin hn) hL (h.surjective hZ hL hLs hc0.le 0).1 q (K := l ^ 4 + 2 * l ^ 7)
    (by positivity : 0 < c ^ 4) (fun s => by
      have h1 := l4Norm_le_mul he zero_le_two s.contMDiff.continuous (h.norm_fastPart_le s)
      rw [hq]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ l ^ 7)]) (fun s => by
      have h1 : 1 * l4Norm e s ≤ l ^ 4 * l4Norm e s :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hl1) (hV0 s)
      have h2 : 1 * q s ≤ (l ^ 4 + 2 * l ^ 7) * q s := mul_le_mul_of_nonneg_right
        ((one_le_pow₀ hl1).trans (le_add_of_nonneg_right (by positivity))) (apply_nonneg q s)
      have h3 := mul_nonneg (by positivity : 0 ≤ l ^ 7) (hV0 (fastPart v m n χ s))
      linarith [hq s]) (fun s t w hw => (hβ' s t w hw).2) (f := f) (v := v₀)
    (by rw [hv₀, neg_add_cancel]) (by
      have h1 : l ^ 7 * l4Norm e (fastPart v m n χ v₀) ≤ l ^ 8 * l4Norm e (fastPart v m n χ v₀) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 (by norm_num)) (hV0 _)
      have h2 : 128 * c ^ 3 ≤ c * c ^ 3 := by gcongr
      have h3 : 0 ≤ c ^ 3 := by positivity
      linarith [hq v₀])
  -- the difference from the solution of the linear equation
  have hW (y : Y) : L (v₀ - V) y = quadraticBilin (n y) (V y) (V y) := by
    rw [map_sub, hv₀]
    show -f y - L V y = _
    rw [sub_eq_iff_eq_add, neg_eq_iff_add_eq_zero, ← hV y]
    abel
  set W := v₀ - V with hWV
  obtain ⟨h1, h2⟩ := h.l4Norm_le hZ hL hLs hc1 hl1 W
  have h3 := (h.surjective hZ hL hLs hc0.le W).2
  have h4 := (hβ' V V W hW).1
  have hM0 : 0 ≤ slowNorm v m n χ e (l ^ 2)⁻¹ (L W) := slowNorm_nonneg (by positivity) _
  set M := slowNorm v m n χ e (l ^ 2)⁻¹ (L W)
  have h5 : l ^ 10 * M ≤ 16 * c ^ 8 := by
    have := mul_le_mul hqV hqV (apply_nonneg q V) (by positivity)
    linarith
  have hc11 (k : ℕ) (hk : k ≤ 10) : 128 * c ^ k ≤ c ^ 11 := by
    calc 128 * c ^ k ≤ c * c ^ 10 := by gcongr
      _ = c ^ 11 := by ring
  refine ⟨V, hV, ?_, ?_, ?_, fun U hU => ?_⟩
  · have h6 : l ^ 8 * ‖W‖ ≤ 16 * c ^ 9 := by
      calc l ^ 8 * ‖W‖ ≤ l ^ 10 * (c * M) := by
            gcongr
            norm_num
        _ = c * (l ^ 10 * M) := by ring
        _ ≤ c * (16 * c ^ 8) := by gcongr
        _ = _ := by ring
    have h7 := norm_sub_le v₀ W
    rw [hWV, sub_sub_cancel, ← hWV] at h7
    have h8 : 0 ≤ c ^ 11 := by positivity
    linarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ l ^ 8), hc11 2 (by norm_num),
      hc11 9 (by norm_num)]
  · have h6 := mul_nonneg (by positivity : 0 ≤ l ^ 7) (hV0 (fastPart v m n χ V))
    have h8 : 0 ≤ c ^ 11 := by positivity
    linarith [hq V, hc11 4 (by norm_num)]
  · have h6 : l ^ 8 * l4Norm e (fastPart v m n χ W) ≤ 32 * c ^ 10 := by
      calc _ ≤ l ^ 8 * (2 * c ^ 2 * l ^ 2 * M) := by gcongr
        _ = 2 * c ^ 2 * (l ^ 10 * M) := by ring
        _ ≤ 2 * c ^ 2 * (16 * c ^ 8) := by gcongr
        _ = _ := by ring
    have h7 : ⇑V = ⇑v₀ + (-1 : ℝ) • ⇑W := by
      rw [neg_one_smul, ← sub_eq_add_neg, ← FrameFields.coe_sub, hWV, sub_sub_cancel]
    have h8 : l4Norm e (fastPart v m n χ V) ≤
        l4Norm e (fastPart v m n χ v₀) + l4Norm e (fastPart v m n χ W) := by
      have h9 := h.continuous_fastPart W.contMDiff.continuous
      rw [h7, fastPart_add, fastPart_smul]
      refine (l4Norm_add_le he (h.continuous_fastPart v₀.contMDiff.continuous)
        (h9.const_smul (-1 : ℝ))).trans_eq ?_
      rw [l4Norm_smul, abs_neg, abs_one, one_mul]
    have h9 : 0 ≤ c ^ 11 := by positivity
    linarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ l ^ 8), hc11 3 (by norm_num),
      hc11 10 (by norm_num)]
  · have hU' (y : Y) : L U y = -shiftTerm (n y) (V y) (U y) := eq_neg_of_add_eq_zero_left (hU y)
    obtain ⟨h6, h7⟩ := hβ V U U (fun y => by
      rw [hU', norm_neg]
      exact norm_shiftTerm_le (h.dotProduct_direction y) _ _) fun y => by
      rw [hU', (isLinearMap_slowValue _ _ _).map_neg, slowValue_shiftTerm (h.dotProduct_field y),
        smul_neg, norm_neg, smul_comm, norm_smul, Real.norm_two]
      refine (mul_le_mul_of_nonneg_left (norm_smul_slowValue_pathQuadratic_le (h.dotProduct_field y)
        (h.dotProduct_plane_le y) (h.dotProduct_direction y) (V y) (U y) (h.cutoff_mem y))
          zero_le_two).trans_eq ?_
      rw [← mul_assoc]
      norm_num [fastPart]
    have h8 := mul_le_mul_of_nonneg_right hqV (apply_nonneg q U)
    have h9 : q U = 0 := by
      refine le_antisymm ?_ (apply_nonneg q U)
      refine nonpos_of_mul_nonpos_right (a := c ^ 4) ?_ (by positivity)
      linarith
    rw [h9, mul_zero, mul_zero] at h6
    have h10 := (h.surjective hZ hL hLs hc0.le U).2
    have h11 := nonpos_of_mul_nonpos_right h6 (by positivity)
    exact norm_le_zero_iff.1 (h10.trans (mul_nonpos_of_nonneg_of_nonpos hc0.le h11))

end SeibergWitten.VortexSurface
