/-
Holomorphic maps of the half plane and the half-turn.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexOrientation

/-!
# The half-turn of the half plane

The points `v` of the half plane are read as complex numbers `v 1 + i v 0`. Maps of the half plane
that are holomorphic preserve orientation. One of them is the half-turn `-8 / z`, which exchanges
the two ends of the half-annulus `1 < |z| < 8`.

## Main definitions

* `StatementNotions.OpenModuli.toComplex`: the points of the plane as complex numbers.
* `StatementNotions.OpenModuli.halfTurn`: the half-turn.

## Main results

* `StatementNotions.OpenModuli.preservesAt_of_hasDerivAt`: holomorphic maps preserve orientation.
* `StatementNotions.OpenModuli.isLocalDiffeomorphAt_halfTurn`: the half-turn is a diffeomorphism.
-/

open Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The points of the plane as complex numbers: `v` is read as `v 1 + i v 0`. -/
def toComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ⟨v 1, v 0⟩
      invFun := fun z => !₂[z.im, z.re]
      map_add' := fun v w => by apply Complex.ext <;> simp
      map_smul' := fun a v => by apply Complex.ext <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun z => rfl }

/-- The complex number of a point of the plane. -/
theorem toComplex_apply (v : EuclideanSpace ℝ (Fin 2)) : toComplex v = ⟨v 1, v 0⟩ := rfl

/-- The point of the plane of a complex number. -/
theorem toComplex_symm_apply (z : ℂ) : toComplex.symm z = !₂[z.im, z.re] := rfl

/-- The norm is the absolute value. -/
theorem norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplex v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, toComplex_apply, Complex.norm_eq_sqrt_sq_add_sq,
    add_comm]
  simp

/-- The differential of a map of half planes that is holomorphic near a point. -/
theorem hasMFDerivAt_of_hasDerivAt {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {F : ℂ → ℂ}
    {F' : ℂ} {z : EuclideanHalfSpace 2} (hF : HasDerivAt F F' (toComplex z.1))
    (hf : ∀ᶠ y in 𝓝 z, toComplex (f y).1 = F (toComplex y.1)) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) f z
      ((toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
        (F' • ContinuousLinearMap.id ℝ ℂ) ∘L (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) := by
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    toComplex.symm (F (toComplex v))
  have hF' : HasFDerivAt F (F' • ContinuousLinearMap.id ℝ ℂ) (toComplex z.1) := by
    refine hF.complexToReal_fderiv.congr_fderiv ?_
    ext
    simp
  have hG : HasFDerivAt G ((toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
      (F' • ContinuousLinearMap.id ℝ ℂ) ∘L (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) z.1 :=
    (toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp z.1
      (hF'.comp z.1 (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt)
  have h1 := hG.hasMFDerivAt.comp z (𝓡∂ 2).hasMFDerivAt
  have hs : ∀ y ∈ {y | toComplex (f y).1 = F (toComplex y.1)}, G y.1 = (f y).1 := fun y hy => by
    show toComplex.symm (F (toComplex y.1)) = _
    rw [← show _ = _ from hy, ContinuousLinearEquiv.symm_apply_apply]
  have h2 := HalfSpace.hasMFDerivWithinAt_symm_comp (h1.hasMFDerivWithinAt
    (s := {y | toComplex (f y).1 = F (toComplex y.1)}))
    (show 0 ≤ G z.1 0 from hs z hf.self_of_nhds ▸ (f z).2)
    fun y hy => show 0 ≤ G y.1 0 from hs y hy ▸ (f y).2
  refine (h2.hasMFDerivAt hf).congr_of_eventuallyEq ?_
  filter_upwards [hf] with y hy
  show f y = (𝓡∂ 2).symm (G y.1)
  rw [hs y hy]
  exact ((𝓡∂ 2).left_inv _).symm

/-- A holomorphic map of half planes preserves orientation. -/
theorem preservesAt_of_hasDerivAt {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {F : ℂ → ℂ}
    {F' : ℂ} {z : EuclideanHalfSpace 2} (hF : HasDerivAt F F' (toComplex z.1)) (hF' : F' ≠ 0)
    (hf : ∀ᶠ y in 𝓝 z, toComplex (f y).1 = F (toComplex y.1)) :
    planeOrientation.PreservesAt planeOrientation f z := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
      (Complex.I • ContinuousLinearMap.id ℝ ℂ) ∘L (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  have hK : 0 < complexSign K := by
    show 0 < (toComplex.symm (Complex.I * toComplex (EuclideanSpace.single 1 1))) 0
    rw [toComplex_symm_apply, toComplex_apply]
    simp
  have hI : ∀ v, K (K v) = -v := fun v => by
    apply toComplex.injective
    simp [K, ← mul_assoc]
  have hd := hasMFDerivAt_of_hasDerivAt hF hf
  refine (isComplexOrientation_planeOrientation hK).preservesAt
    (isComplexOrientation_planeOrientation hK) (fun _ => hI) (fun _ => hI) ?_
      fun v => ⟨0, 1, one_pos, ?_⟩
  · rw [hd.mfderiv]
    exact fun v w h =>
      toComplex.injective (smul_right_injective ℂ hF' (toComplex.symm.injective h))
  · rw [hd.mfderiv, zero_smul, one_smul, zero_add]
    apply toComplex.injective
    exact mul_left_comm F' Complex.I (toComplex v)

/-- The half-turn `-8 / z` of the half-plane about `√8 i`. -/
def halfTurn (z : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (toComplex.symm (-8 / toComplex z.1))

/-- The half-turn in complex numbers. -/
theorem toComplex_halfTurn (z : EuclideanHalfSpace 2) :
    toComplex (halfTurn z).1 = -8 / toComplex z.1 := by
  rw [halfTurn, HalfSpace.val_symm, ContinuousLinearEquiv.apply_symm_apply]
  show 0 ≤ (-8 / toComplex z.1).im
  rw [neg_div, Complex.neg_im, Complex.div_im]
  have h : 0 ≤ z.1 0 := z.2
  have : (toComplex z.1).im = z.1 0 := rfl
  rw [this]
  have h3 := Complex.normSq_nonneg (toComplex z.1)
  norm_num
  positivity

/-- The norm of a point after the half-turn. -/
theorem norm_halfTurn (z : EuclideanHalfSpace 2) : ‖(halfTurn z).1‖ = 8 / ‖z.1‖ := by
  rw [← norm_toComplex, toComplex_halfTurn, norm_div, norm_toComplex]
  simp

/-- The half-turn is an involution. -/
theorem halfTurn_halfTurn {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) :
    halfTurn (halfTurn z) = z := by
  refine Subtype.ext (toComplex.injective ?_)
  rw [toComplex_halfTurn, toComplex_halfTurn]
  have h : toComplex z.1 ≠ 0 := (map_ne_zero_iff _ toComplex.injective).2 hz
  field_simp

/-- The half-turn is a diffeomorphism away from `0`. -/
theorem isLocalDiffeomorphAt_halfTurn {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ halfTurn z := by
  have hs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ halfTurn {z | z.1 ≠ 0} := by
    refine HalfSpace.contMDiffOn_symm_comp (p := fun z : EuclideanHalfSpace 2 =>
      toComplex.symm (-8 / toComplex z.1)) (fun z hz => ?_) fun z hz => ?_
    · have h : ContDiffAt ℝ ∞ (fun v => toComplex.symm (-8 / toComplex v)) z.1 := by
        simp_rw [div_eq_mul_inv]
        exact toComplex.symm.contDiff.contDiffAt.comp z.1 (contDiffAt_const.mul
          (toComplex.contDiff.contDiffAt.inv ((map_ne_zero_iff _ toComplex.injective).2 hz)))
      exact (h.contMDiffAt.comp z (𝓡∂ 2).contMDiff.contMDiffAt).contMDiffWithinAt
    · rw [← toComplex_halfTurn, ContinuousLinearEquiv.symm_apply_apply]
      exact (halfTurn z).2
  have h0 : ∀ z : EuclideanHalfSpace 2, z.1 ≠ 0 → (halfTurn z).1 ≠ 0 := fun z hz => by
    rw [← norm_ne_zero_iff, norm_halfTurn]
    exact div_ne_zero (by norm_num) (norm_ne_zero_iff.2 hz)
  exact ⟨
    { toFun := halfTurn
      invFun := halfTurn
      source := {z | z.1 ≠ 0}
      target := {z | z.1 ≠ 0}
      map_source' := h0
      map_target' := h0
      left_inv' := fun _ => halfTurn_halfTurn
      right_inv' := fun _ => halfTurn_halfTurn
      open_source := isOpen_ne.preimage continuous_subtype_val
      open_target := isOpen_ne.preimage continuous_subtype_val
      contMDiffOn_toFun := hs
      contMDiffOn_invFun := hs }, hz, fun _ _ => rfl⟩

/-- The half-turn preserves orientation. -/
theorem preservesAt_halfTurn {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) :
    planeOrientation.PreservesAt planeOrientation halfTurn z := by
  have h := (map_ne_zero_iff _ toComplex.injective).2 hz
  refine preservesAt_of_hasDerivAt ((hasDerivAt_inv h).const_mul (-8)) ?_
    (Eventually.of_forall fun y => (toComplex_halfTurn y).trans (div_eq_mul_inv _ _))
  simp [h]

end StatementNotions.OpenModuli
