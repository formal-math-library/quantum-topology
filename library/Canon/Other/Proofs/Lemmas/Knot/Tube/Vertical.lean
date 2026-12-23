import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.VerticalShift
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The vertical tube about a knot in general position

A thin tube framed by the vertical, turned any number of times along the knot and started at any
of its points, preserves orientation. On its boundary the meridian is a small ellipse in the
vertical plane across the knot and the unturned longitude is the knot shifted upwards.

## Main results

* `Canon.Link.exists_verticalTube`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

open SolidTorus

private theorem univBall_apply {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) δ w = (δ * (√(1 + ‖w‖ ^ 2))⁻¹) • w := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
  show δ • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) +ᵥ (0 : ℂ) = _
  rw [vadd_eq_add, add_zero, smul_smul]

/-- The map `w ↦ univBall 0 δ w` has derivative `δ` at the origin. -/
private theorem hasFDerivAt_univBall_zero {δ : ℝ} (hδ : 0 < δ) :
    HasFDerivAt (OpenPartialHomeomorph.univBall (0 : ℂ) δ)
      (δ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => δ * (√(1 + ‖w‖ ^ 2))⁻¹) 0 := by
    have h2 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) 0 := differentiableAt_id.norm_sq ℝ
    exact ((((differentiableAt_const _).add h2).sqrt (by simp)).inv (by simp)).const_mul δ
  rw [funext (univBall_apply hδ)]
  exact (hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).congr_fderiv (by simp)

/-- The value of `univBall 0 δ` on the circle. -/
private theorem univBall_circle {δ : ℝ} (hδ : 0 < δ) (z : Circle) :
    OpenPartialHomeomorph.univBall (0 : ℂ) δ z = ((δ * (√2)⁻¹ : ℝ) : ℂ) * z := by
  rw [univBall_apply hδ, Circle.norm_coe, one_pow, one_add_one_eq_two, Complex.real_smul]

/-- Near the origin of the coordinates the turned vertical tube has a positive Jacobian. -/
private theorem isOrientationPreservingAt_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) {t₀ δ : ℝ} (k : ℤ) (hδ : 0 < δ)
    (h : (deriv γ t₀ 0, deriv γ t₀ 1) ≠ 0)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : Continuous F)
    (hFv : ∀ u, F u = tubeCoordinates γ (fun _ => !₂[0, 0, 1]) (t₀ + u 0 / (2 * π),
      OpenPartialHomeomorph.univBall (0 : ℂ) δ
        (Complex.exp ((k * u 0 : ℝ) * Complex.I) * ⟨u 1, u 2⟩))) :
    IsOrientationPreservingAt F 0 := by
  set v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  set T := deriv γ t₀
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((2 * π)⁻¹ • p 0).smulRight T + (δ • p 1).smulRight v + (δ • p 2).smulRight (normalVector T v)
  have hdet : 0 < A.det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, A, p, v, normalVector, cross_apply]
    have h' : 0 < T 0 ^ 2 + T 1 ^ 2 := by
      by_contra hn
      have h0 : T 0 ^ 2 = 0 ∧ T 1 ^ 2 = 0 :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
          (le_antisymm (not_lt.1 hn) (by positivity))
      exact h (Prod.ext (sq_eq_zero_iff.1 h0.1) (sq_eq_zero_iff.1 h0.2))
    have := mul_pos (mul_pos hδ hδ) (mul_pos (inv_pos.2 two_pi_pos) h')
    rw [mul_inv] at this
    linear_combination this
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => (⟨u 1, u 2⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((p 1).prod (p 2))) 0 :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((p 1).prod (p 2))).hasFDerivAt
  have hw : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp ((k * u 0 : ℝ) * Complex.I) * (⟨u 1, u 2⟩ : ℂ))
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((p 1).prod (p 2))) 0 := by
    have h1 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) =>
        Complex.exp ((k * u 0 : ℝ) * Complex.I)) 0 :=
      (((Complex.ofRealCLM.differentiableAt.comp _
        ((p 0).differentiableAt.const_mul (k : ℝ))).mul_const Complex.I)).cexp
    refine (h1.hasFDerivAt.mul hlin).congr_fderiv ?_
    ext u
    simp [p, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  have hb : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) =>
      OpenPartialHomeomorph.univBall (0 : ℂ) δ
      (Complex.exp ((k * u 0 : ℝ) * Complex.I) * ⟨u 1, u 2⟩))
      ((δ • ContinuousLinearMap.id ℝ ℂ).comp
        (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((p 1).prod (p 2)))) 0 := by
    refine HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) ?_ hw
    simpa [show (⟨0, 0⟩ : ℂ) = 0 from rfl] using hasFDerivAt_univBall_zero hδ
  have hd := (hasStrictFDerivAt_tubeCoordinates hγ (contDiff_const (c := v)) t₀).hasFDerivAt
  have hin := ((((p 0).hasFDerivAt.mul_const (2 * π)⁻¹).const_add t₀).prodMk hb :)
  have hcomp : HasFDerivAt F (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    have hp0 : (t₀ + p 0 0 * (2 * π)⁻¹, OpenPartialHomeomorph.univBall (0 : ℂ) δ
        (Complex.exp ((k * (0 : EuclideanSpace ℝ (Fin 3)) 0 : ℝ) * Complex.I) *
          ⟨(0 : EuclideanSpace ℝ (Fin 3)) 1, (0 : EuclideanSpace ℝ (Fin 3)) 2⟩)) = (t₀, 0) := by
      simp [p, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    have hF' : F = fun u => tubeCoordinates γ (fun _ => v) (t₀ + p 0 u * (2 * π)⁻¹,
        OpenPartialHomeomorph.univBall (0 : ℂ) δ
          (Complex.exp ((k * u 0 : ℝ) * Complex.I) * ⟨u 1, u 2⟩)) :=
      funext fun u => by rw [hFv]; rfl
    rw [hF']
    rw [← hp0] at hd
    refine (hd.comp (0 : EuclideanSpace ℝ (Fin 3)) hin).congr_fderiv ?_
    ext1 u
    simp [e, A, p, T, mul_comm]
  exact (isOrientationPreservingAt_iff_det_pos hcomp
    (Eventually.of_forall fun _ => hF.continuousAt)).2 hdet

/-- The turn of `S¹ × ℂ` by `c` along the circle and `k` times about it. -/
private def tubeTurn (c : Circle) (k : ℤ) : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (c * p.1, ((p.1 ^ k : Circle) : ℂ) * p.2)
  invFun p := (c⁻¹ * p.1, (((c⁻¹ * p.1) ^ (-k) : Circle) : ℂ) * p.2)
  left_inv p := Prod.ext (inv_mul_cancel_left _ _) (by
    show (((c⁻¹ * (c * p.1)) ^ (-k) : Circle) : ℂ) * (((p.1 ^ k : Circle) : ℂ) * p.2) = p.2
    rw [inv_mul_cancel_left, ← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Circle.coe_one, one_mul])
  right_inv p := Prod.ext (mul_inv_cancel_left _ _) (by
    show (((c⁻¹ * p.1) ^ k : Circle) : ℂ) * ((((c⁻¹ * p.1) ^ (-k) : Circle) : ℂ) * p.2) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul])
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk
    ((continuous_subtype_val.comp (((continuous_zpow k : Continuous fun z : Circle => z ^ k)).comp
      continuous_fst)).mul continuous_snd)
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk
    ((continuous_subtype_val.comp
      ((continuous_zpow (-k) : Continuous fun z : Circle => z ^ (-k)).comp
        (continuous_const.mul continuous_fst))).mul continuous_snd)

namespace Link

/-- A generic knot has, for each twist and starting point, a thin orientation-preserving tube
whose boundary torus carries the small ellipse about the point and the knot shifted upwards. -/
theorem exists_verticalTube {L : Link} (hL : L.IsKnot) (hgen : L.IsGeneric)
    (i : Fin L.numComponents) (t₀ : ℝ) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ε ∧ ∃ T : C(Torus, ↥L.complement),
      (∀ u : ℝ, (T (1, Circle.exp (2 * π * u))).1 = L.normalCircle i t₀ ρ u) ∧
      (∀ s : ℝ, (T (Circle.exp (2 * π * s), 1)).1 = L.curve i (t₀ + s) + ρ • !₂[0, 0, 1]) ∧
      ∃ τ : SolidTorus → SphereThree, IsTube τ ∧ IsOrientationPreservingTube τ ∧
        tubeCore τ = L.sphereImage ∧
        ∀ p : Torus, τ (boundaryMap p) = toSphereThree (T (p.1, p.1 ^ k * p.2)).1 := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  have himm : ∀ j t, ((deriv (L.curve j) t 0, deriv (L.curve j) t 1) : ℝ × ℝ) ≠ 0 :=
    fun j t => L.deriv_shadow j t ▸ hgen.immersed j t
  have hv : ∀ j, ∀ t c : ℝ, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L.curve j) t := by
    intro j t c e
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp at e0 e1 e2
    rcases e0 with rfl | e0
    · simp at e2
    rcases e1 with rfl | e1
    · simp at e2
    exact himm j t (Prod.ext e0 e1)
  obtain ⟨δ, f, hδ, hδε, hf, hfv, hfc, -⟩ :=
    L.exists_tubeMaps_along (v := fun _ _ => !₂[0, 0, 1]) (fun _ => contDiff_const)
      (fun _ _ => rfl) hv hε
  have hfi : IsOpenEmbedding (f i) := by
    refine hf.comp (f := fun p => (i, p)) (.of_continuous_injective_isOpenMap (by fun_prop)
      (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => ?_)
    convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod hs using 1
    ext ⟨j, z, w⟩
    simp [eq_comm, and_comm]
  have hcore : range (fun z => f i (z, 0)) = L.image := by
    rw [hfc i, Link.image]
    exact subset_antisymm (subset_iUnion (fun j => range (L.curve j)) i)
      (iUnion_subset fun j => (Subsingleton.elim j i) ▸ subset_rfl)
  set c₀ : Circle := Circle.exp (2 * π * t₀)
  have hmem : ∀ p : Torus, f i (c₀ * p.1, (p.2 : ℂ)) ∈ L.complement := fun p h => by
    obtain ⟨z, hz⟩ := hcore.symm ▸ h
    exact Circle.coe_ne_zero p.2 (congrArg Prod.snd (hfi.injective hz)).symm
  let T : C(Torus, ↥L.complement) :=
    ⟨fun p => ⟨f i (c₀ * p.1, (p.2 : ℂ)), hmem p⟩,
      (hfi.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hval : ∀ (s : ℝ) (w : ℂ), f i (c₀ * Circle.exp (2 * π * s), w) =
      tubeCoordinates (L.curve i) (fun _ => !₂[0, 0, 1])
        (t₀ + s, OpenPartialHomeomorph.univBall (0 : ℂ) δ w) := fun s w => by
    rw [← hfv i (t₀ + s, w), ← Circle.exp_add, mul_add]
  refine ⟨δ * (√2)⁻¹, by positivity, le_trans (mul_le_of_le_one_right hδ.le
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))) hδε, T, fun u => ?_, fun s => ?_, ?_⟩
  · show f i (c₀ * 1, _) = _
    rw [show (1 : Circle) = Circle.exp (2 * π * 0) by simp, hval, univBall_circle hδ]
    rw [show ((Circle.exp (2 * π * u) : Circle) : ℂ) =
        ⟨Real.cos (2 * π * u), Real.sin (2 * π * u)⟩ from
      Complex.ext ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
        ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))]
    simp only [tubeCoordinates, Complex.re_ofReal_mul, Complex.im_ofReal_mul, add_zero]
    simp [normalCircle, normalVector, cross_apply]
  · show f i (c₀ * _, _) = _
    rw [hval, univBall_circle hδ, Circle.coe_one, mul_one]
    simp only [tubeCoordinates, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  let Φ : Circle × ℂ → SphereThree := fun p => toSphereThree (f i (tubeTurn c₀ k p))
  have hΦ : IsOpenEmbedding Φ :=
    isOpenEmbedding_toSphereThree.comp (hfi.comp (tubeTurn c₀ k).isOpenEmbedding)
  refine ⟨fun p => Φ (p.1, p.2), ⟨Φ, hΦ, fun _ => rfl⟩, ⟨Φ, hΦ, fun _ => rfl, fun v _ => ?_⟩, ?_,
    fun p => ?_⟩
  · let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun u => ofSphereThree (Φ (circlePlane u))
    have hFf : ∀ u, F u = f i (tubeTurn c₀ k (circlePlane u)) := fun u =>
      ofSphereThree_toSphereThree _
    have hFc : Continuous F := by
      rw [funext hFf]
      exact hfi.continuous.comp ((tubeTurn c₀ k).continuous.comp circlePlane.continuous)
    show IsOrientationPreservingAt F v
    rw [isOrientationPreservingAt_iff, hasLocalClass_iff_of_locally_injective hFc
      (fun a => ⟨π, pi_pos, fun x hx y hy e => injOn_circlePlane a hx hy
        ((tubeTurn c₀ k).injective (hfi.injective ((hFf x).symm.trans (e.trans (hFf y)))))⟩) v 0,
      ← isOrientationPreservingAt_iff]
    refine isOrientationPreservingAt_zero (L.smooth i) k hδ (himm i t₀) hFc fun u => ?_
    rw [hFf, ← hval (u 0 / (2 * π))]
    simp only [tubeTurn, circlePlane, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      ContinuousMap.coe_mk]
    rw [mul_div_cancel₀ _ two_pi_pos.ne', ← Circle.exp_intCast_mul, Circle.coe_exp]
  · rw [tubeCore, Link.sphereImage, ← hcore, ← range_comp]
    refine (congrArg range ?_).trans
      ((mul_left_surjective c₀).range_comp fun z => toSphereThree (f i (z, 0)))
    funext z
    exact congrArg (fun w => toSphereThree (f i (c₀ * z, w))) (mul_zero _)
  · exact rfl

end Link

end Canon
