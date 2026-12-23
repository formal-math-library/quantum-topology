import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Manifold.SmoothTube

/-!
# Tubes given by their lifts to space

A map of space to space that is periodic in the first coordinate, injective up to that period
and of positive Jacobian is the lift, in the coordinates `(exp (i t), x + i y)`, of a smooth
orientation-preserving tube in the three-sphere.

## Main results

* `Canon.IsTubeLift.isOpenEmbedding_tubeMap`
* `Canon.IsTubeLift.contMDiff_tubeMap`
* `Canon.IsTubeLift.isOrientationPreservingTube`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

lemma circlePlane_apply (u : E) : circlePlane u = (Circle.exp (u 0), ⟨u 1, u 2⟩) := rfl

lemma circlePlane_arg (p : Circle × ℂ) :
    circlePlane !₂[Complex.arg (p.1 : ℂ), p.2.re, p.2.im] = p := by
  simp [circlePlane_apply, Circle.exp_arg]

lemma surjective_circlePlane : Function.Surjective circlePlane := fun p => ⟨_, circlePlane_arg p⟩

lemma isOpenMap_circlePlane : IsOpenMap circlePlane := by
  let e : E ≃L[ℝ] ℝ × ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (u 0, ⟨u 1, u 2⟩)
      invFun := fun a => !₂[a.1, a.2.re, a.2.im]
      left_inv := fun u => by ext j; fin_cases j <;> simp
      right_inv := fun a => by simp
      map_add' := fun u v => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun c u => Prod.ext (by simp) (Complex.ext (by simp) (by simp)) }
  have h : IsOpenMap fun a : ℝ × ℂ => (Circle.exp a.1, a.2) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  exact h.comp e.toHomeomorph.isOpenMap

lemma contMDiff_circlePlane : ContMDiff (𝓡 3) cylinder ∞ circlePlane := by
  refine (contMDiff_circleExp.comp
    (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := (0 : Fin 3))).contMDiff).prodMk ?_
  have : ContDiff ℝ ∞ fun u : E => ((u 1 : ℝ) : ℂ) + ((u 2 : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).mul contDiff_const)
  exact this.contMDiff.congr fun u => Complex.ext (by simp [circlePlane_apply])
    (by simp [circlePlane_apply])

/-- A lift of a tube: it is smooth, takes equal values exactly at points with equal coordinates
on the cylinder, and its Jacobian is positive. -/
structure IsTubeLift (ψ : E → E) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  eq_iff : ∀ u u', ψ u = ψ u' ↔ circlePlane u = circlePlane u'
  det_pos : ∀ u, 0 < (fderiv ℝ ψ u).det

/-- The map of the cylinder into the sphere with the given lift. -/
def tubeMap (ψ : E → E) (p : Circle × ℂ) : SphereThree :=
  toSphereThree (ψ !₂[Complex.arg (p.1 : ℂ), p.2.re, p.2.im])

namespace IsTubeLift

variable {ψ : E → E} (h : IsTubeLift ψ)
include h

lemma exists_hasFDerivAt (u : E) :
    ∃ L : E ≃L[ℝ] E, HasStrictFDerivAt ψ (L : E →L[ℝ] E) u := by
  have hd : LinearMap.det (fderiv ℝ ψ u : E →ₗ[ℝ] E) ≠ 0 := (h.det_pos u).ne'
  refine ⟨(LinearMap.equivOfDetNeZero _ hd).toContinuousLinearEquiv, ?_⟩
  refine ((h.contDiff.contDiffAt (x := u)).hasStrictFDerivAt (by simp)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun x => rfl

lemma tubeMap_circlePlane (u : E) : tubeMap ψ (circlePlane u) = toSphereThree (ψ u) := by
  rw [tubeMap, (h.eq_iff _ u).2 (circlePlane_arg _)]

lemma continuous_tubeMap : Continuous (tubeMap ψ) := by
  have hq : IsOpenQuotientMap circlePlane :=
    ⟨surjective_circlePlane, circlePlane.continuous, isOpenMap_circlePlane⟩
  rw [hq.isQuotientMap.continuous_iff, show tubeMap ψ ∘ circlePlane = toSphereThree ∘ ψ from
    funext h.tubeMap_circlePlane]
  exact continuous_toSphereThree.comp h.contDiff.continuous

lemma injective_tubeMap : Function.Injective (tubeMap ψ) := fun p q e => by
  rw [← circlePlane_arg p, ← circlePlane_arg q, ← h.eq_iff]
  exact toSphereThree_injective e

theorem isOpenEmbedding_tubeMap : IsOpenEmbedding (tubeMap ψ) := by
  have hψ : IsOpenMap ψ := isOpenMap_iff_nhds_le.2 fun u => by
    obtain ⟨L, hL⟩ := h.exists_hasFDerivAt u
    exact hL.map_nhds_eq_of_equiv.ge
  refine .of_continuous_injective_isOpenMap h.continuous_tubeMap h.injective_tubeMap fun s hs => ?_
  rw [← image_preimage_eq s surjective_circlePlane, ← image_comp,
    show tubeMap ψ ∘ circlePlane = toSphereThree ∘ ψ from funext h.tubeMap_circlePlane, image_comp]
  exact isOpenEmbedding_toSphereThree.isOpenMap _ (hψ _ (hs.preimage circlePlane.continuous))

theorem contMDiff_tubeMap : ContMDiff cylinder (𝓡 3) ∞ (tubeMap ψ) := fun p => by
  obtain ⟨s, hs, hse⟩ := exists_contMDiffAt_angle p.1
  let σ : Circle × ℂ → E := fun q => !₂[2 * π * s q.1, q.2.re, q.2.im]
  have e : tubeMap ψ = (toSphereThree ∘ ψ) ∘ σ := funext fun q => by
    rw [Function.comp_apply, Function.comp_apply, ← h.tubeMap_circlePlane]
    exact congrArg _ (Prod.ext (hse q.1).symm (by simp [σ, circlePlane_apply]))
  have h1 : ContMDiffAt cylinder 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : Circle × ℂ => (s q.1, q.2)) p :=
    (hs.comp p contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt
  have h2 : ContDiff ℝ ∞ fun a : ℝ × ℂ => (!₂[2 * π * a.1, a.2.re, a.2.im] : E) :=
    contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp <;>
      first
      | fun_prop
      | exact Complex.reCLM.contDiff.comp contDiff_snd
      | exact Complex.imCLM.contDiff.comp contDiff_snd
  rw [e]
  exact (contMDiff_toSphereThree.comp h.contDiff.contMDiff _).comp p
    (h2.contMDiff.contMDiffAt.comp p h1)

theorem injective_mfderiv_tubeMap (p : Circle × ℂ) :
    Function.Injective (mfderiv cylinder (𝓡 3) (tubeMap ψ) p) := by
  obtain ⟨u, rfl⟩ := surjective_circlePlane p
  have hq := contMDiff_circlePlane
  have hcomp := mfderiv_comp u (h.contMDiff_tubeMap.mdifferentiableAt (by simp) (x := circlePlane u))
    (hq.mdifferentiableAt (by simp))
  rw [show tubeMap ψ ∘ circlePlane = toSphereThree ∘ ψ from funext h.tubeMap_circlePlane,
    mfderiv_comp u (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (h.contDiff.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hcomp
  obtain ⟨L, hL⟩ := h.exists_hasFDerivAt u
  let A : E →L[ℝ] E := (mfderiv (𝓡 3) (𝓡 3) toSphereThree (ψ u)).comp (fderiv ℝ ψ u)
  have hA : Function.Injective A := by
    have hi : Function.Injective (fderiv ℝ ψ u) := by
      rw [hL.hasFDerivAt.fderiv]
      exact L.injective
    exact (mfderiv_toSphereThree_injective (ψ u)).comp hi
  let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] E :=
    mfderiv cylinder (𝓡 3) (tubeMap ψ) (circlePlane u)
  have hB : Function.Surjective B.toLinearMap := fun y => by
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) rfl).1 hA y
    exact ⟨mfderiv (𝓡 3) cylinder circlePlane u x,
      (congrArg (fun T => T x) hcomp).symm.trans hx⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).2 hB

theorem isTube : IsTube fun p : SolidTorus => tubeMap ψ (p.1, p.2) :=
  ⟨tubeMap ψ, h.isOpenEmbedding_tubeMap, fun _ => rfl⟩

theorem isOrientationPreservingTube :
    IsOrientationPreservingTube fun p : SolidTorus => tubeMap ψ (p.1, p.2) := by
  refine ⟨tubeMap ψ, h.isOpenEmbedding_tubeMap, fun _ => rfl, fun v _ => ?_⟩
  have e : (fun u : E => ofSphereThree (tubeMap ψ (Circle.exp (u 0), ⟨u 1, u 2⟩))) = ψ :=
    funext fun u => (congrArg ofSphereThree (h.tubeMap_circlePlane u)).trans
      (ofSphereThree_toSphereThree _)
  rw [e]
  obtain ⟨L, hL⟩ := h.exists_hasFDerivAt v
  rw [isOrientationPreservingAt_iff_det_pos hL.hasFDerivAt
    (Eventually.of_forall fun _ => h.contDiff.continuous.continuousAt), ← hL.hasFDerivAt.fderiv]
  exact h.det_pos v

/-- The tube of a lift is smooth. -/
theorem isSmoothTube : IsSmoothTube fun p : SolidTorus => tubeMap ψ (p.1, p.2) :=
  ⟨tubeMap ψ, h.isOpenEmbedding_tubeMap, h.contMDiff_tubeMap, h.injective_mfderiv_tubeMap,
    fun _ => rfl⟩

lemma tubeCore_eq : tubeCore (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) =
    toSphereThree '' range fun t : ℝ => ψ !₂[t, 0, 0] := by
  ext q
  simp only [tubeCore, mem_range, mem_image, exists_exists_eq_and, Function.comp_apply,
    SolidTorus.core]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Complex.arg (z : ℂ), by simp [tubeMap]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp t, ?_⟩
    rw [← h.tubeMap_circlePlane]
    exact congrArg _ (Prod.ext (by simp [circlePlane_apply]) (by simp [circlePlane_apply]; rfl))

end IsTubeLift

end Canon
