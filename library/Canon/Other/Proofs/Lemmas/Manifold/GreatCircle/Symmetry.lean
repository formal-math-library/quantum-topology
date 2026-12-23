import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientationLinear
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Mathlib.LinearAlgebra.Determinant

/-!
# Symmetries of the great circle

Isometries of the sphere that carry the framed great circle to itself, and the turn of the image
of a meridian under an orientation-preserving diffeomorphism that carries it so.

## Main results

* `Canon.GreatCircle.isOrientationPreserving_planeExchange`
* `Canon.GreatCircle.isCarriedBy_planeReflection`
* `Canon.GreatCircle.isMeridianLoop_image`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.GreatCircle

/-- The diffeomorphism of the sphere given by a linear isometry. -/
def sphereDiffeo
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree where
  toEquiv := (sphereIsometryMap (n := 3) e).toEquiv
  contMDiff_toFun := contMDiff_sphereIsometryMap (n := 3) e
  contMDiff_invFun := by
    have h : ((sphereIsometryMap (n := 3) e).toEquiv.symm : SphereThree → SphereThree) =
        sphereIsometryMap (n := 3) e.symm := rfl
    exact h ▸ contMDiff_sphereIsometryMap (n := 3) e.symm

lemma coe_sphereDiffeo (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (q : SphereThree) : (sphereDiffeo e q).1 = e q.1 := rfl

/-- The exchange of the plane of the first two coordinates with that of the last two. -/
def planeExchangeIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3))

/-- The reflection in the second coordinate. -/
def planeReflectionIsometry : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

lemma planeExchangeIsometry_apply (v : EuclideanSpace ℝ (Fin 4)) :
    planeExchangeIsometry v = !₂[v 2, v 3, v 0, v 1] := by
  ext i
  fin_cases i <;> simp [planeExchangeIsometry, Equiv.swap_apply_def]

lemma planeReflectionIsometry_apply (v : EuclideanSpace ℝ (Fin 4)) :
    planeReflectionIsometry v = !₂[v 0, -v 1, v 2, v 3] := by
  ext i
  fin_cases i <;> simp [planeReflectionIsometry]

/-- The exchange of the two planes as a diffeomorphism of the sphere. -/
def planeExchange : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree := sphereDiffeo planeExchangeIsometry

/-- The reflection as a diffeomorphism of the sphere. -/
def planeReflection : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree :=
  sphereDiffeo planeReflectionIsometry

/-- The exchange of the planes preserves orientation. -/
theorem isOrientationPreserving_planeExchange :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      planeExchange := by
  intro x
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine preservesOrientationAt_sphere_of_linear
    (planeExchange.mfderivToContinuousLinearEquiv (by simp) x).bijective
    planeExchangeIsometry.toLinearEquiv.toLinearMap ?_ rfl fun v => ?_
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          planeExchangeIsometry.toLinearEquiv.toLinearMap =
        !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [LinearMap.toMatrix_apply, planeExchangeIsometry_apply]]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · have hι : ContMDiff (𝓡 3) (𝓡 4) 1
        (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
    have h := mfderiv_comp x ((hι (planeExchange x)).mdifferentiableAt one_ne_zero)
      (planeExchange.mdifferentiable (by simp) x)
    have h' := mfderiv_comp x
      planeExchangeIsometry.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      ((hι x).mdifferentiableAt one_ne_zero)
    rw [(planeExchangeIsometry.toContinuousLinearEquiv.hasFDerivAt
      (x := x.1)).hasMFDerivAt.mfderiv] at h'
    exact (DFunLike.congr_fun h v).symm.trans (DFunLike.congr_fun h' v)

lemma planeReflection_strip (p : ℝ × ℝ) : planeReflection (strip p) = strip p :=
  Subtype.ext <| (planeReflectionIsometry_apply _).trans <| by
    ext i
    fin_cases i <;> simp [strip, stripAmbient, SphereThree.mk']

lemma tangentMap_planeReflection_band (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) planeReflection (band t) = band t := by
  have hs : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip := contMDiff_strip.mdifferentiable (by simp)
  show tangentMap (𝓡 3) (𝓡 3) planeReflection (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) strip _) = _
  rw [← tangentMap_comp_at _ (planeReflection.mdifferentiable (by simp) _) (hs _),
    show planeReflection ∘ strip = strip from funext planeReflection_strip]
  rfl

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- The reflection carries the framed great circle to itself. -/
theorem isCarriedBy_planeReflection (U : κ) :
    EmbeddedRibbonGraph.IsCarriedBy planeReflection (graph Coupon U) (graph Coupon U) := by
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun i => i.elim0,
    fun c => c.elim0, fun c => c.elim0, fun i => ?_, fun i => i.elim0⟩
  refine ⟨CircleReparam.id, fun p => band p.2,
    ⟨fun t _ => planeReflection_strip _,
      (contMDiff_band.comp (contMDiff_iff_contDiff.2 contDiff_snd)).contMDiffOn,
      fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨?_, rfl⟩, fun u _ t h => h.elim⟩,
    fun u t => periodic_band t⟩
  · show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) point univ t (1 : ℝ), _]
    rw [mfderivWithin_univ]
    exact isFramedLinkBand_band.independent (0 : Fin 1) t
  · have h := tangentMap_planeReflection_band t
    exact (congrArg (fun q : TangentBundle (𝓡 3) SphereThree =>
      (q.2 : EuclideanSpace ℝ (Fin 3))) h).symm

/-- An orientation-preserving diffeomorphism that carries the great circle to a great circle
takes its meridian to a meridian. -/
theorem isMeridianLoop_image {U U' : κ} (φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (ho : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) φ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ (graph Coupon U) (graph Coupon U'))
    (f : C(↥(graph Coupon U).imageᶜ, ↥(graph Coupon U').imageᶜ))
    (hf : ∀ p, (f p : SphereThree) = φ p) :
    IsMeridianLoop (ManifoldOrientation.sphere 3) (graph Coupon U').image point univ
      (f.comp (meridian (Coupon := Coupon) U)) := by
  obtain ⟨χ, hχ, hinj, hpres, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ :=
    isMeridianLoop_meridian (Coupon := Coupon) U
  have himg := hc.image_eq
  obtain ⟨eL, -, -, -, -, -, -, hl, -⟩ := hc
  obtain ⟨ρ, F, hF, -⟩ := hl (0 : Fin 1)
  refine ⟨φ ∘ χ, fun x => ?_, φ.injective.comp hinj, ?_, fun x => ?_,
    ⟨ρ.toFun ∘ s, ρ.strictMono.comp hs, ρ.smooth.continuous.comp hsc,
      fun z => ⟨mem_univ _, ?_⟩⟩, fun w => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := SphereThree) (hχ x) (φ.isLocalDiffeomorph _)
  · exact IsOrientationPreserving.comp ho hpres (φ.mdifferentiable (by simp))
      fun x => (hχ x).mdifferentiableAt (by simp)
  · rw [← hK x, ← himg]
    exact φ.injective.mem_set_image
  · show φ (χ !₂[0, 0, z]) = point (ρ.toFun (s z))
    rw [(hsa z).2]
    exact hF.1 (s z) (mem_univ _)
  · show (f (meridian U w) : SphereThree) = φ (χ _)
    rw [hf, hw]

/-- So its image turns once about the second circle. -/
theorem class_angle_image_meridian {U U' : κ} (φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (ho : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) φ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ (graph Coupon U) (graph Coupon U'))
    (f : C(↥(graph Coupon U).imageᶜ, ↥(graph Coupon U').imageᶜ))
    (hf : ∀ p, (f p : SphereThree) = φ p) :
    singularHomologyMap 1 ((angle U').comp f) (loopHomologyClass (meridian (Coupon := Coupon) U)) =
      loopHomologyClass (ContinuousMap.id Circle) := by
  rw [singularHomologyMap_comp, singularHomologyMap_loopHomologyClass]
  exact class_angle_meridian (isMeridianLoop_image φ ho hc f hf)

end Canon.GreatCircle

end
