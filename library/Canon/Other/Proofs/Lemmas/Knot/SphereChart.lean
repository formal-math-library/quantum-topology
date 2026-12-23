import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Inverse stereographic projection is a smooth injective immersion
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

theorem contMDiff_toSphereThree :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ toSphereThree := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact contDiff_coe_toSphereThree.contMDiff.codRestrict_sphere fun p => (toSphereThree p).2

/-- The differential of inverse stereographic projection is injective at every point. -/
theorem mfderiv_toSphereThree_injective (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hgd := differentiableAt_stereographicExtension (coe_toSphereThree_three_ne_one x)
  have hgf : (stereographicExtension ∘ fun p => (toSphereThree p).1) = id :=
    funext ofSphereThree_toSphereThree
  have hφ := (contDiff_coe_toSphereThree.differentiable (by simp) x).hasFDerivAt
  have hid := (hgd.hasFDerivAt.comp x hφ).unique ((hasFDerivAt_id x).congr_of_eventuallyEq (.of_forall (congrFun hgf)))
  have hinj : Function.Injective (fderiv ℝ (fun p => (toSphereThree p).1) x) := fun a b hab => by
    simpa using (DFunLike.congr_fun hid a).symm.trans
      ((congrArg _ hab).trans (DFunLike.congr_fun hid b))
  have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val ∘ toSphereThree) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (toSphereThree x)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree x) :=
    mfderiv_comp x ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  intro a b hab
  apply hinj
  show fderiv ℝ (Subtype.val ∘ toSphereThree) x a = fderiv ℝ (Subtype.val ∘ toSphereThree) x b
  rw [hcomp]
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (toSphereThree x)) hab

end Canon
