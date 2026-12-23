/-
The Kauffman bracket on the skein algebras of open subsets of the complex plane.
-/
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.FiniteGeneration.Reduction

/-!
# The Kauffman bracket of open subsets of the complex plane

The complex plane is oriented by its basis `1, i`.  The thickening of an open subset lies in `ℝ³`,
so the Kauffman bracket of framed links of `ℝ³` is a homomorphism from the skein algebra of the
open subset to the ring of coefficients.  The skein algebra of the whole plane is the ring of
coefficients.

## Main results

* `Published3.PlaneBracket.preserves_toSpace_basisOneI`: the orientation of the thickened plane.
* `Published3.PlaneBracket.exists_algHom_bracket_opens`: the homomorphism.
* `Published3.PlaneBracket.surjective_algebraMap_opens_of_eq_top`: the skein algebra of the whole
  plane.
-/

open scoped Manifold ContDiff

noncomputable section

open Skein Skein.ComplexPlane

namespace Published3.PlaneBracket

/-- The basis `1, i` of the complex plane is the standard basis of the Euclidean plane. -/
theorem map_orientation_basisOneI (h : Module.finrank ℝ ℂ =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
    Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr h)
        (Orientation.map (Fin (Module.finrank ℝ ℂ)) toPlane.toLinearEquiv
          (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) =
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr finrank_euclideanSpace_fin.symm)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex,
    ← Module.Basis.orientation_reindex]
  refine congrArg Module.Basis.orientation (Module.Basis.eq_of_apply_eq fun i => ?_)
  obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  change toPlane (Complex.basisOneI k) = _
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, toPlane,
    ← Complex.toBasis_orthonormalBasisOneI]
  exact Complex.orthonormalBasisOneI.repr_self k

/-- The thickening of the complex plane with the orientation of the basis `1, i` has the
orientation of `ℝ³`. -/
theorem preserves_toSpace_basisOneI :
    (thickenedOrientation (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Complex.basisOneI.reindex
      (finCongr Complex.finrank_real_complex.symm)).orientation)).Preserves
        (Manifold.Orientation.euclidean 3) toSpace := by
  have hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ toPlane := toPlane.contDiff.contMDiff
  have h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Complex.basisOneI.reindex
      (finCongr Complex.finrank_real_complex.symm)).orientation).Preserves
        (Manifold.Orientation.euclidean 2) toPlane := fun x => ⟨toPlane.toLinearEquiv, fun v => by
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl, map_orientation_basisOneI _⟩
  exact fun x => Manifold.Orientation.PreservesAt.comp (g := joinEuclidean)
    (f := Prod.map (toPlane : ℂ → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ))
    (preserves_joinEuclidean _)
    (preserves_prodMap_realLine h ((hp.of_le (m := 1) (by simp)).mdifferentiable one_ne_zero) x)
    ((contMDiff_joinEuclidean.of_le (m := 1) (by simp)).mdifferentiableAt one_ne_zero)
    (((hp.of_le (m := 1) (by simp)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero)

variable {R : Type*} [CommRing R] (A : Rˣ) {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
  (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)
include ho

/-- The Kauffman bracket of framed links of `ℝ³` is a homomorphism on the skein algebra of an open
subset of the complex plane. -/
theorem exists_algHom_bracket_opens (U : TopologicalSpace.Opens ℂ) :
    ∃ φ : SkeinAlgebra (o.restrictOpens U) R A →ₐ[R] R, ∀ L,
      φ (SkeinModule.mk _ _ _ L) = (L.map fun p => toSpace ((p.1 : ℂ), p.2)).bracket A := by
  refine ⟨(bracketHom A ho).comp (SkeinAlgebra.inclOpens o R A U), fun L => ?_⟩
  have h : SkeinAlgebra.inclOpens o R A U (SkeinModule.mk _ R A L) =
      SkeinModule.mk _ R A (L.map (Prod.map Subtype.val id)) :=
    SkeinModule.map_prodMap_id_mk contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves _) L
  rw [AlgHom.comp_apply, h, bracketHom_mk]
  exact congrArg (fun L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => L.bracket A)
    (FramedLink.map_map (FramedLink.coe_map_prodMap_id contMDiff_subtype_val
      Subtype.val_injective (o.restrictOpens_preserves _) L) _)

/-- The elements of the skein algebra of the whole plane are scalars. -/
theorem surjective_algebraMap_opens_of_eq_top {U : TopologicalSpace.Opens ℂ} (hU : U = ⊤) :
    Function.Surjective (algebraMap R (SkeinAlgebra (o.restrictOpens U) R A)) := fun x => by
  subst hU
  let e : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra (o.restrictOpens ⊤) R A :=
    SkeinAlgebra.mapAlgEquiv (Manifold.diffeomorphOpensTop 𝓘(ℝ, ℂ) ℂ ∞)
      o.preserves_diffeomorphOpensTop
  obtain ⟨y, rfl⟩ := e.surjective x
  refine ⟨bracketHom A ho y, ?_⟩
  conv_rhs => rw [eq_bracketHom_smul_one A ho y]
  rw [map_smul, map_one, Algebra.algebraMap_eq_smul_one]

end Published3.PlaneBracket
