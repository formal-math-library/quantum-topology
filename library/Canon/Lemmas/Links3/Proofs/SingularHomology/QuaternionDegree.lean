import Canon.Lemmas.Manifold3.ComplexSphere.Degree
import Canon.Published3.SingularHomology.SphereDegree

/-!
# The degree of a self-map of the three-sphere

The unit sphere of `ℂ²` is a three-sphere and also the group of unit quaternions.  The integer by
which a self-map acts on the third homology is the exponent of the power to which the map is
homotopic in that group.

## Main results

* `sphereDegree_conj`: the two degrees of a self-map of the unit sphere of `ℂ²` agree.
* `sphereDegree_conj_exponent`: the same for a map from the sphere to the unit quaternions.
-/

open Metric CategoryTheory AlgebraicTopology Manifold3.ComplexSphere
open scoped Quaternion

namespace Published3.Links.QuaternionDegree

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The unit sphere of Euclidean four-space. -/
private abbrev R : Type := sphere (0 : EuclideanSpace ℝ (Fin (2 + 2))) 1

/-- An integer by which a map acts on the homology is its degree. -/
theorem sphereDegree_eq {f : C(R, R)} {d : ℤ} (h : IsSphereDegree f d) : sphereDegree f = d := by
  obtain ⟨i⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ ℤ) (d := 3) (by simp)
  let e : (TopCat.singularHomology ℤ 3).obj (TopCat.of R) ≃+ ℤ := i.toAddEquiv
  have hf : IsSphereDegree f (sphereDegree f) := (exists_isSphereDegree f).choose_spec
  have h1 := congrArg e ((hf (e.symm 1)).symm.trans (h (e.symm 1)))
  rw [map_zsmul, map_zsmul, e.apply_symm_apply] at h1
  simpa using h1

/-- The power map acts on the third homology with coefficients in `ℤ` as the multiplication by its
exponent. -/
theorem map_powerMap (q : ℤ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (powerMap q)) = q • 𝟙 _ := by
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) 3
  let φ : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ := ULift.moduleEquiv.toModuleIso
  have h := (F.map φ.hom).naturality (TopCat.ofHom (powerMap q))
  have h1 : (F.obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (powerMap q)) = q • 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext (homologyMap_powerMap q))
  refine (cancel_epi ((F.map φ.hom).app (TopCat.of S))).1 (h.symm.trans ?_)
  rw [h1, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

/-- A self-map of the unit sphere of `ℂ²` acts on the third homology as the multiplication by its
exponent in the group of unit quaternions. -/
theorem map_eq_zsmul (f : C(S, S)) :
    (TopCat.singularHomology ℤ 3).map (TopCat.ofHom f) = degree f • 𝟙 _ :=
  (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ) 3 (f := TopCat.ofHom f)
    (g := TopCat.ofHom (powerMap (degree f)))
    (homotopic_iff_degree_eq.2 (degree_powerMap _).symm)).trans (map_powerMap _)

/-- **The two degrees agree**: on any identification of the unit sphere of `ℂ²` with that of
Euclidean four-space, the degree on homology of a self-map is its exponent in the group of unit
quaternions. -/
theorem sphereDegree_conj (e : S ≃ₜ R) (f : C(S, S)) :
    sphereDegree (n := 2) ((e : C(S, R)).comp (f.comp (e.symm : C(R, S)))) = degree f := by
  refine sphereDegree_eq fun α => ?_
  let H := TopCat.singularHomology ℤ 3
  have h : H.map (TopCat.ofHom (e.symm : C(R, S)) ≫ TopCat.ofHom f ≫ TopCat.ofHom (e : C(S, R))) =
      degree f • 𝟙 _ := by
    rw [H.map_comp, H.map_comp, map_eq_zsmul, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul, ← H.map_comp]
    have h2 : TopCat.ofHom (e.symm : C(R, S)) ≫ TopCat.ofHom (e : C(S, R)) = 𝟙 (TopCat.of R) :=
      TopCat.hom_ext (ContinuousMap.ext e.apply_symm_apply)
    rw [h2, H.map_id]
  exact congrArg (fun φ => φ.hom α) h

/-- A map from the sphere to the unit quaternions, read as a self-map of the sphere, has its
exponent as the degree on homology. -/
theorem sphereDegree_conj_exponent (e : S ≃ₜ R) (F : C(S, sphere (0 : ℍ[ℝ]) 1)) :
    sphereDegree (n := 2) ((e : C(S, R)).comp
      (((toQuaternion.symm : C(sphere (0 : ℍ[ℝ]) 1, S)).comp F).comp (e.symm : C(R, S)))) =
        exponent F := by
  rw [sphereDegree_conj, degree]
  exact congrArg exponent (ContinuousMap.ext fun x => toQuaternion.apply_symm_apply _)

end Published3.Links.QuaternionDegree
