import Canon.Lemmas.TensorCat.GradedSpace
import Canon.Lemmas.TensorCat.VecG.GradedModules

/-!
# Homogeneous bases of graded modules

A homogeneous basis of a graded module is an isomorphism with the graded module of an object of
`Vec_G^ω`, and every graded module of finite dimension has one.

## Main results

* `TensorCat.VecG.gradedModulesIso`: the isomorphism of a homogeneous basis.
* `TensorCat.VecG.exists_gradedModules_iso`: a graded module of finite dimension has such a basis.
-/

open CategoryTheory groupCohomology

namespace TensorCat.VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ}

omit [Fintype G] in
/-- The part of degree `g` of a basis vector. -/
theorem degreeProj_piSingle (X : VecG k ω) (g : G) (i : X.ι) :
    degreeProj X g (Pi.single i 1) = if X.deg i = g then Pi.single i 1 else 0 := by
  funext a
  rw [degreeProj_apply]
  by_cases ha : a = i
  · subst ha
    split_ifs <;> rfl
  · split_ifs <;> simp [ha]

/-- The isomorphism given by a basis of homogeneous vectors. -/
noncomputable def gradedModulesIso (X : VecG k ω) (M : GradedModules k G)
    (b : Module.Basis X.ι k M.obj) (h : ∀ i, (M.proj (X.deg i)).hom (b i) = b i) :
    gradedModules.obj X ≅ M :=
  GroupGradedObj.isoMk b.equivFun.symm.toModuleIso fun g => ModuleCat.hom_ext
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (by
      change b.equivFun.symm (degreeProj X g (Pi.single i 1)) =
        (M.proj g).hom (b.equivFun.symm (Pi.single i 1))
      have h1 : b.equivFun.symm (Pi.single i 1) = b i := by
        simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
      rw [degreeProj_piSingle, h1, proj_of_homogeneous (h i)]
      split_ifs
      · exact h1
      · exact map_zero _))

/-- A graded module of finite dimension has a homogeneous basis. -/
theorem exists_gradedModules_iso (M : GradedModules k G) [Module.Finite k M.obj] :
    ∃ X : VecG k ω, Nonempty (gradedModules.obj X ≅ M) := by
  have hM : DirectSum.IsInternal fun g => LinearMap.eqLocus (M.proj g).hom LinearMap.id :=
    GradedSpace.isInternal_of_projections (fun g => (M.proj g).hom) (fun g v hv => hv)
      (fun g h hgh v hv => (proj_of_homogeneous hv h).trans (if_neg hgh))
      (eq_top_iff.2 fun v _ => by
        rw [← sum_proj_gradedModules M v]
        exact Submodule.sum_mem _ fun g _ =>
          Submodule.mem_iSup_of_mem g (proj_proj_gradedModules M g v))
  exact ⟨Obj.of k ω (Σ g, Fin (Module.finrank k (LinearMap.eqLocus (M.proj g).hom LinearMap.id)))
    Sigma.fst, ⟨gradedModulesIso _ M (hM.collectedBasis fun g => Module.finBasis k _)
      fun i => hM.collectedBasis_mem _ i⟩⟩

end TensorCat.VecG
