import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Models.FurtherTheory.CoherentPowers.Powers

/-!
# Semifree modules, localised at the quasi-isomorphisms

Over a field of characteristic zero the simplicial category of semifree modules over a dg algebra
is the localisation of the category of semifree modules at the quasi-isomorphisms.

## Main results

* `FurtherTheory.QCAffine.isLocalizationAt_semifreeModules`
-/

universe u

open CategoryTheory Opposite Simplicial SSet SimplicialCategory InfinityCat DerivedGeometry

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The category of semifree modules, localised at quasi-isomorphisms, is the coherent nerve of
the simplicial category of semifree modules. -/
theorem isLocalizationAt_semifreeModules :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.1.obj))
      (nerveMap (moduleFunctor R) ≫ CoherentNerve.ofNerve (semifreeModules R).Obj) := by
  have hM : IsLocalizationAt (nerveEdges (moduleQuasiIsos R))
      (CoherentNerve.ofNerve (semifreeModules R).Obj) :=
    isLocalizationAt_ofNerve_of_powers (modulePowers R) (moduleQuasiIsos R) moduleQuasiIsos_proj
      fun _ _ _ hf => invertsEdge_of_moduleQuasiIsos hf
  let inv {M N : (semifreeModules R).Obj} :=
    (Equiv.ofBijective _ (moduleHom_bijective M N)).symm
  have hinv : ∀ {M N : (semifreeModules R).Obj} (f : M ⟶ N), moduleHom (inv f) = f :=
    fun f => (Equiv.ofBijective _ (moduleHom_bijective _ _)).apply_symm_apply f
  let s : (semifreeModules R).Obj ⥤ SemifreeModuleCat R.1.obj :=
    { obj := fun M => M
      map := fun f => InducedCategory.homMk (inv f)
      map_id := fun M => InducedCategory.hom_ext
        ((moduleHom_bijective M M).1 ((hinv _).trans (moduleHom_id M).symm))
      map_comp := fun f g => InducedCategory.hom_ext ((moduleHom_bijective _ _).1
        ((hinv _).trans (((moduleHom_comp (inv f) (inv g)).trans
          (congrArg₂ (· ≫ ·) (hinv f) (hinv g))).symm))) }
  refine isLocalizationAt_nerveMap_comp_of_deformation hM (moduleFunctor R) s
    (fun _ _ f hf => MorphismProperty.map_mem_strictMap _ _ f hf)
    (fun M N f hf => (moduleQuasiIsos_moduleHom_iff (inv f)).1 ((hinv f).symm ▸ hf))
    { app := fun M => 𝟙 M
      naturality := fun M N f => ?_ }
    (fun M => DGModule.quasiIsomorphisms_of_bijective Function.bijective_id
      fun _ y hy => ⟨y, hy, rfl⟩)
    { app := fun M => 𝟙 M
      naturality := fun M N f => ?_ } (fun M => ?_)
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact InducedCategory.hom_ext ((moduleHom_bijective _ _).1 (hinv _).symm)
  · exact (Category.comp_id _).trans ((hinv f).symm.trans (Category.id_comp _).symm)
  · have h : moduleQuasiIsos R (moduleHom
        (𝟙 (SemifreeModule.toDGModule (M : SemifreeModule R.1.obj)))) :=
      (moduleQuasiIsos_moduleHom_iff (M := M) (N := M) _).2
        (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id
          fun _ y hy => ⟨y, hy, rfl⟩)
    exact (congrArg (fun f : M ⟶ M => moduleQuasiIsos R f) (moduleHom_id M)).mp h

end FurtherTheory.QCAffine
