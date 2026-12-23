import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Complexes with free cohomology in degree zero

If the cohomology of a complex of modules is free of rank one, in degree zero, then each class of
degree zero of another complex is the image of the generator under a map of complexes.

## Main results

* `DerivedCategory.exists_map_of_bijective_smul`
-/

universe w u

open CategoryTheory Limits

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)}

/-- **Complexes with free cohomology in degree zero** are free. -/
theorem exists_map_of_bijective_smul
    (hK : ∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj K))
    {y : (homologyFunctor (ModuleCat.{u} R) 0).obj K} (hy : Function.Bijective fun r : R => r • y)
    (L : DerivedCategory (ModuleCat.{u} R)) (x : (homologyFunctor (ModuleCat.{u} R) 0).obj L) :
    ∃ f : K ⟶ L, ((homologyFunctor (ModuleCat.{u} R) 0).map f).hom y = x := by
  have : K.IsGE 0 := (isGE_iff _ _).2 fun i hi => hK i hi.ne
  have : K.IsLE 0 := (isLE_iff _ _).2 fun i hi => hK i hi.ne'
  obtain ⟨P, ⟨e⟩⟩ := K.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  let i : (homologyFunctor (ModuleCat.{u} R) 0).obj K ≅ P :=
    (homologyFunctor _ 0).mapIso e ≪≫ singleHomologyIso P
  let t : ModuleCat.of R R ≅ (homologyFunctor (ModuleCat.{u} R) 0).obj K :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ y) hy).toModuleIso
  have : Projective P := Projective.of_iso (t ≪≫ i) inferInstance
  obtain ⟨f, hf, -⟩ := existsUnique_map_homologyFunctor (P := P) (Y := L)
    (i.inv ≫ t.inv ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x))
  refine ⟨e.hom ≫ f, ?_⟩
  have h : t.hom ≫ (homologyFunctor (ModuleCat.{u} R) 0).map (e.hom ≫ f) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) := by
    rw [Functor.map_comp, ← cancel_epi t.inv, ← cancel_epi i.inv, ← hf]
    simp [i]
  have h' : t.hom.hom (1 : R) = y := one_smul R y
  exact (congrArg _ h').symm.trans ((ConcreteCategory.congr_hom h (1 : R)).trans (one_smul R x))

end DerivedCategory
