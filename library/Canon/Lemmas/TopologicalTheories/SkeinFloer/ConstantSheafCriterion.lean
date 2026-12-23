/-
When a locally constant sheaf is constant.
-/
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Constancy of locally constant sheaves

A sheaf of modules is constant with fibre `M` when a map from `M` to its global sections is
bijective on every stalk; so a family of germs, locally the germs of one section, that generates
every stalk makes it constant.

## Main results

* `FarTopology.SkeinFloer.nonempty_iso_constantSheaf_of_forall_germ_bijective`.
* `FarTopology.SkeinFloer.nonempty_iso_constantSheaf_of_germ_family`: constancy from a generating
  family of germs.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X : TopCat.{u}} (F : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- A map of a module to the global sections that is bijective on every stalk identifies the sheaf
with the constant sheaf. -/
theorem nonempty_iso_constantSheaf_of_forall_germ_bijective {M : ModuleCat.{u} R}
    (φ : M ⟶ F.presheaf.obj (op ⊤))
    (hφ : ∀ x : X, Function.Bijective (φ ≫ F.presheaf.germ ⊤ x (Opens.mem_top x))) :
    Nonempty ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj M ≅ F) := by
  let J := Opens.grothendieckTopology X
  let P : TopCat.Presheaf (ModuleCat.{u} R) X := (Functor.const (Opens X)ᵒᵖ).obj M
  let ψ : P ⟶ F.presheaf :=
    { app := fun U => φ ≫ F.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op
      naturality := fun U V i => by
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, ← F.presheaf.map_comp]
        rfl }
  let θ : (constantSheaf J (ModuleCat.{u} R)).obj M ⟶ F :=
    ((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv P F).symm ψ
  have hθ : toSheafify J P ≫ θ.hom = ψ :=
    ((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv_unit _ _ _).symm.trans
      (((sheafificationAdjunction J (ModuleCat.{u} R)).homEquiv P F).apply_symm_apply ψ)
  have hstalk : ∀ x, IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map θ.hom) := by
    intro x
    have h1 := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} R) P
    have h2 : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map ψ) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have hg : ∀ m : M, (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map ψ
          (P.germ ⊤ x (Opens.mem_top x) m) =
          (φ ≫ F.presheaf.germ ⊤ x (Opens.mem_top x)) m := fun m => by
        refine (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x) ψ m).trans ?_
        change F.presheaf.germ ⊤ x (Opens.mem_top x) (F.presheaf.map _ (φ m)) = _
        rw [F.presheaf.germ_res_apply]
        rfl
      have hsurj : ∀ a : P.stalk x, ∃ m : M, P.germ ⊤ x (Opens.mem_top x) m = a := fun a => by
        obtain ⟨U, hU, m, rfl⟩ := P.exists_germ_eq a
        exact ⟨m, (P.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hU m).symm⟩
      refine ⟨fun a b hab => ?_, fun c => ?_⟩
      · obtain ⟨m, rfl⟩ := hsurj a
        obtain ⟨n, rfl⟩ := hsurj b
        rw [hg, hg] at hab
        rw [(hφ x).1 hab]
      · obtain ⟨m, rfl⟩ := (hφ x).2 c
        exact ⟨_, hg m⟩
    have h3 : (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map ψ =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map (toSheafify J P) ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map θ.hom :=
      (congrArg (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map hθ.symm).trans
        ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map_comp (toSheafify J P) θ.hom)
    rw [h3] at h2
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 h2
  have : ∀ x, IsIso ((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x).map θ) := hstalk
  exact ⟨@asIso _ _ _ _ θ (TopCat.Presheaf.isIso_of_stalkFunctor_map_iso θ)⟩

/-- A family of germs, locally the germs of one section, that generates every stalk freely
identifies the sheaf with the constant sheaf with fibre `R`. -/
theorem nonempty_iso_constantSheaf_of_germ_family (a : ∀ x : X, F.presheaf.stalk x)
    (ha : ∀ x, ∃ (U : Opens X) (_ : x ∈ U) (s : F.presheaf.obj (op U)),
      ∀ y (hy : y ∈ U), F.presheaf.germ U y hy s = a y)
    (hgen : ∀ x, Function.Bijective fun r : R => r • a x) :
    Nonempty ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj
      (ModuleCat.of R R) ≅ F) := by
  choose U hU s hs using ha
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf U s := fun x x' => by
    refine TopCat.Presheaf.section_ext F _ _ _ fun z hz => ?_
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply, hs x z hz.1, hs x' z hz.2]
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hU x⟩) s hcompat
  refine nonempty_iso_constantSheaf_of_forall_germ_bijective F
    (ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight t)) fun x => ?_
  convert hgen x using 1
  funext r
  change F.presheaf.germ ⊤ x (Opens.mem_top x) (r • t) = r • a x
  rw [map_smul, ← hs x x (hU x), ← ht x, F.presheaf.germ_res_apply]

end FarTopology.SkeinFloer
