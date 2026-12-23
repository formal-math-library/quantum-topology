/-
The action of a group pulled back along a monoidal equivalence.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Defs

/-!
# Pulling an action back along a monoidal equivalence

Let `e : C₀ ≌ D` be an equivalence of monoidal categories and `A` an action of a group `G` on
`D`.  The functors `e.functor ⋙ A_g ⋙ e.inverse` with the isomorphisms
`TensorCat.GroupAction.pullbackγ` form an action of `G` on `C₀`: the associativity of the
isomorphisms follows from that of `A` by the naturality of the counit of `e` and of the
isomorphisms of `A`.

* `TensorCat.GroupAction.pullback e A`: the pulled back action.
-/

open CategoryTheory MonoidalCategory

universe w' v₀ u₀ v u

namespace TensorCat

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The action of `G` on `C₀` pulled back along a monoidal equivalence `e : C₀ ≌ D`:
`g` acts by `e.functor ⋙ T_g ⋙ e.inverse`. -/
def GroupAction.pullback (e : C₀ ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (A : GroupAction G D) : GroupAction G C₀ where
  F g := e.functor ⋙ A.F g ⋙ e.inverse
  monoidal g := inferInstance
  isEquivalence g := inferInstance
  γ g h := GroupAction.pullbackγ e A g h
  γ_monoidal g h := inferInstance
  assoc g h l X := by
    have he : eqToHom (congrArg (fun m => (e.functor ⋙ A.F m ⋙ e.inverse).obj X)
          (mul_assoc g h l).symm) =
        e.inverse.map (eqToHom (congrArg (fun m => (A.F m).obj (e.functor.obj X))
          (mul_assoc g h l).symm)) :=
      (eqToHom_map e.inverse _).symm
    -- naturality of `γ_{g,h}` at the counit
    have h1 := (A.γ g h).hom.naturality
      (e.counit.app ((A.F l).obj (e.functor.obj X)))
    -- naturality of the counit at the component of `γ_{h,l}` of the pulled back action
    have h2 := e.counit.naturality ((A.F h).map (e.counit.app ((A.F l).obj (e.functor.obj X))) ≫
      (A.γ h l).hom.app (e.functor.obj X))
    have h3 := A.assoc g h l (e.functor.obj X)
    rw [GroupAction.pullbackγ_hom_app, GroupAction.pullbackγ_hom_app,
      GroupAction.pullbackγ_hom_app, GroupAction.pullbackγ_hom_app, he]
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2 ⊢
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    simp only [Category.assoc]
    rw [← Category.assoc ((A.γ g h).hom.app _), ← h1, Category.assoc, h3,
      ← Category.assoc ((A.F g).map (e.functor.map _)), ← Functor.map_comp, h2,
      Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]

end TensorCat
