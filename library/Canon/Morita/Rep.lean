/-
The functor of modules from finite-dimensional algebras to finite linear categories.
-/
import Canon.Lemmas.Morita.RightModule
import Canon.TensorCat.LinCat
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Representations of finite-dimensional algebras

A finite-dimensional algebra over a field has a finite linear category of finite-dimensional
right modules, and a finite-dimensional bimodule carries these modules along by the relative
tensor product. This is a functor of 2-categories from `Alg_k` to `LinCat_k`.

## Main definitions

* `CategoryTheory.MoritaAlg.rep k`: the pseudofunctor `A ↦ RightMod A`, `M ↦ (N ↦ N ⊗_A M)`,
  `f ↦ (N ↦ N ⊗_A f)`.
-/

noncomputable section

universe u

open Morita Morita.FinAlg

namespace CategoryTheory.MoritaAlg

open Bicategory

/-- The functor of 2-categories from the finite-dimensional algebras over a field `k`, their
finite-dimensional bimodules and all maps of these, to the finite linear categories, right exact
linear functors and natural transformations. An algebra `A` goes to its category of
finite-dimensional right modules, an `(A, B)`-bimodule `M` to the functor `N ↦ N ⊗_A M`, and a map
of bimodules `f` to the natural transformation with component `N ⊗_A f` at `N`. It is a
pseudofunctor: the comparisons with identities and composites are the unit and associativity
isomorphisms of relative tensor products.

Convention: any field, not only an algebraically closed one; a right module is a bimodule from `k`, whose left action on a vector space is unique; that this functor is symmetric monoidal, and that it is an equivalence, are properties that are not part of the definition.

See more: bdsv-modular-categories-bordism p.58
See more: bdsv-modular-categories-bordism p.57
See more: bdsv-modular-categories-bordism p.58 -/
def rep (k : Type u) [Field k] :
    Pseudofunctor (FinAlg k) (TensorCat.LinCat.{u, u, u + 1} k) where
  obj A :=
    { carrier := RightMod A
      isFiniteAbelian := isFiniteAbelian_rightMod A }
  map M := ⟨postcomp M, isRightExactLinear_postcomp M⟩
  map₂ {A B _ _} f := ⟨(Bicategory.postcomposing (unit k) A B).map f⟩
  map₂_id {A B} M :=
    TensorCat.LinCat.Hom₂.ext ((Bicategory.postcomposing (unit k) A B).map_id M)
  map₂_comp {A B _ _ _} f g :=
    TensorCat.LinCat.Hom₂.ext ((Bicategory.postcomposing (unit k) A B).map_comp f g)
  mapId A := TensorCat.LinCat.Hom.isoMk (Bicategory.rightUnitorNatIso (unit k) A)
  mapComp M N :=
    TensorCat.LinCat.Hom.isoMk (Bicategory.associatorNatIsoLeft (unit k) M N).symm
  map₂_whisker_left := by
    intros; exact TensorCat.LinCat.Hom₂.ext (NatTrans.ext (funext fun _ => by
      exact comp_whiskerLeft_symm _ _ _))
  map₂_whisker_right := by
    intro a b c f g η h; exact TensorCat.LinCat.Hom₂.ext (NatTrans.ext (funext fun x => by
      change x ◁ (η ▷ h) = (α_ x f h).inv ≫ (x ◁ η) ▷ h ≫ (α_ x g h).hom
      simp))
  map₂_associator := by
    intro a b c d f g h; exact TensorCat.LinCat.Hom₂.ext (NatTrans.ext (funext fun x => by
      change x ◁ (α_ f g h).hom = (α_ x (f ≫ g) h).inv ≫ (α_ x f g).inv ▷ h ≫
        𝟙 (((x ≫ f) ≫ g) ≫ h) ≫ (α_ (x ≫ f) g h).hom ≫ (α_ x f (g ≫ h)).hom
      simp))
  map₂_left_unitor := by
    intro a b f; exact TensorCat.LinCat.Hom₂.ext (NatTrans.ext (funext fun x => by
      change x ◁ (λ_ f).hom = (α_ x (𝟙 a) f).inv ≫ (ρ_ x).hom ▷ f ≫ 𝟙 (x ≫ f)
      simp))
  map₂_right_unitor := by
    intro a b f; exact TensorCat.LinCat.Hom₂.ext (NatTrans.ext (funext fun x => by
      change x ◁ (ρ_ f).hom = (α_ x f (𝟙 b)).inv ≫ (ρ_ (x ≫ f)).hom ≫ 𝟙 (x ≫ f)
      simp))

end CategoryTheory.MoritaAlg

end
