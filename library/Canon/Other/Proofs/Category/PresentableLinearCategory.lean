import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Presentable linear categories as a 2-category

We build the bicategory whose objects are the locally presentable `k`-linear categories, whose
1-morphisms are the `k`-linear functors preserving colimits, and whose 2-morphisms are the natural
isomorphisms. In particular every 2-morphism is invertible.
-/

universe w v u

namespace Canon

open CategoryTheory Limits

set_option linter.checkUnivs false in /-- A locally presentable category equipped with a
`k`-linear structure, called a presentable `k`-linear category. Together with cocontinuous linear
functors and natural isomorphisms, these make up the 2-category of presentable linear
categories. -/
structure PresentableLinearCategory (k : Type w) [CommRing k] where
  /-- The underlying type, whose terms are the objects of the category. -/
  carrier : Type u
  [category : Category.{v} carrier] [preadditive : Preadditive carrier]
  [linear : Linear k carrier] [isLocallyPresentable : IsLocallyPresentable.{v} carrier]

namespace PresentableLinearCategory

variable {k : Type w} [CommRing k]

instance :
    CoeSort (PresentableLinearCategory.{w, v, u} k) (Type u) where
  coe := carrier

instance (A : PresentableLinearCategory.{w, v, u} k) : Category.{v} A.carrier := A.category

instance (A : PresentableLinearCategory.{w, v, u} k) : Preadditive A.carrier := A.preadditive

instance (A : PresentableLinearCategory.{w, v, u} k) : Linear k A.carrier := A.linear

/-- The 1-morphisms: `k`-linear functors between presentable `k`-linear categories which preserve
colimits. -/
structure Hom
    (C Q : PresentableLinearCategory.{w, v, u} k) where
  /-- The functor between the underlying categories. -/
  functor : C ⥤ Q
  [additive : functor.Additive]
  [linear : functor.Linear k] [preservesColimits : PreservesColimitsOfSize.{v, v} functor]

instance {P Q : PresentableLinearCategory.{w, v, u} k}
    (S : Hom P Q) : S.functor.Additive := S.additive

instance :
    CategoryStruct (PresentableLinearCategory.{w, v, u} k) where
  Hom := Hom
  id A := { functor := 𝟭 A }
  comp S T :=
    { functor := S.functor ⋙ T.functor
      linear := by
        haveI := S.linear
        haveI := T.linear
        exact inferInstance
      preservesColimits := by
        haveI := S.preservesColimits
        haveI := T.preservesColimits
        exact inferInstance }

/-- The category of 1-morphisms from `P` to `Q`. Its morphisms are natural isomorphisms between
the underlying functors, taken in the core of the functor category. -/
@[simps]
instance homCategory
    (P Q : PresentableLinearCategory.{w, v, u} k) :
    Category (P ⟶ Q) where
  Hom S T := CoreHom (Core.mk S.functor) (Core.mk T.functor)
  id S := ⟨Iso.refl S.functor⟩
  comp α β := ⟨α.iso ≪≫ β.iso⟩

variable {P Q : PresentableLinearCategory.{w, v, u} k}

@[ext]
lemma hom₂_ext {S T : P ⟶ Q} {α β : S ⟶ T}
    (h : ∀ X, α.iso.hom.app X = β.iso.hom.app X) : α = β := by
  refine CoreHom.ext (Iso.ext (NatTrans.ext ?_))
  exact funext fun X => h X

/-- Promotes a natural isomorphism between underlying functors to an isomorphism between the
corresponding 1-morphisms. -/
@[simps]
def isoMk {F G : P ⟶ Q} (φ : F.functor ≅ G.functor) : F ≅ G where
  hom := ⟨φ⟩
  inv := ⟨φ.symm⟩

@[simp]
lemma id_functor (A : PresentableLinearCategory.{w, v, u} k) :
    (𝟙 A : A ⟶ A).functor = 𝟭 A := rfl

@[simp]
lemma comp_functor {R : PresentableLinearCategory.{w, v, u} k}
    (S : P ⟶ Q) (T : Q ⟶ R) : (S ≫ T).functor = S.functor ⋙ T.functor :=
  rfl

instance :
    Bicategory (PresentableLinearCategory.{w, v, u} k) where
  homCategory A B := inferInstanceAs (Category (A ⟶ B))
  whiskerLeft S _ _ α := CoreHom.mk (Functor.isoWhiskerLeft S.functor (CoreHom.iso α))
  whiskerRight α T := CoreHom.mk (Functor.isoWhiskerRight (CoreHom.iso α) T.functor)
  associator R S T :=
    isoMk (F := (R ≫ S) ≫ T) (G := R ≫ S ≫ T)
      (Functor.associator R.functor S.functor T.functor)
  leftUnitor S := isoMk (F := 𝟙 _ ≫ S) (Functor.leftUnitor S.functor)
  rightUnitor S := isoMk (F := S ≫ 𝟙 _) (Functor.rightUnitor S.functor)
  comp_whiskerLeft := by
    intros
    refine hom₂_ext fun X => ?_
    simp
  whiskerRight_comp := by
    intros
    refine hom₂_ext fun X => ?_
    simp
  whisker_assoc := by
    intros
    refine hom₂_ext fun X => ?_
    simp

end PresentableLinearCategory

end Canon
