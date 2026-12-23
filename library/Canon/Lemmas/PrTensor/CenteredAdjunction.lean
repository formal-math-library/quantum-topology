/-
Adjunctions in the bicategory of centered bimodule categories, through the underlying
functors.
-/
import Canon.Lemmas.PrTensor.CenteredZero
import Canon.PrTensor.Centered
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions of centered bimodule functors

An adjunction in the bicategory of centered bimodule categories is an adjunction between the
underlying functors whose unit and counit are bimodule transformations.

* `PrTensor.CenteredBimod.hom₂_ext` and the component lemmas: 2-morphisms are determined by
  their components, and identities, composites, whiskerings, associators and unitors are
  computed on components.
* `PrTensor.CenteredBimod.adjunctionToFunctor`, `PrTensor.CenteredBimod.adjunctionOfFunctor`:
  the passage between adjunctions in the bicategory and adjunctions of functors.
* `PrTensor.CenteredBimod.zeroAdjunction M N`: the zero functors between two centered
  bimodule categories are adjoint.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

namespace CenteredBimod

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

section Components

open Bicategory

variable {M N P Q : CenteredBimod C D}

/-- Two 2-morphisms with the same components are equal. -/
theorem hom₂_ext {f g : M ⟶ N} {η θ : f ⟶ g} (h : ∀ m, η.1.app m = θ.1.app m) : η = θ :=
  TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext h))

/-- The identity 2-morphism has identity components. -/
theorem id₂_val_app (f : M ⟶ N) (m : M.toBimodCatB.carrier) :
    (𝟙 f : f ⟶ f).1.app m = 𝟙 (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- 2-morphisms are composed as natural transformations. -/
theorem comp₂_val_app {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) (m : M.toBimodCatB.carrier) :
    (η ≫ θ).1.app m = η.1.app m ≫ θ.1.app m :=
  rfl

/-- Left whiskering evaluates the 2-morphism on the image of the first functor. -/
theorem whiskerLeft_val_app (f : M ⟶ N) {g h : N ⟶ P} (η : g ⟶ h) (m : M.toBimodCatB.carrier) :
    (f ◁ η).1.app m = η.1.app (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- Right whiskering applies the second functor to the components of the 2-morphism. -/
theorem whiskerRight_val_app {f g : M ⟶ N} (η : f ⟶ g) (h : N ⟶ P) (m : M.toBimodCatB.carrier) :
    (η ▷ h).1.app m = h.toHom.toBimoduleFunctor.toFunctor.map (η.1.app m) :=
  rfl

/-- The associator has identity components. -/
theorem associator_hom_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.toBimodCatB.carrier) :
    (α_ f g h).hom.1.app m =
      𝟙 (h.toHom.toBimoduleFunctor.toFunctor.obj
        (g.toHom.toBimoduleFunctor.toFunctor.obj (f.toHom.toBimoduleFunctor.toFunctor.obj m))) :=
  rfl

/-- The inverse of the associator has identity components. -/
theorem associator_inv_val_app (f : M ⟶ N) (g : N ⟶ P) (h : P ⟶ Q) (m : M.toBimodCatB.carrier) :
    (α_ f g h).inv.1.app m =
      𝟙 (h.toHom.toBimoduleFunctor.toFunctor.obj
        (g.toHom.toBimoduleFunctor.toFunctor.obj (f.toHom.toBimoduleFunctor.toFunctor.obj m))) :=
  rfl

/-- The left unitor has identity components. -/
theorem leftUnitor_hom_val_app (f : M ⟶ N) (m : M.toBimodCatB.carrier) :
    (λ_ f).hom.1.app m = 𝟙 (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- The inverse of the left unitor has identity components. -/
theorem leftUnitor_inv_val_app (f : M ⟶ N) (m : M.toBimodCatB.carrier) :
    (λ_ f).inv.1.app m = 𝟙 (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- The right unitor has identity components. -/
theorem rightUnitor_hom_val_app (f : M ⟶ N) (m : M.toBimodCatB.carrier) :
    (ρ_ f).hom.1.app m = 𝟙 (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

/-- The inverse of the right unitor has identity components. -/
theorem rightUnitor_inv_val_app (f : M ⟶ N) (m : M.toBimodCatB.carrier) :
    (ρ_ f).inv.1.app m = 𝟙 (f.toHom.toBimoduleFunctor.toFunctor.obj m) :=
  rfl

end Components

section Adjunction

variable {M N : CenteredBimod C D}

attribute [local simp] id₂_val_app comp₂_val_app whiskerLeft_val_app whiskerRight_val_app
  associator_hom_val_app associator_inv_val_app leftUnitor_hom_val_app leftUnitor_inv_val_app
  rightUnitor_hom_val_app rightUnitor_inv_val_app

/-- An adjunction in the bicategory of centered bimodules gives an adjunction between the
underlying functors, with the same unit and counit. -/
def adjunctionToFunctor {f : M ⟶ N} {g : N ⟶ M} (adj : Bicategory.Adjunction f g) :
    f.toHom.toBimoduleFunctor.toFunctor ⊣ g.toHom.toBimoduleFunctor.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := adj.unit.1
      counit := adj.counit.1
      left_triangle := by
        ext m
        have h := congrArg (fun t => t.1.app m) adj.left_triangle
        simp [-Bicategory.Adjunction.left_triangle, Bicategory.leftZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h
      right_triangle := by
        ext n
        have h := congrArg (fun t => t.1.app n) adj.right_triangle
        simp [-Bicategory.Adjunction.right_triangle, Bicategory.rightZigzag,
          bicategoricalComp] at h
        erw [Category.id_comp, Category.id_comp] at h
        simp
        exact h }

/-- The unit of the adjunction of underlying functors is the underlying transformation of
the unit. -/
theorem adjunctionToFunctor_unit {f : M ⟶ N} {g : N ⟶ M} (adj : Bicategory.Adjunction f g) :
    (adjunctionToFunctor adj).unit = adj.unit.1 :=
  rfl

/-- The counit of the adjunction of underlying functors is the underlying transformation of
the counit. -/
theorem adjunctionToFunctor_counit {f : M ⟶ N} {g : N ⟶ M}
    (adj : Bicategory.Adjunction f g) : (adjunctionToFunctor adj).counit = adj.counit.1 :=
  rfl

/-- An adjunction between the underlying functors of two centered bimodule functors whose
unit and counit underlie 2-morphisms, that is are bimodule transformations, is an
adjunction in the bicategory of centered bimodules. -/
def adjunctionOfFunctor {f : M ⟶ N} {g : N ⟶ M}
    (adj : f.toHom.toBimoduleFunctor.toFunctor ⊣ g.toHom.toBimoduleFunctor.toFunctor)
    (η : 𝟙 M ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 N) (hη : η.1 = adj.unit) (hε : ε.1 = adj.counit) :
    Bicategory.Adjunction f g where
  unit := η
  counit := ε
  left_triangle := by
    apply hom₂_ext
    intro m
    have h := adj.left_triangle_components m
    rw [← hη, ← hε] at h
    simp [Bicategory.leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact h
  right_triangle := by
    apply hom₂_ext
    intro n
    have h := adj.right_triangle_components n
    rw [← hη, ← hε] at h
    simp [Bicategory.rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact h

end Adjunction

section Zero

open PrTensorLemmas

variable {M N : CenteredBimod C D}

/-- The 2-morphism from any centered bimodule functor to one whose values are zero
objects. -/
noncomputable def homToOfIsZero (f : M ⟶ N) {g : M ⟶ N}
    (hg : ∀ m, IsZero (g.toHom.toBimoduleFunctor.toFunctor.obj m)) : f ⟶ g :=
  ⟨{ app := fun m => (hg m).from_ _
     naturality := fun _ _ _ => (hg _).eq_of_tgt _ _ },
    fun c m => (isZero_leftAction_bimodCat N.toBimodCatB c (hg m)).eq_of_tgt _ _,
    fun m d => (isZero_rightAction_bimodCat N.toBimodCatB (hg m) d).eq_of_tgt _ _⟩

/-- The 2-morphism from a centered bimodule functor whose values are zero objects to any
other. -/
noncomputable def homOfIsZero {f : M ⟶ N}
    (hf : ∀ m, IsZero (f.toHom.toBimoduleFunctor.toFunctor.obj m)) (g : M ⟶ N) : f ⟶ g :=
  ⟨{ app := fun m => (hf m).to_ _
     naturality := fun _ _ _ => (hf _).eq_of_src _ _ },
    fun _ _ => (hf _).eq_of_src _ _, fun _ _ => (hf _).eq_of_src _ _⟩

/-- A real adjunction that does not consist of identities: the zero functors between two
centered bimodules, in the two directions, are adjoint in the bicategory. -/
noncomputable def zeroAdjunction (M N : CenteredBimod C D) :
    Bicategory.Adjunction (zeroCenteredHom M N) (zeroCenteredHom N M) where
  unit := homToOfIsZero _ fun _ => isZero_bimodZeroObject M.toBimodCatB
  counit := homOfIsZero (fun _ => isZero_bimodZeroObject N.toBimodCatB) _
  left_triangle := hom₂_ext fun _ => (isZero_bimodZeroObject N.toBimodCatB).eq_of_tgt _ _
  right_triangle := hom₂_ext fun _ => (isZero_bimodZeroObject M.toBimodCatB).eq_of_tgt _ _

end Zero

end CenteredBimod

end PrTensor
