import Canon.Lemmas.Links3.Proofs.TensorCat.BimoduleFunctors
import Canon.Other.Proofs.HigherCategory.TensorMorita.Adjunction

/-!
# Equivalences and adjunctions of bimodule functors

The bimodule functors of the proofs are the 1-morphisms of the official bicategory of finite
bimodule categories.  The equivalences of bimodule categories are the equivalences in this
bicategory, and the adjunctions between bimodule functors its adjunctions.

## Main definition

* `Published3.Links.BimoduleAdjunctions.adjunctionEquiv`: the bijection between the adjunctions.

## Main result

* `Published3.Links.BimoduleAdjunctions.isBimoduleEquivalence_iff`: the equivalences.
-/

universe w v u

open CategoryTheory TensorCat
open Bicategory (leftZigzag rightZigzag)
open scoped Bicategory

namespace Published3.Links.BimoduleAdjunctions

open BimoduleFunctors (functorEquiv)

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- **Equivalences of bimodule categories**: a bimodule functor is one exactly when it is an
equivalence in the bicategory of finite bimodule categories. -/
theorem isBimoduleEquivalence_iff (F : M ⟶ N) :
    (functorEquiv F).IsBimoduleEquivalence ↔ ∃ e : Bicategory.Equivalence M N, e.hom = F := by
  constructor
  · rintro ⟨G, ⟨e⟩, ⟨e'⟩⟩
    obtain ⟨η⟩ := (FinBimodCat.nonempty_iso_toOtherFunctor_iff
      (f := F ≫ functorEquiv.symm G) (g := 𝟙 M)).1 ⟨e⟩
    obtain ⟨ε⟩ := (FinBimodCat.nonempty_iso_toOtherFunctor_iff
      (f := functorEquiv.symm G ≫ F) (g := 𝟙 N)).1 ⟨e'⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨functorEquiv e.inv, FinBimodCat.nonempty_iso_toOtherFunctor_iff.2 ⟨e.unit.symm⟩,
      FinBimodCat.nonempty_iso_toOtherFunctor_iff.2 ⟨e.counit⟩⟩

section Adjunction

variable {F : M ⟶ N} {G : N ⟶ M} (η : 𝟙 M ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 N)

/-- The first triangle identity in the bicategory of finite bimodule categories, on components. -/
theorem leftZigzag_eq_iff :
    leftZigzag η ε = (λ_ F).hom ≫ (ρ_ F).inv ↔
      ∀ m, F.toFunctor.map (η.1.app m) ≫ ε.1.app (F.toFunctor.obj m) = 𝟙 (F.toFunctor.obj m) := by
  have h (m) : (leftZigzag η ε).1.app m =
      F.toFunctor.map (η.1.app m) ≫ ε.1.app (F.toFunctor.obj m) := by
    rw [show leftZigzag η ε = η ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε by
      simp [leftZigzag, bicategoricalComp]]
    exact congrArg (F.toFunctor.map (η.1.app m) ≫ ·) (Category.id_comp _)
  have h' (m) : ((λ_ F).hom ≫ (ρ_ F).inv).1.app m =
    𝟙 (F.toFunctor.obj m) := Category.comp_id _
  exact ⟨fun e m => (h m).symm.trans ((congrArg (fun t => t.1.app m) e).trans (h' m)), fun e =>
    BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (h m).trans ((e m).trans (h' m).symm)))⟩

/-- The second triangle identity in the bicategory of finite bimodule categories, on components. -/
theorem rightZigzag_eq_iff :
    rightZigzag η ε = (ρ_ G).hom ≫ (λ_ G).inv ↔
      ∀ n, η.1.app (G.toFunctor.obj n) ≫ G.toFunctor.map (ε.1.app n) = 𝟙 (G.toFunctor.obj n) := by
  have h (n) : (rightZigzag η ε).1.app n =
      η.1.app (G.toFunctor.obj n) ≫ G.toFunctor.map (ε.1.app n) := by
    rw [show rightZigzag η ε = G ◁ η ≫ (α_ G F G).inv ≫ ε ▷ G by
      simp [rightZigzag, bicategoricalComp]]
    exact congrArg (η.1.app (G.toFunctor.obj n) ≫ ·) (Category.id_comp _)
  have h' (n) : ((ρ_ G).hom ≫ (λ_ G).inv).1.app n =
    𝟙 (G.toFunctor.obj n) := Category.comp_id _
  exact ⟨fun e n => (h n).symm.trans ((congrArg (fun t => t.1.app n) e).trans (h' n)), fun e =>
    BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => (h n).trans ((e n).trans (h' n).symm)))⟩

variable (F G) in
/-- **Adjunctions between bimodule functors** are the adjunctions in the bicategory of finite
bimodule categories, with the same units and counits. -/
noncomputable def adjunctionEquiv : Bicategory.Adjunction F G ≃
    Canon.BimoduleFunctorAdjunction (functorEquiv F) (functorEquiv G) where
  toFun a :=
    { adj :=
        { unit := a.unit.1
          counit := a.counit.1
          left_triangle_components := (leftZigzag_eq_iff a.unit a.counit).1 a.left_triangle
          right_triangle_components := (rightZigzag_eq_iff a.unit a.counit).1 a.right_triangle }
      unit := FinBimodCat.toOtherTransformation a.unit
      counit := FinBimodCat.toOtherTransformation a.counit
      unit_toNatTrans := rfl
      counit_toNatTrans := rfl }
  invFun a :=
    { unit := FinBimodCat.toOtherTransformation.symm a.unit
      counit := FinBimodCat.toOtherTransformation.symm a.counit
      left_triangle := (leftZigzag_eq_iff _ _).2 fun m => by
        have hu : a.unit.toNatTrans.app m = a.adj.unit.app m := by rw [a.unit_toNatTrans]
        have hc : a.counit.toNatTrans.app (F.toFunctor.obj m) =
          a.adj.counit.app (F.toFunctor.obj m) := by rw [a.counit_toNatTrans]
        exact (congrArg₂ (fun x y => F.toFunctor.map x ≫ y) hu hc).trans
          (a.adj.left_triangle_components m)
      right_triangle := (rightZigzag_eq_iff _ _).2 fun n => by
        have hu : a.unit.toNatTrans.app (G.toFunctor.obj n) =
          a.adj.unit.app (G.toFunctor.obj n) := by rw [a.unit_toNatTrans]
        have hc : a.counit.toNatTrans.app n = a.adj.counit.app n := by rw [a.counit_toNatTrans]
        exact (congrArg₂ (fun x y => x ≫ G.toFunctor.map y) hu hc).trans
          (a.adj.right_triangle_components n) }
  left_inv _ := rfl
  right_inv a := by
    obtain ⟨⟨_, _, _, _⟩, u, c, hu, hc⟩ := a
    dsimp at hu hc
    subst hu hc
    rfl

end Adjunction

end Published3.Links.BimoduleAdjunctions
