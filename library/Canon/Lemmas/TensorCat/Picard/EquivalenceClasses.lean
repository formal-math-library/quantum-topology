/-
The groupoid of finite bimodule categories and classes of bimodule equivalences.
-/
import Canon.Lemmas.TensorCat.BimoduleFunctorIso
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Mathlib.CategoryTheory.Groupoid

/-!
# Bimodule categories and classes of equivalences

* `TensorCat.EquivClassCat C D`: the finite bimodule categories from `C` to `D`, with the
  bimodule equivalences up to isomorphism as morphisms. It is a groupoid.
-/

noncomputable section

namespace TensorCat

open CategoryTheory

universe u

variable {k : Type u} [Field k] {C D : FinTensorCat.{u, u, u + 1} k}

/-- The finite bimodule categories from `C` to `D`, as the objects of the category of classes of
bimodule equivalences. -/
structure EquivClassCat (C D : FinTensorCat.{u, u, u + 1} k) : Type (u + 2) where
  /-- The underlying bimodule category. -/
  as : FinBimodCat k C D

namespace EquivClassCat

/-- The bimodule equivalences between two bimodule categories. -/
abbrev Equivs (M N : EquivClassCat C D) :=
  { F : M.as ⟶ N.as // F.toFunctor.IsEquivalence }

/-- Isomorphism of bimodule equivalences. -/
def equivsSetoid (M N : EquivClassCat C D) : Setoid (Equivs M N) where
  r F G := Nonempty (F.1 ≅ G.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

/-- A class of bimodule equivalences. -/
def Class (M N : EquivClassCat C D) : Type (u + 2) :=
  ULift.{u + 2} (Quotient (equivsSetoid M N))

variable {M N L : EquivClassCat C D}

/-- The class of a bimodule equivalence. -/
def Class.mk (F : M.as ⟶ N.as) (hF : F.toFunctor.IsEquivalence) : Class M N :=
  ⟨Quotient.mk _ ⟨F, hF⟩⟩

/-- A chosen representative of a class. -/
def Class.rep (f : Class M N) : M.as ⟶ N.as :=
  (Quotient.out f.down).1

theorem Class.rep_isEquivalence (f : Class M N) : f.rep.toFunctor.IsEquivalence :=
  (Quotient.out f.down).2

theorem Class.ext {f g : Class M N} (h : Nonempty (f.rep ≅ g.rep)) : f = g :=
  ULift.ext _ _ ((Quotient.out_eq f.down).symm.trans
    ((Quotient.sound h).trans (Quotient.out_eq g.down)))

theorem Class.rep_mk (F : M.as ⟶ N.as) (hF : F.toFunctor.IsEquivalence) :
    Nonempty ((Class.mk F hF).rep ≅ F) :=
  Quotient.mk_out (s := equivsSetoid M N) ⟨F, hF⟩

theorem Class.rep_comp_isEquivalence (f : Class M N) (g : Class N L) :
    (f.rep ≫ g.rep).toFunctor.IsEquivalence := by
  have := f.rep_isEquivalence
  have := g.rep_isEquivalence
  change (f.rep.toFunctor ⋙ g.rep.toFunctor).IsEquivalence
  infer_instance

instance : CategoryStruct.{u + 2} (EquivClassCat C D) where
  Hom := Class
  id M := Class.mk (𝟙 M.as) (inferInstanceAs (𝟭 M.as.carrier).IsEquivalence)
  comp f g := Class.mk (f.rep ≫ g.rep) (f.rep_comp_isEquivalence g)

/-- The representative of a morphism. -/
abbrev rep (f : M ⟶ N) : M.as ⟶ N.as :=
  Class.rep f

/-- The morphism named by a bimodule equivalence. -/
abbrev homMk (F : M.as ⟶ N.as) (hF : F.toFunctor.IsEquivalence) : M ⟶ N :=
  Class.mk F hF

theorem hom_ext {f g : M ⟶ N} (h : Nonempty (rep f ≅ rep g)) : f = g :=
  Class.ext h

theorem rep_homMk (F : M.as ⟶ N.as) (hF : F.toFunctor.IsEquivalence) :
    Nonempty (rep (homMk F hF) ≅ F) :=
  Class.rep_mk F hF

theorem rep_id (M : EquivClassCat C D) : Nonempty (rep (𝟙 M) ≅ 𝟙 M.as) :=
  Class.rep_mk _ _

theorem rep_comp (f : M ⟶ N) (g : N ⟶ L) : Nonempty (rep (f ≫ g) ≅ rep f ≫ rep g) :=
  Class.rep_mk _ _

instance : Category.{u + 2} (EquivClassCat C D) where
  id_comp {M N} f := by
    obtain ⟨e⟩ := rep_comp (𝟙 M) f
    obtain ⟨e'⟩ := rep_id M
    exact hom_ext ⟨e ≪≫ Bicategory.whiskerRightIso e' _ ≪≫ Bicategory.leftUnitor _⟩
  comp_id {M N} f := by
    obtain ⟨e⟩ := rep_comp f (𝟙 N)
    obtain ⟨e'⟩ := rep_id N
    exact hom_ext ⟨e ≪≫ Bicategory.whiskerLeftIso _ e' ≪≫ Bicategory.rightUnitor _⟩
  assoc {W X Y Z} f g h := by
    obtain ⟨e₁⟩ := rep_comp (f ≫ g) h
    obtain ⟨e₂⟩ := rep_comp f g
    obtain ⟨e₃⟩ := rep_comp f (g ≫ h)
    obtain ⟨e₄⟩ := rep_comp g h
    exact hom_ext ⟨e₁ ≪≫ Bicategory.whiskerRightIso e₂ _ ≪≫ Bicategory.associator _ _ _ ≪≫
      (Bicategory.whiskerLeftIso _ e₄).symm ≪≫ e₃.symm⟩

instance : IsGroupoid (EquivClassCat C D) where
  all_isIso {M N} f := by
    obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ :=
      FinBimodCat.exists_inverse_of_isEquivalence (rep f) (Class.rep_isEquivalence f)
    have hG : G.toFunctor.IsEquivalence :=
      Functor.IsEquivalence.mk' (rep f).toFunctor (FinBimodCat.toFunctorIso ε).symm
        (FinBimodCat.toFunctorIso η)
    obtain ⟨e⟩ := rep_homMk G hG
    obtain ⟨e₁⟩ := rep_comp f (homMk G hG)
    obtain ⟨e₂⟩ := rep_id M
    obtain ⟨e₃⟩ := rep_comp (homMk G hG) f
    obtain ⟨e₄⟩ := rep_id N
    exact ⟨⟨homMk G hG,
      hom_ext ⟨e₁ ≪≫ Bicategory.whiskerLeftIso _ e ≪≫ η ≪≫ e₂.symm⟩,
      hom_ext ⟨e₃ ≪≫ Bicategory.whiskerRightIso e _ ≪≫ ε ≪≫ e₄.symm⟩⟩⟩

end EquivClassCat

end TensorCat
