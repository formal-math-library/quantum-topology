/-
Composites of the regular bimodule category twisted by objects of a braided category.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.TC.Adjunction
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Twisted products of a braided category with itself

An invertible object `z` of a braided finite tensor category `C` turns the unit law
`(u, v) ↦ u ⊗ v` into another presentation `(u, v) ↦ z ⊗ (u ⊗ v)` of the regular bimodule
category as the composite of two copies of itself.

* `TensorCat.FinBimodCat.twistComposite z`: the composite.
* `TensorCat.BimodClass.twistAssocIso`: an isomorphism `A ⊗ B ≅ D ⊗ E` gives an associativity
  isomorphism between the composites twisted by `B`, `A` and by `E`, `D`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

namespace FinBimodCat

/-- `m ↦ z ⊗ m`, commuting with the left action through the braiding. -/
def braidedMul (z : C.carrier) : regular C ⟶ regular C :=
  (regular C).actCenterObj ((Center.ofBraided C.carrier).obj z)

theorem isEquivalence_braidedMul {z w : C.carrier} (e : z ⊗ w ≅ 𝟙_ C.carrier)
    (e' : w ⊗ z ≅ 𝟙_ C.carrier) : (braidedMul z).toFunctor.IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorLeft w : C.carrier ⥤ C.carrier)
    ((leftUnitorNatIso C.carrier).symm ≪≫ (tensoringLeft C.carrier).mapIso e'.symm ≪≫
      tensorLeftTensor w z)
    ((tensorLeftTensor z w).symm ≪≫ (tensoringLeft C.carrier).mapIso e ≪≫
      leftUnitorNatIso C.carrier)

/-- The composite `(u, v) ↦ z ⊗ (u ⊗ v)`. -/
abbrev twistComposite (z : C.carrier) (hz : (braidedMul z).toFunctor.IsEquivalence) :
    Composite (regular C) (regular C) (regular C) :=
  (Composite.leftUnit (regular C)).postcomp (braidedMul z) hz

end FinBimodCat

namespace BimodClass

open FinBimodCat

variable {A B D E : C.carrier}

/-- `A ⊗ ((B ⊗ (u ⊗ v)) ⊗ r) ≅ D ⊗ (u ⊗ (E ⊗ (v ⊗ r)))`: after `ψ`, the object `E` moves past `u`
by the braiding. -/
def twistAssocApp (ψ : A ⊗ B ≅ D ⊗ E) (u v r : C.carrier) :
    A ⊗ (B ⊗ (u ⊗ v)) ⊗ r ≅ D ⊗ u ⊗ E ⊗ v ⊗ r :=
  whiskerLeftIso A (α_ B (u ⊗ v) r ≪≫ whiskerLeftIso B (α_ u v r)) ≪≫
    (α_ A B (u ⊗ v ⊗ r)).symm ≪≫ whiskerRightIso ψ (u ⊗ v ⊗ r) ≪≫ α_ D E (u ⊗ v ⊗ r) ≪≫
      whiskerLeftIso D ((α_ E u (v ⊗ r)).symm ≪≫ whiskerRightIso (β_ E u) (v ⊗ r) ≪≫
        α_ u E (v ⊗ r))

theorem twistAssocApp_hom (ψ : A ⊗ B ≅ D ⊗ E) (u v r : C.carrier) :
    (twistAssocApp ψ u v r).hom =
      𝟙 _ ⊗≫ ψ.hom ▷ (u ⊗ v ⊗ r) ⊗≫ D ◁ (β_ E u).hom ▷ (v ⊗ r) ⊗≫ 𝟙 _ := by
  simp [twistAssocApp]
  monoidal

theorem twistAssocApp_naturality (ψ : A ⊗ B ≅ D ⊗ E) {m m' n n' x x' : C.carrier} (f : m ⟶ m')
    (g : n ⟶ n') (h : x ⟶ x') :
    A ◁ (B ◁ (f ▷ n) ≫ B ◁ (m' ◁ g)) ▷ x ≫ A ◁ (B ⊗ m' ⊗ n') ◁ h ≫
        (twistAssocApp ψ m' n' x').hom =
      (twistAssocApp ψ m n x).hom ≫ D ◁ f ▷ (E ⊗ n ⊗ x) ≫
        D ◁ m' ◁ (E ◁ g ▷ x ≫ E ◁ n' ◁ h) := by
  rw [twistAssocApp_hom, twistAssocApp_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ B) ◁ (f ⊗ₘ g ⊗ₘ h) ≫ ψ.hom ▷ (m' ⊗ n' ⊗ x')) ⊗≫
          D ◁ (β_ E m').hom ▷ (n' ⊗ x') ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ ψ.hom ▷ (m ⊗ n ⊗ x) ⊗≫ D ◁ ((E ◁ f ≫ (β_ E m').hom) ▷ (n ⊗ x) ≫
          (m' ⊗ E) ◁ (g ⊗ₘ h)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      have e := whisker_exchange (β_ E m').hom (g ⊗ₘ h)
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      rw [← e]
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_right]
      simp only [MonoidalCategory.tensorHom_def]
      monoidal

theorem twistAssocApp_balancing_left (ψ : A ⊗ B ≅ D ⊗ E) (m β n x : C.carrier) :
    A ◁ (B ◁ (α_ m β n).hom) ▷ x ≫ (twistAssocApp ψ m (β ⊗ n) x).hom ≫
        D ◁ m ◁ (E ◁ (α_ β n x).hom ≫ (α_ E β (n ⊗ x)).inv ≫ (β_ E β).hom ▷ (n ⊗ x) ≫
          (α_ β E (n ⊗ x)).hom) =
      (twistAssocApp ψ (m ⊗ β) n x).hom ≫ D ◁ (α_ m β (E ⊗ n ⊗ x)).hom := by
  simp [twistAssocApp]
  monoidal

theorem twistAssocApp_balancing_right (ψ : A ⊗ B ≅ D ⊗ E) (m n γ x : C.carrier) :
    A ◁ ((B ◁ (α_ m n γ).inv ≫ (α_ B (m ⊗ n) γ).inv) ▷ x) ≫
        A ◁ (α_ (B ⊗ m ⊗ n) γ x).hom ≫ (twistAssocApp ψ m n (γ ⊗ x)).hom =
      (twistAssocApp ψ m (n ⊗ γ) x).hom ≫ D ◁ m ◁ E ◁ (α_ n γ x).hom := by
  simp [twistAssocApp]
  monoidal

theorem twistAssocApp_left (ψ : A ⊗ B ≅ D ⊗ E) (c m n x : C.carrier) :
    A ◁ ((B ◁ (α_ c m n).hom ≫ (α_ B c (m ⊗ n)).inv ≫ (β_ B c).hom ▷ (m ⊗ n) ≫
        (α_ c B (m ⊗ n)).hom) ▷ x) ≫
      (A ◁ (α_ c (B ⊗ m ⊗ n) x).hom ≫ (α_ A c ((B ⊗ m ⊗ n) ⊗ x)).inv ≫
        (β_ A c).hom ▷ ((B ⊗ m ⊗ n) ⊗ x) ≫ (α_ c A ((B ⊗ m ⊗ n) ⊗ x)).hom) ≫
      c ◁ (twistAssocApp ψ m n x).hom =
    (twistAssocApp ψ (c ⊗ m) n x).hom ≫
      D ◁ (α_ c m (E ⊗ n ⊗ x)).hom ≫ (α_ D c (m ⊗ E ⊗ n ⊗ x)).inv ≫
        (β_ D c).hom ▷ (m ⊗ E ⊗ n ⊗ x) ≫ (α_ c D (m ⊗ E ⊗ n ⊗ x)).hom := by
  rw [twistAssocApp_hom, twistAssocApp_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ (A ⊗ B) c).hom ≫ c ◁ ψ.hom) ▷ (m ⊗ n ⊗ x) ⊗≫
          c ◁ D ◁ (β_ E m).hom ▷ (n ⊗ x) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ ψ.hom ▷ (c ⊗ m ⊗ n ⊗ x) ⊗≫ (β_ (D ⊗ E) c).hom ▷ (m ⊗ n ⊗ x) ⊗≫
          c ◁ D ◁ (β_ E m).hom ▷ (n ⊗ x) ⊗≫ 𝟙 _ := by
      rw [← BraidedCategory.braiding_naturality_left]
      monoidal
    _ = 𝟙 _ ⊗≫ ψ.hom ▷ (c ⊗ m ⊗ n ⊗ x) ⊗≫ D ◁ (β_ E c).hom ▷ (m ⊗ n ⊗ x) ⊗≫
          ((β_ D c).hom ▷ (E ⊗ m) ≫ (c ⊗ D) ◁ (β_ E m).hom) ▷ (n ⊗ x) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
      monoidal

theorem twistAssocApp_right (ψ : A ⊗ B ≅ D ⊗ E) (m n x d : C.carrier) :
    (A ◁ (α_ (B ⊗ m ⊗ n) x d).inv ≫ (α_ A ((B ⊗ m ⊗ n) ⊗ x) d).inv) ≫
        (twistAssocApp ψ m n x).hom ▷ d =
      (twistAssocApp ψ m n (x ⊗ d)).hom ≫
        D ◁ m ◁ (E ◁ (α_ n x d).inv ≫ (α_ E (n ⊗ x) d).inv) ≫
          (D ◁ (α_ m (E ⊗ n ⊗ x) d).inv ≫ (α_ D (m ⊗ E ⊗ n ⊗ x) d).inv) := by
  simp [twistAssocApp]
  monoidal

/-- The associativity isomorphism given by `ψ`. -/
def twistAssocIso (hA : (braidedMul A).toFunctor.IsEquivalence)
    (hB : (braidedMul B).toFunctor.IsEquivalence) (hD : (braidedMul D).toFunctor.IsEquivalence)
    (hE : (braidedMul E).toFunctor.IsEquivalence) (ψ : A ⊗ B ≅ D ⊗ E) :
    AssocIso (twistComposite B hB) (twistComposite A hA) (twistComposite E hE)
      (twistComposite D hD) where
  iso m n x := twistAssocApp ψ m n x
  iso_naturality f g h := twistAssocApp_naturality ψ f g h
  iso_balancing_left m β n x := twistAssocApp_balancing_left ψ m β n x
  iso_balancing_right m n γ x := twistAssocApp_balancing_right ψ m n γ x
  iso_left α m n x := twistAssocApp_left ψ α m n x
  iso_right m n x d := twistAssocApp_right ψ m n x d

/-- Five associativity isomorphisms given by `ψ`'s fail the pentagon by the scalar by which the
`ψ`'s fail to commute, the braiding exchanging the factor of `C` and that of `E`. -/
theorem twistAssocApp_pentagon {A B C₁ D E F H I J K : C.carrier} (ψ₁ : A ⊗ B ≅ D ⊗ E)
    (ψ₂ : D ⊗ C₁ ≅ F ⊗ H) (ψ₃ : B ⊗ C₁ ≅ I ⊗ J) (ψ₄ : A ⊗ I ≅ F ⊗ K) (ψ₅ : K ⊗ J ≅ H ⊗ E)
    (c : k)
    (hψ : (α_ A B C₁).inv ≫ ψ₁.hom ▷ C₁ ≫ (α_ D E C₁).hom ≫ D ◁ (β_ E C₁).hom ≫
        (α_ D C₁ E).inv ≫ ψ₂.hom ▷ E ≫ (α_ F H E).hom =
      c • (A ◁ ψ₃.hom ≫ (α_ A I J).inv ≫ ψ₄.hom ▷ J ≫ (α_ F K J).hom ≫ F ◁ ψ₅.hom))
    (u v r s : C.carrier) :
    (twistAssocApp ψ₁ (C₁ ⊗ u ⊗ v) r s).hom ≫ (twistAssocApp ψ₂ u v (E ⊗ r ⊗ s)).hom =
      c • (A ◁ (twistAssocApp ψ₃ u v r).hom ▷ s ≫ (twistAssocApp ψ₄ u (J ⊗ v ⊗ r) s).hom ≫
        F ◁ u ◁ (twistAssocApp ψ₅ v r s).hom) := by
  simp only [twistAssocApp_hom]
  let L := (α_ A B C₁).inv ≫ ψ₁.hom ▷ C₁ ≫ (α_ D E C₁).hom ≫ D ◁ (β_ E C₁).hom ≫
    (α_ D C₁ E).inv ≫ ψ₂.hom ▷ E ≫ (α_ F H E).hom
  let R := A ◁ ψ₃.hom ≫ (α_ A I J).inv ≫ ψ₄.hom ▷ J ≫ (α_ F K J).hom ≫ F ◁ ψ₅.hom
  let T : (F ⊗ H ⊗ E) ⊗ u ⊗ v ⊗ r ⊗ s ⟶ F ⊗ u ⊗ H ⊗ v ⊗ E ⊗ r ⊗ s :=
    𝟙 _ ⊗≫ F ◁ H ◁ (β_ E u).hom ▷ (v ⊗ r ⊗ s) ⊗≫ F ◁ (β_ H u).hom ▷ (E ⊗ v ⊗ r ⊗ s) ⊗≫
      F ◁ u ◁ H ◁ (β_ E v).hom ▷ (r ⊗ s) ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ L ▷ (u ⊗ v ⊗ r ⊗ s) ≫ T := by
      calc
        _ = 𝟙 _ ⊗≫ ψ₁.hom ▷ (C₁ ⊗ u ⊗ v ⊗ r ⊗ s) ⊗≫
              D ◁ (β_ E C₁).hom ▷ (u ⊗ v ⊗ r ⊗ s) ⊗≫
              ((D ⊗ C₁) ◁ ((β_ E (u ⊗ v)).hom ▷ (r ⊗ s)) ≫
                ψ₂.hom ▷ (((u ⊗ v) ⊗ E) ⊗ r ⊗ s)) ⊗≫
              F ◁ (β_ H u).hom ▷ (v ⊗ E ⊗ r ⊗ s) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_hom]
          monoidal
        _ = 𝟙 _ ⊗≫ L ▷ (u ⊗ v ⊗ r ⊗ s) ⊗≫ F ◁ H ◁ (β_ E u).hom ▷ (v ⊗ r ⊗ s) ⊗≫
              F ◁ (((H ⊗ u) ◁ (β_ E v).hom ≫ (β_ H u).hom ▷ (v ⊗ E)) ▷ (r ⊗ s)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, BraidedCategory.braiding_tensor_right_hom]
          simp only [L]
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          simp only [T]
          monoidal
    _ = c • (𝟙 _ ⊗≫ R ▷ (u ⊗ v ⊗ r ⊗ s) ≫ T) := by
      rw [show L = c • R from hψ]
      simp [monoidalComp]
    _ = _ := by
      congr 1
      symm
      calc
        _ = 𝟙 _ ⊗≫ A ◁ ψ₃.hom ▷ (u ⊗ v ⊗ r ⊗ s) ⊗≫
              ((A ⊗ I) ◁ ((β_ J u).hom ▷ (v ⊗ r ⊗ s)) ≫
                ψ₄.hom ▷ ((u ⊗ J) ⊗ v ⊗ r ⊗ s)) ⊗≫
              F ◁ (β_ K u).hom ▷ (J ⊗ v ⊗ r ⊗ s) ⊗≫
              F ◁ u ◁ ψ₅.hom ▷ (v ⊗ r ⊗ s) ⊗≫ F ◁ u ◁ H ◁ (β_ E v).hom ▷ (r ⊗ s) ⊗≫ 𝟙 _ := by
          monoidal
        _ = 𝟙 _ ⊗≫ A ◁ ψ₃.hom ▷ (u ⊗ v ⊗ r ⊗ s) ⊗≫ ψ₄.hom ▷ (J ⊗ u ⊗ v ⊗ r ⊗ s) ⊗≫
              F ◁ ((β_ (K ⊗ J) u).hom ≫ u ◁ ψ₅.hom) ▷ (v ⊗ r ⊗ s) ⊗≫
              F ◁ u ◁ H ◁ (β_ E v).hom ▷ (r ⊗ s) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom]
          monoidal
        _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
          simp only [R, T]
          monoidal

end BimodClass

end TensorCat

end
