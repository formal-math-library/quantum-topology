/-
The relative tensor product on the groupoid of bimodule categories and classes of equivalences.
-/
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.Dual.AssociatorExistence
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.Dual.AssociatorPentagon
import Canon.Lemmas.TensorCat.Dual.AssociatorTriangle
import Canon.Lemmas.TensorCat.Dual.CompositeExistence
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.InducedFunctorCongr
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.Picard.EquivalenceClasses
import Canon.TensorCat.TC.Adjunction

/-!
# The monoidal groupoid of bimodule categories

For a finite tensor category `C` the finite `C`-bimodule categories and the classes of their
equivalences form a monoidal category: the product is a chosen relative tensor product, the
product of morphisms is the induced functor, the associator is the associativity equivalence and
the unitors are the unit laws.

* `TensorCat.EquivClassCat.prodCat`, `TensorCat.EquivClassCat.prod`: the chosen composite.
* `TensorCat.EquivClassCat.isInduced_rep_tensorHom`,
  `TensorCat.EquivClassCat.isAssociator_rep_associator`: what the monoidal structure is.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace FinBimodCat

variable {A B C : FinTensorCat.{u, u, u + 1} k} {M M' M'' : FinBimodCat k A B}
  {N N' N'' : FinBimodCat k B C} {P P' P'' : FinBimodCat k A C} {c : Composite M N P}
  {c' : Composite M' N' P'} {F F₂ : M ⟶ M'} {G G₂ : N ⟶ N'} {H H₂ : P ⟶ P'}

/-- Functors induced by isomorphic pairs of bimodule functors are isomorphic. -/
theorem Composite.IsInduced.iso_of_iso (h : c.IsInduced c' F G H)
    (h₂ : c.IsInduced c' F₂ G₂ H₂) (φ : F ≅ F₂) (ψ : G ≅ G₂) : Nonempty (H ≅ H₂) :=
  IsInducedFunctor.nonempty_iso c.isRelativeDeligneProduct P'.isFiniteAbelian.abelian
    (fun a => P.leftAction_bilinear.1 a) (fun γ => P.rightAction_bilinear.1 γ)
    (fun a => P'.leftAction_bilinear.1 a) (fun γ => P'.rightAction_bilinear.1 γ)
    (IsInducedFunctor.congr c'.isBimoduleBalanced φ ψ h) h₂

/-- Two equivalences of bimodule categories induce an equivalence of their composites. -/
theorem Composite.exists_isInduced_isEquivalence (c : Composite M N P) (c' : Composite M' N' P')
    (F : M ⟶ M') (G : N ⟶ N') (hF : F.toFunctor.IsEquivalence)
    (hG : G.toFunctor.IsEquivalence) :
    ∃ H : P ⟶ P', c.IsInduced c' F G H ∧ H.toFunctor.IsEquivalence := by
  obtain ⟨F', ⟨φ⟩, ⟨φ'⟩⟩ := exists_inverse_of_isEquivalence F hF
  obtain ⟨G', ⟨ψ⟩, ⟨ψ'⟩⟩ := exists_inverse_of_isEquivalence G hG
  obtain ⟨H, hH⟩ := c.isRelativeDeligneProduct.exists_isInducedFunctor P'.isFiniteAbelian.abelian
    c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => P.leftAction_bilinear.1 a)
    (fun γ => P.rightAction_bilinear.1 γ) (fun a => P'.leftAction_bilinear.1 a)
    (fun γ => P'.rightAction_bilinear.1 γ) F G
  obtain ⟨H', hH'⟩ := c'.isRelativeDeligneProduct.exists_isInducedFunctor
    P.isFiniteAbelian.abelian c'.isBimoduleBalanced c.isBimoduleBalanced
    (fun a => P'.leftAction_bilinear.1 a) (fun γ => P'.rightAction_bilinear.1 γ)
    (fun a => P.leftAction_bilinear.1 a) (fun γ => P.rightAction_bilinear.1 γ) F' G'
  have h₁ : c.IsInduced c (F ≫ F') (G ≫ G') (H ≫ H') := IsInducedFunctor.comp hH hH'
  have h₂ : c'.IsInduced c' (F' ≫ F) (G' ≫ G) (H' ≫ H) := IsInducedFunctor.comp hH' hH
  have i₁ : c.IsInduced c (𝟙 M) (𝟙 N) (𝟙 P) := isInducedFunctor_id c.functor
  have i₂ : c'.IsInduced c' (𝟙 M') (𝟙 N') (𝟙 P') := isInducedFunctor_id c'.functor
  obtain ⟨e₁⟩ := h₁.iso_of_iso i₁ φ ψ
  obtain ⟨e₂⟩ := h₂.iso_of_iso i₂ φ' ψ'
  exact ⟨H, hH, Functor.IsEquivalence.mk' H'.toFunctor (toFunctorIso e₁).symm
    (toFunctorIso e₂)⟩

end FinBimodCat

open FinBimodCat

namespace EquivClassCat

variable {C : FinTensorCat.{u, u, u + 1} k}

/-- The chosen product of two bimodule categories. -/
def prodCat (M N : EquivClassCat C C) : EquivClassCat C C :=
  ⟨(FinBimodCat.exists_composite M.as N.as).choose⟩

/-- The chosen presentation of the product. -/
def prod (M N : EquivClassCat C C) : Composite M.as N.as (prodCat M N).as :=
  (FinBimodCat.exists_composite M.as N.as).choose_spec.some

variable {M M' N N' : EquivClassCat C C}

/-- The class of a functor induced by two classes. -/
def prodHom (f : M ⟶ M') (g : N ⟶ N') : prodCat M N ⟶ prodCat M' N' :=
  homMk _ ((prod M N).exists_isInduced_isEquivalence (prod M' N') (rep f) (rep g)
    (Class.rep_isEquivalence f) (Class.rep_isEquivalence g)).choose_spec.2

theorem isInduced_rep_prodHom (f : M ⟶ M') (g : N ⟶ N') :
    (prod M N).IsInduced (prod M' N') (rep f) (rep g) (rep (prodHom f g)) := by
  have h := ((prod M N).exists_isInduced_isEquivalence (prod M' N') (rep f) (rep g)
    (Class.rep_isEquivalence f) (Class.rep_isEquivalence g)).choose_spec
  obtain ⟨e⟩ := rep_homMk _ h.2
  exact IsInducedFunctor.of_iso e.symm h.1

theorem exists_associatorHom (M N L : EquivClassCat C C) :
    ∃ f : prodCat (prodCat M N) L ⟶ prodCat M (prodCat N L),
      Composite.IsAssociator (prod M N) (prod (prodCat M N) L) (prod N L)
        (prod M (prodCat N L)) (rep f) := by
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ := Composite.exists_isAssociator (prod M N)
    (prod (prodCat M N) L) (prod N L) (prod M (prodCat N L))
  have he : a.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' a'.toFunctor (toFunctorIso η).symm (toFunctorIso ε)
  obtain ⟨e⟩ := rep_homMk a he
  exact ⟨homMk a he, IsAssociator.of_iso e.symm ha⟩

theorem exists_leftUnitorHom (M : EquivClassCat C C) :
    ∃ f : prodCat ⟨regular C⟩ M ⟶ M,
      (prod ⟨regular C⟩ M).IsInduced (Composite.leftUnit M.as) (𝟙 (regular C)) (𝟙 M.as)
        (rep f) := by
  obtain ⟨a, ha, he⟩ := (prod ⟨regular C⟩ M).exists_isInduced_isEquivalence
    (Composite.leftUnit M.as) (𝟙 (regular C)) (𝟙 M.as)
    (inferInstanceAs (𝟭 (regular C).carrier).IsEquivalence)
    (inferInstanceAs (𝟭 M.as.carrier).IsEquivalence)
  obtain ⟨e⟩ := rep_homMk (M := prodCat ⟨regular C⟩ M) (N := M) a he
  exact ⟨homMk a he, IsInducedFunctor.of_iso e.symm ha⟩

theorem exists_rightUnitorHom (M : EquivClassCat C C) :
    ∃ f : prodCat M ⟨regular C⟩ ⟶ M,
      (prod M ⟨regular C⟩).IsInduced (Composite.rightUnit M.as) (𝟙 M.as) (𝟙 (regular C))
        (rep f) := by
  obtain ⟨a, ha, he⟩ := (prod M ⟨regular C⟩).exists_isInduced_isEquivalence
    (Composite.rightUnit M.as) (𝟙 M.as) (𝟙 (regular C))
    (inferInstanceAs (𝟭 M.as.carrier).IsEquivalence)
    (inferInstanceAs (𝟭 (regular C).carrier).IsEquivalence)
  obtain ⟨e⟩ := rep_homMk (M := prodCat M ⟨regular C⟩) (N := M) a he
  exact ⟨homMk a he, IsInducedFunctor.of_iso e.symm ha⟩

instance : MonoidalCategoryStruct (EquivClassCat C C) where
  tensorObj := prodCat
  whiskerLeft M _ _ g := prodHom (𝟙 M) g
  whiskerRight f N := prodHom f (𝟙 N)
  tensorHom f g := prodHom f g
  tensorUnit := ⟨regular C⟩
  associator M N L := asIso (exists_associatorHom M N L).choose
  leftUnitor M := asIso (exists_leftUnitorHom M).choose
  rightUnitor M := asIso (exists_rightUnitorHom M).choose

/-- The product of morphisms is induced by the pair. -/
theorem isInduced_rep_tensorHom (f : M ⟶ M') (g : N ⟶ N') :
    (prod M N).IsInduced (prod M' N') (rep f) (rep g) (rep (f ⊗ₘ g)) :=
  isInduced_rep_prodHom f g

/-- The associator is the associativity equivalence. -/
theorem isAssociator_rep_associator (M N L : EquivClassCat C C) :
    Composite.IsAssociator (prod M N) (prod (prodCat M N) L) (prod N L)
      (prod M (prodCat N L)) (rep (α_ M N L).hom) :=
  (exists_associatorHom M N L).choose_spec

theorem isInduced_rep_leftUnitor (M : EquivClassCat C C) :
    (prod ⟨regular C⟩ M).IsInduced (Composite.leftUnit M.as) (𝟙 (regular C)) (𝟙 M.as)
      (rep (λ_ M).hom) :=
  (exists_leftUnitorHom M).choose_spec

theorem isInduced_rep_rightUnitor (M : EquivClassCat C C) :
    (prod M ⟨regular C⟩).IsInduced (Composite.rightUnit M.as) (𝟙 M.as) (𝟙 (regular C))
      (rep (ρ_ M).hom) :=
  (exists_rightUnitorHom M).choose_spec

instance : MonoidalCategory (EquivClassCat C C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun M N => by
      obtain ⟨e₁⟩ := rep_id M
      obtain ⟨e₂⟩ := rep_id N
      obtain ⟨e₃⟩ := rep_id (prodCat M N)
      have hi : (prod M N).IsInduced (prod M N) (𝟙 M.as) (𝟙 N.as) (𝟙 (prodCat M N).as) :=
        isInducedFunctor_id (prod M N).functor
      obtain ⟨e⟩ := (isInduced_rep_tensorHom (𝟙 M) (𝟙 N)).iso_of_iso hi e₁ e₂
      exact hom_ext ⟨e ≪≫ e₃.symm⟩)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      obtain ⟨e₁⟩ := rep_comp f₁ g₁
      obtain ⟨e₂⟩ := rep_comp f₂ g₂
      obtain ⟨e₃⟩ := rep_comp (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂)
      have hc := IsInducedFunctor.comp (isInduced_rep_tensorHom f₁ f₂)
        (isInduced_rep_tensorHom g₁ g₂)
      obtain ⟨e⟩ := Composite.IsInduced.iso_of_iso hc
        (isInduced_rep_tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)) e₁.symm e₂.symm
      exact hom_ext ⟨e₃ ≪≫ e⟩)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      obtain ⟨e₁⟩ := rep_comp ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) (α_ Y₁ Y₂ Y₃).hom
      obtain ⟨e₂⟩ := rep_comp (α_ X₁ X₂ X₃).hom (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
      obtain ⟨e⟩ := Composite.IsAssociator.nonempty_iso_comp
        (isAssociator_rep_associator X₁ X₂ X₃) (isAssociator_rep_associator Y₁ Y₂ Y₃)
        (isInduced_rep_tensorHom f₁ f₂) (isInduced_rep_tensorHom (f₁ ⊗ₘ f₂) f₃)
        (isInduced_rep_tensorHom f₂ f₃) (isInduced_rep_tensorHom f₁ (f₂ ⊗ₘ f₃))
      exact hom_ext ⟨e₁ ≪≫ e ≪≫ e₂.symm⟩)
    (leftUnitor_naturality := fun {M N} f => by
      obtain ⟨e₁⟩ := rep_comp (𝟙 (𝟙_ (EquivClassCat C C)) ⊗ₘ f) (λ_ N).hom
      obtain ⟨e₂⟩ := rep_comp (λ_ M).hom f
      obtain ⟨e₃⟩ := rep_id (𝟙_ (EquivClassCat C C))
      have h₁ := IsInducedFunctor.comp
        (isInduced_rep_tensorHom (𝟙 (𝟙_ (EquivClassCat C C))) f) (isInduced_rep_leftUnitor N)
      have h₂ := IsInducedFunctor.comp (isInduced_rep_leftUnitor M)
        (isInducedFunctor_ofLeftAction M.as.leftAction_bilinear N.as.leftAction_bilinear (rep f))
      obtain ⟨e⟩ := Composite.IsInduced.iso_of_iso h₁ h₂
        (Bicategory.whiskerRightIso e₃ _)
        (Bicategory.rightUnitor (rep f) ≪≫ (Bicategory.leftUnitor (rep f)).symm)
      exact hom_ext ⟨e₁ ≪≫ e ≪≫ e₂.symm⟩)
    (rightUnitor_naturality := fun {M N} f => by
      obtain ⟨e₁⟩ := rep_comp (f ⊗ₘ 𝟙 (𝟙_ (EquivClassCat C C))) (ρ_ N).hom
      obtain ⟨e₂⟩ := rep_comp (ρ_ M).hom f
      obtain ⟨e₃⟩ := rep_id (𝟙_ (EquivClassCat C C))
      have h₁ := IsInducedFunctor.comp
        (isInduced_rep_tensorHom f (𝟙 (𝟙_ (EquivClassCat C C)))) (isInduced_rep_rightUnitor N)
      have h₂ := IsInducedFunctor.comp (isInduced_rep_rightUnitor M)
        (isInducedFunctor_ofRightAction M.as.rightAction_bilinear N.as.rightAction_bilinear
          (rep f))
      obtain ⟨e⟩ := Composite.IsInduced.iso_of_iso h₁ h₂
        (Bicategory.rightUnitor (rep f) ≪≫ (Bicategory.leftUnitor (rep f)).symm)
        (Bicategory.whiskerRightIso e₃ _)
      exact hom_ext ⟨e₁ ≪≫ e ≪≫ e₂.symm⟩)
    (pentagon := fun W X Y Z => by
      obtain ⟨c₁⟩ := rep_comp ((α_ W X Y).hom ⊗ₘ 𝟙 Z)
        ((α_ W (prodCat X Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom))
      obtain ⟨c₂⟩ := rep_comp (α_ W (prodCat X Y) Z).hom (𝟙 W ⊗ₘ (α_ X Y Z).hom)
      obtain ⟨c₃⟩ := rep_comp (α_ (prodCat W X) Y Z).hom (α_ W X (prodCat Y Z)).hom
      obtain ⟨eZ⟩ := rep_id Z
      obtain ⟨eW⟩ := rep_id W
      have l₁ : (prod (prodCat (prodCat W X) Y) Z).IsInduced (prod (prodCat W (prodCat X Y)) Z)
          (rep (α_ W X Y).hom) (𝟙 Z.as) (rep ((α_ W X Y).hom ⊗ₘ 𝟙 Z)) :=
        IsInducedFunctor.congr (Composite.isBimoduleBalanced _) (Iso.refl _) eZ
          (isInduced_rep_tensorHom _ _)
      have l₃ : (prod W (prodCat (prodCat X Y) Z)).IsInduced (prod W (prodCat X (prodCat Y Z)))
          (𝟙 W.as) (rep (α_ X Y Z).hom) (rep (𝟙 W ⊗ₘ (α_ X Y Z).hom)) :=
        IsInducedFunctor.congr (Composite.isBimoduleBalanced _) eW (Iso.refl _)
          (isInduced_rep_tensorHom _ _)
      obtain ⟨e⟩ := Composite.IsAssociator.pentagon
        (isAssociator_rep_associator (prodCat W X) Y Z)
        (isAssociator_rep_associator W X (prodCat Y Z)) (isAssociator_rep_associator W X Y) l₁
        (isAssociator_rep_associator W (prodCat X Y) Z) (isAssociator_rep_associator X Y Z) l₃
      exact hom_ext ⟨c₁ ≪≫ Bicategory.whiskerLeftIso _ c₂ ≪≫ e ≪≫ c₃.symm⟩)
    (triangle := fun M N => by
      obtain ⟨c₁⟩ := rep_comp (α_ M (𝟙_ (EquivClassCat C C)) N).hom (𝟙 M ⊗ₘ (λ_ N).hom)
      obtain ⟨eM⟩ := rep_id M
      obtain ⟨eN⟩ := rep_id N
      have h₁ : (prod (prodCat M (𝟙_ (EquivClassCat C C))) N).IsInduced (prod M N)
          (rep (ρ_ M).hom) (𝟙 N.as) (rep ((ρ_ M).hom ⊗ₘ 𝟙 N)) :=
        IsInducedFunctor.congr (Composite.isBimoduleBalanced _) (Iso.refl _) eN
          (isInduced_rep_tensorHom _ _)
      have h₂ : (prod M (prodCat (𝟙_ (EquivClassCat C C)) N)).IsInduced (prod M N)
          (𝟙 M.as) (rep (λ_ N).hom) (rep (𝟙 M ⊗ₘ (λ_ N).hom)) :=
        IsInducedFunctor.congr (Composite.isBimoduleBalanced _) eM (Iso.refl _)
          (isInduced_rep_tensorHom _ _)
      obtain ⟨e⟩ := Composite.IsAssociator.triangle
        (isAssociator_rep_associator M (𝟙_ (EquivClassCat C C)) N) (isInduced_rep_rightUnitor M)
        (isInduced_rep_leftUnitor N) h₁ h₂
      exact hom_ext ⟨c₁ ≪≫ e⟩)

end EquivClassCat

end TensorCat
