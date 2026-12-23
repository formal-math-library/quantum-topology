/-
Extension data are the gluing data of the proofs.
-/
import Canon.Lemmas.Links5.Proofs.GluedExtension.Total
import Canon.Lemmas.Published5.ExtensionOfCore
import Canon.Lemmas.TensorCat.Picard.UnitCoherence

/-!
# Extension data

Gluing data contain an equivalence of `C` with the part of degree one. If it keeps products, it
gives the unit isomorphisms of extension data. Such an equivalence always exists, and the glued
category depends on it only through its unit object.

* `Links5.exists_gluingData_eq`: gluing data, with another equivalence, are extension data.
* `Links5.changeUnit`: their glued categories are the same, except for the unit objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat FinBimodCat Published5

namespace Links5

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

/-- A product on a copy of `C` is carried to the tensor product of `C` by some equivalence. -/
theorem exists_isInduced_unit {N : FinBimodCat k C C} (c : Composite N N N) (U : regular C ⟶ N)
    (hU : U.toFunctor.IsEquivalence) :
    ∃ V : regular C ⟶ N, V.toFunctor.IsEquivalence ∧
      (Composite.leftUnit (regular C)).IsInduced c V V V := by
  obtain ⟨U', ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence U hU
  obtain ⟨W, hW, h⟩ := Composite.exists_unitor_equivalence c (𝟙 N)
    (inferInstanceAs (𝟭 N.carrier).IsEquivalence) U'
    (Functor.IsEquivalence.mk' U.toFunctor (toFunctorIso ε).symm (toFunctorIso η))
  obtain ⟨V, ⟨η'⟩, ⟨ε'⟩⟩ := exists_inverse_of_isEquivalence W hW
  have hV : V.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' W.toFunctor (toFunctorIso ε').symm (toFunctorIso η')
  obtain ⟨H, hH, -⟩ := (Composite.leftUnit (regular C)).exists_isInduced_isEquivalence c V V hV hV
  obtain ⟨i⟩ := Composite.IsInduced.iso_of_iso (IsInducedFunctor.comp hH h)
    (isInducedFunctor_id (Composite.leftUnit (regular C)).functor) ε' ε'
  refine ⟨V, hV, IsInducedFunctor.of_iso ?_ hH⟩
  exact (Bicategory.rightUnitor H).symm ≪≫ Bicategory.whiskerLeftIso H η'.symm ≪≫
    (Bicategory.associator H W V).symm ≪≫ Bicategory.whiskerRightIso
      (Bicategory.whiskerLeftIso H (Bicategory.leftUnitor W).symm ≪≫ i) V ≪≫
        Bicategory.leftUnitor V

variable {M : G → FinBimodCat k C C}

/-- Gluing data whose equivalence of `C` with the part of degree one keeps products are extension
data. -/
def extensionData (Γ : GluingData M)
    (e : ∀ c d : C.carrier, Γ.unit.toFunctor.obj (c ⊗ d : C.carrier) ≅
      ((Γ.prod (one_mul 1)).functor.functor.obj (Γ.unit.toFunctor.obj c)).obj
        (Γ.unit.toFunctor.obj d))
    (he : (Composite.leftUnit (regular C)).IsInducedIso (Γ.prod (one_mul 1)) Γ.unit Γ.unit Γ.unit
      e) : ExtensionData C G :=
  .ofCore
    { component := M
      product := Γ.prod
      assoc := fun p q p' q' => Γ.assoc p p' q q'
      pentagon := fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s =>
        (Γ.pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s).symm
      unit := Γ.unit
      unit_isEquivalence := Γ.unit_isEquivalence
      unitIso := e
      isInducedIso_unitIso := he }

theorem gluingData_extensionData (Γ : GluingData M) (e he) :
    (extensionData Γ e he).gluingData = Γ :=
  rfl

/-- **Gluing data are extension data** up to the equivalence of `C` with the part of degree one:
there is one that keeps products. -/
theorem exists_gluingData_eq (Γ : GluingData M) : ∃ (V : regular C ⟶ M 1)
    (hV : V.toFunctor.IsEquivalence) (e : _) (he : _),
      (extensionData { Γ with unit := V, unit_isEquivalence := hV } e he).gluingData =
        { Γ with unit := V, unit_isEquivalence := hV } := by
  obtain ⟨V, hV, e, he⟩ := exists_isInduced_unit (Γ.prod (one_mul 1)) Γ.unit Γ.unit_isEquivalence
  exact ⟨V, hV, e, he, rfl⟩

section ChangeUnit

variable (Γ : GluingData M) (V : regular C ⟶ M 1) (hV : V.toFunctor.IsEquivalence)

/-- Gluing data with another equivalence of `C` with the part of degree one. -/
abbrev withUnit : GluingData M :=
  { Γ with unit := V, unit_isEquivalence := hV }

/-- The glued category has the same families when the equivalence of `C` with the part of degree one
changes. -/
def changeUnit : (withUnit Γ V hV).Total ⥤ Γ.Total where
  obj X := ⟨X.obj⟩
  map f := f

instance : (changeUnit Γ V hV).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.obj⟩, ⟨Iso.refl _⟩⟩⟩

variable [Finite G]

/-- The tensor products do not change either. -/
def changeUnitTensor (X Y : (withUnit Γ V hV).Total) :
    (changeUnit Γ V hV).obj X ⊗ (changeUnit Γ V hV).obj Y ≅ (changeUnit Γ V hV).obj (X ⊗ Y) :=
  Iso.refl (Γ.tensorObj ⟨X.obj⟩ ⟨Y.obj⟩)

/-- Only the unit object of the glued category depends on the equivalence of `C` with the part of
degree one. -/
theorem exists_coreMonoidal_changeUnit :
    ∃ h : (changeUnit Γ V hV).CoreMonoidal, h.μIso = changeUnitTensor Γ V hV :=
  SatakeTheory.exists_coreMonoidal (changeUnit Γ V hV) (changeUnitTensor Γ V hV)
    (fun f g => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun X Y Z => by
      have h : (changeUnitTensor Γ V hV X Y).hom ▷ (changeUnit Γ V hV).obj Z = 𝟙 _ :=
        id_whiskerRight _ _
      have h' : (changeUnit Γ V hV).obj X ◁ (changeUnitTensor Γ V hV Y Z).hom = 𝟙 _ :=
        whiskerLeft_id _ _
      rw [h, h']
      exact (Category.id_comp _).trans ((Category.id_comp _).trans
        ((congrArg _ (Category.comp_id _)).trans (Category.comp_id _)).symm))
    (nonempty_unit_iso_obj (changeUnit Γ V hV) (changeUnitTensor Γ V hV)).some

end ChangeUnit

end Links5
