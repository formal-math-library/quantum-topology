/-
The glued category of extension data has duals.
-/
import Canon.Lemmas.Published5.GluedTensor
import Canon.Lemmas.SatakeTheory.Unique.MonoidalOfTensorator
import Canon.Lemmas.TensorCat.GradedExtension.GlueInclusion

/-!
# Duals in the glued category

Extension data are gluing data, and their glued category is the one of the gluing data: the objects
are the same families, with the same tensor products and associators. Only the unit objects are
chosen differently. Over a fusion category the glued category of gluing data has duals.

* `Published5.ExtensionData.gluingData`: extension data as gluing data.
* `Published5.ExtensionData.toGluing`: the identity on families. It is a monoidal functor, whose
  tensorators are identities (`Published5.ExtensionData.μ_toGluing`).
* `Published5.ExtensionData.nonempty_rigidCategory_glued`: over a fusion category the glued category
  is rigid.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

namespace Published5

section Unit

variable {A B : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]

/-- An equivalence that keeps tensor products keeps the unit. -/
theorem nonempty_unit_iso_obj (F : A ⥤ B) [F.IsEquivalence]
    (m : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)) : Nonempty (𝟙_ B ≅ F.obj (𝟙_ A)) :=
  ⟨(F.objObjPreimageIso (𝟙_ B)).symm ≪≫ F.mapIso (λ_ _).symm ≪≫ (m _ _).symm ≪≫
    whiskerLeftIso _ (F.objObjPreimageIso (𝟙_ B)) ≪≫ ρ_ _⟩

end Unit

namespace ExtensionData

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (D : ExtensionData C G)

/-- The products of extension data as gluing data. -/
def gluingData : GluingData D.component where
  prod := D.product
  assoc p q p' q' := D.assoc p p' q q'
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s :=
    (D.pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s).symm
  unit := D.unit
  unit_isEquivalence := D.unit_isEquivalence

/-- The families of the glued category as those of the gluing data. -/
def toGluing : D.Glued ⥤ D.gluingData.Total where
  obj X := ⟨X⟩
  map f := f

instance isEquivalence_toGluing : D.toGluing.IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.obj, ⟨Iso.refl _⟩⟩⟩

variable [Finite G]

/-- The tensor products are the same. -/
def gluingMulIso (X Y : D.Glued) :
    D.toGluing.obj X ⊗ D.toGluing.obj Y ≅ D.toGluing.obj (X ⊗ Y) :=
  Iso.refl (D.gluingData.tensorObj (D.toGluing.obj X) (D.toGluing.obj Y))

section Family

variable {D} {X X' Y Y' Z : ∀ g, (D.component g).carrier}

/-- The tensor products of morphisms are the same. -/
theorem gluingData_tensorHom (f : X ⟶ X') (f' : Y ⟶ Y') :
    (D.gluingData.tensorHom (X := ⟨X⟩) (X' := ⟨X'⟩) (Y := ⟨Y⟩) (Y' := ⟨Y'⟩) f f' :
      D.familyTensor.tensorObj X Y ⟶ D.familyTensor.tensorObj X' Y') =
      D.familyTensor.whiskerRight f Y ≫ D.familyTensor.whiskerLeft X' f' :=
  FamilyTensor.family_ext (T := D.familyTensor) (X := X) (Y := Y) fun _ _ _ p =>
    (GluingData.incl_tensorHom (Γ := D.gluingData) (X := ⟨X⟩) (X' := ⟨X'⟩) (Y := ⟨Y⟩) (Y' := ⟨Y'⟩)
      f f' p).trans ((Category.assoc _ _ _).trans
        ((congrArg _ (FamilyTensor.inj_whiskerLeft (T := D.familyTensor) X' f' p).symm).trans
          (FamilyTensor.inj_whiskerRight_assoc (T := D.familyTensor) f Y p _).symm))

theorem gluingData_inclLeft {f g h a m : G} (p : f * g = a) (q : a * h = m) :
    D.gluingData.inclLeft ⟨X⟩ ⟨Y⟩ ⟨Z⟩ p q = D.familyTensor.injLeft X Y Z p q :=
  congrArg (· ≫ D.gluingData.incl _ ⟨Z⟩ q) (GluingData.boxMap_id_right q _ _)

theorem gluingData_inclRight {f g h b m : G} (p : g * h = b) (q : f * b = m) :
    D.gluingData.inclRight ⟨X⟩ ⟨Y⟩ ⟨Z⟩ p q = D.familyTensor.injRight X Y Z p q :=
  congrArg (· ≫ D.gluingData.incl ⟨X⟩ _ q) (GluingData.boxMap_id_left q _ _)

/-- The associators are the same. -/
theorem gluingData_assocIso_hom :
    ((D.gluingData.assocIso ⟨X⟩ ⟨Y⟩ ⟨Z⟩).hom :
      D.familyTensor.tensorObj (D.familyTensor.tensorObj X Y) Z ⟶
        D.familyTensor.tensorObj X (D.familyTensor.tensorObj Y Z)) =
      D.familyTensor.assocHom X Y Z :=
  funext fun m => FamilyTensor.hom_ext_left (T := D.familyTensor) (X := X) (Y := Y) (Z := Z)
    fun {f g h a} p q =>
      have q' : f * (g * h) = m := by rw [← mul_assoc, p, q]
      (congrArg (· ≫ D.gluingData.assocApp ⟨X⟩ ⟨Y⟩ ⟨Z⟩ m) (gluingData_inclLeft p q).symm).trans
        ((GluingData.inclLeft_assocApp ⟨X⟩ ⟨Y⟩ ⟨Z⟩ p rfl q q').trans
          ((congrArg _ (gluingData_inclRight rfl q')).trans
            (FamilyTensor.injLeft_assocHom (T := D.familyTensor) X Y Z p q rfl q').symm))

end Family

/-- The identity on families is a monoidal functor, whose tensorators are identities. -/
theorem exists_coreMonoidal_toGluing :
    ∃ h : D.toGluing.CoreMonoidal, h.μIso = D.gluingMulIso :=
  SatakeTheory.exists_coreMonoidal D.toGluing D.gluingMulIso
    (fun f g => (Category.comp_id _).trans
      ((gluingData_tensorHom f g).trans (Category.id_comp _).symm))
    (fun X Y Z => by
      have h : (D.gluingMulIso X Y).hom ▷ D.toGluing.obj Z = 𝟙 _ := id_whiskerRight _ _
      have h' : D.toGluing.obj X ◁ (D.gluingMulIso Y Z).hom = 𝟙 _ := whiskerLeft_id _ _
      rw [h, h']
      exact (Category.id_comp _).trans ((Category.id_comp _).trans
        ((gluingData_assocIso_hom (X := X) (Y := Y) (Z := Z)).symm.trans
          ((congrArg _ (Category.comp_id _)).trans (Category.comp_id _)).symm)))
    (nonempty_unit_iso_obj D.toGluing D.gluingMulIso).some

/-- The monoidal structure of the identity on families. -/
instance monoidal_toGluing : D.toGluing.Monoidal :=
  D.exists_coreMonoidal_toGluing.choose.toMonoidal

theorem μ_toGluing (X Y : D.Glued) :
    Functor.LaxMonoidal.μ D.toGluing X Y = (D.gluingMulIso X Y).hom :=
  congrArg (fun m => (m X Y).hom) D.exists_coreMonoidal_toGluing.choose_spec

/-- The identity on families is a tensor functor. -/
theorem isTensorFunctor_toGluing : IsTensorFunctor k D.toGluing :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, inferInstance, inferInstance, inferInstance⟩

/-- **Over a fusion category the glued category has duals.** -/
theorem nonempty_rigidCategory_glued (hC : IsFusion k C.carrier) :
    Nonempty (RigidCategory D.Glued) :=
  have ⟨_⟩ := D.gluingData.nonempty_rigidCategory_total hC
  ⟨rigidCategoryOfEquivalence (F := D.toGluing) D.toGluing.asEquivalence.toAdjunction⟩

end ExtensionData

end Published5
