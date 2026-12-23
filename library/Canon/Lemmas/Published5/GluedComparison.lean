/-
The glued extension of the data of an extension.
-/
import Canon.Lemmas.Published5.ExtensionDataOf
import Canon.Lemmas.Published5.RealisationEquivalence
import Canon.Lemmas.Published5.UnitActionRealisation
import Canon.Published5.GluedExtension

/-!
# The glued extension of the data of an extension

The extension data of a graded extension `E` glue to `E`.

* `Published5.ExtensionData.toTotal E`: the functor that sends a family of objects of the components
  to its direct sum. It is a monoidal equivalence.
* `Published5.ExtensionData.component_toTotal`: it respects the degrees.
* `Published5.ExtensionData.inclusionIso E`: it respects the embeddings of `C`.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  (E : GradedExtension C G)

namespace ExtensionData

/-- The components of an extension, inside the extension. -/
def realisation : (ofExtension E).familyTensor.Realisation E.total.carrier where
  functor g := (E.grading.component g).ι
  additive g := (E.component_ι_isRightExactLinear g).1
  mul _ _ _ := Iso.refl _
  mul_left _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  mul_right _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  mul_assoc _ _ _ _ (x : (E.grading.component _).FullSubcategory)
      (y : (E.grading.component _).FullSubcategory) (z : (E.grading.component _).FullSubcategory) := by
    change 𝟙 _ ≫ 𝟙 (x.obj ⊗ y.obj) ▷ z.obj ≫ (α_ x.obj y.obj z.obj).hom =
      (α_ x.obj y.obj z.obj).hom ≫ 𝟙 _ ≫ x.obj ◁ 𝟙 (y.obj ⊗ z.obj)
    simp

theorem realisation_unit :
    ε E.incl ▷ 𝟙_ E.total.carrier ≫ E.incl.obj (𝟙_ C.carrier) ◁ ε E.incl ≫
        ((realisation E).mul (one_mul 1) (ofExtension E).familyUnit.obj
          (ofExtension E).familyUnit.obj).inv ≫
          ((realisation E).functor 1).map (ofExtension E).familyUnit.iso.hom =
      (λ_ (𝟙_ E.total.carrier)).hom ≫ ε E.incl :=
  (congrArg (fun f => _ ≫ _ ≫ f) ((Category.id_comp _).trans (Category.id_comp _))).trans
    (ε_whisker_ε E.incl)

instance hasFiniteBiproducts_total : HasFiniteBiproducts E.total.carrier :=
  IsLocallyFinite.hasFiniteBiproducts k _

instance monoidalPreadditive_total : MonoidalPreadditive E.total.carrier :=
  E.grading.monoidalPreadditive

/-- The monoidal structure of the inclusion of the part of degree one. -/
@[instance_reducible]
def realisationOne :
    letI := (ofExtension E).familyUnit.one.monoidalCategory
    ((realisation E).functor 1).Monoidal :=
  letI := (ofExtension E).familyUnit.one.monoidalCategory
  ((realisation E).oneTensorator (ofExtension E).familyUnit (Functor.Monoidal.εIso E.incl)
    (realisation_unit E)).coreMonoidal.toMonoidal

/-- The action of `C` on the part of degree one is the tensor product with its image. -/
def actionComparison :
    letI := (ofExtension E).familyUnit.one.monoidalCategory
    letI := realisationOne E
    (ofExtension E).commutingAction.Comparison ((realisation E).functor 1) E.incl :=
  letI := (ofExtension E).familyUnit.one.monoidalCategory
  letI := realisationOne E
  { iso := fun _ _ => Iso.refl _
    iso_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    iso_right := fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    iso_assoc := fun c d (X : (E.grading.component 1).FullSubcategory) => by
      change (δ E.incl c d ▷ X.obj ≫ (α_ (E.incl.obj c) (E.incl.obj d) X.obj).hom) ≫
          𝟙 _ ≫ E.incl.obj c ◁ 𝟙 (E.incl.obj d ⊗ X.obj) =
        𝟙 _ ≫ δ E.incl c d ▷ X.obj ≫ (α_ (E.incl.obj c) (E.incl.obj d) X.obj).hom
      simp
    iso_tensor := fun c (X : (E.grading.component 1).FullSubcategory)
        (Y : (E.grading.component 1).FullSubcategory) => by
      change 𝟙 _ ≫ (α_ (E.incl.obj c) X.obj Y.obj).hom ≫ 𝟙 _ =
        𝟙 (E.incl.obj c ⊗ X.obj) ▷ Y.obj ≫ (α_ (E.incl.obj c) X.obj Y.obj).hom ≫
          E.incl.obj c ◁ 𝟙 (X.obj ⊗ Y.obj)
      simp
    iso_unit := fun X => Category.id_comp _ }

variable [Finite G]

/-- The functor from the glued extension of the data of an extension to the extension: it sends a
family to its direct sum. -/
def toTotal : (ofExtension E).Glued ⥤ E.total.carrier :=
  (realisation E).sum

instance monoidal_toTotal : (toTotal E).Monoidal :=
  letI := (ofExtension E).familyUnit.total.monoidalCategory
  ((realisation E).sumTensorator (ofExtension E).familyUnit (Functor.Monoidal.εIso E.incl)
    (realisation_unit E)).coreMonoidal.toMonoidal

omit [Finite G] in
theorem faithful_realisation (g : G) : ((realisation E).functor g).Faithful :=
  (E.grading.component g).faithful_ι

omit [Finite G] in
theorem full_realisation (g : G) : ((realisation E).functor g).Full :=
  (E.grading.component g).full_ι

attribute [local instance] faithful_realisation full_realisation

instance isEquivalence_toTotal : (toTotal E).IsEquivalence where
  faithful := (realisation E).faithful_sum
  full := (realisation E).full_sum fun p x y f => E.grading.eq_zero_of_ne p x.property y.property f
  essSurj := ⟨fun Z => by
    obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := E.grading.exists_decomposition Z
    exact Functor.essImage.ofIso e.symm
      ((realisation E).exists_sum hb fun i => ⟨⟨Y i, hY i⟩, ⟨Iso.refl _⟩⟩)⟩

instance additive_toTotal : (toTotal E).Additive :=
  (realisation E).additive_sum

instance linear_toTotal : (toTotal E).Linear k :=
  (realisation E).linear_sum k fun g => (E.component_ι_isRightExactLinear g).2.1

/-- A family that is zero outside degree `g` becomes an object of degree `g`. -/
theorem component_toTotal {g : G} {X : (ofExtension E).Glued} (hX : ∀ h, g ≠ h → IsZero (X h)) :
    E.grading.component g ((toTotal E).obj X) := by
  have := E.grading.isClosedUnderIsomorphisms g
  exact (E.grading.component g).prop_of_iso
    ((realisation E).sumSingle (X g) ≪≫ (toTotal E).mapIso (isoSingle (Iso.refl _) hX).symm)
    (X g).property

/-- The embedding of `C` in the glued extension becomes that of the extension. -/
def inclusionIso : (ofExtension E).inclusion ⋙ toTotal E ≅ E.incl :=
  letI := (ofExtension E).familyUnit.one.monoidalCategory
  letI := realisationOne E
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (realisation E).singleSum.symm ≪≫
    (actionComparison E).natIso

theorem isMonoidal_inclusionIso : NatTrans.IsMonoidal (inclusionIso E).hom := by
  let := (ofExtension E).familyUnit.one.monoidalCategory
  let := (ofExtension E).familyUnit.total.monoidalCategory
  let := realisationOne E
  let := (ofExtension E).commutingAction.unitalTensorator.coreMonoidal.toMonoidal
  let := (ofExtension E).familyUnit.singleTensorator.coreMonoidal.toMonoidal
  let : (realisation E).sum.Monoidal := monoidal_toTotal E
  have h₁ : NatTrans.IsMonoidal (realisation E).singleSum.hom :=
    (realisation E).isMonoidal_singleSum (ofExtension E).familyUnit
      (Functor.Monoidal.εIso E.incl) (realisation_unit E)
  have h₂ : NatTrans.IsMonoidal (actionComparison E).natIso.hom :=
    (actionComparison E).isMonoidal_natIso
  exact inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (realisation E).singleSum.inv ≫ (actionComparison E).natIso.hom))

end ExtensionData

end Published5

end
