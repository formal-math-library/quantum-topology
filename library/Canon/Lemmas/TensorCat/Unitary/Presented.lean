/-
The objects of a category together with their presentations by a monoidal equivalence.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.UnitaryTransport
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Objects with a presentation by a unitary category

Let `F : U ⥤ Q` be a monoidal functor.  The category `TensorCat.Presented F` has as objects the
triples of an object `X` of `Q`, an object `A` of `U` and an isomorphism `e : F A ≅ X`, and as
morphisms those of `U` between the objects `A`.  The tensor product is that of `Q` on `X` and
that of `U` on `A`, with `F (A ⊗ B) ≅ F A ⊗ F B ≅ X ⊗ Y` as the isomorphism.

The projection to `U` is an equivalence with identities as structure morphisms, so a unitary
modular structure of `U` passes to the presented objects.  The functor `(X, A, e) ↦ X` to `Q`
sends `f` to `e⁻¹ ≫ F f ≫ e'`; its structure morphisms are identities of `Q`, and it is
surjective on objects when `F` is essentially surjective: `Q` is the category of presented
objects with the presentations forgotten.

* `TensorCat.Presented.toModel`: the projection to `U`.
* `TensorCat.Presented.toBase`: the projection to `Q`.
-/

universe v v' u u'

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The objects of `Q` with a presentation as an image of `F`, with the morphisms of `U`. -/
def Presented {U : Type u} [Category.{v} U] {Q : Type u'} [Category.{v'} Q] (F : U ⥤ Q) :
    Type max u u' v' :=
  InducedCategory U (fun p : (A : U) × (X : Q) × (F.obj A ≅ X) => p.1)

namespace Presented

variable {U : Type u} [Category.{v} U] {Q : Type u'} [Category.{v'} Q] (F : U ⥤ Q)

instance : Category.{v} (Presented F) :=
  inferInstanceAs (Category.{v} (InducedCategory U _))

instance [Preadditive U] : Preadditive (Presented F) :=
  inferInstanceAs (Preadditive (InducedCategory U _))

instance {R : Type*} [Semiring R] [Preadditive U] [Linear R U] : Linear R (Presented F) :=
  inferInstanceAs (Linear R
    (InducedCategory U (fun p : (A : U) × (X : Q) × (F.obj A ≅ X) => p.1)))

/-- The projection of the presented objects to `U`. -/
def toModel : Presented F ⥤ U :=
  inducedFunctor (fun p : (A : U) × (X : Q) × (F.obj A ≅ X) => p.1)

instance : (toModel F).Full := inferInstanceAs (inducedFunctor _).Full

instance : (toModel F).Faithful := inferInstanceAs (inducedFunctor _).Faithful

instance [Preadditive U] : (toModel F).Additive := inferInstanceAs (inducedFunctor _).Additive

instance {R : Type*} [Semiring R] [Preadditive U] [Linear R U] : (toModel F).Linear R :=
  inferInstanceAs
    ((inducedFunctor (fun p : (A : U) × (X : Q) × (F.obj A ≅ X) => p.1)).Linear R)

instance : (toModel F).EssSurj where
  mem_essImage A := ⟨⟨A, F.obj A, Iso.refl _⟩, ⟨Iso.refl _⟩⟩

instance : (toModel F).IsEquivalence where

/-- The projection of the presented objects to `Q`. -/
def toBase : Presented F ⥤ Q where
  obj p := p.2.1
  map {p p'} f := p.2.2.inv ≫ F.map f.hom ≫ p'.2.2.hom
  map_id p := by
    change p.2.2.inv ≫ F.map (𝟙 p.1) ≫ p.2.2.hom = 𝟙 p.2.1
    simp
  map_comp {p p' p''} f g := by
    change p.2.2.inv ≫ F.map (f.hom ≫ g.hom) ≫ p''.2.2.hom = _
    simp

/-- The projection to `Q` is isomorphic to the projection to `U` followed by `F`. -/
def toBaseIso : toModel F ⋙ F ≅ toBase F :=
  NatIso.ofComponents (fun p => p.2.2) fun {p p'} f => by
    change F.map f.hom ≫ p'.2.2.hom = p.2.2.hom ≫ p.2.2.inv ≫ F.map f.hom ≫ p'.2.2.hom
    simp

instance [F.IsEquivalence] : (toBase F).IsEquivalence :=
  Functor.isEquivalence_of_iso (toBaseIso F)

instance [Preadditive U] [Preadditive Q] [F.Additive] : (toBase F).Additive where
  map_add {p p' f g} := by
    change p.2.2.inv ≫ F.map (f.hom + g.hom) ≫ p'.2.2.hom = _
    simp [toBase]
    rfl

instance {R : Type*} [Semiring R] [Preadditive U] [Linear R U] [Preadditive Q] [Linear R Q]
    [F.Linear R] : (toBase F).Linear R where
  map_smul {p p'} f r := by
    change p.2.2.inv ≫ F.map (r • f.hom) ≫ p'.2.2.hom = _
    simp [toBase, Functor.map_smul]
    rfl

/-- Every object of `Q` is presented when `F` is essentially surjective. -/
theorem toBase_obj_surjective [F.EssSurj] : Function.Surjective (toBase F).obj :=
  fun X => ⟨⟨F.objPreimage X, X, F.objObjPreimageIso X⟩, rfl⟩

section Monoidal

variable [MonoidalCategory U] [MonoidalCategory Q] [F.Monoidal]

/-- The associator of `Q`, read through presentations of its three arguments, is the image of
the associator of `U`. -/
theorem associator_natural_of_presentation {A B C : U} {X Y Z : Q} (a : F.obj A ≅ X)
    (b : F.obj B ≅ Y) (c : F.obj C ≅ Z) :
    ((((a.inv ⊗ₘ b.inv) ≫ μ F A B) ⊗ₘ c.inv) ≫ μ F (A ⊗ B) C) ≫
        F.map (α_ A B C).hom ≫ δ F A (B ⊗ C) ≫ (a.hom ⊗ₘ (δ F B C ≫ (b.hom ⊗ₘ c.hom))) =
      (α_ X Y Z).hom := by
  rw [Functor.Monoidal.map_associator,
    show ((a.inv ⊗ₘ b.inv) ≫ μ F A B) ⊗ₘ c.inv =
      ((a.inv ⊗ₘ b.inv) ⊗ₘ c.inv) ≫ μ F A B ▷ F.obj C by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
    show a.hom ⊗ₘ (δ F B C ≫ (b.hom ⊗ₘ c.hom)) =
      F.obj A ◁ δ F B C ≫ (a.hom ⊗ₘ (b.hom ⊗ₘ c.hom)) by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, id_tensorHom_id,
    Category.id_comp]

/-- The left unitor of `Q`, read through a presentation of its argument, is the image of the
left unitor of `U`. -/
theorem leftUnitor_natural_of_presentation {A : U} {X : Q} (a : F.obj A ≅ X) :
    ((ε F ⊗ₘ a.inv) ≫ μ F (𝟙_ U) A) ≫ F.map (λ_ A).hom ≫ a.hom = (λ_ X).hom := by
  rw [Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η, Category.comp_id,
    id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The right unitor of `Q`, read through a presentation of its argument, is the image of the
right unitor of `U`. -/
theorem rightUnitor_natural_of_presentation {A : U} {X : Q} (a : F.obj A ≅ X) :
    ((a.inv ⊗ₘ ε F) ≫ μ F A (𝟙_ U)) ≫ F.map (ρ_ A).hom ≫ a.hom = (ρ_ X).hom := by
  rw [Functor.Monoidal.map_rightUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η, Category.comp_id,
    tensorHom_id, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The tensor product of presented objects. -/
instance : MonoidalCategoryStruct (Presented F) where
  tensorObj p p' :=
    ⟨p.1 ⊗ p'.1, p.2.1 ⊗ p'.2.1, (Functor.Monoidal.μIso F _ _).symm ≪≫ (p.2.2 ⊗ᵢ p'.2.2)⟩
  whiskerLeft p _ _ f := InducedCategory.homMk (p.1 ◁ f.hom)
  whiskerRight f p := InducedCategory.homMk (f.hom ▷ p.1)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨𝟙_ U, 𝟙_ Q, (Functor.Monoidal.εIso F).symm⟩
  associator p p' p'' := InducedCategory.isoMk (α_ p.1 p'.1 p''.1)
  leftUnitor p := InducedCategory.isoMk (λ_ p.1)
  rightUnitor p := InducedCategory.isoMk (ρ_ p.1)

/-- The projection to `U` commutes with the tensor products on the nose. -/
def toModelInducingData : Monoidal.InducingFunctorData (toModel F) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq p {p₁ p₂} f := by
    change p.1 ◁ f.hom = 𝟙 (p.1 ⊗ p₁.1) ≫ p.1 ◁ f.hom ≫ 𝟙 (p.1 ⊗ p₂.1)
    simp
  whiskerRight_eq {p₁ p₂} f p := by
    change f.hom ▷ p.1 = 𝟙 (p₁.1 ⊗ p.1) ≫ f.hom ▷ p.1 ≫ 𝟙 (p₂.1 ⊗ p.1)
    simp
  tensorHom_eq {p₁ q₁ p₂ q₂} f g := by
    change f.hom ⊗ₘ g.hom = 𝟙 (p₁.1 ⊗ p₂.1) ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 (q₁.1 ⊗ q₂.1)
    simp
  εIso := Iso.refl _
  associator_eq p p' p'' := by
    change (α_ p.1 p'.1 p''.1).hom =
      (𝟙 ((p.1 ⊗ p'.1) ⊗ p''.1) ≫ (𝟙 (p.1 ⊗ p'.1) ⊗ₘ 𝟙 p''.1)) ≫
        (α_ p.1 p'.1 p''.1).hom ≫
          ((𝟙 p.1 ⊗ₘ 𝟙 (p'.1 ⊗ p''.1)) ≫ 𝟙 (p.1 ⊗ (p'.1 ⊗ p''.1)))
    simp
  leftUnitor_eq p := by
    change (λ_ p.1).hom = (𝟙 (𝟙_ U ⊗ p.1) ≫ (𝟙 (𝟙_ U) ⊗ₘ 𝟙 p.1)) ≫ (λ_ p.1).hom
    simp
  rightUnitor_eq p := by
    change (ρ_ p.1).hom = (𝟙 (p.1 ⊗ 𝟙_ U) ≫ (𝟙 p.1 ⊗ₘ 𝟙 (𝟙_ U))) ≫ (ρ_ p.1).hom
    simp

instance : MonoidalCategory (Presented F) :=
  Monoidal.induced (toModel F) (toModelInducingData F)

instance : (toModel F).Monoidal :=
  Monoidal.fromInducedMonoidal (toModel F) (toModelInducingData F)

/-- The unit comparison of the projection to `U` is an identity. -/
theorem toModel_ε : ε (toModel F) = 𝟙 (𝟙_ U) := rfl

/-- The tensor comparison of the projection to `U` is an identity. -/
theorem toModel_μ (p p' : Presented F) : μ (toModel F) p p' = 𝟙 (p.1 ⊗ p'.1) := rfl

/-- The projection to `Q` is monoidal, with identities of `Q` as structure morphisms. -/
instance : (toBase F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {p p'} f q => by
        change (p.2.2.inv ≫ F.map f.hom ≫ p'.2.2.hom) ▷ q.2.1 ≫ 𝟙 _ =
          𝟙 _ ≫ ((p.2.2.inv ⊗ₘ q.2.2.inv) ≫ μ F p.1 q.1) ≫
            F.map (f.hom ▷ q.1) ≫ δ F p'.1 q.1 ≫ (p'.2.2.hom ⊗ₘ q.2.2.hom)
        rw [Functor.Monoidal.map_whiskerRight]
        simp only [Category.assoc, Category.id_comp, Category.comp_id,
          Functor.Monoidal.μ_δ_assoc]
        simp [tensorHom_def, ← whisker_exchange, ← whisker_exchange_assoc]
      μIso_hom_natural_right := fun {p p'} q f => by
        change q.2.1 ◁ (p.2.2.inv ≫ F.map f.hom ≫ p'.2.2.hom) ≫ 𝟙 _ =
          𝟙 _ ≫ ((q.2.2.inv ⊗ₘ p.2.2.inv) ≫ μ F q.1 p.1) ≫
            F.map (q.1 ◁ f.hom) ≫ δ F q.1 p'.1 ≫ (q.2.2.hom ⊗ₘ p'.2.2.hom)
        rw [Functor.Monoidal.map_whiskerLeft]
        simp only [Category.assoc, Category.id_comp, Category.comp_id,
          Functor.Monoidal.μ_δ_assoc]
        simp [tensorHom_def', whisker_exchange, whisker_exchange_assoc]
      associativity := fun p p' p'' => by
        change 𝟙 _ ▷ p''.2.1 ≫ 𝟙 _ ≫
            ((((p.2.2.inv ⊗ₘ p'.2.2.inv) ≫ μ F p.1 p'.1) ⊗ₘ p''.2.2.inv) ≫
              μ F (p.1 ⊗ p'.1) p''.1) ≫ F.map (α_ p.1 p'.1 p''.1).hom ≫
            δ F p.1 (p'.1 ⊗ p''.1) ≫
              (p.2.2.hom ⊗ₘ (δ F p'.1 p''.1 ≫ (p'.2.2.hom ⊗ₘ p''.2.2.hom))) =
          (α_ p.2.1 p'.2.1 p''.2.1).hom ≫ p.2.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp [associator_natural_of_presentation F p.2.2 p'.2.2 p''.2.2]
      left_unitality := fun p => by
        change (λ_ p.2.1).hom = 𝟙 (𝟙_ Q) ▷ p.2.1 ≫ 𝟙 _ ≫
          ((ε F ⊗ₘ p.2.2.inv) ≫ μ F (𝟙_ U) p.1) ≫ F.map (λ_ p.1).hom ≫ p.2.2.hom
        simp [leftUnitor_natural_of_presentation F p.2.2]
      right_unitality := fun p => by
        change (ρ_ p.2.1).hom = p.2.1 ◁ 𝟙 (𝟙_ Q) ≫ 𝟙 _ ≫
          ((p.2.2.inv ⊗ₘ ε F) ≫ μ F p.1 (𝟙_ U)) ≫ F.map (ρ_ p.1).hom ≫ p.2.2.hom
        simp [rightUnitor_natural_of_presentation F p.2.2] }

/-- The unit comparison of the projection to `Q` is an identity. -/
theorem toBase_ε : ε (toBase F) = 𝟙 (𝟙_ Q) := rfl

/-- The tensor comparison of the projection to `Q` is an identity. -/
theorem toBase_μ (p p' : Presented F) : μ (toBase F) p p' = 𝟙 (p.2.1 ⊗ p'.2.1) := rfl

/-- The projection to `Q` takes tensor products to tensor products. -/
theorem exists_toBase_μ_eq (p p' : Presented F) :
    ∃ h : (toBase F).obj p ⊗ (toBase F).obj p' = (toBase F).obj (p ⊗ p'),
      μ (toBase F) p p' = eqToHom h :=
  ⟨rfl, rfl⟩

/-- The projection to `Q` takes the unit to the unit. -/
theorem exists_toBase_ε_eq :
    ∃ h : 𝟙_ Q = (toBase F).obj (𝟙_ (Presented F)), ε (toBase F) = eqToHom h :=
  ⟨rfl, rfl⟩

end Monoidal

section Braided

variable [MonoidalCategory U] [BraidedCategory U] [MonoidalCategory Q] [BraidedCategory Q]
  [F.Braided]

/-- The braiding of the presented objects is the braiding of `U`. -/
instance : BraidedCategory (Presented F) :=
  .ofFaithful (toModel F) (fun p p' => InducedCategory.isoMk (β_ p.1 p'.1)) (fun p p' => by
    change 𝟙 (p.1 ⊗ p'.1) ≫ (β_ p.1 p'.1).hom = (β_ p.1 p'.1).hom ≫ 𝟙 (p'.1 ⊗ p.1)
    simp)

instance : (toModel F).Braided where
  braided p p' := by
    change 𝟙 (p.1 ⊗ p'.1) ≫ (β_ p.1 p'.1).hom = (β_ p.1 p'.1).hom ≫ 𝟙 (p'.1 ⊗ p.1)
    simp

instance : (toBase F).Braided where
  braided p p' := by
    change 𝟙 _ ≫ ((p.2.2.inv ⊗ₘ p'.2.2.inv) ≫ μ F p.1 p'.1) ≫ F.map (β_ p.1 p'.1).hom ≫
        δ F p'.1 p.1 ≫ (p'.2.2.hom ⊗ₘ p.2.2.hom) =
      (β_ p.2.1 p'.2.1).hom ≫ 𝟙 _
    rw [Functor.map_braiding]
    simp only [Category.assoc, Category.id_comp, Category.comp_id, Functor.Monoidal.μ_δ_assoc]
    rw [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

end Braided

section Dagger

variable [Preadditive U] [Linear ℂ U]

/-- The dagger of the presented objects is the dagger of `U`. -/
noncomputable instance [DaggerCategory U] : DaggerCategory (Presented F) :=
  DaggerCategory.transport (toModel F)

/-- The dagger of the presented objects, read in `U`. -/
theorem dagger_hom [DaggerCategory U] {p p' : Presented F} (f : p ⟶ p') :
    (DaggerCategory.dagger f).hom = DaggerCategory.dagger f.hom :=
  DaggerCategory.map_dagger_transport (toModel F) f

end Dagger

section Unitary

variable [Preadditive U] [Linear ℂ U] [MonoidalCategory U] [MonoidalCategory Q] [F.Monoidal]

/-- The presented objects are tensor equivalent to `U`. -/
theorem isTensorEquivalent : IsTensorEquivalent ℂ (Presented F) U :=
  ⟨toModel F, inferInstance, IsTensorFunctor.of_isEquivalence (toModel F), inferInstance⟩

/-- The presented objects of a fusion category form a fusion category. -/
instance [IsFusion ℂ U] : IsFusion ℂ (Presented F) :=
  (isTensorEquivalent F).isFusion_iff.2 inferInstance

end Unitary

/-- The presented objects of a unitary modular category form a unitary modular category. -/
theorem isUnitaryModular [Preadditive U] [Linear ℂ U] [MonoidalCategory U] [BraidedCategory U]
    [IsFusion ℂ U] [DaggerCategory U] [IsUnitaryModular U] [MonoidalCategory Q]
    [BraidedCategory Q] [F.Braided] : IsUnitaryModular (Presented F) :=
  IsUnitaryModular.transport (toModel F) (DaggerCategory.dagger_id (𝟙_ U))
    fun p p' => DaggerCategory.dagger_id (p.1 ⊗ p'.1)

section Pairing

variable [MonoidalCategory U] [MonoidalCategory Q] [F.Monoidal]

/-- An exact pairing of `U` between the models of two presented objects is one of the presented
objects. -/
@[instance_reducible]
def exactPairing (p p' : Presented F) (P : ExactPairing p.1 p'.1) : ExactPairing p p' where
  coevaluation' := InducedCategory.homMk P.coevaluation'
  evaluation' := InducedCategory.homMk P.evaluation'
  coevaluation_evaluation' := InducedCategory.hom_ext P.coevaluation_evaluation'
  evaluation_coevaluation' := InducedCategory.hom_ext P.evaluation_coevaluation'

end Pairing

/-- An automorphism of the identity functor of `U` with unitary components that `F` sends to one
of `Q` gives unitary automorphisms of the presented objects which lie over the latter. -/
theorem exists_iso_toBase_map_eq [Preadditive U] [Linear ℂ U] [DaggerCategory U] {θ' : 𝟭 U ≅ 𝟭 U}
    {θ : 𝟭 Q ≅ 𝟭 Q} (h : ∀ A, F.map (θ'.hom.app A) = θ.hom.app (F.obj A))
    (hd : ∀ A, DaggerCategory.dagger (θ'.hom.app A) = θ'.inv.app A) (p : Presented F) :
    ∃ t : p ≅ p, (toBase F).map t.hom = θ.hom.app ((toBase F).obj p) ∧
      DaggerCategory.dagger t.hom = t.inv := by
  refine ⟨InducedCategory.isoMk (θ'.app p.1), ?_,
    InducedCategory.hom_ext ((dagger_hom F _).trans (hd p.1))⟩
  change p.2.2.inv ≫ F.map (θ'.hom.app p.1) ≫ p.2.2.hom = θ.hom.app p.2.1
  rw [h, ← show (𝟭 Q).map p.2.2.hom ≫ θ.hom.app p.2.1 = θ.hom.app _ ≫ p.2.2.hom from
    θ.hom.naturality p.2.2.hom, Functor.id_map, Iso.inv_hom_id_assoc]

/-- A solution of the conjugate equations of `U` at the model of a presented object, with scalar
norms, gives one of the presented object. -/
theorem exists_exactPairing [Preadditive U] [Linear ℂ U] [DaggerCategory U] [MonoidalCategory U]
    [MonoidalCategory Q] [F.Monoidal] (p : Presented F) {B : U} (P : ExactPairing p.1 B) {d : ℂ}
    (h1 : P.coevaluation' ≫ DaggerCategory.dagger P.coevaluation' = d • 𝟙 (𝟙_ U))
    (h2 : DaggerCategory.dagger P.evaluation' ≫ P.evaluation' = d • 𝟙 (𝟙_ U)) :
    ∃ (p' : Presented F) (P' : ExactPairing p p'),
      P'.coevaluation' ≫ DaggerCategory.dagger P'.coevaluation' = d • 𝟙 (𝟙_ (Presented F)) ∧
        DaggerCategory.dagger P'.evaluation' ≫ P'.evaluation' = d • 𝟙 (𝟙_ (Presented F)) := by
  refine ⟨⟨B, F.obj B, Iso.refl _⟩, exactPairing F p _ P, InducedCategory.hom_ext ?_,
    InducedCategory.hom_ext ?_⟩
  · exact (congrArg (P.coevaluation' ≫ ·) (dagger_hom F _)).trans h1
  · exact (congrArg (· ≫ P.evaluation') (dagger_hom F _)).trans h2

end Presented

end TensorCat
