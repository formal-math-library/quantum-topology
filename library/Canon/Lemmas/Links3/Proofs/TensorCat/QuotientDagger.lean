import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Dagger
import Canon.Published3.TensorCat.QuotientDagger

/-!
# The dagger on classes of morphisms between modules with forms

`Canon.FinDimModule.Formed.monoidalDagger` is a dagger on the classes of morphisms between modules
with forms, modulo the negligible morphisms. The modules with forms and all their morphisms form a
monoidal category with a dagger, the negligible morphisms are a tensor ideal in it, and the dagger
on classes is the official dagger of the quotient by this ideal.

## Main definitions and results

* `Published3.Links.QuotientDagger.toFormed`: the equivalence of the two categories of classes.
* `Published3.Links.QuotientDagger.toFormed_tensorHom`: it respects tensor products.
* `Published3.Links.QuotientDagger.toFormed_dagger`: it respects the daggers.
-/

open CategoryTheory MonoidalCategory Canon Canon.FinDimModule

noncomputable section

namespace Published3.Links.QuotientDagger

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}
  [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] {σ : H → H} (Q : FormObject P σ → Prop)

/-- The modules with forms of a class, with all morphisms of modules. -/
abbrev WithForm : Type _ := InducedCategory P.FullSubcategory fun A : Subtype Q => A.1.obj

variable [hQ : IsTensorClosed Q]

/-- The form on a tensor product is the braided tensor product of the two forms. -/
instance : MonoidalCategoryStruct (WithForm Q) where
  tensorObj A B := ⟨FormObject.tensor hQ.coalgebraStar A.1 B.1, hQ.tensor_mem _ _ A.2 B.2⟩
  whiskerLeft A _ _ f := InducedCategory.homMk (A.1.obj ◁ f.hom)
  whiskerRight f B := InducedCategory.homMk (f.hom ▷ B.1.obj)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨FormObject.unit P σ hQ.coalgebraStar, hQ.unit_mem⟩
  associator A B C := InducedCategory.isoMk (α_ A.1.obj B.1.obj C.1.obj)
  leftUnitor A := InducedCategory.isoMk (λ_ A.1.obj)
  rightUnitor A := InducedCategory.isoMk (ρ_ A.1.obj)

/-- The tensor product of modules with forms is that of the modules. -/
instance : MonoidalCategory (WithForm Q) :=
  Monoidal.induced (inducedFunctor _)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      associator_eq := fun A B C => by
        show (α_ A.1.obj B.1.obj C.1.obj).hom =
          (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ A.1.obj B.1.obj C.1.obj).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
      leftUnitor_eq := fun A => by
        show (λ_ A.1.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ A.1.obj).hom
        simp only [id_tensorHom_id, Category.id_comp]
      rightUnitor_eq := fun A => by
        show (ρ_ A.1.obj).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ A.1.obj).hom
        simp only [id_tensorHom_id, Category.id_comp] }

/-- The tensor product is additive in each variable. -/
instance : MonoidalPreadditive (WithForm Q) where
  whiskerLeft_zero := InducedCategory.hom_ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := InducedCategory.hom_ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := InducedCategory.hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  add_whiskerRight _ _ := InducedCategory.hom_ext (MonoidalPreadditive.add_whiskerRight ..)

/-- The tensor product is linear in each variable. -/
instance : MonoidalLinear ℂ (WithForm Q) where
  whiskerLeft_smul _ _ _ _ _ := InducedCategory.hom_ext (MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := InducedCategory.hom_ext (MonoidalLinear.smul_whiskerRight _ _ _)

omit hQ in
/-- The adjoints of morphisms between modules with forms. -/
@[instance_reducible]
def daggerCategory : TensorCat.DaggerCategory (WithForm Q) where
  dagger :=
    { toFun := fun f => InducedCategory.homMk (FormObject.dagger f.hom)
      map_add' := fun f g => InducedCategory.hom_ext (FormObject.dagger_add f.hom g.hom)
      map_smul' := fun z f => InducedCategory.hom_ext (FormObject.dagger_smul z f.hom) }
  dagger_comp f g := InducedCategory.hom_ext (FormObject.dagger_comp f.hom g.hom)
  dagger_dagger f := InducedCategory.hom_ext (FormObject.dagger_dagger f.hom)

/-- The tensor ideal of the negligible morphisms. -/
def negligible : TensorIdeal ℂ (WithForm Q) where
  hom X Y :=
    { carrier := {f | IsNegligible f.hom}
      add_mem' := fun h h' => IsNegligible.add h h'
      zero_mem' := IsNegligible.zero
      smul_mem' := fun a _ h => IsNegligible.smul h a }
  comp_mem h f g := ⟨IsNegligible.comp_left h g.hom, IsNegligible.comp_right h f.hom⟩
  tensor_mem {X Y Z T α} h β := by
    constructor
    · show IsNegligible (α.hom ⊗ₘ β.hom)
      rw [MonoidalCategory.tensorHom_def]
      exact IsNegligible.comp_right (IsNegligible.whiskerRight h _) _
    · show IsNegligible (β.hom ⊗ₘ α.hom)
      rw [MonoidalCategory.tensorHom_def]
      exact IsNegligible.comp_left (IsNegligible.whiskerLeft h _) _

/-- The classes of morphisms of the proofs are those of the official quotient. -/
def toFormed : (negligible Q).Quotient ⥤ Formed Q :=
  CategoryTheory.Quotient.lift _
    { obj := fun A => A
      map := fun f => Formed.ofHom f.hom
      map_id := fun _ => InducedCategory.hom_ext
        ((NegligibleQuotient.functor P.FullSubcategory).map_id _)
      map_comp := fun f g => InducedCategory.hom_ext
        ((NegligibleQuotient.functor P.FullSubcategory).map_comp f.hom g.hom) }
    fun _ _ f g h => (Formed.ofHom_eq_ofHom_iff f.hom g.hom).2 h

/-- The two categories of classes are equivalent. -/
instance : (toFormed Q).IsEquivalence where
  faithful := ⟨by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩ ⟨g⟩ h
    exact ((negligible Q).quotientFunctor_map_eq_iff f g).2
      ((Formed.ofHom_eq_ofHom_iff f.hom g.hom).1 h)⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨f, rfl⟩ := Formed.ofHom_surjective (Q := Q) X.as Y.as f
    exact ⟨(negligible Q).quotientFunctor.map (InducedCategory.homMk f), rfl⟩⟩
  essSurj := ⟨fun A => ⟨(negligible Q).quotientFunctor.obj A, ⟨Iso.refl _⟩⟩⟩

/-- The tensor products of classes agree. -/
theorem toFormed_tensorHom {X Y X' Y' : (negligible Q).Quotient} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (toFormed Q).map (f ⊗ₘ g) = (toFormed Q).map f ⊗ₘ (toFormed Q).map g := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨X'⟩ := X'
  obtain ⟨Y'⟩ := Y'
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact (congrArg (toFormed Q).map ((negligible Q).quotientFunctor_map_tensorHom f g).symm).trans
    (Formed.ofHom_tensorHom f.hom g.hom)

/-- **The dagger on classes.** The dagger on the classes of morphisms between modules with forms is
the official dagger of the quotient by the negligible morphisms. -/
theorem toFormed_dagger (hneg : ∀ {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj),
    IsNegligible f → IsNegligible (FormObject.dagger f)) {X Y : (negligible Q).Quotient}
    (f : X ⟶ Y) :
    letI := daggerCategory Q
    (toFormed Q).map ((quotientDagger (negligible Q) fun h => hneg _ h).dagger f) =
      (Formed.monoidalDagger hneg).dagger ((toFormed Q).map f) := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f⟩ := f
  exact (Formed.dagger_ofHom hneg f.hom).symm

end Published3.Links.QuotientDagger
