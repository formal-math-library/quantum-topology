import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding

/-!
# Morphisms of the `G`-centre

The underlying morphisms of identities, composites, sums, tensor products and constraints of the
`G`-centre of a graded category are those of the category.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

open CategoryTheory MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C} {A B E : γ.GCentre}

@[ext]
theorem hom_ext {f f' : A ⟶ B} (h : f.f = f'.f) : f = f' :=
  RelativeCenter.Hom.ext h

@[simp]
theorem id_f (A : γ.GCentre) : (𝟙 A : A ⟶ A).f = 𝟙 A.1 :=
  rfl

@[simp, reassoc]
theorem comp_f (f : A ⟶ B) (f' : B ⟶ E) : (f ≫ f').f = f.f ≫ f'.f :=
  rfl

section Linear

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

@[simp]
theorem add_f (f f' : A ⟶ B) : (f + f').f = f.f + f'.f :=
  rfl

@[simp]
theorem zero_f (A B : γ.GCentre) : (0 : A ⟶ B).f = 0 :=
  rfl

@[simp]
theorem smul_f (r : k) (f : A ⟶ B) : (r • f).f = r • f.f :=
  rfl

end Linear

@[simp]
theorem whiskerLeft_f (A : γ.GCentre) (f : B ⟶ E) : (A ◁ f).f = A.1 ◁ f.f :=
  rfl

@[simp]
theorem whiskerRight_f (f : B ⟶ E) (A : γ.GCentre) : (f ▷ A).f = f.f ▷ A.1 :=
  rfl

@[simp]
theorem tensorHom_f {A' B' : γ.GCentre} (f : A ⟶ A') (f' : B ⟶ B') :
    (f ⊗ₘ f').f = f.f ⊗ₘ f'.f :=
  rfl

@[simp]
theorem associator_hom_f (A B E : γ.GCentre) : (α_ A B E).hom.f = (α_ A.1 B.1 E.1).hom :=
  rfl

@[simp]
theorem associator_inv_f (A B E : γ.GCentre) : (α_ A B E).inv.f = (α_ A.1 B.1 E.1).inv :=
  rfl

@[simp]
theorem leftUnitor_hom_f (A : γ.GCentre) : (λ_ A).hom.f = (λ_ A.1).hom :=
  rfl

@[simp]
theorem leftUnitor_inv_f (A : γ.GCentre) : (λ_ A).inv.f = (λ_ A.1).inv :=
  rfl

@[simp]
theorem rightUnitor_hom_f (A : γ.GCentre) : (ρ_ A).hom.f = (ρ_ A.1).hom :=
  rfl

@[simp]
theorem rightUnitor_inv_f (A : γ.GCentre) : (ρ_ A).inv.f = (ρ_ A.1).inv :=
  rfl

@[simp, reassoc]
theorem eqToHom_f (h : A = B) : (eqToHom h).f = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

@[simp, reassoc]
theorem iso_hom_inv_f (e : A ≅ B) : e.hom.f ≫ e.inv.f = 𝟙 A.1 := by
  rw [← comp_f, e.hom_inv_id, id_f]

@[simp, reassoc]
theorem iso_inv_hom_f (e : A ≅ B) : e.inv.f ≫ e.hom.f = 𝟙 B.1 := by
  rw [← comp_f, e.inv_hom_id, id_f]

/-- The inverse half-braiding of a tensor product. -/
theorem tensor_inv (A B : γ.GCentre) (V : C) (hV : γ.component 1 V) :
    ((A ⊗ B).2.β V hV).inv = (α_ V A.1 B.1).inv ≫ (A.2.β V hV).inv ▷ B.1 ≫ (α_ _ _ _).hom ≫
      A.1 ◁ (B.2.β V hV).inv ≫ (α_ _ _ _).inv := by
  change (α_ _ _ _ ≪≫ whiskerLeftIso A.1 (B.2.β V hV) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (A.2.β V hV) B.1 ≪≫ α_ _ _ _).inv = _
  simp

/-- The inverse half-braiding of the unit. -/
theorem tensorUnit_inv (V : C) (hV : γ.component 1 V) :
    ((𝟙_ γ.GCentre).2.β V hV).inv = (ρ_ V).hom ≫ (λ_ V).inv :=
  rfl

end TensorCat.Grading.GCentre
