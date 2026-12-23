/-
The comparisons of composites and of units, carried along a monoidal homomorphism.
-/
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete
import Canon.Lemmas.StatementNotions.Trifunctor.ImageCells
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction

/-!
# The comparisons of a trifunctor, carried along a homomorphism

Let `F` be a homomorphism of bicategories with tensor products, with comparisons `χ` and `ι`. A
transformation from the tensor product of two pseudofunctors to a third has an image under `F`, and
so has one out of the constant pseudofunctor at the unit.

* `StatementNotions.Trifunctor.tensorOf`, `StatementNotions.Trifunctor.constantOf`: the tensor product
  of two pseudofunctors, and the constant pseudofunctor at an object.
* `StatementNotions.Trifunctor.imageComposite`, `StatementNotions.Trifunctor.imageUnit`: the images of
  transformations out of them.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u₀

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.Trifunctor

open SegalTricategory (comp_assoc strongTrans_heq)

variable {A : Type u₃} [Bicategory.{w₃, v₃} A] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- A transformation, as one between equal pseudofunctors, with given components and naturality
squares. -/
def copyTrans {P P' Q Q' : A ⥤ᵖ B} (hP : P = P') (hQ : Q = Q') (σ : P ⟶ Q)
    (app : ∀ a, P'.obj a ⟶ Q'.obj a)
    (naturality : ∀ {a b} (f : a ⟶ b), P'.map f ≫ app b ≅ app a ≫ Q'.map f)
    (h : ∀ a, σ.app a ≍ app a) (h' : ∀ {a b} (f : a ⟶ b), σ.naturality f ≍ naturality f) :
    P' ⟶ Q' where
  app := app
  naturality := naturality
  naturality_naturality η := by
    subst hP hQ
    obtain rfl : σ.app = app := funext fun a => eq_of_heq (h a)
    rw [← eq_of_heq (h' _), ← eq_of_heq (h' _)]
    exact σ.naturality_naturality η
  naturality_id a := by
    subst hP hQ
    obtain rfl : σ.app = app := funext fun a => eq_of_heq (h a)
    rw [← eq_of_heq (h' _)]
    exact σ.naturality_id a
  naturality_comp f g := by
    subst hP hQ
    obtain rfl : σ.app = app := funext fun a => eq_of_heq (h a)
    rw [← eq_of_heq (h' _), ← eq_of_heq (h' _), ← eq_of_heq (h' _)]
    exact σ.naturality_comp f g

/-- The tensor product `X ↦ F X ⊗ G X` of two pseudofunctors. -/
abbrev tensorOf (S : TensorAssociator B) (F G : A ⥤ᵖ B) : A ⥤ᵖ B :=
  (diag A).toPseudofunctor.comp ((F.prod G).comp S.tensor)

variable {S : TensorAssociator B} {S' : TensorAssociator B'} {F : B ⥤ᵖ B'}

theorem comp_tensorOf_comp (S' : TensorAssociator B') (F : B ⥤ᵖ B') (F₁ F₂ : A ⥤ᵖ B) :
    ((diag A).toPseudofunctor.comp (F₁.prod F₂)).comp ((F.prod F).comp S'.tensor) =
      tensorOf S' (F₁.comp F) (F₂.comp F) := by
  rw [← comp_assoc, comp_assoc (F₁.prod F₂)]
  rfl

variable (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F) {F₁ F₂ F₃ : A ⥤ᵖ B}

/-- The comparison `χ` at the values of two pseudofunctors. -/
def comparisonAt (F₁ F₂ : A ⥤ᵖ B) :
    tensorOf S' (F₁.comp F) (F₂.comp F) ⟶ (tensorOf S F₁ F₂).comp F :=
  copyTrans (comp_tensorOf_comp S' F F₁ F₂)
    (by rw [← comp_assoc, comp_assoc (F₁.prod F₂), comp_assoc (diag A).toPseudofunctor])
    (χ.preWhisker ((diag A).toPseudofunctor.comp (F₁.prod F₂)))
    (fun a => χApp χ (F₁.obj a) (F₂.obj a))
    (fun f => tensorComparisonNat χ (F₁.map f) (F₂.map f)) (fun _ => .rfl) fun _ => .rfl

/-- The image of a comparison of composites. -/
def imageComposite (c : tensorOf S F₁ F₂ ⟶ F₃) :
    tensorOf S' (F₁.comp F) (F₂.comp F) ⟶ F₃.comp F :=
  comparisonAt χ F₁ F₂ ≫ c.postWhisker F

/-- The constant pseudofunctor at an object, through the terminal bicategory. -/
abbrev constantOf (A : Type u₃) [Bicategory.{w₃, v₃} A] (x : B) : A ⥤ᵖ B :=
  ((Bicategory.Prod.sectL A AlgebraicTricategory.pt).toPseudofunctor.comp
    (Bicategory.Prod.snd A _).toPseudofunctor).comp (Pseudofunctor.constPt x)

/-- The comparison `ι`, as a transformation of constant pseudofunctors. -/
def unitComparison {x : B} {y : B'} (i : y ⟶ F.obj x) :
    constantOf A y ⟶ (constantOf A x).comp F where
  app _ := i
  naturality _ := λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm
  naturality_naturality η := by
    change 𝟙 (𝟙 y) ▷ i ≫ (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom =
      (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom ≫ i ◁ F.map₂ (𝟙 (𝟙 x))
    simp
  naturality_id a := by
    change (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom ≫
        i ◁ (F.map₂ (𝟙 (𝟙 x) ≫ 𝟙 (𝟙 x)) ≫ (F.mapId x).hom) =
      (𝟙 (𝟙 y) ≫ 𝟙 (𝟙 y)) ▷ i ≫ (λ_ i).hom ≫ (ρ_ i).inv
    simp
  naturality_comp f g := by
    change (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom ≫
        i ◁ (F.map₂ (𝟙 (𝟙 x) ≫ (ρ_ (𝟙 x)).inv) ≫ (F.mapComp (𝟙 x) (𝟙 x)).hom) =
      (𝟙 (𝟙 y) ≫ (ρ_ (𝟙 y)).inv) ▷ i ≫ (α_ _ _ _).hom ≫
        𝟙 y ◁ (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom ≫ (α_ _ _ _).inv ≫
          (λ_ i ≪≫ (ρ_ i).symm ≪≫ whiskerLeftIso i (F.mapId x).symm).hom ▷ F.map (𝟙 x) ≫
            (α_ _ _ _).hom
    have h : F.map₂ (ρ_ (𝟙 x)).inv ≫ (F.mapComp (𝟙 x) (𝟙 x)).hom =
        (ρ_ (F.map (𝟙 x))).inv ≫ F.map (𝟙 x) ◁ (F.mapId x).inv := by
      rw [← cancel_epi (F.map₂ (ρ_ (𝟙 x)).hom), ← F.map₂_comp_assoc, Iso.hom_inv_id, F.map₂_id,
        Pseudofunctor.map₂_right_unitor]
      simp
    rw [Category.id_comp, Category.id_comp, h]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    refine Eq.trans (b := 𝟙 _ ⊗≫ i ◁ ((F.mapId x).inv ▷ 𝟙 _ ≫ F.map (𝟙 x) ◁ (F.mapId x).inv) ⊗≫
      𝟙 _) (by bicategory) ?_
    rw [← whisker_exchange]
    bicategory

/-- The image of a comparison of units. -/
def imageUnit {x : B} {y : B'} (i : y ⟶ F.obj x) (c : constantOf A x ⟶ F₁) :
    constantOf A y ⟶ F₁.comp F :=
  unitComparison i ≫ c.postWhisker F

end StatementNotions.Trifunctor
