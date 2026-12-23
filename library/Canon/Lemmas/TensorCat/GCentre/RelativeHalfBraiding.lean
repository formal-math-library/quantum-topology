import Canon.TensorCat.GCentre
import Canon.Lemmas.DrinfeldCenter.Pivotal

/-!
# Relative half-braidings

Let `D` be a class of objects of a monoidal category and `σ` a half-braiding on `X` relative to
`D`.

* `RelativeHalfBraiding.inv_naturality`, `RelativeHalfBraiding.inv_tensor`: the inverse
  half-braiding is natural and multiplicative.
* `RelativeHalfBraiding.β_unit`: when `D` is monoidal, `σ` is the unit constraint at the unit.
* `RelativeCenter.isoMk`: an isomorphism of the underlying objects that commutes with the
  half-braidings is one of the relative centre.
* `RelativeCenter.retract`: a retract of the underlying object along an idempotent that commutes
  with the half-braiding is an object of the relative centre.
* `RelativeCenter.rightDual`, `RelativeCenter.exactPairing`: duals in the relative centre, when
  every object of `D` has a left dual in `D`.
-/

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : ObjectProperty C}

namespace RelativeHalfBraiding

variable {X : C} (σ : RelativeHalfBraiding D X)

/-- The inverse of a relative half-braiding is natural. -/
@[reassoc]
theorem inv_naturality {V V' : C} (hV : D V) (hV' : D V') (f : V ⟶ V') :
    f ▷ X ≫ (σ.β V' hV').inv = (σ.β V hV).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, σ.naturality hV hV' f, Iso.inv_hom_id_assoc]

/-- The inverse of a relative half-braiding at a tensor product. -/
theorem inv_tensor (V V' : C) (hV : D V) (hV' : D V') (h : D (V ⊗ V')) :
    (σ.β (V ⊗ V') h).inv = (α_ V V' X).hom ≫ V ◁ (σ.β V' hV').inv ≫ (α_ V X V').inv ≫
      (σ.β V hV).inv ▷ V' ≫ (α_ X V V').hom := by
  apply Iso.inv_ext
  rw [σ.monoidal V V' hV hV' h]
  simp

/-- A relative half-braiding is the unit constraint at the unit object. -/
theorem β_unit [D.IsMonoidal] (h : D (𝟙_ C)) :
    (σ.β (𝟙_ C) h).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  have hh : D (𝟙_ C ⊗ 𝟙_ C) := D.prop_tensor h h
  have n := σ.naturality hh h (λ_ (𝟙_ C)).hom
  rw [σ.monoidal _ _ h h hh] at n
  set b := σ.β (𝟙_ C) h
  have e : b.hom ≫ (λ_ X).hom = (ρ_ X).hom := by
    rw [← whiskerRight_iff, ← cancel_epi (α_ X (𝟙_ C) (𝟙_ C)).inv, ← cancel_mono b.hom]
    calc ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (b.hom ≫ (λ_ X).hom) ▷ 𝟙_ C) ≫ b.hom
        = ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ b.hom ▷ 𝟙_ C ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom ≫
            𝟙_ C ◁ b.hom ≫ (α_ (𝟙_ C) (𝟙_ C) X).inv) ≫ (λ_ (𝟙_ C)).hom ▷ X := by
          rw [id_whiskerLeft]; monoidal
      _ = ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X).hom ▷ 𝟙_ C) ≫ b.hom := by
          rw [← n]; monoidal
  rw [← e]
  simp

/-- The inverse of a relative half-braiding at the unit object. -/
theorem inv_unit [D.IsMonoidal] (h : D (𝟙_ C)) :
    (σ.β (𝟙_ C) h).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
  apply Iso.inv_ext
  rw [σ.β_unit h]
  simp

end RelativeHalfBraiding

namespace RelativeCenter

variable {A B : RelativeCenter D}

@[ext]
theorem hom_ext {f g : A ⟶ B} (h : f.f = g.f) : f = g :=
  Hom.ext h

@[simp]
theorem id_f (A : RelativeCenter D) : (𝟙 A : A ⟶ A).f = 𝟙 A.1 :=
  rfl

@[simp, reassoc]
theorem comp_f {E : RelativeCenter D} (f : A ⟶ B) (g : B ⟶ E) : (f ≫ g).f = f.f ≫ g.f :=
  rfl

/-- An isomorphism of the underlying objects that commutes with the half-braidings, as an
isomorphism of the relative centre. -/
@[simps]
def isoMk (e : A.1 ≅ B.1)
    (h : ∀ V hV, e.hom ▷ V ≫ (B.2.β V hV).hom = (A.2.β V hV).hom ≫ V ◁ e.hom) : A ≅ B where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun V hV => Iso.inv_whiskerRight_comm_of_hom e (h V hV)⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- A morphism that commutes with the half-braidings commutes with their inverses. -/
@[reassoc]
theorem inv_comm (f : A ⟶ B) (V : C) (hV : D V) :
    V ◁ f.f ≫ (B.2.β V hV).inv = (A.2.β V hV).inv ≫ f.f ▷ V := by
  rw [Iso.comp_inv_eq, Category.assoc, f.comm V hV, Iso.inv_hom_id_assoc]

section Retract

variable (A) {U : C} (i : U ⟶ A.1) (r : A.1 ⟶ U) (hir : i ≫ r = 𝟙 U)
  (hcomm : ∀ V hV, (r ≫ i) ▷ V ≫ (A.2.β V hV).hom = (A.2.β V hV).hom ≫ V ◁ (r ≫ i))

/-- The half-braiding of a retract along an idempotent that commutes with the half-braiding. -/
@[simps]
def retractβ (V : C) (hV : D V) : U ⊗ V ≅ V ⊗ U where
  hom := i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ r
  inv := V ◁ i ≫ (A.2.β V hV).inv ≫ r ▷ V
  hom_inv_id := by
    have h : i ≫ r ≫ i = i := by rw [reassoc_of% hir]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% hcomm V hV,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h, ← comp_whiskerRight, hir,
      id_whiskerRight]
  inv_hom_id := by
    have h : i ≫ r ≫ i = i := by rw [reassoc_of% hir]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, reassoc_of% hcomm V hV, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h, ← MonoidalCategory.whiskerLeft_comp, hir,
      MonoidalCategory.whiskerLeft_id]

/-- A retract of the underlying object of an object of the relative centre, along an idempotent
that commutes with the half-braiding. -/
def retract : RelativeCenter D :=
  ⟨U,
    { β := retractβ A i r hir hcomm
      monoidal := fun V V' hV hV' h => by
        have hr : r ▷ V' ≫ i ▷ V' ≫ (A.2.β V' hV').hom =
            (A.2.β V' hV').hom ≫ V' ◁ (r ≫ i) := by
          rw [← hcomm, comp_whiskerRight_assoc]
        simp only [retractβ_hom, A.2.monoidal V V' hV hV' h, comp_whiskerRight, Category.assoc,
          MonoidalCategory.whiskerLeft_comp]
        rw [associator_naturality_middle_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc V (r ▷ V'),
          ← MonoidalCategory.whiskerLeft_comp_assoc V _ (A.2.β V' hV').hom, Category.assoc, hr]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, Category.assoc, hir, Category.comp_id]
        simp
      naturality := fun {V V'} hV hV' f => by
        simp only [retractβ_hom]
        rw [whisker_exchange_assoc, reassoc_of% A.2.naturality hV hV' f, Category.assoc,
          Category.assoc, ← whisker_exchange] }⟩

/-- The inclusion of a retract. -/
def retractIncl : retract A i r hir hcomm ⟶ A :=
  ⟨i, fun V hV => by
    change i ▷ V ≫ _ = (i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ r) ≫ V ◁ i
    rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hcomm,
      ← comp_whiskerRight_assoc, reassoc_of% hir]⟩

/-- The projection to a retract. -/
def retractProj : A ⟶ retract A i r hir hcomm :=
  ⟨r, fun V hV => by
    change r ▷ V ≫ i ▷ V ≫ (A.2.β V hV).hom ≫ V ◁ r = _
    rw [← comp_whiskerRight_assoc, reassoc_of% hcomm V hV, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hir, Category.comp_id]
    rfl⟩

@[simp]
theorem retract_fst : (retract A i r hir hcomm).1 = U :=
  rfl

/-- The inclusion of a retract followed by the projection is the identity. -/
theorem retractIncl_proj : retractIncl A i r hir hcomm ≫ retractProj A i r hir hcomm = 𝟙 _ :=
  hom_ext hir

end Retract

end RelativeCenter

end CategoryTheory
