/-
Half-braidings on the images of a dense monoidal functor.
-/
import Canon.Lemmas.TensorCat.Dual.RexDense
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Half-braidings and dense monoidal functors

Let `U : A ⥤ E` be a monoidal functor. A half-braiding of an object `Y` of `A` gives
isomorphisms `U Y ⊗ U x ≅ U x ⊗ U Y` (`imageHalfBraiding`), natural in `x` and satisfying the
hexagon identity on the objects `U x ⊗ U x'`. When `U` is dense for right exact functors and
the tensor product of `E` is right exact linear in each variable, they extend to a
half-braiding of `U Y` (`IsRexDense.exists_halfBraiding`), and a morphism between two objects
with half-braidings commutes with them as soon as it does at the objects `U x`
(`IsRexDense.halfBraiding_comm`).

* `imageHalfBraiding`, `imageHalfBraiding_naturality`, `imageHalfBraiding_tensor`,
  `imageHalfBraiding_comm`: the image of a half-braiding.
* `prodHalfBraiding`: the half-braiding of a pair of objects with half-braidings in a product
  of monoidal categories.
* `hexagon_of_epi₁`, `hexagon_of_epi₂`, `halfBraiding_comm_of_epi`: the hexagon identity and
  the commutation with a morphism pass to quotients.
* `IsRexDense.exists_halfBraiding`, `IsRexDense.halfBraiding_comm`: the extension.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₁ u₁

section Image

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
variable (U : A ⥤ E) [U.Monoidal] {Y : A} (b : HalfBraiding Y)

/-- The image of a half-braiding under a monoidal functor `U`, at the objects `U x`. -/
def imageHalfBraiding (x : A) : U.obj Y ⊗ U.obj x ≅ U.obj x ⊗ U.obj Y :=
  Functor.Monoidal.μIso U Y x ≪≫ U.mapIso (b.β x) ≪≫ (Functor.Monoidal.μIso U x Y).symm

/-- The image of a half-braiding is the tensorator, the image of the half-braiding and the
inverse tensorator. -/
theorem imageHalfBraiding_hom (x : A) :
    (imageHalfBraiding U b x).hom = μ U Y x ≫ U.map (b.β x).hom ≫ δ U x Y :=
  rfl

/-- The image of a half-braiding is natural in the object. -/
theorem imageHalfBraiding_naturality {x x' : A} (f : x ⟶ x') :
    U.obj Y ◁ U.map f ≫ (imageHalfBraiding U b x').hom =
      (imageHalfBraiding U b x).hom ≫ U.map f ▷ U.obj Y := by
  rw [imageHalfBraiding_hom, imageHalfBraiding_hom, μ_natural_right_assoc, ← U.map_comp_assoc,
    b.naturality, U.map_comp_assoc, Category.assoc, Category.assoc, δ_natural_left]

/-- The image of a half-braiding satisfies the hexagon identity on the objects
`U x ⊗ U x'`, identified with `U (x ⊗ x')` by the tensorator. -/
theorem imageHalfBraiding_tensor (x x' : A) :
    U.obj Y ◁ μ U x x' ≫ (imageHalfBraiding U b (x ⊗ x')).hom ≫ δ U x x' ▷ U.obj Y =
      (α_ _ _ _).inv ≫ (imageHalfBraiding U b x).hom ▷ U.obj x' ≫ (α_ _ _ _).hom ≫
        U.obj x ◁ (imageHalfBraiding U b x').hom ≫ (α_ _ _ _).inv := by
  have h₁ : μ U (x ⊗ Y) x' ≫ U.map (α_ x Y x').hom =
      δ U x Y ▷ U.obj x' ≫ (α_ _ _ _).hom ≫ U.obj x ◁ μ U Y x' ≫ μ U x (Y ⊗ x') := by
    rw [← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  have h₂ : μ U x (x' ⊗ Y) ≫ U.map (α_ x x' Y).inv ≫ δ U (x ⊗ x') Y ≫ δ U x x' ▷ U.obj Y =
      U.obj x ◁ δ U x' Y ≫ (α_ _ _ _).inv := by
    rw [← cancel_mono (α_ (U.obj x) (U.obj x') (U.obj Y)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Functor.OplaxMonoidal.associativity, ← U.map_comp_assoc, Iso.inv_hom_id, U.map_id,
      Category.id_comp, Functor.Monoidal.μ_δ_assoc]
  simp only [imageHalfBraiding_hom, b.monoidal, Functor.map_comp, Category.assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Functor.LaxMonoidal.associativity_inv_assoc]
  rw [← μ_natural_left_assoc, reassoc_of% h₁, ← μ_natural_right_assoc, h₂]

/-- The image under a monoidal functor of a morphism that commutes with two half-braidings
commutes with the images of the half-braidings. -/
theorem imageHalfBraiding_comm {Y' : A} (b' : HalfBraiding Y') (g : Y ⟶ Y')
    (hg : ∀ x, g ▷ x ≫ (b'.β x).hom = (b.β x).hom ≫ x ◁ g) (x : A) :
    U.map g ▷ U.obj x ≫ (imageHalfBraiding U b' x).hom =
      (imageHalfBraiding U b x).hom ≫ U.obj x ◁ U.map g := by
  rw [imageHalfBraiding_hom, imageHalfBraiding_hom, μ_natural_left_assoc, ← U.map_comp_assoc,
    hg, U.map_comp_assoc, Category.assoc, Category.assoc, δ_natural_right]

end Image

section Prod

variable {C₁ : Type u} [Category.{v} C₁] [MonoidalCategory C₁]
variable {C₂ : Type u₁} [Category.{v₁} C₂] [MonoidalCategory C₂]

/-- The half-braiding of a pair of objects with half-braidings, in the product of two monoidal
categories: the pair of the half-braidings. -/
def prodHalfBraiding {Y₁ : C₁} {Y₂ : C₂} (b₁ : HalfBraiding Y₁) (b₂ : HalfBraiding Y₂) :
    HalfBraiding ((Y₁, Y₂) : C₁ × C₂) where
  β x := Iso.prod (b₁.β x.1) (b₂.β x.2)
  monoidal x x' := by
    ext
    · simp [b₁.monoidal]
    · simp [b₂.monoidal]
  naturality f := by
    ext
    · simp [b₁.naturality]
    · simp [b₂.naturality]

end Prod

section Quotient

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
variable {X : E} {β : ∀ e : E, X ⊗ e ≅ e ⊗ X}

/-- The hexagon identity of a natural family `β e : X ⊗ e ≅ e ⊗ X` passes to a quotient of
the first object. -/
theorem hexagon_of_epi₁
    (nat : ∀ {e e' : E} (f : e ⟶ e'), X ◁ f ≫ (β e').hom = (β e).hom ≫ f ▷ X)
    {e₀ e : E} (π : e₀ ⟶ e) (e' : E) [Epi (X ◁ (π ▷ e'))]
    (h : (β (e₀ ⊗ e')).hom = (α_ _ _ _).inv ≫ (β e₀).hom ▷ e' ≫ (α_ _ _ _).hom ≫
      e₀ ◁ (β e').hom ≫ (α_ _ _ _).inv) :
    (β (e ⊗ e')).hom = (α_ _ _ _).inv ≫ (β e).hom ▷ e' ≫ (α_ _ _ _).hom ≫
      e ◁ (β e').hom ≫ (α_ _ _ _).inv := by
  rw [← cancel_epi (X ◁ (π ▷ e')), nat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, nat,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The hexagon identity of a natural family `β e : X ⊗ e ≅ e ⊗ X` passes to a quotient of
the second object. -/
theorem hexagon_of_epi₂
    (nat : ∀ {e e' : E} (f : e ⟶ e'), X ◁ f ≫ (β e').hom = (β e).hom ≫ f ▷ X)
    (e : E) {e₀' e' : E} (π : e₀' ⟶ e') [Epi (X ◁ (e ◁ π))]
    (h : (β (e ⊗ e₀')).hom = (α_ _ _ _).inv ≫ (β e).hom ▷ e₀' ≫ (α_ _ _ _).hom ≫
      e ◁ (β e₀').hom ≫ (α_ _ _ _).inv) :
    (β (e ⊗ e')).hom = (α_ _ _ _).inv ≫ (β e).hom ▷ e' ≫ (α_ _ _ _).hom ≫
      e ◁ (β e').hom ≫ (α_ _ _ _).inv := by
  rw [← cancel_epi (X ◁ (e ◁ π)), nat, h]
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, nat,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- The commutation of a morphism with two natural families `β e : X ⊗ e ≅ e ⊗ X` and
`β' e : X' ⊗ e ≅ e ⊗ X'` passes to a quotient of the object `e`. -/
theorem halfBraiding_comm_of_epi {X' : E} {β' : ∀ e : E, X' ⊗ e ≅ e ⊗ X'}
    (nat : ∀ {e e' : E} (f : e ⟶ e'), X ◁ f ≫ (β e').hom = (β e).hom ≫ f ▷ X)
    (nat' : ∀ {e e' : E} (f : e ⟶ e'), X' ◁ f ≫ (β' e').hom = (β' e).hom ≫ f ▷ X')
    (g : X ⟶ X') {e₀ e : E} (π : e₀ ⟶ e) [Epi (X ◁ π)]
    (h : g ▷ e₀ ≫ (β' e₀).hom = (β e₀).hom ≫ e₀ ◁ g) :
    g ▷ e ≫ (β' e).hom = (β e).hom ≫ e ◁ g := by
  rw [← cancel_epi (X ◁ π), reassoc_of% nat, ← whisker_exchange, whisker_exchange_assoc, nat',
    reassoc_of% h]

end Quotient

section Dense

variable {k : Type w} [Field k]
variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
variable {U : A ⥤ E} [U.Monoidal]

/-- Let `U : A ⥤ E` be a monoidal functor that is dense for right exact functors, the tensor
product of `E` being right exact linear in each variable. A half-braiding of an object `Y` of
`A` extends to a half-braiding of `U Y`: the one whose value at `U x` is the image of the
half-braiding of `Y` at `x`. -/
theorem IsRexDense.exists_halfBraiding (hU : IsRexDense k U)
    (hE : ∃ a : Abelian E, a.toPreadditive = ‹Preadditive E›)
    (ht : IsRightExactBilinear k (curriedTensor E)) {Y : A} (b : HalfBraiding Y) :
    ∃ b' : HalfBraiding (U.obj Y), ∀ x, b'.β (U.obj x) = imageHalfBraiding U b x := by
  have hl : ∀ e : E, IsRightExactLinear k (tensorLeft e) := ht.1
  have hr : ∀ e : E, IsRightExactLinear k (tensorRight e) := ht.2
  obtain ⟨γ, hγ⟩ := hU.exists_natIso hE (hl (U.obj Y)) (hr (U.obj Y)) (imageHalfBraiding U b)
    (fun f => imageHalfBraiding_naturality U b f)
  let β : ∀ e : E, U.obj Y ⊗ e ≅ e ⊗ U.obj Y := fun e => γ.app e
  have nat : ∀ {e e' : E} (f : e ⟶ e'), U.obj Y ◁ f ≫ (β e').hom = (β e).hom ≫ f ▷ U.obj Y :=
    fun f => γ.hom.naturality f
  have hβ : ∀ x, (β (U.obj x)).hom = (imageHalfBraiding U b x).hom := hγ
  have hgen : ∀ x x', (β (U.obj x ⊗ U.obj x')).hom =
      (α_ _ _ _).inv ≫ (β (U.obj x)).hom ▷ U.obj x' ≫ (α_ _ _ _).hom ≫
        U.obj x ◁ (β (U.obj x')).hom ≫ (α_ _ _ _).inv := by
    intro x x'
    rw [hβ, hβ, ← imageHalfBraiding_tensor, ← hβ, reassoc_of% (nat (μ U x x')),
      ← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id]
  have hle := fun e => (hl e).preservesEpimorphisms
  have hre := fun e => (hr e).preservesEpimorphisms
  refine ⟨{ β := β, monoidal := fun e e' => ?_, naturality := fun f => nat f }, fun x =>
    Iso.ext (hβ x)⟩
  obtain ⟨x, π, hπ⟩ := hU.1 e
  obtain ⟨x', π', hπ'⟩ := hU.1 e'
  have : Epi (U.obj Y ◁ (π ▷ U.obj x')) :=
    inferInstanceAs (Epi ((tensorLeft (U.obj Y)).map ((tensorRight (U.obj x')).map π)))
  have : Epi (U.obj Y ◁ (e ◁ π')) :=
    inferInstanceAs (Epi ((tensorLeft (U.obj Y)).map ((tensorLeft e).map π')))
  exact hexagon_of_epi₂ nat e π' (hexagon_of_epi₁ nat π (U.obj x') (hgen x x'))

/-- Let `U : A ⥤ E` be a functor that is dense for right exact functors, the tensor product
of `E` being right exact linear in each variable. A morphism between two objects of `E` with
half-braidings commutes with the half-braidings as soon as it does at the objects `U x`. -/
theorem IsRexDense.halfBraiding_comm {X : Type u₁} [Category.{v₁} X] {U : X ⥤ E}
    (hU : IsRexDense k U)
    (ht : IsRightExactBilinear k (curriedTensor E)) {Z Z' : E} (b : HalfBraiding Z)
    (b' : HalfBraiding Z') (g : Z ⟶ Z')
    (h : ∀ x, g ▷ U.obj x ≫ (b'.β (U.obj x)).hom = (b.β (U.obj x)).hom ≫ U.obj x ◁ g)
    (e : E) : g ▷ e ≫ (b'.β e).hom = (b.β e).hom ≫ e ◁ g := by
  obtain ⟨x, π, hπ⟩ := hU.1 e
  have := (ht.1 Z).preservesEpimorphisms
  have : Epi (Z ◁ π) := inferInstanceAs (Epi ((tensorLeft Z).map π))
  exact halfBraiding_comm_of_epi (fun f => b.naturality f) (fun f => b'.naturality f) g π (h x)

end Dense

end TensorCat
