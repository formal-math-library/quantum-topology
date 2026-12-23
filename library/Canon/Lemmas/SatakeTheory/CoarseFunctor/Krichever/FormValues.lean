import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PullbackMaps

/-!
# Values of forms at a point

Consider a form on the tensor product of the pullbacks of two objects to a space `Z`, for example of
a bundle and a crystal.  Vectors of the two objects at a point have a product in the fibre over a
point of `Z`, where the form has a value.  The forms of interest are determined by their values on
given vectors.

## Main definitions

* `SatakeTheory.CoarseFunctor.formValue`: the value of a form on two vectors.
* `SatakeTheory.CoarseFunctor.HasFormValues`: the families of values of all forms.
* `SatakeTheory.CoarseFunctor.formVector`: the product of two vectors over another space.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T A Z B X : 𝒮} {a : T ⟶ A} {y : T ⟶ Z} {g : A ⟶ B} {t : Z ⟶ B} {z : A ⟶ X} {s : Z ⟶ X}
  (hg : a ≫ g = y ≫ t) (hz : a ≫ z = y ≫ s) {O : 𝒜 B} {P : 𝒜 X}

/-- The value of a form at a point, on two vectors. -/
def formValue (v : 𝟙_ _ ⟶ (F.map g).obj O) (c : 𝟙_ _ ⟶ (F.map z).obj P)
    (φ : (F.map t).obj O ⊗ (F.map s).obj P ⟶ 𝟙_ _) : End (𝟙_ (𝒜 T)) :=
  vectorMul (F.map y) (moveVector F hg rfl v) (moveVector F hz rfl c) ≫ (F.map y).map φ ≫ η _

/-- Forms are determined by their values on given vectors, which are the families in `E`. -/
def HasFormValues {κ ν R : Type*} (v : ν → (𝟙_ _ ⟶ (F.map g).obj O))
    (c : κ → (𝟙_ _ ⟶ (F.map z).obj P)) (ρ : R → End (𝟙_ (𝒜 T))) (E : Set (ν × κ → R)) : Prop :=
  Function.Injective (fun φ (p : ν × κ) => formValue F hg hz (v p.1) (c p.2) φ) ∧
    Set.range (fun φ (p : ν × κ) => formValue F hg hz (v p.1) (c p.2) φ) = (ρ ∘ ·) '' E

section Vector

variable {V : 𝒮} {o : T ⟶ Z} {q : Z ⟶ V} {t : V ⟶ B} {s : V ⟶ X} (hg : a ≫ g = (o ≫ q) ≫ t)
  (hz : a ≫ z = (o ≫ q) ≫ s)

/-- The product of two vectors, as a vector of a pulled back tensor product. -/
def formVector (v : 𝟙_ _ ⟶ (F.map g).obj O) (c : 𝟙_ _ ⟶ (F.map z).obj P) :
    𝟙_ _ ⟶ (F.map o).obj ((F.map q).obj ((F.map t).obj O ⊗ (F.map s).obj P)) :=
  vectorMul (F.map (o ≫ q)) (moveVector F hg rfl v) (moveVector F hz rfl c) ≫ (F.comp rfl).inv.app _

end Vector

end SatakeTheory.CoarseFunctor

end
