/-
Regularity of the morphisms of the Drinfeld centre descends from an extension of scalars.
-/
import Canon.Lemmas.TensorCat.ScalarExt.Monoidal
import Canon.TensorCat.DrinfeldCenter

/-!
# The Drinfeld centre and extension of scalars

Let `C` be a `k`-linear monoidal category with bilinear tensor product and `L` a commutative
`k`-algebra. An object of the Drinfeld centre of `C` gives an object of the Drinfeld centre of
the extension of scalars `TensorCat.ScalarExt k L C`: the same object with the images of the
components of its half-braiding (`TensorCat.ScalarExt.centerHalfBraiding`), which are natural
in all the morphisms of the extension because these are sums of multiples of images.

A `k`-linear map `ρ : L → k` with `ρ 1 = 1` gives the retraction `a ⊗ f ↦ ρ a • f` of the
morphisms of the extension onto those of `C`. It commutes with the whiskerings and with the
composition with images, so it takes a morphism of the centre of the extension between two
images to a morphism of the centre of `C`.

## Main result

* `TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_scalarExt`: if every morphism of the
  Drinfeld centre of the extension of scalars is von Neumann regular, so is every morphism of
  the Drinfeld centre of `C`.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace TensorCat

namespace ScalarExt

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (k L) in
/-- The half-braiding of the image in the extension of scalars of an object of the Drinfeld
centre: the images of the components of its half-braiding. -/
noncomputable def centerHalfBraiding (Z : DrinfeldCenter C) :
    HalfBraiding (⟨(DrinfeldCenter.forget C).obj Z⟩ : ScalarExt k L C) where
  β U := (embedding k L C).mapIso (DrinfeldCenter.halfBraiding Z U.obj)
  monoidal U U' := by
    change homMk (1 : L) _ =
      homMk (1 : L) _ ≫ homMk (1 : L) _ ▷ U' ≫ homMk (1 : L) _ ≫ U ◁ homMk (1 : L) _ ≫
        homMk (1 : L) _
    rw [homMk_whiskerRight, whiskerLeft_homMk, homMk_comp_homMk, homMk_comp_homMk,
      homMk_comp_homMk, homMk_comp_homMk, mul_one, mul_one, mul_one, mul_one]
    exact congrArg (homMk (k := k) (1 : L)) (DrinfeldCenter.halfBraiding_tensor Z U.obj U'.obj)
  naturality {U U'} s := by
    induction s using hom_induction with
    | homMk a f =>
      change _ ◁ homMk a f ≫ homMk (1 : L) _ = homMk (1 : L) _ ≫ homMk a f ▷ _
      rw [whiskerLeft_homMk, homMk_whiskerRight, homMk_comp_homMk, homMk_comp_homMk, mul_one,
        one_mul]
      exact congrArg (homMk (k := k) a) (DrinfeldCenter.halfBraiding_naturality Z f)
    | add s t hs ht =>
      rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hs, ht,
        MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- The image in the extension of scalars of a morphism of the Drinfeld centre commutes with
the half-braidings of the images. -/
theorem centerHalfBraiding_comm {A B : DrinfeldCenter C} (φ : A ⟶ B) (U : ScalarExt k L C) :
    (embedding k L C).map ((DrinfeldCenter.forget C).map φ) ▷ U ≫
        ((centerHalfBraiding k L B).β U).hom =
      ((centerHalfBraiding k L A).β U).hom ≫
        U ◁ (embedding k L C).map ((DrinfeldCenter.forget C).map φ) := by
  change homMk (1 : L) _ ▷ U ≫ homMk (1 : L) _ = homMk (1 : L) _ ≫ U ◁ homMk (1 : L) _
  rw [homMk_whiskerRight, whiskerLeft_homMk, homMk_comp_homMk, homMk_comp_homMk]
  exact congrArg (homMk (k := k) (1 * 1 : L)) (DrinfeldCenter.halfBraiding_comm φ U.obj)

end ScalarExt

namespace DrinfeldCenter

open ScalarExt

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- If every morphism of the Drinfeld centre of the extension of scalars of `C` to `L` is
regular, then every morphism `φ` of the Drinfeld centre of `C` is regular: `φ ≫ ψ ≫ φ = φ`
for some `ψ`. Here `ρ : L → k` is a `k`-linear map with `ρ 1 = 1`, and `ψ` is the image under
`a ⊗ f ↦ ρ a • f` of a regular inverse of the image of `φ`. -/
theorem exists_comp_comp_eq_of_scalarExt (ρ : L →ₗ[k] k) (hρ : ρ 1 = 1)
    (hreg : ∀ {A B : DrinfeldCenter (ScalarExt k L C)} (φ : A ⟶ B),
      ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ)
    {A B : DrinfeldCenter C} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  let A' : DrinfeldCenter (ScalarExt k L C) := mk _ (centerHalfBraiding k L A)
  let B' : DrinfeldCenter (ScalarExt k L C) := mk _ (centerHalfBraiding k L B)
  let φ' : A' ⟶ B' := homMk ((embedding k L C).map ((forget C).map φ))
    (centerHalfBraiding_comm φ)
  obtain ⟨ψ', hψ'⟩ := hreg φ'
  obtain ⟨g, hg⟩ : ∃ g : (⟨(forget C).obj B⟩ : ScalarExt k L C) ⟶ ⟨(forget C).obj A⟩,
      g = (forget (ScalarExt k L C)).map ψ' := ⟨_, rfl⟩
  have h1 : ∀ U : C, g ▷ (⟨U⟩ : ScalarExt k L C) ≫
      (embedding k L C).map (halfBraiding A U).hom =
      (embedding k L C).map (halfBraiding B U).hom ≫ (⟨U⟩ : ScalarExt k L C) ◁ g := by
    intro U
    rw [hg]
    exact halfBraiding_comm ψ' (⟨U⟩ : ScalarExt k L C)
  have h2 : (embedding k L C).map ((forget C).map φ) ≫ g ≫
      (embedding k L C).map ((forget C).map φ) = (embedding k L C).map ((forget C).map φ) := by
    rw [hg]
    exact congrArg (forget (ScalarExt k L C)).map hψ'
  clear hg
  have hcomm : ∀ U : C, retract ρ g ▷ U ≫ (halfBraiding A U).hom =
      (halfBraiding B U).hom ≫ U ◁ retract ρ g := by
    intro U
    have h := congrArg (retract ρ) (h1 U)
    rw [retract_comp_map, retract_map_comp, retract_whiskerRight, retract_whiskerLeft] at h
    exact h
  refine ⟨homMk (retract ρ g) hcomm, hom_ext ?_⟩
  have h := congrArg (retract ρ) h2
  rw [retract_map_comp_comp, retract_map ρ hρ] at h
  exact h

end DrinfeldCenter

end TensorCat
