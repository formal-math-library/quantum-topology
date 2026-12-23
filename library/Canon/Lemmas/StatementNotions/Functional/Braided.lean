/-
The braided structure that a family of isomorphisms between functionals gives.
-/
import Canon.Lemmas.StatementNotions.Functional.Tensorator

/-!
# A braided structure from functionals

Let a functor between braided categories carry isomorphisms between the functionals of all words,
compatible with the moves of words, products of functionals and an endomorphism of the identity
that projects to the unit.  If the functor is full and essentially surjective, it is braided
monoidal.

## Main results

* `StatementNotions.Functional.Family.nonempty_braided`: the braided structure.
* `StatementNotions.Functional.Family.Corr.unique`: a morphism into a letter is determined by the
  morphism that it corresponds to.
-/

open CategoryTheory MonoidalCategory

universe v v₀ u u₀ w t

namespace StatementNotions.Functional.Family

variable {k : Type w} [Field k]
  {B : Type u₀} [Category.{v₀} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {G : B ⥤ A} {e₀ : 𝟭 B ⟶ 𝟭 B} {e : 𝟭 A ⟶ 𝟭 A} {T : Family.{v, v₀, u, u₀, w, t} k G e₀ e}
  {a : A} {a₀ : B} {x : T.Word a a₀}

theorem corr_id : T.Corr x x (𝟙 a) (𝟙 a₀) := fun _ _ _ _ => by
  simp

/-- A morphism into a letter is determined by the morphism that it corresponds to. -/
theorem Corr.unique [RightRigidCategory A] [G.EssSurj] {Z : B} {f f' : a ⟶ G.obj Z} {f₀ : a₀ ⟶ Z}
    (h : T.Corr x (T.of Z) f f₀) (h' : T.Corr x (T.of Z) f' f₀) : f = f' :=
  let _ : ExactPairing (G.obj Z)ᘁ (G.obj Z) := BraidedCategory.exactPairing_swap _ _
  eq_of_functionals G (d := (G.obj Z)ᘁ) fun W φ =>
    (T.map _).injective ((h (T.of W) φ).trans (h' (T.of W) φ).symm)

variable (x) in
/-- A functional of the unit letter that corresponds to the identity removes this letter. -/
theorem corr_leftUnitor {υ : G.obj (𝟙_ B) ⟶ 𝟙_ A} (hυ : T.map (T.of (𝟙_ B)) υ = 𝟙 _) :
    T.Corr (T.mul (T.of (𝟙_ B)) x) x (υ ▷ a ≫ (λ_ a).hom) (λ_ a₀).hom := fun c c₀ w φ => by
  have h := (T.corr_assoc (T.of (𝟙_ B)) x w).map_comp (υ ▷ (a ⊗ c) ≫ (λ_ _).hom ≫ φ)
  rw [T.map_mul, hυ, id_whiskerRight, Category.id_comp, ← associator_naturality_left_assoc] at h
  simpa using h

/-- **A family of functionals makes the functor braided.** -/
theorem nonempty_braided [MonoidalPreadditive A] [MonoidalLinear k A] [RightRigidCategory A]
    [G.EssSurj] [G.Full] (T : Family.{v, v₀, u, u₀, w, t} k G e₀ e)
    (hB : IsScalarObject k (𝟙_ B)) (he₀ : FactorsThroughUnit k e₀) (he : FactorsThroughUnit k e)
    (he₁ : e.app (𝟙_ A) ≠ 0) (hA : ∀ R : A, IsScalarSum k R) : Nonempty G.Braided := by
  have h (X Y : B) : ∃ j : G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y),
      T.Corr (T.mul (T.of X) (T.of Y)) (T.of (X ⊗ Y)) j.hom (𝟙 _) := by
    obtain ⟨j, hj⟩ := T.exists_tensorator X Y
    exact ⟨j, corr_of_letters hB he₀ he he₁ hA hj⟩
  choose J hJ using h
  let υ : G.obj (𝟙_ B) ⟶ 𝟙_ A := (T.map (T.of (𝟙_ B))).symm (𝟙 _)
  have hυ (X : B) : υ ▷ G.obj X ≫ (λ_ (G.obj X)).hom = (J (𝟙_ B) X).hom ≫ G.map (λ_ X).hom :=
    (corr_leftUnitor (T.of X) (LinearEquiv.apply_symm_apply _ _)).unique
      (by simpa using (hJ (𝟙_ B) X).comp (T.corr_letter (λ_ X).hom))
  have hi : IsIso υ := by
    let X := G.objPreimage (𝟙_ A)
    let i : G.obj X ≅ 𝟙_ A := G.objObjPreimageIso (𝟙_ A)
    have h₁ : υ = (ρ_ _).inv ≫ G.obj (𝟙_ B) ◁ i.inv ≫
        ((J (𝟙_ B) X).hom ≫ G.map (λ_ X).hom) ≫ i.hom := by
      rw [← hυ, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc,
        i.inv_hom_id, unitors_equal, Category.comp_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [h₁]
    infer_instance
  have hβ (X Y : B) : (J X Y).hom ≫ G.map (β_ X Y).hom =
      (β_ (G.obj X) (G.obj Y)).hom ≫ (J Y X).hom :=
    Corr.unique (by simpa using (hJ X Y).comp (T.corr_letter (β_ X Y).hom))
      (by simpa using (T.corr_braid (T.of X) (T.of Y)).comp (hJ Y X))
  have hu (X : B) : (λ_ (G.obj X)).hom =
      (asIso υ).inv ▷ G.obj X ≫ (J (𝟙_ B) X).hom ≫ G.map (λ_ X).hom := by
    rw [← hυ, ← comp_whiskerRight_assoc]
    simp
  let M : G.CoreMonoidal :=
    { εIso := (asIso υ).symm
      μIso := J
      μIso_hom_natural_left := fun f X' => Corr.unique
        (by simpa using ((T.corr_letter f).whiskerRight (T.of X')).comp (hJ _ X'))
        (by simpa using (hJ _ X').comp (T.corr_letter (f ▷ X')))
      μIso_hom_natural_right := fun X' f => Corr.unique
        (by simpa using ((T.corr_letter f).whiskerLeft (T.of X')).comp (hJ X' _))
        (by simpa using (hJ X' _).comp (T.corr_letter (X' ◁ f)))
      associativity := fun X Y Z => by
        have h₁ := ((hJ X Y).whiskerRight (T.of Z)).comp
          ((hJ (X ⊗ Y) Z).comp (T.corr_letter (α_ X Y Z).hom))
        have h₂ := (T.corr_assoc (T.of X) (T.of Y) (T.of Z)).comp
          (((hJ Y Z).whiskerLeft (T.of X)).comp (hJ X (Y ⊗ Z)))
        exact Corr.unique (by simpa using h₁) (by simpa using h₂)
      left_unitality := hu
      right_unitality := fun X => by
        rw [← braiding_leftUnitor X, G.map_comp, ← Category.assoc (J X (𝟙_ B)).hom, hβ,
          Category.assoc, BraidedCategory.braiding_naturality_right_assoc]
        exact ((congrArg (_ ≫ ·) (hu X).symm).trans (braiding_leftUnitor _)).symm }
  let _ : G.Monoidal := M.toMonoidal
  exact ⟨{ braided := hβ }⟩

end StatementNotions.Functional.Family
