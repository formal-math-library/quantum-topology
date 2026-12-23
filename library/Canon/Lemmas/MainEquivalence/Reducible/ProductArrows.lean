import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages

/-!
# Maps from products to direct images

Let `q` be a monoidal functor with a right adjoint.  Maps from the inverse image of a factor give
maps from a product to a direct image.

## Main definitions and results

* `MainEquivalence.productArrow`: the map to a direct image.
* `MainEquivalence.whiskerLeft_productArrow`: it is natural in the second factor.
* `MainEquivalence.exists_telescope_products`: telescopes of products, after isomorphisms of the
  second factors.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory Functor.OplaxMonoidal
open Triangulated.CompactThick (telescopeMap)

namespace MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {q : C ⥤ D} [q.Monoidal] {R : D ⥤ C} (a : q ⊣ R)

/-- The map to a direct image from a product, by maps from the inverse images of the factors. -/
def productArrow {Q B : C} {K N : D} (ε : q.obj Q ⟶ K) (t : K ⊗ q.obj B ⟶ N) : Q ⊗ B ⟶ R.obj N :=
  a.homEquiv _ _ (δ q _ _ ≫ ε ▷ _ ≫ t)

/-- Maps to direct images from products are natural in the second factor. -/
theorem whiskerLeft_productArrow {Q B B' : C} {K N : D} (φ : B' ⟶ B) (ε : q.obj Q ⟶ K)
    (t : K ⊗ q.obj B ⟶ N) : Q ◁ φ ≫ productArrow a ε t = productArrow a ε (K ◁ q.map φ ≫ t) := by
  rw [productArrow, productArrow, ← a.homEquiv_naturality_left, ← δ_natural_right_assoc,
    whisker_exchange_assoc]

/-- Steps of products, after isomorphisms of the second factors. -/
theorem whiskerRight_step_comp_inv {Q Q' V E E' B B' : C} (T : Q ⟶ Q' ⊗ V) (β : E ≅ B)
    (β' : E' ≅ B') {s : V ⊗ B ⟶ B'} {m : V ⊗ E ⟶ E'} (h : V ◁ β.hom ≫ s = m ≫ β'.hom) :
    (T ▷ B ≫ (α_ _ _ _).hom ≫ Q' ◁ s) ≫ Q' ◁ β'.inv =
      Q ◁ β.inv ≫ T ▷ E ≫ (α_ _ _ _).hom ≫ Q' ◁ m := by
  have h' : s ≫ β'.inv = V ◁ β.inv ≫ m := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h']

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasCoproducts.{u} C]

/-- **Telescopes of products**, after isomorphisms of the second factors, with their maps to a
direct image. -/
theorem exists_telescope_products {Q E B : ℕ → C} {V : C} {T : ∀ n, Q n ⟶ Q (n + 1) ⊗ V}
    {m : ∀ n, V ⊗ E n ⟶ E (n + 1)} {Z : C} {y : _ ⟶ Z} {b : Z ⟶ _}
    (hy : Triangle.mk (telescopeMap.{u} (fun n => Q n ⊗ E n) fun n =>
      T n ▷ E n ≫ (α_ _ _ _).hom ≫ _ ◁ m n) y b ∈ distTriang C) {K : ℕ → D} {N : D}
    {ε : ∀ n, q.obj (Q n) ⟶ K n} {t : ∀ n, K n ⊗ q.obj (E n) ⟶ N} {ψ : Z ⟶ R.obj N}
    (hψ : ∀ n, Sigma.ι (fun n : ULift.{u} ℕ => Q n.down ⊗ E n.down) ⟨n⟩ ≫ y ≫ ψ =
      productArrow a (ε n) (t n)) (β : ∀ n, E n ≅ B n) {s : ∀ n, V ⊗ B n ⟶ B (n + 1)}
    (hs : ∀ n, V ◁ (β n).hom ≫ s n = m n ≫ (β (n + 1)).hom) :
    ∃ (y' : _ ⟶ Z) (b' : _), Triangle.mk (telescopeMap.{u} (fun n => Q n ⊗ B n) fun n =>
        T n ▷ B n ≫ (α_ _ _ _).hom ≫ _ ◁ s n) y' b' ∈ distTriang C ∧
      ∀ n, Sigma.ι (fun n : ULift.{u} ℕ => Q n.down ⊗ B n.down) ⟨n⟩ ≫ y' ≫ ψ =
        productArrow a (ε n) (_ ◁ q.map (β n).inv ≫ t n) := by
  obtain ⟨b', h⟩ := exists_telescope_of_iso hy (fun n => whiskerLeftIso _ (β n).symm)
    (fun n => whiskerRight_step_comp_inv (T n) (β n) (β (n + 1)) (hs n)) (Iso.refl _)
  refine ⟨_, b', h, fun n => (Sigma.ι_desc_assoc _ _ _).trans ?_⟩
  rw [← whiskerLeft_productArrow, ← hψ, Iso.refl_hom, Category.comp_id, Category.assoc,
    Category.assoc]
  rfl

end MainEquivalence

end
