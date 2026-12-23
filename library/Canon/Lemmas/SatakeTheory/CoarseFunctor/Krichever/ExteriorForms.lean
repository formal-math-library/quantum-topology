import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors

/-!
# Products of forms on exterior products

Maps from the factors of an exterior product to the unit have a product along the list of factors.
Its value at a product of vectors is the product of the values.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.exteriorForm`: the product of forms.
* `SatakeTheory.CoarseFunctor.exteriorVector_map_exteriorForm`: its values.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace SatakeTheory.CoarseFunctor

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D E : Type*} [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E] {F : ∀ i, 𝒜 i ⥤ D} {C : ∀ i, 𝒜 i}

/-- The product of forms along a list. -/
def exteriorForm (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) :
    (l : List I) → ((exteriorProduct F l).obj C ⟶ 𝟙_ D)
  | [] => 𝟙 _
  | i :: l => (s i ⊗ₘ exteriorForm s l) ≫ (λ_ _).hom

/-- The value of a product of two forms at a product of vectors. -/
theorem vectorMul_map_tensorHom_leftUnitor (G : D ⥤ E) [G.Monoidal] {A B : D}
    (u : 𝟙_ E ⟶ G.obj A) (v : 𝟙_ E ⟶ G.obj B) (s : A ⟶ 𝟙_ D) (t : B ⟶ 𝟙_ D) :
    vectorMul G u v ≫ G.map ((s ⊗ₘ t) ≫ (λ_ _).hom) ≫ η G =
      (u ≫ G.map s ≫ η G) ≫ v ≫ G.map t ≫ η G := by
  have key (a y : 𝟙_ E ⟶ G.obj (𝟙_ D)) :
      vectorMul G a y ≫ G.map (λ_ (𝟙_ D)).hom ≫ η G = (a ≫ η G) ≫ y ≫ η G := by
    have h : μ G (𝟙_ D) (𝟙_ D) ≫ G.map (λ_ (𝟙_ D)).hom = (η G ▷ _) ≫ (λ_ _).hom := by
      rw [← cancel_epi (ε G ▷ _)]
      simp
    rw [vectorMul, Category.assoc, Category.assoc, reassoc_of% h, tensorHom_def_assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]
    simp [unitors_inv_equal, unitors_equal]
  have h := vectorMul_map (G := G) u v s t
  rw [G.map_comp, Category.assoc, reassoc_of% h, key]
  simp only [Category.assoc]

/-- **Products of forms** have the products of their values. -/
theorem exteriorVector_map_exteriorForm (G : D ⥤ E) [G.Monoidal]
    (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) (u : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) {R : Type*}
    [CommMonoid R] (ρ : R →* End (𝟙_ E)) {e : I → R} {l : List I}
    (h : ∀ i ∈ l, u i ≫ G.map (s i) ≫ η G = ρ (e i)) :
    exteriorVector G u l ≫ G.map (exteriorForm s l) ≫ η G = ρ (l.map e).prod := by
  induction l with
  | nil =>
    change ε G ≫ G.map (𝟙 _) ≫ η G = _
    simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm, map_mul, End.mul_def,
      ← ih fun j hj => h j (List.mem_cons_of_mem i hj), ← h i List.mem_cons_self]
    exact vectorMul_map_tensorHom_leftUnitor G _ _ _ _

end SatakeTheory.CoarseFunctor
