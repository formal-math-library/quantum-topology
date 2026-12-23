import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors

/-!
# Products of pairings

A pairing of two objects of a monoidal category is a map from their product to the unit.  In a
braided category pairings multiply, and products of evaluations of dual objects are evaluations of
their products.  Braided functors keep products of pairings, and so does the exchange of
neighbouring factors in a symmetric category.

## Main definitions

* `SatakeTheory.MainEquivalence.mapPairing`: the image of a pairing under a monoidal functor.
* `SatakeTheory.MainEquivalence.mulPairing`, `SatakeTheory.MainEquivalence.tuplePairing`: products of
  pairings.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_tuple`: products of duals are dual.
* `SatakeTheory.MainEquivalence.tupleMap_mapPairing`: braided functors keep products of pairings.
* `SatakeTheory.MainEquivalence.exchangeFactors_tuplePairing`: so does the exchange of factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Pairings under a monoidal functor. -/
def mapPairing (F : C ⥤ D) [F.Monoidal] {A A' : C} (p : A ⊗ A' ⟶ 𝟙_ C) :
    F.obj A ⊗ F.obj A' ⟶ 𝟙_ D :=
  μ F A A' ≫ F.map p ≫ η F

/-- The image of the pairing of the unit with itself. -/
theorem mapPairing_leftUnitor (F : C ⥤ D) [F.Monoidal] :
    mapPairing F (λ_ (𝟙_ C)).hom = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ D)).hom := by
  rw [mapPairing, ← Functor.OplaxMonoidal.left_unitality_hom, tensorHom_def, Category.assoc,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc, leftUnitor_naturality]

section Braided

variable [BraidedCategory C] [BraidedCategory D]

/-- **Products of pairings.** -/
def mulPairing {A A' B B' : C} (p : A ⊗ A' ⟶ 𝟙_ C) (q : B ⊗ B' ⟶ 𝟙_ C) :
    (A ⊗ B) ⊗ (A' ⊗ B') ⟶ 𝟙_ C :=
  tensorμ A B A' B' ≫ (p ⊗ₘ q) ≫ (λ_ _).hom

/-- Products of tuples of pairings. -/
def tuplePairing : {n : ℕ} → {a a' : Fin n → C} → (∀ j, a j ⊗ a' j ⟶ 𝟙_ C) →
    (tensorTuple a ⊗ tensorTuple a' ⟶ 𝟙_ C)
  | 0, _, _, _ => (λ_ _).hom
  | _ + 1, _, _, p => mulPairing (p 0) (tuplePairing fun j => p j.succ)

/-- Products of exact pairings are exact. -/
theorem exists_exactPairing_mul (A A' B B' : C) [ExactPairing A' A] [ExactPairing B' B] :
    ∃ _ : ExactPairing (A' ⊗ B') (A ⊗ B),
      ε_ (A' ⊗ B') (A ⊗ B) = mulPairing (ε_ A' A) (ε_ B' B) := by
  let _ : ExactPairing ((A', B') : C × C) (A, B) :=
    { coevaluation' := Prod.mkHom (η_ A' A) (η_ B' B)
      evaluation' := Prod.mkHom (ε_ A' A) (ε_ B' B)
      coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation A' A)
        (ExactPairing.coevaluation_evaluation B' B)
      evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation A' A)
        (ExactPairing.evaluation_coevaluation B' B) }
  exact ⟨Functor.Monoidal.mapExactPairing (tensor C) (A', B') (A, B), rfl⟩

/-- Products of tuples of exact pairings are exact. -/
theorem exists_exactPairing_tuple {n : ℕ} (a a' : Fin n → C) [∀ j, ExactPairing (a' j) (a j)] :
    ∃ _ : ExactPairing (tensorTuple a') (tensorTuple a),
      ε_ (tensorTuple a') (tensorTuple a) = tuplePairing fun j => ε_ (a' j) (a j) := by
  induction n with
  | zero => exact ⟨exactPairingUnit, unitors_equal.symm⟩
  | succ n ih =>
    obtain ⟨_, h⟩ := ih (fun j => a j.succ) fun j => a' j.succ
    obtain ⟨t, ht⟩ := exists_exactPairing_mul (a 0) (a' 0) (tensorTuple fun j => a j.succ)
      (tensorTuple fun j => a' j.succ)
    exact ⟨t, ht.trans (congrArg (mulPairing _) h)⟩

/-- Maps that keep pairings multiply. -/
theorem tensorHom_mulPairing {A A' B B' A₁ A₁' B₁ B₁' : C} {p : A ⊗ A' ⟶ 𝟙_ C}
    {q : B ⊗ B' ⟶ 𝟙_ C} {p₁ : A₁ ⊗ A₁' ⟶ 𝟙_ C} {q₁ : B₁ ⊗ B₁' ⟶ 𝟙_ C} {f : A ⟶ A₁} {f' : A' ⟶ A₁'}
    {g : B ⟶ B₁} {g' : B' ⟶ B₁'} (hp : (f ⊗ₘ f') ≫ p₁ = p) (hq : (g ⊗ₘ g') ≫ q₁ = q) :
    ((f ⊗ₘ g) ⊗ₘ (f' ⊗ₘ g')) ≫ mulPairing p₁ q₁ = mulPairing p q := by
  rw [mulPairing, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, hp, hq, mulPairing]

/-- Products of pairings are associative. -/
theorem associator_mulPairing {A₁ A₂ A₃ A₁' A₂' A₃' : C} (p₁ : A₁ ⊗ A₁' ⟶ 𝟙_ C)
    (p₂ : A₂ ⊗ A₂' ⟶ 𝟙_ C) (p₃ : A₃ ⊗ A₃' ⟶ 𝟙_ C) : ((α_ A₁ A₂ A₃).hom ⊗ₘ (α_ A₁' A₂' A₃').hom) ≫
      mulPairing p₁ (mulPairing p₂ p₃) = mulPairing (mulPairing p₁ p₂) p₃ := by
  have h₁ : (p₁ ⊗ₘ mulPairing p₂ p₃) = (A₁ ⊗ A₁') ◁ tensorμ A₂ A₃ A₂' A₃' ≫
      (p₁ ⊗ₘ (p₂ ⊗ₘ p₃)) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  have h₂ : (mulPairing p₁ p₂ ⊗ₘ p₃) = tensorμ A₁ A₂ A₁' A₂' ▷ (A₃ ⊗ A₃') ≫
      ((p₁ ⊗ₘ p₂) ⊗ₘ p₃) ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  have h₃ : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    monoidal
  rw [mulPairing, h₁, mulPairing, h₂]
  simp only [Category.assoc]
  rw [← associator_monoidal_assoc, ← associator_naturality_assoc, h₃]

/-- Braided functors keep products of pairings. -/
theorem μ_mapPairing_mulPairing (F : C ⥤ D) [F.Braided] {A A' B B' : C} (p : A ⊗ A' ⟶ 𝟙_ C)
    (q : B ⊗ B' ⟶ 𝟙_ C) : (μ F A B ⊗ₘ μ F A' B') ≫ mapPairing F (mulPairing p q) =
      mulPairing (mapPairing F p) (mapPairing F q) := by
  have h : (mapPairing F p ⊗ₘ mapPairing F q) =
      (μ F A A' ⊗ₘ μ F B B') ≫ (F.map p ⊗ₘ F.map q) ≫ (η F ⊗ₘ η F) := by
    simp [mapPairing]
  rw [mapPairing, mulPairing, mulPairing, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← μ_natural_assoc, ← mapPairing_leftUnitor,
    mapPairing]

/-- Braided functors keep products of tuples of pairings. -/
theorem tupleMap_mapPairing (F : C ⥤ D) [F.Braided] {n : ℕ} {a a' : Fin n → C} {b b' : Fin n → D}
    {k : ∀ j, b j ⟶ F.obj (a j)} {k' : ∀ j, b' j ⟶ F.obj (a' j)} {p : ∀ j, a j ⊗ a' j ⟶ 𝟙_ C}
    {q : ∀ j, b j ⊗ b' j ⟶ 𝟙_ D} (h : ∀ j, (k j ⊗ₘ k' j) ≫ mapPairing F (p j) = q j) :
    (tupleMap F k ⊗ₘ tupleMap F k') ≫ mapPairing F (tuplePairing p) = tuplePairing q := by
  induction n with
  | zero =>
    change (ε F ⊗ₘ ε F) ≫ mapPairing F (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ D)).hom
    rw [mapPairing_leftUnitor, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.ε_η,
      id_tensorHom_id, Category.id_comp]
  | succ n ih =>
    have e {A A' B B' : C} {V V' W W' : D} {f : V ⟶ F.obj A} {f' : V' ⟶ F.obj A'} {g : W ⟶ F.obj B}
        {g' : W' ⟶ F.obj B'} {p : A ⊗ A' ⟶ 𝟙_ C} {q : B ⊗ B' ⟶ 𝟙_ C} {p' : V ⊗ V' ⟶ 𝟙_ D}
        {q' : W ⊗ W' ⟶ 𝟙_ D} (hp : (f ⊗ₘ f') ≫ mapPairing F p = p')
        (hq : (g ⊗ₘ g') ≫ mapPairing F q = q') : ((f ⊗ₘ g) ≫ μ F A B ⊗ₘ (f' ⊗ₘ g') ≫ μ F A' B') ≫
          mapPairing F (mulPairing p q) = mulPairing p' q' := by
      rw [← tensorHom_comp_tensorHom, Category.assoc, μ_mapPairing_mulPairing,
        tensorHom_mulPairing hp hq]
    exact e (h 0) (ih fun j => h j.succ)

end Braided

/-- The exchange of the middle factors and the braiding. -/
theorem tensorμ_braiding [SymmetricCategory C] (A B A' B' : C) :
    tensorμ A B A' B' ≫ (β_ (A ⊗ A') (B ⊗ B')).hom =
      ((β_ A B).hom ⊗ₘ (β_ A' B').hom) ≫ tensorμ B A B' A' := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding B A', tensorHom_def]

/-- Products of pairings in the other order. -/
theorem braiding_mulPairing [SymmetricCategory C] {A A' B B' : C} (p : A ⊗ A' ⟶ 𝟙_ C)
    (q : B ⊗ B' ⟶ 𝟙_ C) :
    ((β_ A B).hom ⊗ₘ (β_ A' B').hom) ≫ mulPairing q p = mulPairing p q := by
  rw [mulPairing, ← Category.assoc, ← tensorμ_braiding, Category.assoc,
    ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor, ← unitors_equal, mulPairing]

/-- **The exchange** of neighbouring factors keeps pairings. -/
theorem exchangeFactors_tuplePairing [SymmetricCategory C] {n : ℕ} (i : Fin n)
    {a a' : Fin (n + 1) → C} (p : ∀ j, a j ⊗ a' j ⟶ 𝟙_ C) :
    (exchangeFactors i a ⊗ₘ exchangeFactors i a') ≫ tuplePairing (fun j => p (exchangeIndex i j)) =
      tuplePairing p := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · have h {A A' B B' T T' : C} (p : A ⊗ A' ⟶ 𝟙_ C) (q : B ⊗ B' ⟶ 𝟙_ C) (r : T ⊗ T' ⟶ 𝟙_ C) :
          ((α_ A B T).inv ≫ (β_ A B).hom ▷ T ≫ (α_ B A T).hom ⊗ₘ
            (α_ A' B' T').inv ≫ (β_ A' B').hom ▷ T' ≫ (α_ B' A' T').hom) ≫
              mulPairing q (mulPairing p r) = mulPairing p (mulPairing q r) := by
        rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
          associator_mulPairing, ← tensorHom_id, ← tensorHom_id,
          tensorHom_mulPairing (braiding_mulPairing p q) ((congrArg (· ≫ r)
            (id_tensorHom_id _ _)).trans (Category.id_comp r)), ← associator_mulPairing,
          tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
          Category.id_comp]
      exact h (p 0) (p 1) (tuplePairing fun j => p j.succ.succ)
    · have h {A A' T T' S S' : C} {s : T ⟶ S} {s' : T' ⟶ S'} (p : A ⊗ A' ⟶ 𝟙_ C)
          {q : T ⊗ T' ⟶ 𝟙_ C} {r : S ⊗ S' ⟶ 𝟙_ C} (h : (s ⊗ₘ s') ≫ r = q) :
          (A ◁ s ⊗ₘ A' ◁ s') ≫ mulPairing p r = mulPairing p q := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_mulPairing ((congrArg (· ≫ p)
          (id_tensorHom_id _ _)).trans (Category.id_comp p)) h]
      exact h (p 0) (ih i fun j => p j.succ)

end SatakeTheory.MainEquivalence

end
