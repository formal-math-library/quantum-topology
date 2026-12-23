/-
The exchange of factors of tensor products of chain complexes.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Swap
import Canon.Lemmas.StatementNotions.ChainPairing.Units

/-!
# The exchange of the inner factors

The tensor product of two tensor products of chain complexes is that of the tensor products of the
first and of the second factors.

## Main definitions

* `StatementNotions.ChainPairing.exchange A B X Y`: the exchange of the inner factors.
-/

open CategoryTheory MonoidalCategory
open FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R]

/-- The exchange of the inner factors of the tensor product of two tensor products. -/
def exchange (A B X Y : ChainComplex (ModuleCat.{u} R) ℕ) :
    (A ⊗ B) ⊗ (X ⊗ Y) ⟶ (A ⊗ X) ⊗ (B ⊗ Y) :=
  (α_ A B (X ⊗ Y)).hom ≫ A ◁ ((α_ B X Y).inv ≫ swap B X ▷ Y ≫ (α_ X B Y).hom) ≫
    (α_ A X (B ⊗ Y)).inv

section

variable {X X' : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The exchange of factors is natural. -/
theorem whiskerRight_swap (f : X ⟶ X') (Y : ChainComplex (ModuleCat.{u} R) ℕ) :
    f ▷ Y ≫ swap X' Y = swap X Y ≫ Y ◁ f := pairing_ext fun {p q n} h x y => by
  have h' : q + p = n := (add_comm q p).trans h
  rw [pairing_swap _ h h', ← tensorHom_id, pairing_tensorHom, ← Category.comp_id (swap X' Y),
    pairing_swap _ h h', ← Category.comp_id (Y ◁ f), pairing_whiskerLeft]
  rfl

/-- The exchange of the unit complex with another one. -/
theorem swap_unit (X : ChainComplex (ModuleCat.{u} R) ℕ) :
    swap (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) X = (λ_ X).hom ≫ (ρ_ X).inv := by
  obtain ⟨e, he⟩ := unitHom_surjective (𝟙 (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)))
  have h {n : ℕ} (x : X.X n) : pairing (ρ_ X).hom (add_zero n) x e = x :=
    (unit_right_iff e (ρ_ X).hom (𝟙 X)).1 (by rw [he, whiskerLeft_id]; simp) x
  have h' := (unit_left_iff e (swap _ X ≫ (ρ_ X).hom) (𝟙 X)).2 fun {n} y => by
    rw [pairing_swap _ (zero_add n) (add_zero n), h, zero_mul, pow_zero, one_smul]
    rfl
  rw [he, id_whiskerRight, Category.id_comp, Category.comp_id] at h'
  rw [← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

/-- The exchange of the inner factors is natural. -/
theorem whiskerRight_exchange {A A' B B' : ChainComplex (ModuleCat.{u} R) ℕ} (f : A ⟶ A')
    (g : B ⟶ B') (X Y : ChainComplex (ModuleCat.{u} R) ℕ) :
    (f ⊗ₘ g) ▷ (X ⊗ Y) ≫ exchange A' B' X Y = exchange A B X Y ≫ (f ▷ X ⊗ₘ g ▷ Y) := by
  have h : g ▷ (X ⊗ Y) ≫ (α_ B' X Y).inv ≫ swap B' X ▷ Y ≫ (α_ X B' Y).hom =
      ((α_ B X Y).inv ≫ swap B X ▷ Y ≫ (α_ X B Y).hom) ≫ X ◁ g ▷ Y := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, whiskerRight_swap]
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [exchange, ← id_tensorHom, ← tensorHom_id, Category.assoc] at h ⊢
  rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, h, ← associator_inv_naturality,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.assoc, Category.comp_id]

/-- The exchange of the inner factors if the outer ones are unit complexes. -/
theorem exchange_unit (X Y : ChainComplex (ModuleCat.{u} R) ℕ) :
    exchange (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) X Y ≫
        ((λ_ X).hom ⊗ₘ (λ_ Y).hom) =
      (λ_ (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))).hom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom := by
  rw [exchange, swap_unit]
  monoidal

end StatementNotions.ChainPairing

end
