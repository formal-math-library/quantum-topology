import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitProducts

/-!
# Products of values pull back

A product of values at points of a prestack pulls back to the product of the values at the pulled
back points.  The exchange of neighbouring factors and the factors that split are maps on one
prestack, followed by this isomorphism.

## Main definitions and results

* `SatakeTheory.MainEquivalence.joinFactors`: the first two factors of a product come together.
* `SatakeTheory.MainEquivalence.pullProduct`: products of values pull back.
* `SatakeTheory.MainEquivalence.exchangeProduct_eq`, `SatakeTheory.MainEquivalence.moveProduct_eq`,
  `SatakeTheory.MainEquivalence.joinProduct_eq`: factors that change places or split.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Factors

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]

/-- The first two factors of a product come together. -/
abbrev joinFactors {a b c : 𝒞} (m : a ⊗ b ⟶ c) (t : 𝒞) : a ⊗ b ⊗ t ⟶ c ⊗ t :=
  (α_ a b t).inv ≫ m ▷ t

instance isIso_exchangeFactors [BraidedCategory 𝒞] {n : ℕ} (i : Fin n) (a : Fin (n + 1) → 𝒞) :
    IsIso (exchangeFactors i a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · exact inferInstanceAs
        (IsIso ((α_ (a 0) (a 1) _).inv ≫ (β_ (a 0) (a 1)).hom ▷ _ ≫ (α_ _ _ _).hom))
    · have := ih i fun j => a j.succ
      exact inferInstanceAs (IsIso (a 0 ◁ exchangeFactors i fun j => a j.succ))

private theorem tensorHom_comp_comp {X X' Y Y' Z W : 𝒞} (a : X ⟶ X') (e : Y ⟶ Y') (t : Y' ⟶ Z)
    (m : X' ⊗ Z ⟶ W) : (a ⊗ₘ e ≫ t) ≫ m = X ◁ e ≫ (a ⊗ₘ t) ≫ m := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end Factors

variable {k : Type u} [Field k] [CharZero k] {Y Y' B : Prestack k} {n : ℕ} {g : Y ⟶ Y'}
  {p : Y ⟶ B} {p' : Y' ⟶ B}

/-- **Products of values pull back.** -/
def pullProduct {v : Fin n → (Y ⟶ B)} {v' : Fin n → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h' : ∀ j, g ≫ v' j = v j) (A : sheafColours B) (C : Fin n → sheafColours B) :
    productOfValues p v A C ⟶ (colourPullback g).obj (productOfValues p' v' A C) :=
  (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ tupleMap (colourPullback g) fun j =>
    eqToHom (colourPullback_obj_of_comp (h' j) (C j))) ≫ μ (colourPullback g) _ _

instance isIso_pullProduct {v : Fin n → (Y ⟶ B)} {v' : Fin n → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h' : ∀ j, g ≫ v' j = v j) (A : sheafColours B) (C : Fin n → sheafColours B) :
    IsIso (pullProduct h h' A C) := by
  have := isIso_tupleMap (colourPullback g) fun j =>
    eqToHom (colourPullback_obj_of_comp (h' j) (C j))
  unfold pullProduct
  infer_instance

/-- Two neighbouring factors change places on one prestack. -/
theorem exchangeProduct_eq (i : Fin n) {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h' : ∀ j, g ≫ v' j = v (exchangeIndex i j)) (A : sheafColours B)
    (C : Fin (n + 1) → sheafColours B) : exchangeProduct i h h' A C =
      (colourPullback p).obj A ◁ (exchangeFactors i fun j => (colourPullback (v j)).obj (C j)) ≫
        pullProduct h h' A fun j => C (exchangeIndex i j) :=
  tensorHom_comp_comp _ _ _ _

/-- The first factor splits on one prestack. -/
theorem moveProduct_eq {v : Fin n → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h₀ : g ≫ v' 0 = p) (h' : ∀ j : Fin n, g ≫ v' j.succ = v j) (A : sheafColours B)
    (C : Fin (n + 1) → sheafColours B) : moveProduct h h₀ h' A C =
      (δ (colourPullback p) A (C 0) ▷ _ ≫ (α_ _ _ _).hom) ≫
        pullProduct (v := Fin.cons p v) h (Fin.cases h₀ h') A C :=
  (Category.assoc _ _ _).symm

/-- The first factor of the tuple splits on one prestack. -/
theorem joinProduct_eq {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 2) → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h₀ : g ≫ v' 0 = v 0) (h' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j)
    (A : sheafColours B) (C : Fin (n + 2) → sheafColours B) : joinProduct h h₀ h' A C =
      (colourPullback p).obj A ◁ (δ (colourPullback (v 0)) (C 0) (C 1) ▷ _ ≫ (α_ _ _ _).hom) ≫
        pullProduct (v := Fin.cons (v 0) v) h (Fin.cases h₀ h') A C :=
  (congrArg (fun a => (_ ⊗ₘ a) ≫ _) (Category.assoc _ _ _).symm).trans
    (tensorHom_comp_comp _ _ _ _)

end SatakeTheory.MainEquivalence

end
