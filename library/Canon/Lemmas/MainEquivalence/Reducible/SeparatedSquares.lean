import Canon.Lemmas.MainEquivalence.Reducible.SeparatedFactorMaps

/-!
# Squares of separated factors

Let objects `c` of a braided category have maps to tensor products `a ⊗ b`.  Then the product of
several `c` maps to the product of the `a` times that of the `b`.  Maps of the factors multiply,
also if they lie over a braided functor.

## Main results

* `SatakeTheory.MainEquivalence.separate_square`: two factors.
* `SatakeTheory.MainEquivalence.separateTuple_square`: tuples.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]

section Maps

variable [BraidedCategory 𝒟]

/-- Maps of separated factors multiply. -/
theorem separate_naturality {a b c s t y a' b' c' s' t' y' : 𝒟} {m : c ⟶ a ⊗ b}
    {m' : c' ⟶ a' ⊗ b'} {q : y ⟶ s ⊗ t} {q' : y' ⟶ s' ⊗ t'} {u : c ⟶ c'} {u₁ : a ⟶ a'}
    {u₂ : b ⟶ b'} {v : y ⟶ y'} {v₁ : s ⟶ s'} {v₂ : t ⟶ t'} (h : u ≫ m' = m ≫ (u₁ ⊗ₘ u₂))
    (h' : v ≫ q' = q ≫ (v₁ ⊗ₘ v₂)) : (u ⊗ₘ v) ≫ (m' ⊗ₘ q') ≫ tensorμ a' b' s' t' =
      ((m ⊗ₘ q) ≫ tensorμ a b s t) ≫ ((u₁ ⊗ₘ v₁) ⊗ₘ (u₂ ⊗ₘ v₂)) := by
  rw [tensorHom_comp_tensorHom_assoc, h, h', ← tensorHom_comp_tensorHom_assoc, tensorμ_natural,
    Category.assoc]

/-- Maps of tuples of separated factors multiply. -/
theorem separateTuple_naturality {n : ℕ} {a b c a' b' c' : Fin n → 𝒟} {m : ∀ j, c j ⟶ a j ⊗ b j}
    {m' : ∀ j, c' j ⟶ a' j ⊗ b' j} {u : ∀ j, c j ⟶ c' j} {u₁ : ∀ j, a j ⟶ a' j}
    {u₂ : ∀ j, b j ⟶ b' j} (h : ∀ j, u j ≫ m' j = m j ≫ (u₁ j ⊗ₘ u₂ j)) :
    tensorTupleMap u ≫ tensorTupleMap m' ≫ separateFactors a' b' =
      (tensorTupleMap m ≫ separateFactors a b) ≫ (tensorTupleMap u₁ ⊗ₘ tensorTupleMap u₂) := by
  have h₁ := (tensorTuples 𝒟 n).map_comp u m'
  have h₂ := (tensorTuples 𝒟 n).map_comp m fun j => u₁ j ⊗ₘ u₂ j
  rw [Category.assoc, ← separateFactors_naturality]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (h₁.symm.trans ((congrArg tensorTupleMap (funext h)).trans h₂))

/-- Two factors separate by isomorphisms. -/
theorem isIso_separate {a b c s t y : 𝒟} {m : c ⟶ a ⊗ b} {q : y ⟶ s ⊗ t} (hm : IsIso m)
    (hq : IsIso q) : IsIso ((m ⊗ₘ q) ≫ tensorμ a b s t) := by
  have : IsIso (tensorμ a b s t) := ⟨tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  infer_instance

/-- The factors of a tuple separate by isomorphisms. -/
theorem isIso_separateTuple {n : ℕ} {a b c : Fin n → 𝒟} {m : ∀ j, c j ⟶ a j ⊗ b j}
    (hm : ∀ j, IsIso (m j)) : IsIso (tensorTupleMap m ≫ separateFactors a b) := by
  have := isIso_separateFactors a b
  have : IsIso (X := fun j => c j) (Y := fun j => a j ⊗ b j) m := (isIso_pi_iff _).2 hm
  have : IsIso (tensorTupleMap m) := inferInstanceAs (IsIso ((tensorTuples 𝒟 n).map m))
  infer_instance

end Maps

variable (F : 𝒞 ⥤ 𝒟)

section Functors

variable [BraidedCategory 𝒞] [BraidedCategory 𝒟] [F.LaxBraided]

/-- Maps of separated factors over a braided functor multiply. -/
theorem separate_square {a b c s t y : 𝒟} {a' b' c' s' t' y' : 𝒞} {m : c ⟶ a ⊗ b}
    {m' : c' ⟶ a' ⊗ b'} {q : y ⟶ s ⊗ t} {q' : y' ⟶ s' ⊗ t'} {u : c ⟶ F.obj c'} {u₁ : a ⟶ F.obj a'}
    {u₂ : b ⟶ F.obj b'} {v : y ⟶ F.obj y'} {v₁ : s ⟶ F.obj s'} {v₂ : t ⟶ F.obj t'}
    (h : u ≫ F.map m' = m ≫ (u₁ ⊗ₘ u₂) ≫ μ F a' b')
    (h' : v ≫ F.map q' = q ≫ (v₁ ⊗ₘ v₂) ≫ μ F s' t') :
    ((u ⊗ₘ v) ≫ μ F c' y') ≫ F.map ((m' ⊗ₘ q') ≫ tensorμ a' b' s' t') =
      ((m ⊗ₘ q) ≫ tensorμ a b s t) ≫
        ((u₁ ⊗ₘ v₁) ≫ μ F a' s' ⊗ₘ (u₂ ⊗ₘ v₂) ≫ μ F b' t') ≫ μ F (a' ⊗ s') (b' ⊗ t') := by
  rw [Functor.map_comp, Category.assoc, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, h, h',
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    ← tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc]

/-- Maps of tuples of separated factors over a braided functor multiply. -/
theorem separateTuple_square {n : ℕ} {a b c : Fin n → 𝒟} {a' b' c' : Fin n → 𝒞}
    {m : ∀ j, c j ⟶ a j ⊗ b j} {m' : ∀ j, c' j ⟶ a' j ⊗ b' j} {u : ∀ j, c j ⟶ F.obj (c' j)}
    {u₁ : ∀ j, a j ⟶ F.obj (a' j)} {u₂ : ∀ j, b j ⟶ F.obj (b' j)}
    (h : ∀ j, u j ≫ F.map (m' j) = m j ≫ (u₁ j ⊗ₘ u₂ j) ≫ μ F (a' j) (b' j)) :
    tupleMap F u ≫ F.map (tensorTupleMap m' ≫ separateFactors a' b') =
      (tensorTupleMap m ≫ separateFactors a b) ≫ (tupleMap F u₁ ⊗ₘ tupleMap F u₂) ≫ μ F _ _ := by
  rw [Functor.map_comp, ← Category.assoc, ← tensorTupleMap_comp_tupleMap F fun j => (h j).symm,
    Category.assoc, tupleMap_comp_map_separateFactors, Category.assoc]

end Functors

end SatakeTheory.MainEquivalence

end
