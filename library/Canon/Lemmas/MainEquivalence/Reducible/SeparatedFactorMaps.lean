import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors
import Canon.Lemmas.MainEquivalence.Reducible.SeparatedFactors

/-!
# Maps of products of pairs of factors

The map `separateFactors`, from the product of a tuple of products `a j ⊗ b j` to the product of the
`a j` times that of the `b j`, is an isomorphism, natural in the factors.  Monoidal functors keep
it, and so do exchanges of neighbours in a symmetric category.

## Main results

* `SatakeTheory.MainEquivalence.isIso_separateFactors`: it is an isomorphism.
* `SatakeTheory.MainEquivalence.separateFactors_naturality`: it is natural.
* `SatakeTheory.MainEquivalence.tupleMap_comp_map_separateFactors`: monoidal functors keep it.
* `SatakeTheory.MainEquivalence.splitFactors_comp_tensorμ`: the first pair may split.
* `SatakeTheory.MainEquivalence.exchangeFactors_comp_separateFactors`: neighbours may change places.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]

section Braided

variable [BraidedCategory 𝒞] {n : ℕ}

theorem isIso_separateFactors (a b : Fin n → 𝒞) : IsIso (separateFactors a b) := by
  induction n with
  | zero => exact inferInstanceAs (IsIso (λ_ (𝟙_ 𝒞)).inv)
  | succ n ih =>
    have := ih (fun j => a j.succ) fun j => b j.succ
    have h (x₁ x₂ y₁ y₂ : 𝒞) : IsIso (tensorμ x₁ x₂ y₁ y₂) :=
      ⟨tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
    exact inferInstanceAs (IsIso ((a 0 ⊗ b 0) ◁ separateFactors _ _ ≫ tensorμ (a 0) (b 0) _ _))

theorem separateFactors_naturality {a a' b b' : Fin n → 𝒞} (f : ∀ j, a j ⟶ a' j)
    (g : ∀ j, b j ⟶ b' j) : (tensorTupleMap fun j => f j ⊗ₘ g j) ≫ separateFactors a' b' =
      separateFactors a b ≫ (tensorTupleMap f ⊗ₘ tensorTupleMap g) := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (λ_ (𝟙_ 𝒞)).inv = (λ_ (𝟙_ 𝒞)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  | succ n ih =>
    have h {x x' y y' s s' t t' u u' : 𝒞} (f : x ⟶ x') (g : y ⟶ y') {v : s ⟶ s'} {w : t ⟶ t'}
        {p : u ⟶ u'} {q : u ⟶ s ⊗ t} {q' : u' ⟶ s' ⊗ t'} (e : p ≫ q' = q ≫ (v ⊗ₘ w)) :
        ((f ⊗ₘ g) ⊗ₘ p) ≫ (x' ⊗ y') ◁ q' ≫ tensorμ x' y' s' t' =
          ((x ⊗ y) ◁ q ≫ tensorμ x y s t) ≫ ((f ⊗ₘ v) ⊗ₘ (g ⊗ₘ w)) := by
      rw [Category.assoc, ← tensorμ_natural, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, e, Category.comp_id,
        Category.id_comp]
    exact h _ _ (ih _ _)

/-- Pairs of factors separate over a monoidal functor. -/
theorem tupleMap_comp_map_separateFactors [BraidedCategory 𝒟] (F : 𝒞 ⥤ 𝒟) [F.LaxBraided]
    {a b : Fin n → 𝒞} {c d : Fin n → 𝒟} (k : ∀ j, c j ⟶ F.obj (a j)) (l : ∀ j, d j ⟶ F.obj (b j)) :
    (tupleMap F fun j => (k j ⊗ₘ l j) ≫ μ F (a j) (b j)) ≫ F.map (separateFactors a b) =
      separateFactors c d ≫ (tupleMap F k ⊗ₘ tupleMap F l) ≫ μ F _ _ := by
  induction n with
  | zero =>
    change ε F ≫ F.map (λ_ (𝟙_ 𝒞)).inv = (λ_ (𝟙_ 𝒟)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F _ _
    rw [Iso.eq_inv_comp, tensorHom_def', Category.assoc, ← leftUnitor_naturality_assoc,
      ← Functor.LaxMonoidal.left_unitality_inv]
    simp
  | succ n ih =>
    have h {x y s t : 𝒞} {x' y' s' t' u' : 𝒟} {u : 𝒞} (k : x' ⟶ F.obj x) (l : y' ⟶ F.obj y)
        {v : s' ⟶ F.obj s} {w : t' ⟶ F.obj t} {p : u' ⟶ F.obj u} {q : u ⟶ s ⊗ t}
        {q' : u' ⟶ s' ⊗ t'} (e : p ≫ F.map q = q' ≫ (v ⊗ₘ w) ≫ μ F s t) :
        (((k ⊗ₘ l) ≫ μ F x y ⊗ₘ p) ≫ μ F (x ⊗ y) u) ≫ F.map ((x ⊗ y) ◁ q ≫ tensorμ x y s t) =
          ((x' ⊗ y') ◁ q' ≫ tensorμ x' y' s' t') ≫
            ((k ⊗ₘ v) ≫ μ F x s ⊗ₘ (l ⊗ₘ w) ≫ μ F y t) ≫ μ F (x ⊗ s) (y ⊗ t) := by
      rw [Functor.map_comp, Category.assoc, ← μ_natural_right_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, e, Category.comp_id, ← Category.id_comp (k ⊗ₘ l),
        Category.assoc, ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
        ← tensorμ_comp_μ_tensorHom_μ_comp_μ, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
        id_tensorHom, Category.assoc]
    exact h _ _ (ih _ _)

/-- Pairs of factors separate if the first one splits. -/
theorem splitFactors_comp_tensorμ {a a₁ a₂ b b₁ b₂ s t : 𝒞} (m : a ⟶ a₁ ⊗ a₂) (m' : b ⟶ b₁ ⊗ b₂) :
    ((m ⊗ₘ m') ≫ tensorδ a₁ b₁ a₂ b₂) ▷ (s ⊗ t) ≫ (α_ _ _ _).hom ≫
        (a₁ ⊗ b₁) ◁ tensorμ a₂ b₂ s t ≫ tensorμ a₁ b₁ (a₂ ⊗ s) (b₂ ⊗ t) =
      tensorμ a b s t ≫ (m ▷ s ≫ (α_ _ _ _).hom ⊗ₘ m' ▷ t ≫ (α_ _ _ _).hom) := by
  rw [← tensor_associativity, ← comp_whiskerRight_assoc, Category.assoc, tensorδ_tensorμ,
    Category.comp_id, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]

end Braided

/-- Pairs of factors separate, if two neighbouring pairs change places. -/
theorem exchangeFactors_comp_separateFactors [SymmetricCategory 𝒞] {n : ℕ} (i : Fin n)
    (a b : Fin (n + 1) → 𝒞) : exchangeFactors i (fun j => a j ⊗ b j) ≫
        separateFactors (fun j => a (exchangeIndex i j)) (fun j => b (exchangeIndex i j)) =
      separateFactors a b ≫ (exchangeFactors i a ⊗ₘ exchangeFactors i b) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · have h₁ (w x y z : 𝒞) : (β_ (w ⊗ x) (y ⊗ z)).hom ≫ tensorμ y z w x =
          tensorμ w x y z ≫ ((β_ w y).hom ⊗ₘ (β_ x z).hom) := by
        simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding z w, tensorHom_def]
      have h₂ {w x y z s t u : 𝒞} (q : u ⟶ s ⊗ t) :
          ((α_ (w ⊗ x) (y ⊗ z) u).inv ≫ (β_ (w ⊗ x) (y ⊗ z)).hom ▷ u ≫ (α_ _ _ _).hom) ≫
            (y ⊗ z) ◁ ((w ⊗ x) ◁ q ≫ tensorμ w x s t) ≫ tensorμ y z (w ⊗ s) (x ⊗ t) =
          ((w ⊗ x) ◁ ((y ⊗ z) ◁ q ≫ tensorμ y z s t) ≫ tensorμ w x (y ⊗ s) (z ⊗ t)) ≫
            ((α_ w y s).inv ≫ (β_ w y).hom ▷ s ≫ (α_ _ _ _).hom ⊗ₘ
              (α_ x z t).inv ≫ (β_ x z).hom ▷ t ≫ (α_ _ _ _).hom) := by
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
          ← associator_inv_naturality_right_assoc, ← tensor_associativity,
          ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc, tensorμ_natural_left_assoc,
          tensorHom_comp_tensorHom, Category.assoc]
        refine congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 ?_)
        rw [← tensor_associativity_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc,
          Iso.hom_inv_id_assoc]
      exact h₂ _
    · have h {x y s t s' t' u u' : 𝒞} {v : s ⟶ s'} {w : t ⟶ t'} {p : u ⟶ u'} {q : u ⟶ s ⊗ t}
          {q' : u' ⟶ s' ⊗ t'} (e : p ≫ q' = q ≫ (v ⊗ₘ w)) :
          (x ⊗ y) ◁ p ≫ (x ⊗ y) ◁ q' ≫ tensorμ x y s' t' =
            ((x ⊗ y) ◁ q ≫ tensorμ x y s t) ≫ (x ◁ v ⊗ₘ y ◁ w) := by
        rw [← whiskerLeft_comp_assoc, e, whiskerLeft_comp_assoc, tensorμ_natural_right,
          Category.assoc]
      exact h (ih i _ _)

end SatakeTheory.MainEquivalence

end
