import Canon.Lemmas.MainEquivalence.Reducible.SeparatedSquares

/-!
# Pairs of factors that split

Let objects of a braided category have maps to tensor products `a ⊗ b`.  Then a product of such
objects maps to the product of the `a` times that of the `b`.  This commutes with maps over a
braided functor that split the first object.

## Main results

* `SatakeTheory.MainEquivalence.prod_δ_comp_δ`: products of two labels split.
* `SatakeTheory.MainEquivalence.splitPairs_square`: the first pair splits.
* `SatakeTheory.MainEquivalence.separatePairs_comp`: maps of the factors, after they have separated.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- A square over a functor, with sides replaced by equal ones. -/
theorem comp_map_eq_of_eq {𝒜 𝒞 : Type*} [Category* 𝒜] [Category* 𝒞] {F : 𝒜 ⥤ 𝒞} {x y : 𝒞}
    {x' y' : 𝒜} {a a₁ : x ⟶ F.obj x'} {b b₁ : x' ⟶ y'} {c c₁ : x ⟶ y} {d d₁ : y ⟶ F.obj y'}
    (h : a₁ ≫ F.map b₁ = c₁ ≫ d₁) (ha : a = a₁) (hb : b = b₁) (hc : c = c₁) (hd : d = d₁) :
    a ≫ F.map b = c ≫ d := by
  subst ha hb hc hd
  exact h

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

section Labels

variable {𝒬 𝒱 𝒱₂ 𝒲 𝒲₂ : Type*} [Category* 𝒬] [MonoidalCategory 𝒬] [BraidedCategory 𝒬] [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒱₂] [MonoidalCategory 𝒱₂] [Category* 𝒲] [MonoidalCategory 𝒲]
  [Category* 𝒲₂] [MonoidalCategory 𝒲₂]

/-- Braided functors keep the exchange of the inner factors. -/
theorem map_tensorδ_comp_δ (P : 𝒬 ⥤ 𝒞) [P.Braided] (w x y z : 𝒬) :
    P.map (tensorδ w x y z) ≫ δ P (w ⊗ x) (y ⊗ z) ≫ (δ P w x ⊗ₘ δ P y z) =
      δ P (w ⊗ y) (x ⊗ z) ≫ (δ P w y ⊗ₘ δ P x z) ≫
        tensorδ (P.obj w) (P.obj x) (P.obj y) (P.obj z) := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ P w x y z
  have : IsIso (tensorμ (P.obj w) (P.obj x) (P.obj y) (P.obj z)) :=
    ⟨tensorδ .., tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  rw [← cancel_epi (tensorμ (P.obj w) (P.obj x) (P.obj y) (P.obj z) ≫
    (μ P w y ⊗ₘ μ P x z) ≫ μ P (w ⊗ y) (x ⊗ z))]
  nth_rw 1 [h]
  have h₁ : P.map (tensorμ w x y z) ≫ P.map (tensorδ w x y z) = 𝟙 _ := by
    rw [← P.map_comp, tensorμ_tensorδ, P.map_id]
  simp only [Category.assoc, reassoc_of% h₁, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Functor.Monoidal.μ_δ,
    id_tensorHom_id, Category.id_comp, tensorμ_tensorδ]

variable (A : 𝒱 ⥤ 𝒬) [A.Monoidal] (A₂ : 𝒱₂ ⥤ 𝒬) [A₂.Monoidal] (E : 𝒲 ⥤ 𝒱) [E.Monoidal]
  (E₂ : 𝒲₂ ⥤ 𝒱₂) [E₂.Monoidal] (P : 𝒬 ⥤ 𝒞) [P.Braided]

/-- Values of products of two labels split. -/
theorem prod_δ_comp_δ (U U' : 𝒱 × 𝒱₂) : δ ((A.prod A₂ ⋙ tensor 𝒬) ⋙ P) U U' ≫
        (δ P (A.obj U.1) (A₂.obj U.2) ⊗ₘ δ P (A.obj U'.1) (A₂.obj U'.2)) =
      δ P (A.obj (U ⊗ U').1) (A₂.obj (U ⊗ U').2) ≫
        (δ (A ⋙ P) U.1 U'.1 ⊗ₘ δ (A₂ ⋙ P) U.2 U'.2) ≫ tensorδ _ _ _ _ := by
  have h₁ : δ (A.prod A₂ ⋙ tensor 𝒬) U U' = (δ A U.1 U'.1 ⊗ₘ δ A₂ U.2 U'.2) ≫ tensorδ _ _ _ _ := rfl
  rw [comp_δ, h₁, comp_δ, comp_δ, P.map_comp, Category.assoc, Category.assoc]
  refine (congrArg (P.map _ ≫ ·) (map_tensorδ_comp_δ P (A.obj U.1) (A₂.obj U.2) (A.obj U'.1)
    (A₂.obj U'.2))).trans ?_
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  rfl

/-- Values of products of two moving labels split. -/
theorem prod_δ_comp_δ' (W W' : 𝒲 × 𝒲₂) : δ (E.prod E₂ ⋙ (A.prod A₂ ⋙ tensor 𝒬) ⋙ P) W W' ≫
        (δ P (A.obj (E.obj W.1)) (A₂.obj (E₂.obj W.2)) ⊗ₘ
          δ P (A.obj (E.obj W'.1)) (A₂.obj (E₂.obj W'.2))) =
      δ P (A.obj (E.obj (W ⊗ W').1)) (A₂.obj (E₂.obj (W ⊗ W').2)) ≫
        (δ (E ⋙ A ⋙ P) W.1 W'.1 ⊗ₘ δ (E₂ ⋙ A₂ ⋙ P) W.2 W'.2) ≫ tensorδ _ _ _ _ := by
  have h := prod_δ_comp_δ A A₂ P ((E.prod E₂).obj W) ((E.prod E₂).obj W')
  have h₁ : ((A.prod A₂ ⋙ tensor 𝒬) ⋙ P).map (δ (E.prod E₂) W W') =
    P.map (A.map (δ E W.1 W'.1) ⊗ₘ A₂.map (δ E₂ W.2 W'.2)) := rfl
  rw [comp_δ, comp_δ E, comp_δ E₂, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [h₁, ← tensorHom_comp_tensorHom, Category.assoc]
  exact (δ_natural_assoc P (A.map (δ E W.1 W'.1)) (A₂.map (δ E₂ W.2 W'.2)) _).symm

end Labels

section Maps

variable {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜] (F : 𝒜 ⥤ 𝒞)
  [F.LaxBraided]

/-- **Pairs of factors separate over a braided functor if the first pair splits.** -/
theorem splitPairs_square {z z₁ z₂ t a a₁ a₂ b b₁ b₂ s s' : 𝒞} {z' a' b' x u u' : 𝒜}
    {d : z ⟶ z₁ ⊗ z₂} {q : z ⟶ a ⊗ b} {q₁ : z₁ ⟶ a₁ ⊗ b₁} {q₂ : z₂ ⟶ a₂ ⊗ b₂} {m : a ⟶ a₁ ⊗ a₂}
    {m' : b ⟶ b₁ ⊗ b₂} (hd : d ≫ (q₁ ⊗ₘ q₂) = q ≫ (m ⊗ₘ m') ≫ tensorδ a₁ b₁ a₂ b₂)
    {r : t ⟶ s ⊗ s'} {q' : z' ⟶ a' ⊗ b'} {r' : x ⟶ u ⊗ u'} {e₁ : z₁ ⟶ F.obj z'}
    {k₁ : a₁ ⟶ F.obj a'} {l₁ : b₁ ⟶ F.obj b'} {e : z₂ ⊗ t ⟶ F.obj x} {k : a₂ ⊗ s ⟶ F.obj u}
    {l : b₂ ⊗ s' ⟶ F.obj u'} (h₁ : e₁ ≫ F.map q' = q₁ ≫ (k₁ ⊗ₘ l₁) ≫ μ F a' b')
    (h : e ≫ F.map r' = ((q₂ ⊗ₘ r) ≫ tensorμ a₂ b₂ s s') ≫ (k ⊗ₘ l) ≫ μ F u u') :
    (d ▷ t ≫ (α_ _ _ _).hom ≫ (e₁ ⊗ₘ e) ≫ μ F z' x) ≫ F.map ((q' ⊗ₘ r') ≫ tensorμ a' b' u u') =
      ((q ⊗ₘ r) ≫ tensorμ a b s s') ≫
        (m ▷ s ≫ (α_ _ _ _).hom ≫ (k₁ ⊗ₘ k) ≫ μ F a' u ⊗ₘ
          m' ▷ s' ≫ (α_ _ _ _).hom ≫ (l₁ ⊗ₘ l) ≫ μ F b' u') ≫ μ F (a' ⊗ u) (b' ⊗ u') := by
  have h₂ : (q₁ ⊗ₘ (q₂ ⊗ₘ r) ≫ tensorμ a₂ b₂ s s') =
      (q₁ ⊗ₘ q₂ ⊗ₘ r) ≫ (a₁ ⊗ b₁) ◁ tensorμ a₂ b₂ s s' := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₃ : d ▷ t ≫ ((q₁ ⊗ₘ q₂) ⊗ₘ r) =
      (q ⊗ₘ r) ≫ ((m ⊗ₘ m') ≫ tensorδ a₁ b₁ a₂ b₂) ▷ (s ⊗ s') := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hd,
      Category.id_comp, Category.comp_id]
  have h₄ := separate_square F h₁ h
  simp only [Category.assoc] at h₄ ⊢
  have h₅ := splitFactors_comp_tensorμ (s := s) (t := s') m m'
  rw [h₄, h₂, Category.assoc, ← associator_naturality_assoc, reassoc_of% h₃, reassoc_of% h₅,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end Maps

/-- The first pair of a tuple separates. -/
theorem separateTuple_succ {n : ℕ} {t u u' : Fin (n + 1) → 𝒞} (q : ∀ j, t j ⟶ u j ⊗ u' j) :
    tensorTupleMap q ≫ separateFactors u u' =
      (q 0 ⊗ₘ (tensorTupleMap fun j => q j.succ) ≫
        separateFactors (fun j => u j.succ) fun j => u' j.succ) ≫ tensorμ _ _ _ _ := by
  have h {a b c d e f g : 𝒞} (q : a ⟶ b ⊗ c) (r : d ⟶ e) (s : e ⟶ f ⊗ g) :
      (q ⊗ₘ r) ≫ (b ⊗ c) ◁ s ≫ tensorμ b c f g = (q ⊗ₘ r ≫ s) ≫ tensorμ b c f g := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  exact h _ _ _

/-- Maps of the factors, after a pair and a tuple of pairs have separated. -/
theorem separatePairs_comp {n : ℕ} {z a b a' b' : 𝒞} {t u u' w w' : Fin (n + 1) → 𝒞}
    (q₀ : z ⟶ a ⊗ b) (c₀ : a ⟶ a') (c₀' : b ⟶ b') (q : ∀ j, t j ⟶ u j ⊗ u' j)
    (c : ∀ j, u j ⟶ w j) (c' : ∀ j, u' j ⟶ w' j) :
    ((q₀ ⊗ₘ tensorTupleMap q ≫ separateFactors u u') ≫ tensorμ a b _ _) ≫
        ((c₀ ⊗ₘ tensorTupleMap c) ⊗ₘ (c₀' ⊗ₘ tensorTupleMap c')) =
      (q₀ ≫ (c₀ ⊗ₘ c₀') ⊗ₘ (q 0 ≫ (c 0 ⊗ₘ c' 0) ⊗ₘ
        (tensorTupleMap fun j => q j.succ ≫ (c j.succ ⊗ₘ c' j.succ)) ≫
          separateFactors (fun j => w j.succ) fun j => w' j.succ) ≫ tensorμ _ _ _ _) ≫
            tensorμ _ _ _ _ := by
  have h : (tensorTupleMap q ≫ separateFactors u u') ≫ (tensorTupleMap c ⊗ₘ tensorTupleMap c') =
      (tensorTupleMap fun j => q j ≫ (c j ⊗ₘ c' j)) ≫ separateFactors w w' := by
    rw [Category.assoc, ← separateFactors_naturality, ← Category.assoc]
    exact congrArg (· ≫ _) ((tensorTuples 𝒞 (n + 1)).map_comp q fun j => c j ⊗ₘ c' j).symm
  rw [Category.assoc, ← tensorμ_natural, tensorHom_comp_tensorHom_assoc, h, separateTuple_succ]
  rfl

end SatakeTheory.MainEquivalence

end
