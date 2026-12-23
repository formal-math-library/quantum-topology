import Canon.Lemmas.MainEquivalence.Reducible.WordSquares

/-!
# Squares of products in which a factor splits

In a square of monoidal functors that commutes on objects, products of identities commute also if
the factor before a tuple splits, or the first factor of a tuple.

## Main results

* `SatakeTheory.MainEquivalence.app_comp_map_δ`: monoidal transformations and the splitting of
  products.
* `SatakeTheory.MainEquivalence.tensor_eqToHom_square`: the product of a square with identities.
* `SatakeTheory.MainEquivalence.split_tuple_square`: the factor before a tuple splits.
* `SatakeTheory.MainEquivalence.split_first_square`: the first factor of a tuple splits.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Monoidal transformations commute with the splitting of products. -/
theorem app_comp_map_δ {𝒱 𝒜 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒜]
    [MonoidalCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞] {S : 𝒱 ⥤ 𝒞} [S.Monoidal] {G : 𝒱 ⥤ 𝒜}
    [G.Monoidal] {F : 𝒜 ⥤ 𝒞} [F.Monoidal] (τ : S ⟶ G ⋙ F) [NatTrans.IsMonoidal τ] (U U' : 𝒱) :
    τ.app (U ⊗ U') ≫ F.map (δ G U U') =
      δ S U U' ≫ (τ.app U ⊗ₘ τ.app U') ≫ μ F (G.obj U) (G.obj U') := by
  have h := NatTrans.IsMonoidal.tensor (τ := τ) U U'
  rw [← cancel_epi (μ S U U'), reassoc_of% h, Functor.Monoidal.μ_δ_assoc, comp_μ, Category.assoc,
    ← F.map_comp, Functor.Monoidal.μ_δ, F.map_id, Category.comp_id]

variable {𝒜 𝒜' 𝒞 𝒞' : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒜']
  [MonoidalCategory 𝒜'] [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒞'] [MonoidalCategory 𝒞']
  {F : 𝒜 ⥤ 𝒞} {G : 𝒜' ⥤ 𝒜} {F' : 𝒜' ⥤ 𝒞'} {G₀ : 𝒞' ⥤ 𝒞}
  (hG : ∀ A, F.obj (G.obj A) = G₀.obj (F'.obj A)) {τ : G ⋙ F ⟶ F' ⋙ G₀}
  [F.LaxMonoidal] [G.LaxMonoidal] [F'.LaxMonoidal] [G₀.LaxMonoidal] [NatTrans.IsMonoidal τ]
  (hτ : ∀ A, τ.app A = eqToHom (hG A))

include hτ

/-- The product of a square of maps over monoidal functors with identities. -/
theorem tensor_eqToHom_square {a b : 𝒜} {a' b' : 𝒜'} {a₀ b₀ : 𝒞} {a₀' b₀' : 𝒞'} {c : a ⟶ G.obj a'}
    {d : a₀ ⟶ F.obj a} {c₀ : a₀ ⟶ G₀.obj a₀'} {d' : a₀' ⟶ F'.obj a'}
    (h : d ≫ F.map c ≫ eqToHom (hG a') = c₀ ≫ G₀.map d') (k : b = G.obj b') (l : b₀ = F.obj b)
    (k₀ : b₀ = G₀.obj b₀') (l' : b₀' = F'.obj b') :
    ((d ⊗ₘ eqToHom l) ≫ μ F a b) ≫ F.map ((c ⊗ₘ eqToHom k) ≫ μ G a' b') ≫
        eqToHom (hG (a' ⊗ b')) =
      ((c₀ ⊗ₘ eqToHom k₀) ≫ μ G₀ a₀' b₀') ≫ G₀.map ((d' ⊗ₘ eqToHom l') ≫ μ F' a' b') :=
  tensor_square hG hτ h (eqToHom_square l k _ k₀ l')

/-- Products of identities over monoidal functors, if the factor before a tuple splits. -/
theorem split_tuple_square {n : ℕ} {a a₁ : 𝒜} {x x₁ : 𝒞} {a₁' : 𝒜'} {x₁' : 𝒞'} {a₂ : 𝒜} {x₂ : 𝒞}
    {b : Fin n → 𝒜} {b' : Fin (n + 1) → 𝒜'} {b₀ : Fin n → 𝒞} {b₀' : Fin (n + 1) → 𝒞'}
    {m : a ⟶ a₁ ⊗ a₂} {m₀ : x ⟶ x₁ ⊗ x₂} {d : x ⟶ F.obj a} (h₁ : x₁ = F.obj a₁) (h₂ : x₂ = F.obj a₂)
    (hm : d ≫ F.map m = m₀ ≫ (eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ μ F a₁ a₂) (k₁ : a₁ = G.obj a₁')
    (k₂ : a₂ = G.obj (b' 0)) (hk : ∀ j, b j = G.obj (b' j.succ)) (hl : ∀ j, b₀ j = F.obj (b j))
    (l₁ : x₁ = G₀.obj x₁') (l₂ : x₂ = G₀.obj (b₀' 0)) (hk₀ : ∀ j, b₀ j = G₀.obj (b₀' j.succ))
    (l₁' : x₁' = F'.obj a₁') (hl' : ∀ j, b₀' j = F'.obj (b' j)) :
    ((d ⊗ₘ tupleMap F fun j => eqToHom (hl j)) ≫ μ F a (tensorTuple b)) ≫
      F.map (m ▷ tensorTuple b ≫ (α_ _ _ _).hom ≫ (eqToHom k₁ ⊗ₘ (eqToHom k₂ ⊗ₘ tupleMap G fun j =>
        eqToHom (hk j)) ≫ μ G (b' 0) (tensorTuple fun j => b' j.succ)) ≫ μ G a₁' (tensorTuple b')) ≫
          eqToHom (hG (a₁' ⊗ tensorTuple b')) =
      (m₀ ▷ tensorTuple b₀ ≫ (α_ _ _ _).hom ≫ (eqToHom l₁ ⊗ₘ (eqToHom l₂ ⊗ₘ tupleMap G₀ fun j =>
        eqToHom (hk₀ j)) ≫ μ G₀ (b₀' 0) (tensorTuple fun j => b₀' j.succ)) ≫
          μ G₀ x₁' (tensorTuple b₀')) ≫
        G₀.map ((eqToHom l₁' ⊗ₘ tupleMap F' fun j => eqToHom (hl' j)) ≫
          μ F' a₁' (tensorTuple b')) :=
  split_square hG hm (tensor_square hG hτ (eqToHom_square _ _ _ _ _)
    (tensor_square hG hτ (eqToHom_square _ _ _ _ _)
      (tuple_square hG hτ hk hl hk₀ fun j => hl' j.succ)))

/-- Products of identities over monoidal functors, if the first factor of a tuple splits. -/
theorem split_first_square {n : ℕ} {a c a₁ : 𝒜} {x z x₁ : 𝒞} {a' : 𝒜'} {x' : 𝒞'}
    {b : Fin (n + 1) → 𝒜} {b' : Fin (n + 2) → 𝒜'} {b₀ : Fin (n + 1) → 𝒞} {b₀' : Fin (n + 2) → 𝒞'}
    {m : c ⟶ a₁ ⊗ b 0} {m₀ : z ⟶ x₁ ⊗ b₀ 0} {d : z ⟶ F.obj c} (h : x = F.obj a) (k : a = G.obj a')
    (l : x = G₀.obj x') (l' : x' = F'.obj a') (h₁ : x₁ = F.obj a₁) (hl : ∀ j, b₀ j = F.obj (b j))
    (hm : d ≫ F.map m = m₀ ≫ (eqToHom h₁ ⊗ₘ eqToHom (hl 0)) ≫ μ F a₁ (b 0)) (k₁ : a₁ = G.obj (b' 0))
    (hk : ∀ j, b j = G.obj (b' j.succ)) (l₁ : x₁ = G₀.obj (b₀' 0))
    (hk₀ : ∀ j, b₀ j = G₀.obj (b₀' j.succ)) (hl' : ∀ j, b₀' j = F'.obj (b' j)) :
    ((eqToHom h ⊗ₘ (d ⊗ₘ tupleMap F fun j : Fin n => eqToHom (hl j.succ)) ≫
      μ F c (tensorTuple fun j => b j.succ)) ≫ μ F a (c ⊗ tensorTuple fun j => b j.succ)) ≫
        F.map ((eqToHom k ⊗ₘ m ▷ (tensorTuple fun j => b j.succ) ≫ (α_ _ _ _).hom ≫
          (eqToHom k₁ ⊗ₘ tupleMap G fun j => eqToHom (hk j)) ≫
            μ G (b' 0) (tensorTuple fun j => b' j.succ)) ≫ μ G a' (tensorTuple b')) ≫
          eqToHom (hG (a' ⊗ tensorTuple b')) =
      ((eqToHom l ⊗ₘ m₀ ▷ (tensorTuple fun j => b₀ j.succ) ≫ (α_ _ _ _).hom ≫
        (eqToHom l₁ ⊗ₘ tupleMap G₀ fun j => eqToHom (hk₀ j)) ≫
          μ G₀ (b₀' 0) (tensorTuple fun j => b₀' j.succ)) ≫ μ G₀ x' (tensorTuple b₀')) ≫
        G₀.map ((eqToHom l' ⊗ₘ tupleMap F' fun j => eqToHom (hl' j)) ≫ μ F' a' (tensorTuple b')) :=
  tensor_square hG hτ (eqToHom_square _ _ _ _ _) (split_square hG hm
    (tensor_square hG hτ (eqToHom_square _ _ _ _ _)
      (tuple_square hG hτ hk hl hk₀ fun j => hl' j.succ)))

end SatakeTheory.MainEquivalence

end
