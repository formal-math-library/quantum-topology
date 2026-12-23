import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors

/-!
# Squares of products over monoidal functors

Maps over a monoidal functor multiply.  In a square of monoidal functors that commutes on objects
the products of identities commute, also if neighbouring factors change places or a factor splits.

## Main results

* `SatakeTheory.MainEquivalence.tensor_square`: products.
* `SatakeTheory.MainEquivalence.tuple_square`: products of tuples.
* `SatakeTheory.MainEquivalence.exchange_square`: neighbours change places.
* `SatakeTheory.MainEquivalence.split_square`: a factor splits.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒜 𝒜' 𝒞 𝒞' : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒜']
  [MonoidalCategory 𝒜'] [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒞'] [MonoidalCategory 𝒞']

private theorem tensor_map (G : 𝒜' ⥤ 𝒜) [G.LaxMonoidal] (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {a b : 𝒜}
    {a' b' : 𝒜'} {a₀ b₀ : 𝒞} (c : a ⟶ G.obj a') (e : b ⟶ G.obj b') (d : a₀ ⟶ F.obj a)
    (m : b₀ ⟶ F.obj b) : ((d ⊗ₘ m) ≫ μ F a b) ≫ F.map ((c ⊗ₘ e) ≫ μ G a' b') =
      (d ≫ F.map c ⊗ₘ m ≫ F.map e) ≫ μ (G ⋙ F) a' b' := by
  rw [comp_μ, ← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc, Category.assoc,
    μ_natural_assoc]

/-- Maps over a braided functor commute with the exchange of two neighbouring factors. -/
theorem exchangeFactors_comp_tupleMap [BraidedCategory 𝒜] [BraidedCategory 𝒞] (F : 𝒜 ⥤ 𝒞)
    [F.Braided] {n : ℕ} (i : Fin n) {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → 𝒞}
    (k : ∀ j, b j ⟶ F.obj (a j)) :
    exchangeFactors i b ≫ tupleMap F (fun j => k (exchangeIndex i j)) =
      tupleMap F k ≫ F.map (exchangeFactors i a) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · exact exchange_comp F (k 0) (k 1) (tupleMap F fun j => k j.succ.succ)
    · have h {X Y Z : 𝒜} {e : Y ⟶ Z} {x y z : 𝒞} {e' : y ⟶ z} {u : x ⟶ F.obj X} {v : y ⟶ F.obj Y}
          {w : z ⟶ F.obj Z} (h : e' ≫ w = v ≫ F.map e) :
          x ◁ e' ≫ (u ⊗ₘ w) ≫ μ F X Z = ((u ⊗ₘ v) ≫ μ F X Y) ≫ F.map (X ◁ e) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.assoc,
          ← μ_natural_right, tensorHom_comp_whiskerLeft_assoc]
      exact h (ih i fun j => k j.succ)

/-- Maps over a monoidal functor multiply associatively. -/
private theorem associator_comp_tensor (F : 𝒜 ⥤ 𝒞) [F.LaxMonoidal] {a₁ a₂ b : 𝒜} {c₁ c₂ e : 𝒞}
    (d₁ : c₁ ⟶ F.obj a₁) (d₂ : c₂ ⟶ F.obj a₂) (s : e ⟶ F.obj b) :
    ((d₁ ⊗ₘ d₂) ≫ μ F a₁ a₂ ⊗ₘ s) ≫ μ F (a₁ ⊗ a₂) b ≫ F.map (α_ a₁ a₂ b).hom =
      (α_ c₁ c₂ e).hom ≫ (d₁ ⊗ₘ (d₂ ⊗ₘ s) ≫ μ F a₂ b) ≫ μ F a₁ (a₂ ⊗ b) := by
  have h₂ : (d₁ ⊗ₘ (d₂ ⊗ₘ s) ≫ μ F a₂ b) = (d₁ ⊗ₘ (d₂ ⊗ₘ s)) ≫ F.obj a₁ ◁ μ F a₂ b := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have h₃ : ((d₁ ⊗ₘ d₂) ≫ μ F a₁ a₂ ⊗ₘ s) = ((d₁ ⊗ₘ d₂) ⊗ₘ s) ≫ μ F a₁ a₂ ▷ F.obj b := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₂, h₃, Category.assoc, Category.assoc, whiskerLeft_μ_comp_μ, ← associator_naturality_assoc,
    Iso.hom_inv_id_assoc]

variable {F : 𝒜 ⥤ 𝒞} {G : 𝒜' ⥤ 𝒜} {F' : 𝒜' ⥤ 𝒞'} {G₀ : 𝒞' ⥤ 𝒞}

omit [MonoidalCategory 𝒜] [MonoidalCategory 𝒜'] [MonoidalCategory 𝒞] [MonoidalCategory 𝒞'] in
/-- Squares of identities. -/
theorem eqToHom_square {x : 𝒞} {a : 𝒜} {a' : 𝒜'} {c : 𝒞'} (h₁ : x = F.obj a) (h₂ : a = G.obj a')
    (h₃ : F.obj (G.obj a') = G₀.obj (F'.obj a')) (h₄ : x = G₀.obj c) (h₅ : c = F'.obj a') :
    eqToHom h₁ ≫ F.map (eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ ≫ G₀.map (eqToHom h₅) := by
  subst h₂ h₅
  simp

variable (hG : ∀ A, F.obj (G.obj A) = G₀.obj (F'.obj A)) {τ : G ⋙ F ⟶ F' ⋙ G₀}

section Lax

variable [F.LaxMonoidal] [G.LaxMonoidal] [F'.LaxMonoidal] [G₀.LaxMonoidal] [NatTrans.IsMonoidal τ]
  (hτ : ∀ A, τ.app A = eqToHom (hG A))

include hτ

/-- Squares of maps over monoidal functors multiply. -/
theorem tensor_square {a b : 𝒜} {a' b' : 𝒜'} {a₀ b₀ : 𝒞} {a₀' b₀' : 𝒞'} {c : a ⟶ G.obj a'}
    {e : b ⟶ G.obj b'} {d : a₀ ⟶ F.obj a} {m : b₀ ⟶ F.obj b} {c₀ : a₀ ⟶ G₀.obj a₀'}
    {e₀ : b₀ ⟶ G₀.obj b₀'} {d' : a₀' ⟶ F'.obj a'} {m' : b₀' ⟶ F'.obj b'}
    (h : d ≫ F.map c ≫ eqToHom (hG a') = c₀ ≫ G₀.map d')
    (h' : m ≫ F.map e ≫ eqToHom (hG b') = e₀ ≫ G₀.map m') :
    ((d ⊗ₘ m) ≫ μ F a b) ≫ F.map ((c ⊗ₘ e) ≫ μ G a' b') ≫ eqToHom (hG (a' ⊗ b')) =
      ((c₀ ⊗ₘ e₀) ≫ μ G₀ a₀' b₀') ≫ G₀.map ((d' ⊗ₘ m') ≫ μ F' a' b') := by
  rw [← hτ] at h h'
  rw [← hτ, ← Category.assoc, tensor_map, tensor_map, ← h, ← h', Category.assoc,
    NatTrans.IsMonoidal.tensor, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

variable {n : ℕ} {b : Fin n → 𝒜} {b' : Fin n → 𝒜'} {b₀ : Fin n → 𝒞} {b₀' : Fin n → 𝒞'}

/-- Products of identities over monoidal functors. -/
theorem tuple_square (hk : ∀ j, b j = G.obj (b' j)) (hl : ∀ j, b₀ j = F.obj (b j))
    (hk₀ : ∀ j, b₀ j = G₀.obj (b₀' j)) (hl' : ∀ j, b₀' j = F'.obj (b' j)) :
    (tupleMap F fun j => eqToHom (hl j)) ≫
      F.map (tupleMap G fun j => eqToHom (hk j)) ≫ eqToHom (hG (tensorTuple b')) =
        (tupleMap G₀ fun j => eqToHom (hk₀ j)) ≫ G₀.map (tupleMap F' fun j => eqToHom (hl' j)) := by
  rw [← hτ, ← Category.assoc, tupleMap_map, tupleMap_map, tupleMap_app]
  refine congrArg (tupleMap _) (funext fun j => ?_)
  rw [hτ, Category.assoc]
  exact eqToHom_square (hl j) (hk j) _ (hk₀ j) (hl' j)

end Lax

/-- Products of identities over braided functors, if two neighbours change places. -/
theorem exchange_square [BraidedCategory 𝒜] [BraidedCategory 𝒞] [F.Braided] [G.LaxMonoidal]
    [F'.LaxMonoidal] [G₀.LaxMonoidal] [NatTrans.IsMonoidal τ]
    (hτ : ∀ A, τ.app A = eqToHom (hG A)) {n : ℕ} (i : Fin n) {b : Fin (n + 1) → 𝒜}
    {b' : Fin (n + 1) → 𝒜'} {b₀ : Fin (n + 1) → 𝒞} {b₀' : Fin (n + 1) → 𝒞'}
    (hk : ∀ j, b (exchangeIndex i j) = G.obj (b' j)) (hl : ∀ j, b₀ j = F.obj (b j))
    (hk₀ : ∀ j, b₀ (exchangeIndex i j) = G₀.obj (b₀' j)) (hl' : ∀ j, b₀' j = F'.obj (b' j)) :
    (tupleMap F fun j => eqToHom (hl j)) ≫ F.map (exchangeFactors i b ≫ tupleMap G fun j =>
      eqToHom (hk j)) ≫ eqToHom (hG (tensorTuple b')) =
        (exchangeFactors i b₀ ≫ tupleMap G₀ fun j => eqToHom (hk₀ j)) ≫
          G₀.map (tupleMap F' fun j => eqToHom (hl' j)) := by
  rw [F.map_comp, Category.assoc, ← Category.assoc, ← exchangeFactors_comp_tupleMap, Category.assoc,
    tuple_square hG hτ hk _ hk₀ hl', Category.assoc]

omit [MonoidalCategory 𝒜'] [MonoidalCategory 𝒞'] in
/-- Products over monoidal functors, if the first factor splits. -/
theorem split_square [F.LaxMonoidal] {a a₁ a₂ b : 𝒜} {x x₁ x₂ y : 𝒞} {m : a ⟶ a₁ ⊗ a₂}
    {m₀ : x ⟶ x₁ ⊗ x₂} {d : x ⟶ F.obj a} {d₁ : x₁ ⟶ F.obj a₁} {d₂ : x₂ ⟶ F.obj a₂}
    {s : y ⟶ F.obj b} (h : d ≫ F.map m = m₀ ≫ (d₁ ⊗ₘ d₂) ≫ μ F a₁ a₂) {z : 𝒜'} {z₀ : 𝒞'}
    {r : a₁ ⊗ a₂ ⊗ b ⟶ G.obj z} {r₀ : x₁ ⊗ x₂ ⊗ y ⟶ G₀.obj z₀} {t : z₀ ⟶ F'.obj z}
    (h' : ((d₁ ⊗ₘ (d₂ ⊗ₘ s) ≫ μ F a₂ b) ≫ μ F a₁ (a₂ ⊗ b)) ≫ F.map r ≫ eqToHom (hG z) =
      r₀ ≫ G₀.map t) : ((d ⊗ₘ s) ≫ μ F a b) ≫ F.map (m ▷ b ≫ (α_ a₁ a₂ b).hom ≫ r) ≫
        eqToHom (hG z) = (m₀ ▷ y ≫ (α_ x₁ x₂ y).hom ≫ r₀) ≫ G₀.map t := by
  have h₁ : (d ⊗ₘ s) ≫ μ F a b ≫ F.map (m ▷ b) ≫ F.map (α_ a₁ a₂ b).hom =
      m₀ ▷ y ≫ (α_ x₁ x₂ y).hom ≫ (d₁ ⊗ₘ (d₂ ⊗ₘ s) ≫ μ F a₂ b) ≫ μ F a₁ (a₂ ⊗ b) := by
    rw [← μ_natural_left_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, h,
      ← associator_comp_tensor, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  simp only [Category.assoc, Functor.map_comp, ← h'] at h₁ ⊢
  rw [reassoc_of% h₁]

end SatakeTheory.MainEquivalence

end
