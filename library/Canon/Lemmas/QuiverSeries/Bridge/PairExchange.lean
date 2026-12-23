/-
Nested cups let a braiding pass from one half of the pairs to the other.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Pivotal.CupSlide

/-!
# Powers of a pair of objects

For objects `A`, `B` of a braided monoidal category the power `(A ⊗ B)^{⊗n}` is isomorphic to
`A^{⊗n} ⊗ B^{⊗n}` by moving each `B` to the right below the factors `A` it meets, that is by the
exchanges of factors of the reversed braiding.  Under this isomorphism `n` copies of a morphism
`η : 𝟙 ⟶ A ⊗ B` become a morphism through which a braiding of the factors `A` passes as the
braiding of the factors `B` at the same place, so a braid passes as its reversed word.

* `QuiverSeries.pairExchange`, `QuiverSeries.pairSplit`: the isomorphisms.
* `QuiverSeries.splitCups`, `QuiverSeries.splitCaps`: the copies of cups and of caps.
* `QuiverSeries.splitCups_rep`: the passage of a braid.
-/

open CategoryTheory MonoidalCategory BraidedCategory Braid

universe v u

namespace QuiverSeries

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The exchange of the middle factors of `(A ⊗ B) ⊗ (X ⊗ Y)` by the inverse braiding: the
exchange of factors of the reversed braiding. -/
def pairExchange (A B X Y : C) : (A ⊗ B) ⊗ (X ⊗ Y) ≅ (A ⊗ X) ⊗ (B ⊗ Y) where
  hom := @tensorμ C _ _ (reverseBraiding C) A B X Y
  inv := @tensorδ C _ _ (reverseBraiding C) A B X Y
  hom_inv_id := @tensorμ_tensorδ C _ _ (reverseBraiding C) A B X Y
  inv_hom_id := @tensorδ_tensorμ C _ _ (reverseBraiding C) A B X Y

/-- The exchange of the middle factors, written out. -/
theorem pairExchange_hom (A B X Y : C) :
    (pairExchange A B X Y).hom = (α_ A B (X ⊗ Y)).hom ≫ A ◁ (α_ B X Y).inv ≫
      A ◁ ((β_ X B).inv ▷ Y) ≫ A ◁ (α_ X B Y).hom ≫ (α_ A X (B ⊗ Y)).inv := rfl

/-- The inverse of the exchange of the middle factors, written out. -/
theorem pairExchange_inv (A B X Y : C) :
    (pairExchange A B X Y).inv = (α_ A X (B ⊗ Y)).hom ≫ A ◁ (α_ X B Y).inv ≫
      A ◁ ((β_ X B).hom ▷ Y) ≫ A ◁ (α_ B X Y).hom ≫ (α_ A B (X ⊗ Y)).inv := rfl

/-- The exchange is natural in the two right factors. -/
theorem pairExchange_natural_right (A B : C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (A ⊗ B) ◁ (f ⊗ₘ g) ≫ (pairExchange A B X' Y').hom =
      (pairExchange A B X Y).hom ≫ (A ◁ f ⊗ₘ B ◁ g) :=
  @tensorμ_natural_right C _ _ (reverseBraiding C) A B X Y X' Y' f g

/-- The exchange is natural in the two left factors. -/
theorem pairExchange_natural_left {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (X Y : C) :
    (f ⊗ₘ g) ▷ (X ⊗ Y) ≫ (pairExchange A' B' X Y).hom =
      (pairExchange A B X Y).hom ≫ (f ▷ X ⊗ₘ g ▷ Y) :=
  @tensorμ_natural_left C _ _ (reverseBraiding C) A B A' B' f g X Y

/-- Two exchanges in succession, the first two pairs exchanged first. -/
theorem whiskerLeft_pairExchange_comp (A B X Y : C) :
    (A ⊗ B) ◁ (pairExchange A B X Y).hom ≫ (pairExchange A B (A ⊗ X) (B ⊗ Y)).hom =
      (α_ (A ⊗ B) (A ⊗ B) (X ⊗ Y)).inv ≫ (pairExchange A B A B).hom ▷ (X ⊗ Y) ≫
        (pairExchange (A ⊗ A) (B ⊗ B) X Y).hom ≫ ((α_ A A X).hom ⊗ₘ (α_ B B Y).hom) := by
  have h := @tensor_associativity C _ _ (reverseBraiding C) A B A B X Y
  simp only [pairExchange] at h ⊢
  rw [h, Iso.inv_hom_id_assoc]

/-- The power of a pair as a pair of powers. -/
def pairSplit (A B : C) : (n : ℕ) →
    (BraidRep.tensorPow (A ⊗ B) n ≅ BraidRep.tensorPow A n ⊗ BraidRep.tensorPow B n)
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 => whiskerLeftIso (A ⊗ B) (pairSplit A B n) ≪≫
      pairExchange A B (BraidRep.tensorPow A n) (BraidRep.tensorPow B n)

/-- A cup passed beneath by a strand from its right. -/
theorem whiskerLeft_comp_braiding_inv (T : C) {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    T ◁ f ≫ (α_ T X Y).inv ≫ (β_ X T).inv ▷ Y ≫ (α_ X T Y).hom =
      (ρ_ T).hom ≫ (λ_ T).inv ≫ f ▷ T ≫ (α_ X Y T).hom ≫ X ◁ (β_ Y T).hom := by
  have h := braiding_naturality_left f T
  rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h
  calc
    _ = (ρ_ T).hom ≫ (λ_ T).inv ≫ ((λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f) ≫
          (α_ T X Y).inv ≫ (β_ X T).inv ▷ Y ≫ (α_ X T Y).hom := by simp
    _ = _ := by
      rw [← h]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
        Iso.inv_hom_id, Category.comp_id]

/-- A cap passed beneath by a strand from its right. -/
theorem braiding_hom_comp_whiskerLeft (T : C) {X Y : C} (e : X ⊗ Y ⟶ 𝟙_ C) :
    (α_ X T Y).inv ≫ (β_ X T).hom ▷ Y ≫ (α_ T X Y).hom ≫ T ◁ e =
      X ◁ (β_ Y T).inv ≫ (α_ X Y T).inv ≫ e ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv := by
  have h := braiding_naturality_left e T
  rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h
  rw [h]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

variable {A B : C}

/-- `n` copies of a morphism `η : 𝟙 ⟶ A ⊗ B`, sorted. -/
def splitCups (η : 𝟙_ C ⟶ A ⊗ B) :
    (n : ℕ) → (𝟙_ C ⟶ BraidRep.tensorPow A n ⊗ BraidRep.tensorPow B n)
  | 0 => (λ_ (𝟙_ C)).inv
  | n + 1 => (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ splitCups η n) ≫
      (pairExchange A B (BraidRep.tensorPow A n) (BraidRep.tensorPow B n)).hom

/-- `n` copies of a morphism `e : A ⊗ B ⟶ 𝟙`, sorted. -/
def splitCaps (e : A ⊗ B ⟶ 𝟙_ C) :
    (n : ℕ) → (BraidRep.tensorPow A n ⊗ BraidRep.tensorPow B n ⟶ 𝟙_ C)
  | 0 => (λ_ (𝟙_ C)).hom
  | n + 1 => (pairExchange A B (BraidRep.tensorPow A n) (BraidRep.tensorPow B n)).inv ≫
      (e ⊗ₘ splitCaps e n) ≫ (λ_ (𝟙_ C)).hom

/-- Two sorted cups are two nested cups followed by the braiding of their right factors. -/
theorem two_cups_eq_nested_right (η : 𝟙_ C ⟶ A ⊗ B) :
    (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom =
      η ≫ A ◁ ((λ_ B).inv ≫ η ▷ B ≫ (α_ A B B).hom ≫ A ◁ (β_ B B).hom) ≫
        (α_ A A (B ⊗ B)).inv := by
  rw [pairExchange_hom, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ η ⊗≫ A ◁ (B ◁ η ≫ (α_ B A B).inv ≫ (β_ A B).inv ▷ B ≫ (α_ A B B).hom) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by
      rw [whiskerLeft_comp_braiding_inv]; monoidal

/-- Two nested cups followed by the braiding of their left factors are two sorted cups. -/
theorem nested_left_eq_two_cups (η : 𝟙_ C ⟶ A ⊗ B) :
    η ≫ A ◁ ((λ_ B).inv ≫ η ▷ B ≫ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫
        (β_ A A).hom ▷ (B ⊗ B) =
      (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom := by
  have hs : A ◁ η ≫ (α_ A A B).inv ≫ (β_ A A).hom ▷ B =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η ▷ A ≫ (α_ A B A).hom ≫ A ◁ (β_ A B).inv ≫
        (α_ A A B).inv := by
    have h := braiding_naturality_right A η
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc] at h
    rw [← reassoc_of% h]
    simp
  rw [pairExchange_hom, tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ η ⊗≫ (A ◁ η ≫ (α_ A A B).inv ≫ (β_ A A).hom ▷ B) ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [hs]; monoidal

/-- Through two sorted cups the braiding of the left factors passes as that of the right
factors. -/
theorem two_cups_braiding (η : 𝟙_ C ⟶ A ⊗ B) :
    ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom) ≫ (β_ A A).hom ▷ (B ⊗ B) =
      ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom) ≫
        (A ⊗ A) ◁ (β_ B B).hom := by
  conv_rhs => rw [← nested_left_eq_two_cups]
  rw [two_cups_eq_nested_right]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- Two sorted cups beside further pairs, in the order of the powers. -/
theorem splitCups_succ_succ (η : 𝟙_ C ⟶ A ⊗ B) (n : ℕ) :
    splitCups η (n + 2) = (λ_ (𝟙_ C)).inv ≫
      (((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom) ⊗ₘ splitCups η n) ≫
        (pairExchange (A ⊗ A) (B ⊗ B) _ _).hom ≫
          ((α_ A A (BraidRep.tensorPow A n)).hom ⊗ₘ (α_ B B (BraidRep.tensorPow B n)).hom) := by
  change (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ splitCups η n) ≫
    (pairExchange A B _ _).hom)) ≫ (pairExchange A B (A ⊗ _) (B ⊗ _)).hom = _
  calc
    _ = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ splitCups η n))) ≫
          (A ⊗ B) ◁ (pairExchange A B _ _).hom ≫ (pairExchange A B (A ⊗ _) (B ⊗ _)).hom := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      simp only [Category.assoc]
    _ = _ := by
      have e : (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ splitCups η n))) ≫ (α_ _ _ _).inv =
          (((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ⊗ₘ splitCups η n) := by monoidal
      rw [whiskerLeft_pairExchange_comp, reassoc_of% e, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
      simp only [Category.assoc]

/-- A morphism of the first two pairs of sorted pairs. -/
theorem sortedPairs_comp_first {X Y : C} (c : 𝟙_ C ⟶ (A ⊗ A) ⊗ (B ⊗ B)) (H : 𝟙_ C ⟶ X ⊗ Y)
    (p : A ⊗ A ⟶ A ⊗ A) (q : B ⊗ B ⟶ B ⊗ B) :
    ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ H) ≫ (pairExchange (A ⊗ A) (B ⊗ B) X Y).hom ≫
        ((α_ A A X).hom ⊗ₘ (α_ B B Y).hom)) ≫
      (((α_ A A X).inv ≫ p ▷ X ≫ (α_ A A X).hom) ⊗ₘ ((α_ B B Y).inv ≫ q ▷ Y ≫ (α_ B B Y).hom)) =
    (λ_ (𝟙_ C)).inv ≫ ((c ≫ (p ⊗ₘ q)) ⊗ₘ H) ≫ (pairExchange (A ⊗ A) (B ⊗ B) X Y).hom ≫
      ((α_ A A X).hom ⊗ₘ (α_ B B Y).hom) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc]
  rw [← tensorHom_comp_tensorHom, ← reassoc_of% pairExchange_natural_left p q,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A morphism of all pairs but the first of sorted pairs. -/
theorem sortedPairs_comp_rest {X Y : C} (η : 𝟙_ C ⟶ A ⊗ B) (H : 𝟙_ C ⟶ X ⊗ Y) (p : X ⟶ X)
    (q : Y ⟶ Y) :
    ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ H) ≫ (pairExchange A B X Y).hom) ≫ (A ◁ p ⊗ₘ B ◁ q) =
      (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ (H ≫ (p ⊗ₘ q))) ≫ (pairExchange A B X Y).hom := by
  simp only [Category.assoc]
  rw [← pairExchange_natural_right, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

/-- Through the sorted cups a generator of the left powers passes as the generator of the right
powers at the same place. -/
theorem splitCups_gen (η : 𝟙_ C ⟶ A ⊗ B) : ∀ (n : ℕ) (i : Fin n),
    splitCups η (n + 1) ≫ (BraidRep.gen A n i).hom ▷ BraidRep.tensorPow B (n + 1) =
      splitCups η (n + 1) ≫ BraidRep.tensorPow A (n + 1) ◁ (BraidRep.gen B n i).hom
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      have h1 := sortedPairs_comp_first
        ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom) (splitCups η n)
        (β_ A A).hom (𝟙 _)
      have h2 := sortedPairs_comp_first
        ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ (pairExchange A B A B).hom) (splitCups η n)
        (𝟙 _) (β_ B B).hom
      simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, tensorHom_id,
        id_tensorHom] at h1 h2
      rw [splitCups_succ_succ]
      exact h1.trans ((congrArg
        (fun c => (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ splitCups η n) ≫ (pairExchange (A ⊗ A) (B ⊗ B) _ _).hom ≫
          ((α_ A A (BraidRep.tensorPow A n)).hom ⊗ₘ (α_ B B (BraidRep.tensorPow B n)).hom))
        (two_cups_braiding η)).trans h2.symm)
    | succ j =>
      have h1 := sortedPairs_comp_rest η (splitCups η (n + 1)) (BraidRep.gen A n j).hom (𝟙 _)
      have h2 := sortedPairs_comp_rest η (splitCups η (n + 1)) (𝟙 _) (BraidRep.gen B n j).hom
      simp only [MonoidalCategory.whiskerLeft_id, tensorHom_id, id_tensorHom] at h1 h2
      exact h1.trans ((congrArg
        (fun c => (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ c) ≫ (pairExchange A B _ _).hom)
        (splitCups_gen η n j)).trans h2.symm)

omit [BraidedCategory C] in
/-- If `f` passes through a morphism as `g`, then so does the inverse of `f`. -/
theorem comp_inv_whisker {U V : C} (H : 𝟙_ C ⟶ U ⊗ V) (f : U ≅ U) (g : V ≅ V)
    (h : H ≫ f.hom ▷ V = H ≫ U ◁ g.hom) : H ≫ f.inv ▷ V = H ≫ U ◁ g.inv := by
  rw [← cancel_mono (U ◁ g.hom), Category.assoc, Category.assoc, ← whisker_exchange,
    ← reassoc_of% h, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]

/-- The empty braid acts as the identity. -/
theorem rep_one_hom (X : C) (n : ℕ) : (BraidRep.rep X n 1).hom = 𝟙 _ := by
  rw [map_one]; rfl

/-- A product of braids acts by the right factor first. -/
theorem rep_mul_hom (X : C) (n : ℕ) (b c : BraidGroup n) :
    (BraidRep.rep X n (b * c)).hom = (BraidRep.rep X n c).hom ≫ (BraidRep.rep X n b).hom := by
  rw [map_mul]; rfl

/-- A braid passes through the sorted cups as its reversed word. -/
theorem splitCups_rep (η : 𝟙_ C ⟶ A ⊗ B) :
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      splitCups η n ≫
          (BraidRep.rep A n (BraidGroup.mk n (FreeGroup.mk w))).hom ▷ BraidRep.tensorPow B n =
        splitCups η n ≫
          BraidRep.tensorPow A n ◁
            (BraidRep.rep B n (BraidGroup.mk n (FreeGroup.mk w.reverse))).hom
  | 0, w => by
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, rep_one_hom, rep_one_hom, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  | n + 1, w => by
    induction w with
    | nil =>
      rw [List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, rep_one_hom, rep_one_hom, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id]
    | cons a w ih =>
      have hA : BraidGroup.mk (n + 1) (FreeGroup.mk (a :: w)) =
          BraidGroup.mk (n + 1) (FreeGroup.mk [a]) *
            BraidGroup.mk (n + 1) (FreeGroup.mk w) := by
        rw [← map_mul, FreeGroup.mul_mk]; rfl
      have hB : BraidGroup.mk (n + 1) (FreeGroup.mk (a :: w).reverse) =
          BraidGroup.mk (n + 1) (FreeGroup.mk w.reverse) *
            BraidGroup.mk (n + 1) (FreeGroup.mk [a]) := by
        rw [← map_mul, FreeGroup.mul_mk, List.reverse_cons]
      rw [hA, hB, rep_mul_hom, rep_mul_hom, comp_whiskerRight, reassoc_of% ih, whisker_exchange,
        MonoidalCategory.whiskerLeft_comp]
      have hg : splitCups η (n + 1) ≫
            (BraidRep.rep A (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk [a]))).hom ▷
              BraidRep.tensorPow B (n + 1) =
          splitCups η (n + 1) ≫ BraidRep.tensorPow A (n + 1) ◁
            (BraidRep.rep B (n + 1) (BraidGroup.mk (n + 1) (FreeGroup.mk [a]))).hom := by
        obtain ⟨i, b⟩ := a
        have hσ : BraidGroup.mk (n + 1) (FreeGroup.mk [(i, true)]) =
            BraidGroup.σ (n := n + 1) i := rfl
        cases b with
        | true => rw [hσ, BraidRep.rep_σ, BraidRep.rep_σ]; exact splitCups_gen η n i
        | false =>
          have hσ' : BraidGroup.mk (n + 1) (FreeGroup.mk [(i, false)]) =
              (BraidGroup.σ (n := n + 1) i)⁻¹ := by
            rw [← hσ, ← map_inv, FreeGroup.inv_mk]; rfl
          rw [hσ', map_inv, map_inv, BraidRep.rep_σ, BraidRep.rep_σ]
          change splitCups η (n + 1) ≫
              (BraidRep.gen A n i).inv ▷ BraidRep.tensorPow B (n + 1) =
            splitCups η (n + 1) ≫ BraidRep.tensorPow A (n + 1) ◁ (BraidRep.gen B n i).inv
          exact comp_inv_whisker _ (BraidRep.gen A n i) (BraidRep.gen B n i) (splitCups_gen η n i)
      rw [reassoc_of% hg]

end QuiverSeries
