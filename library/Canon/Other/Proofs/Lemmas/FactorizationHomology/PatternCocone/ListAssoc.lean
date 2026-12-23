import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListRenumber

/-!
# Lists of discs split twice, and split with an empty half

Splitting the first disc and then its left half gives, up to the associator, the product of
splitting it and then its right half; splitting it with an empty half gives the unitor.

## Main results

* `Canon.DiscTuple.mergeListIso_assoc`: three discs in the first one;
* `Canon.DiscTuple.addUnit_mergeListIso_left`, `Canon.DiscTuple.addUnit_mergeListIso_right`: an
  empty half.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscTuple

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {r : ℕ} (a b c : A) (T : Fin r → A)

/-- A relabelled product is that of the relabelled labels. -/
theorem tensorList_map_eq {α β : Type*} {f : α → A} {g : β → A} (e : β → α)
    (h : ∀ i, f (e i) = g i) : ∀ L : List β, tensorList f (L.map e) = tensorList g L
  | [] => rfl
  | j :: L => congrArg₂ (· ⊗ ·) (h j) (tensorList_map_eq e h L)

/-- The two ways to three discs in the first give one product of labels. -/
theorem tensorList_three : ∀ L : List (Fin (r + 1)),
    tensorList (Fin.cons a (Fin.cons b (Fin.cons c T)))
        ((L.flatMap (mergeBlocks r)).flatMap (mergeBlocks (r + 1))) =
      tensorList (Fin.cons b (Fin.cons c (Fin.cons a T)))
        (((L.flatMap (mergeBlocks r)).map (swapFirst r)).flatMap (mergeBlocks (r + 1)))
  | [] => rfl
  | j :: L => by
    induction j using Fin.cases with
    | zero => exact congrArg (fun R => a ⊗ (b ⊗ (c ⊗ R))) (tensorList_three L)
    | succ i => exact congrArg (T i ⊗ ·) (tensorList_three L)

/-- The labels of the split right half. -/
theorem cons_swapFirst_apply (i : Fin (r + 2)) :
    (Fin.cons (b ⊗ c) (Fin.cons a T) : Fin (r + 2) → A) (swapFirst r i) =
      (Fin.cons a (Fin.cons (b ⊗ c) T) : Fin (r + 2) → A) i :=
  Fin.cases rfl (Fin.cases rfl fun _ => rfl) i

/-- The discs of a list with three discs in the first, the second split: the discs are renumbered
first so that the second half is in front. -/
theorem mergeListIso_assoc : ∀ (L : List (Fin (r + 1)))
    (h₁ : tensorList (Fin.cons a (Fin.cons b (Fin.cons c T)))
        ((L.flatMap (mergeBlocks r)).flatMap (mergeBlocks (r + 1))) =
      tensorList (Fin.cons b (Fin.cons c (Fin.cons a T)))
        (((L.flatMap (mergeBlocks r)).map (swapFirst r)).flatMap (mergeBlocks (r + 1))))
    (h₂ : tensorList (Fin.cons (b ⊗ c) (Fin.cons a T))
        ((L.flatMap (mergeBlocks r)).map (swapFirst r)) =
      tensorList (Fin.cons a (Fin.cons (b ⊗ c) T)) (L.flatMap (mergeBlocks r))),
    (mergeListIso A (L.flatMap (mergeBlocks r))).hom.app (Fin.cons a (Fin.cons b (Fin.cons c T))) ≫
        (mergeListIso A L).hom.app (Fin.cons (a ⊗ b) (Fin.cons c T)) ≫
        tensorListMap (fun i => (consIso (α_ a b c) T).hom i) L =
      eqToHom h₁ ≫
        (mergeListIso A ((L.flatMap (mergeBlocks r)).map (swapFirst r))).hom.app
          (Fin.cons b (Fin.cons c (Fin.cons a T))) ≫
        eqToHom h₂ ≫ (mergeListIso A L).hom.app (Fin.cons a (Fin.cons (b ⊗ c) T))
  | [], h₁, h₂ => by
    have key {x : A} :
        (𝟙 x ≫ 𝟙 x) ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x = 𝟙 x ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x ≫ (𝟙 x ≫ 𝟙 x) := by simp
    exact key
  | j :: L, h₁, h₂ => by
    have g₁ := tensorList_three a b c T L
    have g₂ := tensorList_map_eq (swapFirst r) (cons_swapFirst_apply a b c T)
      (L.flatMap (mergeBlocks r))
    have IH := mergeListIso_assoc L g₁ g₂
    induction j using Fin.cases with
    | zero =>
      have key {R₁ R₁' R₂ R₂' R₂'' R₃ R₄ : A} {g : R₁ = R₁'} {g' : R₂' = R₂''} {u : R₁ ⟶ R₂}
          {v : R₂ ⟶ R₃} {w : R₃ ⟶ R₄} {u' : R₁' ⟶ R₂'} {v' : R₂'' ⟶ R₄}
          (ih : u ≫ v ≫ w = eqToHom g ≫ u' ≫ eqToHom g' ≫ v')
          (h : a ⊗ b ⊗ c ⊗ R₁ = a ⊗ b ⊗ c ⊗ R₁')
          (h' : a ⊗ (b ⊗ c) ⊗ R₂' = a ⊗ (b ⊗ c) ⊗ R₂'') :
          ((α_ a b (c ⊗ R₁)).inv ≫ (a ⊗ b) ◁ (c ◁ u)) ≫
              ((α_ (a ⊗ b) c R₂).inv ≫ ((a ⊗ b) ⊗ c) ◁ v) ≫ ((α_ a b c).hom ⊗ₘ w) =
            eqToHom h ≫ a ◁ ((α_ b c R₁').inv ≫ (b ⊗ c) ◁ u') ≫ eqToHom h' ≫
              (α_ a (b ⊗ c) R₂'').inv ≫ (a ⊗ (b ⊗ c)) ◁ v' := by
        subst g g'
        simp only [eqToHom_refl, Category.id_comp] at ih ⊢
        calc _ = 𝟙 _ ⊗≫ (a ⊗ b ⊗ c) ◁ (u ≫ v ≫ w) ⊗≫ 𝟙 _ := by
              rw [tensorHom_def]; monoidal
          _ = _ := by rw [ih]; monoidal
      refine (congrArg₂ (fun x y => x ≫ y ≫ _)
        ((mergeListIso_zero_cons _ _).trans (congrArg (fun x => _ ≫ _ ◁ x)
          (mergeListIso_succ_cons 0 _ _)))
        (mergeListIso_zero_cons _ _)).trans ((key IH h₁ h₂).trans ?_)
      exact (congrArg₂ (fun x y => eqToHom h₁ ≫ x ≫ eqToHom h₂ ≫ y)
        ((mergeListIso_succ_cons 0 _ _).trans (congrArg (fun x => _ ◁ x)
          (mergeListIso_zero_cons _ _)))
        (mergeListIso_zero_cons _ _)).symm
    | succ i =>
      have key {x R₁ R₁' R₂ R₂' R₂'' R₃ R₄ : A} {g : R₁ = R₁'} {g' : R₂' = R₂''} {u : R₁ ⟶ R₂}
          {v : R₂ ⟶ R₃} {w : R₃ ⟶ R₄} {u' : R₁' ⟶ R₂'} {v' : R₂'' ⟶ R₄}
          (ih : u ≫ v ≫ w = eqToHom g ≫ u' ≫ eqToHom g' ≫ v')
          (h : x ⊗ R₁ = x ⊗ R₁') (h' : x ⊗ R₂' = x ⊗ R₂'') :
          x ◁ u ≫ x ◁ v ≫ (𝟙 x ⊗ₘ w) = eqToHom h ≫ x ◁ u' ≫ eqToHom h' ≫ x ◁ v' := by
        subst g g'
        simp only [eqToHom_refl, Category.id_comp] at ih ⊢
        rw [id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp, ih, whiskerLeft_comp]
      refine (congrArg₂ (fun x y => x ≫ y ≫ _) (mergeListIso_succ_cons i.succ _ _)
        (mergeListIso_succ_cons i _ _)).trans ((key IH h₁ h₂).trans ?_)
      exact (congrArg₂ (fun x y => eqToHom h₁ ≫ x ≫ eqToHom h₂ ≫ y)
        (mergeListIso_succ_cons i.succ _ _) (mergeListIso_succ_cons i _ _)).symm

/-- Leaving out the empty left half lists the discs. -/
theorem flatMap_addUnitBlocks_mergeBlocks : ∀ L : List (Fin (r + 1)),
    (L.flatMap (mergeBlocks r)).flatMap (addUnitBlocks (r + 1)) = L
  | [] => rfl
  | j :: L => by
    induction j using Fin.cases with
    | zero => exact congrArg ((0 : Fin (r + 1)) :: ·) (flatMap_addUnitBlocks_mergeBlocks L)
    | succ i => exact congrArg (i.succ :: ·) (flatMap_addUnitBlocks_mergeBlocks L)

/-- Leaving out the empty right half lists the discs. -/
theorem flatMap_addUnitBlocks_swapFirst : ∀ L : List (Fin (r + 1)),
    ((L.flatMap (mergeBlocks r)).map (swapFirst r)).flatMap (addUnitBlocks (r + 1)) = L
  | [] => rfl
  | j :: L => by
    induction j using Fin.cases with
    | zero => exact congrArg ((0 : Fin (r + 1)) :: ·) (flatMap_addUnitBlocks_swapFirst L)
    | succ i => exact congrArg (i.succ :: ·) (flatMap_addUnitBlocks_swapFirst L)

/-- The labels with the unit in the right half. -/
theorem cons_unit_swapFirst_apply (i : Fin (r + 2)) :
    (Fin.cons (𝟙_ A) (Fin.cons a T) : Fin (r + 2) → A) (swapFirst r i) =
      (Fin.cons a (Fin.cons (𝟙_ A) T) : Fin (r + 2) → A) i :=
  Fin.cases rfl (Fin.cases rfl fun _ => rfl) i

/-- An empty left half gives the left unitor. -/
theorem addUnit_mergeListIso_left : ∀ (L : List (Fin (r + 1)))
    (h : tensorList (Fin.cons a T) ((L.flatMap (mergeBlocks r)).flatMap (addUnitBlocks (r + 1))) =
      tensorList (Fin.cons a T) L),
    (addUnitListIso A (L.flatMap (mergeBlocks r))).hom.app (Fin.cons a T) ≫
        (mergeListIso A L).hom.app (Fin.cons (𝟙_ A) (Fin.cons a T)) ≫
        tensorListMap (fun i => (consIso (λ_ a) T).hom i) L = eqToHom h
  | [], h => by
    have key {x : A} : (𝟙 x ≫ 𝟙 x) ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x = 𝟙 x := by simp
    exact key
  | j :: L, h => by
    have IH := addUnit_mergeListIso_left L
      (congrArg (tensorList _) (flatMap_addUnitBlocks_mergeBlocks L))
    induction j using Fin.cases with
    | zero =>
      have key {R₁ R₂ R₃ R₄ : A} {g : R₁ = R₄} {u : R₁ ⟶ R₂} {v : R₂ ⟶ R₃} {w : R₃ ⟶ R₄}
          (ih : u ≫ v ≫ w = eqToHom g) (h : a ⊗ R₁ = a ⊗ R₄) :
          ((λ_ (a ⊗ R₁)).inv ≫ 𝟙_ A ◁ (a ◁ u)) ≫
              ((α_ (𝟙_ A) a R₂).inv ≫ (𝟙_ A ⊗ a) ◁ v) ≫ ((λ_ a).hom ⊗ₘ w) = eqToHom h := by
        subst g
        rw [eqToHom_refl] at ih ⊢
        calc _ = 𝟙 _ ⊗≫ a ◁ (u ≫ v ≫ w) ⊗≫ 𝟙 _ := by rw [tensorHom_def]; monoidal
          _ = _ := by rw [ih]; monoidal
      exact (congrArg₂ (fun x y => x ≫ y ≫ _)
        ((addUnitListIso_zero_cons _ _).trans (congrArg (fun x => _ ≫ _ ◁ x)
          (addUnitListIso_succ_cons 0 _ _)))
        (mergeListIso_zero_cons _ _)).trans (key IH h)
    | succ i =>
      have key {x R₁ R₂ R₃ R₄ : A} {g : R₁ = R₄} {u : R₁ ⟶ R₂} {v : R₂ ⟶ R₃} {w : R₃ ⟶ R₄}
          (ih : u ≫ v ≫ w = eqToHom g) (h : x ⊗ R₁ = x ⊗ R₄) :
          x ◁ u ≫ x ◁ v ≫ (𝟙 x ⊗ₘ w) = eqToHom h := by
        subst g
        rw [eqToHom_refl] at ih ⊢
        rw [id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp, ih, whiskerLeft_id]
      exact (congrArg₂ (fun x y => x ≫ y ≫ _) (addUnitListIso_succ_cons i.succ _ _)
        (mergeListIso_succ_cons i _ _)).trans (key IH h)

/-- An empty right half gives the right unitor. -/
theorem addUnit_mergeListIso_right : ∀ (L : List (Fin (r + 1)))
    (h : tensorList (Fin.cons a T)
        (((L.flatMap (mergeBlocks r)).map (swapFirst r)).flatMap (addUnitBlocks (r + 1))) =
      tensorList (Fin.cons a T) L)
    (h' : tensorList (Fin.cons (𝟙_ A) (Fin.cons a T))
        ((L.flatMap (mergeBlocks r)).map (swapFirst r)) =
      tensorList (Fin.cons a (Fin.cons (𝟙_ A) T)) (L.flatMap (mergeBlocks r))),
    (addUnitListIso A ((L.flatMap (mergeBlocks r)).map (swapFirst r))).hom.app (Fin.cons a T) ≫
        eqToHom h' ≫
        (mergeListIso A L).hom.app (Fin.cons a (Fin.cons (𝟙_ A) T)) ≫
        tensorListMap (fun i => (consIso (ρ_ a) T).hom i) L = eqToHom h
  | [], h, h' => by
    have key {x : A} : (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x ≫ (𝟙 x ≫ 𝟙 x) ≫ 𝟙 x = 𝟙 x := by simp
    exact key
  | j :: L, h, h' => by
    have IH := addUnit_mergeListIso_right L
      (congrArg (tensorList _) (flatMap_addUnitBlocks_swapFirst L))
      (tensorList_map_eq (swapFirst r) (cons_unit_swapFirst_apply a T) _)
    induction j using Fin.cases with
    | zero =>
      have key {R₁ R₂ R₂' R₃ R₄ : A} {g : R₁ = R₄} {g' : R₂ = R₂'} {u : R₁ ⟶ R₂} {v : R₂' ⟶ R₃}
          {w : R₃ ⟶ R₄} (ih : u ≫ eqToHom g' ≫ v ≫ w = eqToHom g) (h : a ⊗ R₁ = a ⊗ R₄)
          (h' : a ⊗ 𝟙_ A ⊗ R₂ = a ⊗ 𝟙_ A ⊗ R₂') :
          a ◁ ((λ_ R₁).inv ≫ 𝟙_ A ◁ u) ≫ eqToHom h' ≫
              ((α_ a (𝟙_ A) R₂').inv ≫ (a ⊗ 𝟙_ A) ◁ v) ≫ ((ρ_ a).hom ⊗ₘ w) = eqToHom h := by
        subst g g'
        simp only [eqToHom_refl, Category.id_comp] at ih ⊢
        calc _ = 𝟙 _ ⊗≫ a ◁ (u ≫ v ≫ w) ⊗≫ 𝟙 _ := by rw [tensorHom_def]; monoidal
          _ = _ := by rw [ih]; monoidal
      exact (congrArg₂ (fun x y => x ≫ eqToHom h' ≫ y ≫ _)
        ((addUnitListIso_succ_cons 0 _ _).trans (congrArg (fun x => _ ◁ x)
          (addUnitListIso_zero_cons _ _)))
        (mergeListIso_zero_cons _ _)).trans (key IH h h')
    | succ i =>
      have key {x R₁ R₂ R₂' R₃ R₄ : A} {g : R₁ = R₄} {g' : R₂ = R₂'} {u : R₁ ⟶ R₂} {v : R₂' ⟶ R₃}
          {w : R₃ ⟶ R₄} (ih : u ≫ eqToHom g' ≫ v ≫ w = eqToHom g) (h : x ⊗ R₁ = x ⊗ R₄)
          (h' : x ⊗ R₂ = x ⊗ R₂') :
          x ◁ u ≫ eqToHom h' ≫ x ◁ v ≫ (𝟙 x ⊗ₘ w) = eqToHom h := by
        subst g g'
        simp only [eqToHom_refl, Category.id_comp] at ih ⊢
        rw [id_tensorHom, ← whiskerLeft_comp, ← whiskerLeft_comp, ih, whiskerLeft_id]
      exact (congrArg₂ (fun x y => x ≫ eqToHom h' ≫ y ≫ _) (addUnitListIso_succ_cons i.succ _ _)
        (mergeListIso_succ_cons i _ _)).trans (key IH h h')

end Canon.DiscTuple

end
