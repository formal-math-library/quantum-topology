import Canon.Other.Proofs.Lemmas.Category.Pattern.Algebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Crossing products of copies of an algebra

Let crossings `c i j` of an algebra `F` with itself, `i < j`, be compatible with the product and the
unit of `F` in both factors and satisfy the braid relation for each three indices. Putting a further
factor in increasing order makes the power `F^⊗n` a module over each of its copies, and these
actions make the power an algebra in which the copies are exchanged by the crossings and whose
increasing product is the identity.

## Main statements

* `Canon.CrossingProduct.exists_algebra`: the crossing product exists.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map of the square of an algebra passes products and units from one factor to the other. -/
structure IsMonCrossing (F : Mon C) (c : F.X ⊗ F.X ⟶ F.X ⊗ F.X) : Prop where
  /-- The unit passes from the left. -/
  one_left : η[F.X] ▷ F.X ≫ c = (λ_ F.X).hom ≫ (ρ_ F.X).inv ≫ F.X ◁ η[F.X]
  /-- The unit passes from the right. -/
  one_right : F.X ◁ η[F.X] ≫ c = (ρ_ F.X).hom ≫ (λ_ F.X).inv ≫ η[F.X] ▷ F.X
  /-- A product passes from the left as its factors do one after the other. -/
  mul_left : μ[F.X] ▷ F.X ≫ c = (α_ _ _ _).hom ≫ F.X ◁ c ≫ (α_ _ _ _).inv ≫ c ▷ F.X ≫
    (α_ _ _ _).hom ≫ F.X ◁ μ[F.X]
  /-- A product passes from the right as its factors do one after the other. -/
  mul_right : F.X ◁ μ[F.X] ≫ c = (α_ _ _ _).inv ≫ c ▷ F.X ≫ (α_ _ _ _).hom ≫ F.X ◁ c ≫
    (α_ _ _ _).inv ≫ μ[F.X] ▷ F.X

namespace CrossingProduct

variable {F : Mon C}

/-- A family of crossings, `c i j` used for `i < j`, each compatible with the algebra and every
three of them satisfying the braid relation. -/
structure IsCrossingFamily (F : Mon C) {n : ℕ}
    (c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)) : Prop where
  /-- Each crossing is compatible with the algebra. -/
  isMonCrossing : ∀ i j, i < j → IsMonCrossing F (c i j)
  /-- The braid relation. -/
  braid : ∀ i j l, i < j → j < l →
    c j l ▷ F.X ≫ (α_ _ _ _).hom ≫ F.X ◁ c i l ≫ (α_ _ _ _).inv ≫ c i j ▷ F.X ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ F.X ◁ c i j ≫ (α_ _ _ _).inv ≫ c i l ▷ F.X ≫ (α_ _ _ _).hom ≫
        F.X ◁ c j l

theorem IsCrossingFamily.succ {n : ℕ}
    {c : Fin (n + 1) → Fin (n + 1) → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)} (hc : IsCrossingFamily F c) :
    IsCrossingFamily F fun i j => c i.succ j.succ where
  isMonCrossing _ _ h := hc.isMonCrossing _ _ (Fin.succ_lt_succ_iff.2 h)
  braid _ _ _ h h' := hc.braid _ _ _ (Fin.succ_lt_succ_iff.2 h) (Fin.succ_lt_succ_iff.2 h')

variable (F) in
/-- The power of the unit. -/
def unitPow : ∀ n : ℕ, 𝟙_ C ⟶ tensorPow F.X n
  | 0 => 𝟙 _
  | n + 1 => (λ_ _).inv ≫ (η[F.X] ⊗ₘ unitPow n)

/-- A further factor, of index `i`, is put in increasing order. -/
def insertMap : ∀ {n : ℕ}, (Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)) → Fin n →
    (F.X ⊗ tensorPow F.X n ⟶ tensorPow F.X n)
  | 0, _, i => i.elim0
  | n + 1, c, i =>
    Fin.cases ((α_ F.X F.X (tensorPow F.X n)).inv ≫ μ[F.X] ▷ tensorPow F.X n)
      (fun j => (α_ F.X F.X (tensorPow F.X n)).inv ≫ c 0 j.succ ▷ tensorPow F.X n ≫
        (α_ F.X F.X (tensorPow F.X n)).hom ≫
          F.X ◁ insertMap (fun a b => c a.succ b.succ) j) i

/-- Actions of the copies compose to an action of the power. -/
def powAct {M : C} : ∀ {m : ℕ}, (Fin m → (F.X ⊗ M ⟶ M)) → (tensorPow F.X m ⊗ M ⟶ M)
  | 0, _ => (λ_ M).hom
  | m + 1, r => (α_ F.X (tensorPow F.X m) M).hom ≫ F.X ◁ powAct (fun i => r i.succ) ≫ r 0

/-- Actions of the copies of `F`, exchanged by the crossings. -/
structure IsMultiAction {n : ℕ} (c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)) {M : C}
    (r : Fin n → (F.X ⊗ M ⟶ M)) : Prop where
  /-- The unit acts trivially. -/
  one : ∀ i, η[F.X] ▷ M ≫ r i = (λ_ M).hom
  /-- A product acts as its factors do. -/
  mul : ∀ i, μ[F.X] ▷ M ≫ r i = (α_ _ _ _).hom ≫ F.X ◁ r i ≫ r i
  /-- Two actions are exchanged by their crossing. -/
  exchange : ∀ i j, i < j → F.X ◁ r i ≫ r j =
    (α_ _ _ _).inv ≫ c i j ▷ M ≫ (α_ _ _ _).hom ≫ F.X ◁ r j ≫ r i

theorem IsMultiAction.succ {n : ℕ} {c : Fin (n + 1) → Fin (n + 1) → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)}
    {M : C} {r : Fin (n + 1) → (F.X ⊗ M ⟶ M)} (h : IsMultiAction c r) :
    IsMultiAction (fun a b => c a.succ b.succ) fun i => r i.succ where
  one _ := h.one _
  mul _ := h.mul _
  exchange _ _ hij := h.exchange _ _ (Fin.succ_lt_succ_iff.2 hij)

/-- A map of objects with actions commutes with the actions of the power. -/
theorem powAct_naturality {M N : C} (g : M ⟶ N) : ∀ {m : ℕ} (r : Fin m → (F.X ⊗ M ⟶ M))
    (s : Fin m → (F.X ⊗ N ⟶ N)), (∀ i, r i ≫ g = F.X ◁ g ≫ s i) →
      powAct r ≫ g = tensorPow F.X m ◁ g ≫ powAct s
  | 0, _, _, _ => (leftUnitor_naturality g).symm
  | m + 1, r, s, h => by
    simp only [powAct, tensorPow_succ, Category.assoc]
    rw [h 0, ← whiskerLeft_comp_assoc, powAct_naturality g _ _ fun i => h i.succ,
      whiskerLeft_comp_assoc, associator_naturality_right_assoc]

/-- The action of the power on a product with a further factor. -/
theorem powAct_whiskerRight {M Z : C} : ∀ {m : ℕ} (r : Fin m → (F.X ⊗ M ⟶ M)),
    powAct (fun i => (α_ F.X M Z).inv ≫ r i ▷ Z) = (α_ _ _ _).inv ≫ powAct r ▷ Z
  | 0, _ => by simp only [powAct, tensorPow_zero]; monoidal
  | m + 1, r => by
    simp only [powAct, tensorPow_succ]
    rw [powAct_whiskerRight fun i => r i.succ]
    monoidal

/-- The unit of the power acts trivially. -/
theorem unitPow_powAct {M : C} : ∀ {n : ℕ} (r : Fin n → (F.X ⊗ M ⟶ M)),
    (∀ i, η[F.X] ▷ M ≫ r i = (λ_ M).hom) → unitPow F n ▷ M ≫ powAct r = (λ_ M).hom
  | 0, _, _ => by simp [unitPow, powAct]
  | n + 1, r, h => by
    simp only [unitPow, powAct, tensorPow_succ, comp_whiskerRight, Category.assoc]
    calc
      _ = (λ_ (𝟙_ C)).inv ▷ M ≫ (α_ _ _ _).hom ≫
            (η[F.X] ▷ (𝟙_ C ⊗ M) ≫ F.X ◁ (unitPow F n ▷ M ≫ powAct fun i => r i.succ)) ≫
              r 0 := by
        simp only [tensorHom_def]; monoidal
      _ = _ := by
        rw [unitPow_powAct _ fun i => h i.succ, ← whisker_exchange, Category.assoc, h 0]
        monoidal

/-- Acting by a factor put in increasing order is acting by the factor. -/
theorem insertMap_powAct {M : C} : ∀ {n : ℕ} {c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)}
    {r : Fin n → (F.X ⊗ M ⟶ M)}, IsMultiAction c r → ∀ i : Fin n,
      insertMap c i ▷ M ≫ powAct r = (α_ _ _ _).hom ≫ F.X ◁ powAct r ≫ r i
  | 0, _, _, _, i => i.elim0
  | n + 1, c, r, h, i => by
    induction i using Fin.cases with
    | zero =>
      simp only [insertMap, Fin.cases_zero, powAct, tensorPow_succ]
      calc
        _ = 𝟙 _ ⊗≫ (μ[F.X] ▷ (tensorPow F.X n ⊗ M) ≫ F.X ◁ powAct fun i => r i.succ) ≫ r 0 := by
          monoidal
        _ = _ := by
          rw [← whisker_exchange, Category.assoc, h.mul 0]
          monoidal
    | succ j =>
      have ih := insertMap_powAct h.succ j
      simp only [insertMap, Fin.cases_succ, powAct, tensorPow_succ]
      calc
        _ = 𝟙 _ ⊗≫ c 0 j.succ ▷ (tensorPow F.X n ⊗ M) ⊗≫
              F.X ◁ (insertMap (fun a b => c a.succ b.succ) j ▷ M ≫
                powAct fun i => r i.succ) ≫ r 0 := by
          monoidal
        _ = 𝟙 _ ⊗≫ (c 0 j.succ ▷ (tensorPow F.X n ⊗ M) ≫
              (F.X ⊗ F.X) ◁ powAct fun i => r i.succ) ⊗≫ F.X ◁ r j.succ ≫ r 0 := by
          rw [ih]; monoidal
        _ = 𝟙 _ ⊗≫ (F.X ⊗ F.X) ◁ (powAct fun i => r i.succ) ⊗≫
              ((α_ _ _ _).inv ≫ c 0 j.succ ▷ M ≫ (α_ _ _ _).hom ≫ F.X ◁ r j.succ ≫ r 0) := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by
          rw [← h.exchange 0 j.succ (Fin.succ_pos j)]; monoidal

/-- Putting factors in increasing order makes the power a module over each copy. -/
theorem isMultiAction_insertMap : ∀ {n : ℕ} {c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)},
    IsCrossingFamily F c → IsMultiAction c (insertMap c)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, c, hc => by
    have ih := isMultiAction_insertMap hc.succ
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        simp only [insertMap, Fin.cases_zero, tensorPow_succ]
        calc
          _ = 𝟙 _ ⊗≫ (η[F.X] ▷ F.X ≫ μ[F.X]) ▷ tensorPow F.X n := by monoidal
          _ = _ := by rw [MonObj.one_mul]; monoidal
      | succ j =>
        simp only [insertMap, Fin.cases_succ, tensorPow_succ]
        calc
          _ = 𝟙 _ ⊗≫ (η[F.X] ▷ F.X ≫ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                F.X ◁ insertMap (fun a b => c a.succ b.succ) j := by monoidal
          _ = 𝟙 _ ⊗≫ F.X ◁ (η[F.X] ▷ tensorPow F.X n ≫
                insertMap (fun a b => c a.succ b.succ) j) := by
            rw [(hc.isMonCrossing 0 j.succ (Fin.succ_pos j)).one_left]; monoidal
          _ = _ := by rw [ih.one]; monoidal
    · induction i using Fin.cases with
      | zero =>
        simp only [insertMap, Fin.cases_zero, tensorPow_succ]
        calc
          _ = 𝟙 _ ⊗≫ (μ[F.X] ▷ F.X ≫ μ[F.X]) ▷ tensorPow F.X n := by monoidal
          _ = _ := by rw [MonObj.mul_assoc]; monoidal
      | succ j =>
        simp only [insertMap, Fin.cases_succ, tensorPow_succ]
        calc
          _ = 𝟙 _ ⊗≫ (μ[F.X] ▷ F.X ≫ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                F.X ◁ insertMap (fun a b => c a.succ b.succ) j := by monoidal
          _ = 𝟙 _ ⊗≫ (F.X ◁ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                c 0 j.succ ▷ (F.X ⊗ tensorPow F.X n) ⊗≫
                  F.X ◁ (μ[F.X] ▷ tensorPow F.X n ≫
                    insertMap (fun a b => c a.succ b.succ) j) := by
            rw [(hc.isMonCrossing 0 j.succ (Fin.succ_pos j)).mul_left]; monoidal
          _ = 𝟙 _ ⊗≫ (F.X ◁ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                (c 0 j.succ ▷ (F.X ⊗ tensorPow F.X n) ≫
                  (F.X ⊗ F.X) ◁ insertMap (fun a b => c a.succ b.succ) j) ⊗≫
                F.X ◁ insertMap (fun a b => c a.succ b.succ) j := by
            rw [ih.mul]; monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j =>
          simp only [insertMap, Fin.cases_succ, Fin.cases_zero, tensorPow_succ]
          calc
            _ = 𝟙 _ ⊗≫ (F.X ◁ μ[F.X] ≫ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                  F.X ◁ insertMap (fun a b => c a.succ b.succ) j := by monoidal
            _ = 𝟙 _ ⊗≫ c 0 j.succ ▷ F.X ▷ tensorPow F.X n ⊗≫
                  F.X ◁ c 0 j.succ ▷ tensorPow F.X n ⊗≫
                    (μ[F.X] ▷ (F.X ⊗ tensorPow F.X n) ≫
                      F.X ◁ insertMap (fun a b => c a.succ b.succ) j) := by
              rw [(hc.isMonCrossing 0 j.succ hij).mul_right]; monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          simp only [insertMap, Fin.cases_succ, tensorPow_succ]
          calc
            _ = 𝟙 _ ⊗≫ (F.X ◁ c 0 i.succ) ▷ tensorPow F.X n ⊗≫
                  ((F.X ⊗ F.X) ◁ insertMap (fun a b => c a.succ b.succ) i ≫
                    c 0 j.succ ▷ tensorPow F.X n) ⊗≫
                  F.X ◁ insertMap (fun a b => c a.succ b.succ) j := by monoidal
            _ = 𝟙 _ ⊗≫ (F.X ◁ c 0 i.succ) ▷ tensorPow F.X n ⊗≫
                  c 0 j.succ ▷ (F.X ⊗ tensorPow F.X n) ⊗≫
                  F.X ◁ (F.X ◁ insertMap (fun a b => c a.succ b.succ) i ≫
                    insertMap (fun a b => c a.succ b.succ) j) := by
              rw [whisker_exchange]; monoidal
            _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ F.X ◁ c 0 i.succ ≫ (α_ _ _ _).inv ≫
                  c 0 j.succ ▷ F.X ≫ (α_ _ _ _).hom ≫ F.X ◁ c i.succ j.succ) ▷
                    tensorPow F.X n ⊗≫
                  F.X ◁ (F.X ◁ insertMap (fun a b => c a.succ b.succ) j ≫
                    insertMap (fun a b => c a.succ b.succ) i) := by
              rw [ih.exchange i j (Fin.succ_lt_succ_iff.1 hij)]; monoidal
            _ = 𝟙 _ ⊗≫ (c i.succ j.succ ▷ F.X) ▷ tensorPow F.X n ⊗≫
                  (F.X ◁ c 0 j.succ) ▷ tensorPow F.X n ⊗≫
                  (c 0 i.succ ▷ (F.X ⊗ tensorPow F.X n) ≫
                    (F.X ⊗ F.X) ◁ insertMap (fun a b => c a.succ b.succ) j) ⊗≫
                  F.X ◁ insertMap (fun a b => c a.succ b.succ) i := by
              rw [← hc.braid 0 i.succ j.succ (Fin.succ_pos i) hij]; monoidal
            _ = _ := by rw [← whisker_exchange]; monoidal

/-- Acting on the unit of the power gives back the power. -/
theorem powAct_insertMap_unitPow : ∀ {n : ℕ} {c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)},
    IsCrossingFamily F c →
      (ρ_ (tensorPow F.X n)).inv ≫ tensorPow F.X n ◁ unitPow F n ≫ powAct (insertMap c) = 𝟙 _
  | 0, _, _ => by simp [unitPow, powAct, unitors_equal]
  | n + 1, c, hc => by
    have ih := powAct_insertMap_unitPow hc.succ
    have hg := powAct_naturality ((λ_ (tensorPow F.X n)).inv ≫ η[F.X] ▷ tensorPow F.X n)
      (insertMap fun a b => c a.succ b.succ) (fun i => insertMap c i.succ) fun i => by
        simp only [insertMap, Fin.cases_succ, tensorPow_succ]
        symm
        calc
          _ = 𝟙 _ ⊗≫ (F.X ◁ η[F.X] ≫ c 0 i.succ) ▷ tensorPow F.X n ⊗≫
                F.X ◁ insertMap (fun a b => c a.succ b.succ) i := by monoidal
          _ = 𝟙 _ ⊗≫ (η[F.X] ▷ (F.X ⊗ tensorPow F.X n) ≫
                F.X ◁ insertMap (fun a b => c a.succ b.succ) i) := by
            rw [(hc.isMonCrossing 0 i.succ (Fin.succ_pos i)).one_right]; monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
    simp only [unitPow, powAct, tensorPow_succ, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ F.X ◁ (tensorPow F.X n ◁ (η[F.X] ▷ 𝟙_ C ≫ F.X ◁ unitPow F n) ≫
            powAct fun i => insertMap c i.succ) ≫ insertMap c 0 := by monoidal
      _ = 𝟙 _ ⊗≫ F.X ◁ (tensorPow F.X n ◁ unitPow F n ⊗≫ (tensorPow F.X n ◁
            ((λ_ (tensorPow F.X n)).inv ≫ η[F.X] ▷ tensorPow F.X n) ≫
              powAct fun i => insertMap c i.succ)) ≫ insertMap c 0 := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ F.X ◁ ((ρ_ (tensorPow F.X n)).inv ≫ tensorPow F.X n ◁ unitPow F n ≫
            powAct (insertMap fun a b => c a.succ b.succ)) ⊗≫
            F.X ◁ η[F.X] ▷ tensorPow F.X n ≫ insertMap c 0 := by
        rw [← hg]; monoidal
      _ = _ := by
        simp only [ih, insertMap, Fin.cases_zero]
        calc
          _ = 𝟙 _ ⊗≫ (F.X ◁ η[F.X] ≫ μ[F.X]) ▷ tensorPow F.X n := by monoidal
          _ = _ := by rw [MonObj.mul_one]; monoidal

/-- An algebra on the power of `F` with copies exchanged by a family of crossings and the identity
as increasing product. -/
theorem exists_algebra {n : ℕ} {c : Fin n → Fin n → (F.X ⊗ F.X ⟶ F.X ⊗ F.X)}
    (hc : IsCrossingFamily F c) :
    ∃ (a : Mon C) (e : Fin n → (F ⟶ a)), IsIso (orderedProd a fun i => (e i).hom) ∧
      ∀ i j, i < j → ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] =
        c i j ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X] := by
  let T := tensorPow F.X n
  let r := insertMap c
  have hr : IsMultiAction c r := isMultiAction_insertMap hc
  let _ : MonObj T :=
    { one := unitPow F n
      mul := powAct r
      one_mul := unitPow_powAct r hr.one
      mul_one := by
        rw [← cancel_epi (ρ_ T).inv, powAct_insertMap_unitPow hc, Iso.inv_hom_id]
      mul_assoc := by
        have h := powAct_naturality (powAct r) (fun i => (α_ F.X T T).inv ≫ r i ▷ T) r
          fun i => by rw [Category.assoc, insertMap_powAct hr i, Iso.inv_hom_id_assoc]
        rw [powAct_whiskerRight] at h
        rw [← h]; simp }
  let J : Fin n → (F.X ⟶ T) := fun i => (ρ_ F.X).inv ≫ F.X ◁ unitPow F n ≫ r i
  have hJ (i : Fin n) : J i ▷ T ≫ μ[T] = r i := by
    show J i ▷ T ≫ powAct r = r i
    simp only [J, comp_whiskerRight, Category.assoc]
    rw [insertMap_powAct hr i]
    calc
      _ = 𝟙 _ ⊗≫ F.X ◁ (unitPow F n ▷ T ≫ powAct r) ≫ r i := by monoidal
      _ = _ := by rw [unitPow_powAct r hr.one]; monoidal
  have hmul {P : C} (i : Fin n) (q : P ⟶ T) : (J i ⊗ₘ q) ≫ μ[T] = F.X ◁ q ≫ r i := by
    rw [tensorHom_def', Category.assoc, hJ]
  have hhom (i : Fin n) : IsMonHom (J i) :=
    { one_hom := by
        show η[F.X] ≫ (ρ_ F.X).inv ≫ F.X ◁ unitPow F n ≫ r i = unitPow F n
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hr.one,
          leftUnitor_naturality, unitors_inv_equal.symm, Iso.inv_hom_id_assoc]
      mul_hom := by
        rw [hmul]
        show μ[F.X] ≫ (ρ_ F.X).inv ≫ F.X ◁ unitPow F n ≫ r i =
          F.X ◁ ((ρ_ F.X).inv ≫ F.X ◁ unitPow F n ≫ r i) ≫ r i
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hr.mul]
        monoidal }
  refine ⟨⟨T⟩, fun i => Mon.Hom.mk (J i), ?_, fun i j hij => ?_⟩
  · have h : ∀ {m : ℕ} (s : Fin m → Fin n), orderedProd (⟨T⟩ : Mon C) (fun i => J (s i)) =
        (ρ_ (tensorPow F.X m)).inv ≫ tensorPow F.X m ◁ unitPow F n ≫
          powAct fun i => r (s i) := by
      intro m
      induction m with
      | zero =>
        intro s
        show unitPow F n = _
        simp [powAct, unitors_inv_equal.symm]
      | succ m ih =>
        intro s
        dsimp only [tensorPow_succ, OrderedProduct.orderedProd_succ]
        rw [hmul, ih fun i => s i.succ]
        simp only [powAct, tensorPow_succ]
        monoidal
    show IsIso (orderedProd (⟨T⟩ : Mon C) fun i => J (id i))
    rw [h id]
    show IsIso ((ρ_ T).inv ≫ T ◁ unitPow F n ≫ powAct (insertMap c))
    rw [powAct_insertMap_unitPow hc]
    infer_instance
  · show (J j ⊗ₘ J i) ≫ μ[T] = c i j ≫ (J i ⊗ₘ J j) ≫ μ[T]
    rw [hmul, hmul]
    simp only [J, whiskerLeft_comp, Category.assoc]
    rw [hr.exchange i j hij]
    calc
      _ = 𝟙 _ ⊗≫ ((F.X ⊗ F.X) ◁ unitPow F n ≫ c i j ▷ T) ⊗≫ F.X ◁ r j ≫ r i := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

end CrossingProduct

end Canon

end
