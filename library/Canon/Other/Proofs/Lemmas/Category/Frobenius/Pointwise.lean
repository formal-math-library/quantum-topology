import Canon.Other.Proofs.Lemmas.Category.Frobenius.ComulMap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Function.Basic

/-!
# Endomorphisms and states on the factors of a power

Endomorphisms of the object act factor by factor on its powers, and a family of states gives a
state of a power. Both pass the maps of indices of a commutative Frobenius object.

## Main definitions

* `FrobeniusWord.mapHead`, `FrobeniusWord.pointwise`: endomorphisms on factors.
* `FrobeniusWord.consState`, `FrobeniusWord.stateProd`: states on factors.
* `FrobeniusWord.mulBy`: the multiplication by a state.

## Main results

* `FrobeniusWord.pointwise_split`, `FrobeniusWord.pointwise_comulMap`,
  `FrobeniusWord.stateProd_comulMap`, `FrobeniusWord.comul_whiskerLeft_mul`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable (A : C)

/-- An endomorphism on the first factor. -/
def mapHead (t : A ⟶ A) (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A (n + 1) :=
  t ▷ tensorPow A n

/-- An endomorphism on each factor. -/
def pointwise : ∀ {n : ℕ}, (Fin n → (A ⟶ A)) → (tensorPow A n ⟶ tensorPow A n)
  | 0, _ => 𝟙 _
  | n + 1, u => mapHead A (u 0) n ≫ lift A (pointwise (u ∘ Fin.succ))

/-- A new first factor in a given state. -/
def consState (x : 𝟙_ C ⟶ A) (n : ℕ) : tensorPow A n ⟶ tensorPow A (n + 1) :=
  (λ_ (tensorPow A n)).inv ≫ x ▷ tensorPow A n

/-- Every factor in its state. -/
def stateProd : ∀ {n : ℕ}, (Fin n → (𝟙_ C ⟶ A)) → (tensorPow A 0 ⟶ tensorPow A n)
  | 0, _ => 𝟙 _
  | n + 1, x => stateProd (x ∘ Fin.succ) ≫ consState A (x 0) n

end Def

variable {A : C} {a b : ℕ}

/-- The multiplication by a state. -/
def mulBy [MonObj A] (x : 𝟙_ C ⟶ A) : A ⟶ A :=
  (λ_ A).inv ≫ x ▷ A ≫ μ[A]

theorem pointwise_succ {n : ℕ} (u : Fin (n + 1) → (A ⟶ A)) :
    pointwise A u = mapHead A (u 0) n ≫ lift A (pointwise A (u ∘ Fin.succ)) := rfl

theorem stateProd_succ {n : ℕ} (x : Fin (n + 1) → (𝟙_ C ⟶ A)) :
    stateProd A x = stateProd A (x ∘ Fin.succ) ≫ consState A (x 0) n := rfl

@[simp]
theorem mapHead_id (n : ℕ) : mapHead A (𝟙 A) n = 𝟙 _ :=
  id_whiskerRight _ _

@[reassoc]
theorem mapHead_comp (s t : A ⟶ A) (n : ℕ) :
    mapHead A (s ≫ t) n = mapHead A s n ≫ mapHead A t n :=
  comp_whiskerRight _ _ _

@[reassoc]
theorem lift_mapHead (t : A ⟶ A) (f : tensorPow A a ⟶ tensorPow A b) :
    lift A f ≫ mapHead A t b = mapHead A t a ≫ lift A f :=
  whisker_exchange _ _

theorem pointwise_one : ∀ {n : ℕ}, pointwise A (fun _ : Fin n ↦ 𝟙 A) = 𝟙 _
  | 0 => rfl
  | n + 1 => by
    rw [pointwise_succ, show (fun _ : Fin (n + 1) ↦ 𝟙 A) ∘ Fin.succ = fun _ ↦ 𝟙 A from rfl,
      pointwise_one, mapHead_id, lift_id, Category.comp_id]

@[reassoc]
theorem pointwise_comp : ∀ {n : ℕ} (u v : Fin n → (A ⟶ A)),
    pointwise A u ≫ pointwise A v = pointwise A (fun i ↦ u i ≫ v i)
  | 0, _, _ => Category.comp_id _
  | n + 1, u, v => by
    simp only [pointwise_succ, mapHead_comp, Category.assoc]
    rw [lift_mapHead_assoc, ← lift_comp, pointwise_comp]
    rfl

/-- An endomorphism at the first factor alone. -/
theorem pointwise_update_zero (t : A ⟶ A) (n : ℕ) :
    pointwise A (Function.update (fun _ : Fin (n + 1) ↦ 𝟙 A) 0 t) = mapHead A t n := by
  rw [pointwise_succ, Function.update_self, show Function.update (fun _ : Fin (n + 1) ↦ 𝟙 A) 0 t ∘
    Fin.succ = fun _ ↦ 𝟙 A from funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _,
    pointwise_one, lift_id, Category.comp_id]

/-- A state passes any morphism. -/
@[reassoc]
theorem consState_lift (x : 𝟙_ C ⟶ A) (f : tensorPow A a ⟶ tensorPow A b) :
    consState A x a ≫ lift A f = f ≫ consState A x b := by
  have h {P Q : C} (f : P ⟶ Q) : ((λ_ P).inv ≫ x ▷ P) ≫ A ◁ f = f ≫ (λ_ Q).inv ≫ x ▷ Q := by
    simp [← whisker_exchange]
  exact h f

@[reassoc]
theorem consState_mapHead (x : 𝟙_ C ⟶ A) (t : A ⟶ A) (n : ℕ) :
    consState A x n ≫ mapHead A t n = consState A (x ≫ t) n := by
  have h (P : C) : ((λ_ P).inv ≫ x ▷ P) ≫ t ▷ P = (λ_ P).inv ≫ (x ≫ t) ▷ P := by
    simp
  exact h _

/-- Endomorphisms act on the states. -/
theorem stateProd_pointwise : ∀ {n : ℕ} (x : Fin n → (𝟙_ C ⟶ A)) (u : Fin n → (A ⟶ A)),
    stateProd A x ≫ pointwise A u = stateProd A (fun i ↦ x i ≫ u i)
  | 0, _, _ => Category.comp_id _
  | n + 1, x, u => by
    rw [stateProd_succ, pointwise_succ, Category.assoc, consState_mapHead_assoc, consState_lift,
      ← Category.assoc, stateProd_pointwise]
    rfl

section Monoid

variable [MonObj A]

theorem one_mulBy (x : 𝟙_ C ⟶ A) : η[A] ≫ mulBy x = x := by
  rw [mulBy, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

theorem mulBy_hom (x : 𝟙_ C ⟶ A) (t : A ⟶ A) [IsMonHom t] :
    mulBy x ≫ t = t ≫ mulBy (x ≫ t) := by
  rw [mulBy, mulBy, Category.assoc, Category.assoc, IsMonHom.mul_hom, tensorHom_def_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]

/-- Two new factors multiply to one in the product state. -/
@[reassoc]
theorem consState_consState_mulHead (x y : 𝟙_ C ⟶ A) (n : ℕ) :
    consState A y n ≫ consState A x (n + 1) ≫ mulHead A n = consState A (y ≫ mulBy x) n := by
  have key (P : C) : ((λ_ P).inv ≫ y ▷ P) ≫
      ((λ_ (A ⊗ P)).inv ≫ x ▷ (A ⊗ P)) ≫ (α_ A A P).inv ≫ μ[A] ▷ P =
        (λ_ P).inv ≫ (y ≫ mulBy x) ▷ P := by
    simp only [mulBy]
    monoidal
  exact key _

/-- Endomorphisms passing a product of the first two factors. -/
@[reassoc]
theorem mapHead_lift_mapHead_mulHead {p q t : A ⟶ A} (h : (p ⊗ₘ q) ≫ μ = μ ≫ t) (n : ℕ) :
    mapHead A p (n + 1) ≫ lift A (mapHead A q n) ≫ mulHead A n =
      mulHead A n ≫ mapHead A t n := by
  have key (P : C) : p ▷ (A ⊗ P) ≫ A ◁ q ▷ P ≫ (α_ A A P).inv ≫ μ[A] ▷ P =
      ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ t ▷ P := by
    calc _ = (α_ A A P).inv ≫ ((p ⊗ₘ q) ≫ μ[A]) ▷ P := by rw [tensorHom_def]; monoidal
      _ = _ := by rw [h]; monoidal
  exact key _

end Monoid

section Comonoid

variable [ComonObj A]

@[reassoc]
theorem mapHead_counitHead {t : A ⟶ A} (h : t ≫ ε = ε) (n : ℕ) :
    mapHead A t n ≫ counitHead A n = counitHead A n := by
  have key (P : C) : t ▷ P ≫ ε[A] ▷ P ≫ (λ_ P).hom = ε[A] ▷ P ≫ (λ_ P).hom := by
    rw [← comp_whiskerRight_assoc, h]
  exact key _

/-- An endomorphism passing a coproduct of the first factor. -/
@[reassoc]
theorem mapHead_comulHead {t p q : A ⟶ A} (h : t ≫ Δ = Δ ≫ (p ⊗ₘ q)) (n : ℕ) :
    mapHead A t n ≫ comulHead A n =
      comulHead A n ≫ mapHead A p (n + 1) ≫ lift A (mapHead A q n) := by
  have key (P : C) : t ▷ P ≫ Δ[A] ▷ P ≫ (α_ A A P).hom =
      (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ p ▷ (A ⊗ P) ≫ A ◁ q ▷ P := by
    calc _ = (t ≫ Δ[A]) ▷ P ≫ (α_ A A P).hom := by monoidal
      _ = _ := by rw [h, tensorHom_def]; monoidal
  exact key _

variable [MonObj A]

/-- Endomorphisms between a coproduct and a product of the first factor. -/
@[reassoc]
theorem comulHead_mapHead_mulHead {p q t : A ⟶ A} (h : Δ ≫ (p ⊗ₘ q) ≫ μ = t) (n : ℕ) :
    comulHead A n ≫ mapHead A p (n + 1) ≫ lift A (mapHead A q n) ≫ mulHead A n =
      mapHead A t n := by
  have key (P : C) : (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ p ▷ (A ⊗ P) ≫ A ◁ q ▷ P ≫
      (α_ A A P).inv ≫ μ[A] ▷ P = t ▷ P := by
    calc _ = (Δ[A] ≫ (p ⊗ₘ q) ≫ μ[A]) ▷ P := by rw [tensorHom_def]; monoidal
      _ = _ := by rw [h]
  exact key _

variable [IsFrobeniusObj A]

/-- The multiplication by a state passes the coproduct on the first leg. -/
theorem mulBy_comul_left (x : 𝟙_ C ⟶ A) : mulBy x ≫ Δ = Δ ≫ (mulBy x ⊗ₘ 𝟙 A) := by
  calc _ = (λ_ A).inv ≫ x ▷ A ≫ (μ[A] ≫ Δ[A]) := by simp [mulBy]
    _ = (λ_ A).inv ≫ x ▷ A ≫ A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      rw [IsFrobeniusObj.comul_right_mul]
    _ = _ := by
      rw [← whisker_exchange_assoc, tensorHom_id, mulBy]
      monoidal

end Comonoid

section Symmetric

variable [SymmetricCategory C]

@[reassoc]
theorem mapHead_swapHead (t : A ⟶ A) (n : ℕ) :
    mapHead A t (n + 1) ≫ swapHead A n = swapHead A n ≫ lift A (mapHead A t n) := by
  have key (P : C) :
      t ▷ (A ⊗ P) ≫ tensorCrossing A A P = tensorCrossing A A P ≫ A ◁ t ▷ P := by
    simpa using tensorCrossing_naturality t (𝟙 A) (𝟙 P)
  exact key _

@[reassoc]
theorem lift_mapHead_swapHead (t : A ⟶ A) (n : ℕ) :
    lift A (mapHead A t n) ≫ swapHead A n = swapHead A n ≫ mapHead A t (n + 1) := by
  rw [← swapHead_swapHead_assoc n (lift A (mapHead A t n) ≫ swapHead A n),
    ← mapHead_swapHead_assoc, swapHead_swapHead, Category.comp_id]

/-- A new first factor exchanged with the next is a new second factor. -/
@[reassoc]
theorem consState_swapHead (x : 𝟙_ C ⟶ A) (n : ℕ) :
    consState A x (n + 1) ≫ swapHead A n = lift A (consState A x n) := by
  have h (P : C) : ((λ_ (A ⊗ P)).inv ≫ x ▷ (A ⊗ P)) ≫ tensorCrossing A A P =
      A ◁ ((λ_ P).inv ≫ x ▷ P) := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ x ▷ A ≫ (β_ A A).hom) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ x) ▷ P ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left, leftUnitor_inv_braiding_assoc]
      _ = _ := by monoidal
  exact h _

/-- An exchange of neighbours exchanges the endomorphisms. -/
theorem pointwise_swapAt : ∀ {n : ℕ} (u : Fin (n + 1) → (A ⟶ A)) (k : Fin n),
    pointwise A u ≫ swapAt A k =
      swapAt A k ≫ pointwise A (u ∘ Equiv.swap k.castSucc k.succ) := by
  intro n
  induction n with
  | zero => exact fun _ k ↦ k.elim0
  | succ n ih =>
    intro u k
    cases k using Fin.cases with
    | zero =>
      have h2 : ((u ∘ Equiv.swap (0 : Fin (n + 2)) 1) ∘ Fin.succ) ∘ Fin.succ =
          (u ∘ Fin.succ) ∘ Fin.succ := funext fun i ↦ congrArg u
        (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun e ↦ Fin.succ_ne_zero i (Fin.succ_injective _ e)))
      simp only [swapAt_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, pointwise_succ, h2,
        Function.comp_apply, Equiv.swap_apply_left, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        lift_comp, Category.assoc]
      rw [lift_lift_swapHead, lift_mapHead_swapHead_assoc, mapHead_swapHead_assoc,
        lift_mapHead_assoc]
    | succ k =>
      have hs : (u ∘ Equiv.swap k.succ.castSucc k.succ.succ) ∘ Fin.succ =
          (u ∘ Fin.succ) ∘ Equiv.swap k.castSucc k.succ := funext fun i ↦ by
        simp only [Function.comp_apply, Fin.castSucc_succ]
        rw [(Fin.succ_injective _).swap_apply]
      have h0 : Equiv.swap k.succ.castSucc k.succ.succ (0 : Fin (n + 2)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      rw [swapAt_succ, pointwise_succ u,
        pointwise_succ (u ∘ Equiv.swap k.succ.castSucc k.succ.succ), hs, Category.assoc,
        Function.comp_apply, h0, ← lift_comp, ih, lift_comp, lift_mapHead_assoc]

/-- An exchange of neighbours exchanges the states. -/
theorem stateProd_swapAt : ∀ {n : ℕ} (x : Fin (n + 1) → (𝟙_ C ⟶ A)) (k : Fin n),
    stateProd A x ≫ swapAt A k = stateProd A (x ∘ Equiv.swap k.castSucc k.succ) := by
  intro n
  induction n with
  | zero => exact fun _ k ↦ k.elim0
  | succ n ih =>
    intro x k
    cases k using Fin.cases with
    | zero =>
      have h2 : ((x ∘ Equiv.swap (0 : Fin (n + 2)) 1) ∘ Fin.succ) ∘ Fin.succ =
          (x ∘ Fin.succ) ∘ Fin.succ := funext fun i ↦ congrArg x
        (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun e ↦ Fin.succ_ne_zero i (Fin.succ_injective _ e)))
      simp only [swapAt_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, stateProd_succ, h2,
        Function.comp_apply, Equiv.swap_apply_left, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        Category.assoc]
      rw [consState_swapHead, consState_lift]
    | succ k =>
      have hs : (x ∘ Equiv.swap k.succ.castSucc k.succ.succ) ∘ Fin.succ =
          (x ∘ Fin.succ) ∘ Equiv.swap k.castSucc k.succ := funext fun i ↦ by
        simp only [Function.comp_apply, Fin.castSucc_succ]
        rw [(Fin.succ_injective _).swap_apply]
      have h0 : Equiv.swap k.succ.castSucc k.succ.succ (0 : Fin (n + 2)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      rw [swapAt_succ, stateProd_succ x,
        stateProd_succ (x ∘ Equiv.swap k.succ.castSucc k.succ.succ), hs, Category.assoc,
        Function.comp_apply, h0, consState_lift, ← Category.assoc, ih]

section Comonoid

variable [ComonObj A]

/-- An endomorphism of a factor passing the copy of that factor. -/
@[reassoc]
theorem pointwise_split {r : ℕ} (u : Fin r → (A ⟶ A)) (c : Fin r) {p q : A ⟶ A}
    (h : u c ≫ Δ = Δ ≫ (p ⊗ₘ q)) :
    pointwise A u ≫ split A c =
      split A c ≫ mapHead A p r ≫ lift A (pointwise A (Function.update u c q)) := by
  induction r with
  | zero => exact c.elim0
  | succ r ih =>
    cases c using Fin.cases with
    | zero =>
      have hs : Function.update u 0 q ∘ Fin.succ = u ∘ Fin.succ :=
        funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [split_zero, pointwise_succ, pointwise_succ, Function.update_self, hs, Category.assoc,
        lift_comulHead, mapHead_comulHead_assoc h]
      simp only [lift_comp]
    | succ k =>
      have hs : Function.update u k.succ q ∘ Fin.succ = Function.update (u ∘ Fin.succ) k q :=
        Function.update_comp_eq_of_injective _ (Fin.succ_injective r) k q
      rw [split_succ, pointwise_succ, pointwise_succ,
        Function.update_of_ne (Fin.succ_ne_zero k).symm, hs, Category.assoc, ← lift_comp_assoc,
        ih (u ∘ Fin.succ) k h]
      simp only [lift_comp, Category.assoc]
      rw [← lift_mapHead_assoc, lift_lift_swapHead, lift_mapHead_swapHead_assoc,
        mapHead_swapHead_assoc, lift_mapHead_assoc]

/-- Endomorphisms keeping the counit pass the forgetting of every factor. -/
theorem pointwise_discard : ∀ {r : ℕ} (u : Fin r → (A ⟶ A)), (∀ i, u i ≫ ε = ε) →
    pointwise A u ≫ discard A r = discard A r
  | 0, _, _ => Category.id_comp _
  | r + 1, u, h => by
    rw [pointwise_succ, discard, Category.assoc, lift_counitHead_assoc,
      pointwise_discard (u ∘ Fin.succ) fun i ↦ h i.succ, mapHead_counitHead_assoc (h 0)]

/-- Endomorphisms of the comonoid pass maps of indices. -/
@[reassoc]
theorem pointwise_comulMap {n r : ℕ} (f : Fin n → Fin r) (u : Fin r → (A ⟶ A))
    (hε : ∀ i, u i ≫ ε = ε) (hΔ : ∀ i, u i ≫ Δ = Δ ≫ (u i ⊗ₘ u i)) :
    pointwise A u ≫ comulMap A f = comulMap A f ≫ pointwise A (u ∘ f) := by
  induction n with
  | zero => exact (pointwise_discard u hε).trans (Category.comp_id _).symm
  | succ n ih =>
    rw [comulMap_succ, pointwise_succ, Category.assoc, pointwise_split_assoc u (f 0) (hΔ _),
      Function.update_eq_self, ← lift_comp, ih, lift_comp, lift_mapHead_assoc]
    rfl

variable [MonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

omit [ComonObj A] [IsFrobeniusObj A] in
theorem rightUnitor_inv_mul (x : 𝟙_ C ⟶ A) : (ρ_ A).inv ≫ A ◁ x ≫ μ = mulBy x := by
  rw [mulBy, ← leftUnitor_inv_braiding_assoc, ← BraidedCategory.braiding_naturality_left_assoc,
    IsCommMonObj.mul_comm]

/-- A coproduct, an endomorphism of the second leg and a product is a multiplication by a state. -/
theorem comul_whiskerLeft_mul (t : A ⟶ A) :
    Δ ≫ A ◁ t ≫ μ = mulBy (η[A] ≫ Δ ≫ A ◁ t ≫ μ) := by
  rw [← rightUnitor_inv_mul]
  calc _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ (μ[A] ≫ Δ) ≫ A ◁ t ≫ μ := by simp
    _ = (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ Δ[A] ≫ A ◁ A ◁ t ≫ A ◁ μ[A] ≫ μ[A] := by
      rw [← IsFrobeniusObj.comul_right_mul]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, MonObj.mul_assoc]
      monoidal
    _ = _ := by monoidal

/-- The multiplication by a state passes the coproduct on the second leg. -/
theorem mulBy_comul_right (x : 𝟙_ C ⟶ A) : mulBy x ≫ Δ = Δ ≫ (𝟙 A ⊗ₘ mulBy x) := by
  have := IsFrobeniusObj.isCommComonObj A
  conv_lhs => rw [← IsCommComonObj.comul_comm A]
  rw [reassoc_of% (mulBy_comul_left x), BraidedCategory.braiding_naturality,
    IsCommComonObj.comul_comm_assoc]

/-- The multiplication by a state can be moved to any preimage of its factor. -/
theorem mulBy_comulMap {n r : ℕ} (f : Fin n → Fin r) (x : 𝟙_ C ⟶ A) (i : Fin n) :
    pointwise A (Function.update (fun _ ↦ 𝟙 A) (f i) (mulBy x)) ≫ comulMap A f =
      comulMap A f ≫ pointwise A (Function.update (fun _ ↦ 𝟙 A) i (mulBy x)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [comulMap_succ, pointwise_update_zero, pointwise_split_assoc _ _
        (p := mulBy x) (q := 𝟙 A) (by rw [Function.update_self]; exact mulBy_comul_left x),
        Function.update_idem, Function.update_eq_self, pointwise_one, lift_id, Category.id_comp,
        Category.assoc, lift_mapHead]
    | succ i =>
      set u := Function.update (fun _ : Fin r ↦ 𝟙 A) (f i.succ) (mulBy x) with hu
      have h : u (f 0) ≫ Δ = Δ ≫ (𝟙 A ⊗ₘ u (f 0)) := by
        rw [hu]
        rcases eq_or_ne (f 0) (f i.succ) with e | e
        · rw [e, Function.update_self]; exact mulBy_comul_right x
        · rw [Function.update_of_ne e, id_tensorHom_id]; simp
      have hs : Function.update (fun _ : Fin (n + 1) ↦ 𝟙 A) i.succ (mulBy x) ∘ Fin.succ =
          Function.update (fun _ ↦ 𝟙 A) i (mulBy x) :=
        Function.update_comp_eq_of_injective _ (Fin.succ_injective n) i _
      rw [comulMap_succ, pointwise_split_assoc u (f 0) h, mapHead_id, Category.id_comp,
        Function.update_eq_self, pointwise_succ, hs,
        Function.update_of_ne (Fin.succ_ne_zero i).symm, mapHead_id, Category.id_comp, ← lift_comp,
        Category.assoc, ← lift_comp, hu, show f i.succ = (f ∘ Fin.succ) i from rfl, ih]

/-- An exchange of neighbours after a map of indices. -/
@[reassoc]
theorem comulMap_swapAt : ∀ {n r : ℕ} (f : Fin (n + 1) → Fin r) (k : Fin n),
    comulMap A f ≫ swapAt A k = comulMap A (f ∘ Equiv.swap k.castSucc k.succ) := by
  intro n
  induction n with
  | zero => exact fun _ k ↦ k.elim0
  | succ n ih =>
    intro r f k
    cases k using Fin.cases with
    | zero =>
      have h2 : ((f ∘ Equiv.swap (0 : Fin (n + 2)) 1) ∘ Fin.succ) ∘ Fin.succ =
          (f ∘ Fin.succ) ∘ Fin.succ := funext fun i ↦ congrArg f
        (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun e ↦ Fin.succ_ne_zero i (Fin.succ_injective _ e)))
      simp only [swapAt_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, comulMap_succ, h2,
        Function.comp_apply, Equiv.swap_apply_left, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
        lift_comp, Category.assoc]
      rw [lift_lift_swapHead, split_lift_split_assoc]
    | succ k =>
      have hs : (f ∘ Equiv.swap k.succ.castSucc k.succ.succ) ∘ Fin.succ =
          (f ∘ Fin.succ) ∘ Equiv.swap k.castSucc k.succ := funext fun i ↦ by
        simp only [Function.comp_apply, Fin.castSucc_succ]
        rw [(Fin.succ_injective _).swap_apply]
      have h0 : Equiv.swap k.succ.castSucc k.succ.succ (0 : Fin (n + 2)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
          (Fin.succ_ne_zero _).symm
      rw [swapAt_succ, comulMap_succ f,
        comulMap_succ (f ∘ Equiv.swap k.succ.castSucc k.succ.succ), hs, Category.assoc,
        Function.comp_apply, h0, ← lift_comp, ih]

/-- A permutation of the indices permutes the states. -/
theorem stateProd_comulMap {n : ℕ} (x : Fin n → (𝟙_ C ⟶ A)) (σ : Equiv.Perm (Fin n)) :
    stateProd A x ≫ comulMap A σ = stateProd A (x ∘ σ) := by
  cases n with
  | zero => exact Category.comp_id _
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) :=
      Equiv.Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction generalizing x with
    | mem σ hσ =>
      obtain ⟨k, rfl⟩ := hσ
      have h := comulMap_swapAt (A := A) id k
      rw [comulMap_id, Category.id_comp, Function.id_comp] at h
      rw [← h, stateProd_swapAt]
    | one => rw [Equiv.Perm.coe_one, comulMap_id, Category.comp_id]; rfl
    | mul σ τ _ _ hσ hτ =>
      rw [Equiv.Perm.coe_mul, ← comulMap_comp, ← Category.assoc, hσ, hτ]
      rfl

end Comonoid

end Symmetric

end Canon.FrobeniusWord
