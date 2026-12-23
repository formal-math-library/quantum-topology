import Canon.Other.Proofs.Lemmas.Category.Frobenius.Cocommutative
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Genus
import Canon.Other.Proofs.Lemmas.Category.PropertyF.Cabling

/-!
# Operations on the powers of a Frobenius object

The powers `tensorPow A n` are bracketed to the right. The product, the coproduct, the counit, the
states made of handles and the crossing act on their first factors, and `lift` puts one more factor
in front. For a commutative Frobenius object in a symmetric monoidal category these operations
satisfy the relations below.

## Main definitions

* `FrobeniusWord.lift`: a morphism of powers behind one more first factor.
* `FrobeniusWord.cons`, `counitHead`, `mulHead`, `comulHead`, `swapHead`, `swapAt`: the
  operations.
* `FrobeniusWord.closedAct`: a closed component acting on a power.

## Main results

* `FrobeniusWord.braid`, `FrobeniusWord.lift_comulHead_mulHead`,
  `FrobeniusWord.cons_cons_mulHead`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable (A : C)

/-- A morphism of powers behind one more first factor. -/
def lift {a b : ℕ} (f : tensorPow A a ⟶ tensorPow A b) :
    tensorPow A (a + 1) ⟶ tensorPow A (b + 1) :=
  A ◁ f

@[simp]
theorem lift_id (n : ℕ) : lift A (𝟙 (tensorPow A n)) = 𝟙 _ :=
  whiskerLeft_id _ _

@[simp, reassoc]
theorem lift_comp {a b c : ℕ} (f : tensorPow A a ⟶ tensorPow A b)
    (g : tensorPow A b ⟶ tensorPow A c) : lift A (f ≫ g) = lift A f ≫ lift A g :=
  whiskerLeft_comp _ _ _

/-- The product of the first two factors. -/
def mulHead [MonObj A] (n : ℕ) : tensorPow A (n + 1 + 1) ⟶ tensorPow A (n + 1) :=
  (α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n

/-- The coproduct on the first factor. -/
def comulHead [ComonObj A] (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A (n + 1 + 1) :=
  Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom

/-- The counit on the first factor. -/
def counitHead [ComonObj A] (n : ℕ) : tensorPow A (n + 1) ⟶ tensorPow A n :=
  ε[A] ▷ tensorPow A n ≫ (λ_ (tensorPow A n)).hom

/-- A new first factor in the state of `g` handles on the unit. -/
def cons [MonObj A] [ComonObj A] (g n : ℕ) : tensorPow A n ⟶ tensorPow A (n + 1) :=
  (λ_ (tensorPow A n)).inv ≫ genusState A g ▷ tensorPow A n

/-- A closed component of genus `g` beside a power. -/
def closedAct [MonObj A] [ComonObj A] (g n : ℕ) : tensorPow A n ⟶ tensorPow A n :=
  cons A g n ≫ counitHead A n

/-- The exchange of the first two factors. -/
def swapHead [BraidedCategory C] (n : ℕ) :
    tensorPow A (n + 1 + 1) ⟶ tensorPow A (n + 1 + 1) :=
  tensorCrossing A A (tensorPow A n)

/-- The exchange of the factors `k` and `k + 1`. -/
def swapAt [BraidedCategory C] :
    ∀ {n : ℕ}, Fin n → (tensorPow A (n + 1) ⟶ tensorPow A (n + 1))
  | n + 1, k => Fin.cases (swapHead A n) (fun k => lift A (swapAt k)) k

@[simp]
theorem swapAt_zero [BraidedCategory C] (n : ℕ) : swapAt A (0 : Fin (n + 1)) = swapHead A n :=
  rfl

@[simp]
theorem swapAt_succ [BraidedCategory C] {n : ℕ} (k : Fin n) :
    swapAt A k.succ = lift A (swapAt A k) :=
  rfl

end Def

variable {A : C} {a b : ℕ}

/-- The product of the first factors passes any morphism. -/
@[reassoc]
theorem lift_lift_mulHead [MonObj A] (f : tensorPow A a ⟶ tensorPow A b) :
    lift A (lift A f) ≫ mulHead A b = mulHead A a ≫ lift A f := by
  have h {P Q : C} (f : P ⟶ Q) : A ◁ A ◁ f ≫ (α_ A A Q).inv ≫ μ[A] ▷ Q =
      ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ A ◁ f := by
    simp [← whisker_exchange]
  exact h f

section Comonoid

variable [ComonObj A]

/-- The counit on the first factor passes any morphism. -/
@[reassoc]
theorem lift_counitHead (f : tensorPow A a ⟶ tensorPow A b) :
    lift A f ≫ counitHead A b = counitHead A a ≫ f := by
  have h {P Q : C} (f : P ⟶ Q) : A ◁ f ≫ ε[A] ▷ Q ≫ (λ_ Q).hom =
      (ε[A] ▷ P ≫ (λ_ P).hom) ≫ f := by
    rw [whisker_exchange_assoc]; simp
  exact h f

/-- The coproduct on the first factor passes any morphism. -/
@[reassoc]
theorem lift_comulHead (f : tensorPow A a ⟶ tensorPow A b) :
    lift A f ≫ comulHead A b = comulHead A a ≫ lift A (lift A f) := by
  have h {P Q : C} (f : P ⟶ Q) : A ◁ f ≫ Δ[A] ▷ Q ≫ (α_ A A Q).hom =
      (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ A ◁ A ◁ f := by
    rw [whisker_exchange_assoc]; simp
  exact h f

/-- The coproduct and the counit on the first factor cancel. -/
@[reassoc (attr := simp)]
theorem comulHead_counitHead (n : ℕ) : comulHead A n ≫ counitHead A (n + 1) = 𝟙 _ := by
  have h (P : C) :
      (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ ε[A] ▷ (A ⊗ P) ≫ (λ_ (A ⊗ P)).hom = 𝟙 _ := by
    calc _ = (Δ[A] ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ P := by monoidal
      _ = _ := by simp
  exact h _

/-- The coproducts on the two legs of a coproduct agree. -/
@[reassoc]
theorem comulHead_lift_comulHead (n : ℕ) :
    comulHead A n ≫ lift A (comulHead A n) = comulHead A n ≫ comulHead A (n + 1) := by
  have h (P : C) : (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ A ◁ (Δ[A] ▷ P ≫ (α_ A A P).hom) =
      (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ Δ[A] ▷ (A ⊗ P) ≫ (α_ A A (A ⊗ P)).hom := by
    calc _ = (Δ[A] ≫ A ◁ Δ[A]) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ComonObj.comul_assoc]; monoidal
  exact h _

end Comonoid

section Monoid

variable [MonObj A] [ComonObj A]

/-- A new first factor passes any morphism. -/
@[reassoc]
theorem cons_lift (g : ℕ) (f : tensorPow A a ⟶ tensorPow A b) :
    cons A g a ≫ lift A f = f ≫ cons A g b := by
  have h {P Q : C} (f : P ⟶ Q) : ((λ_ P).inv ≫ genusState A g ▷ P) ≫ A ◁ f =
      f ≫ (λ_ Q).inv ≫ genusState A g ▷ Q := by
    simp [← whisker_exchange]
  exact h f

/-- A closed component passes any morphism. -/
@[reassoc]
theorem closedAct_comp (g : ℕ) (f : tensorPow A a ⟶ tensorPow A b) :
    closedAct A g a ≫ f = f ≫ closedAct A g b := by
  rw [closedAct, closedAct, Category.assoc, ← lift_counitHead f, cons_lift_assoc]

variable [IsFrobeniusObj A]

/-- Splitting the second factor, then multiplying, is multiplying, then splitting. -/
@[reassoc]
theorem lift_comulHead_mulHead (n : ℕ) :
    lift A (comulHead A n) ≫ mulHead A (n + 1) = mulHead A n ≫ comulHead A n := by
  have h (P : C) : A ◁ (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ (α_ A A (A ⊗ P)).inv ≫ μ[A] ▷ (A ⊗ P) =
      ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ Δ[A] ▷ P ≫ (α_ A A P).hom := by
    calc _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [IsFrobeniusObj.comul_right_mul]; monoidal
  exact h _

/-- Splitting the first factor, then multiplying its second leg, is multiplying, then splitting. -/
@[reassoc]
theorem comulHead_lift_mulHead (n : ℕ) :
    comulHead A (n + 1) ≫ lift A (mulHead A n) = mulHead A n ≫ comulHead A n := by
  have h (P : C) : (Δ[A] ▷ (A ⊗ P) ≫ (α_ A A (A ⊗ P)).hom) ≫ A ◁ ((α_ A A P).inv ≫ μ[A] ▷ P) =
      ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ Δ[A] ▷ P ≫ (α_ A A P).hom := by
    calc _ = 𝟙 _ ⊗≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [IsFrobeniusObj.comul_left_mul]; monoidal
  exact h _

/-- Two new factors in handle states multiply to one, the handles added. -/
@[reassoc (attr := simp)]
theorem cons_cons_mulHead (g h n : ℕ) :
    cons A g n ≫ cons A h (n + 1) ≫ mulHead A n = cons A (h + g) n := by
  have key (P : C) : ((λ_ P).inv ≫ genusState A g ▷ P) ≫
      ((λ_ (A ⊗ P)).inv ≫ genusState A h ▷ (A ⊗ P)) ≫ (α_ A A P).inv ≫ μ[A] ▷ P =
        (λ_ P).inv ≫ genusState A (h + g) ▷ P := by
    calc _ = (λ_ P).inv ≫
          ((λ_ (𝟙_ C)).inv ≫ (genusState A h ⊗ₘ genusState A g) ≫ μ[A]) ▷ P := by
          rw [tensorHom_def']; monoidal
      _ = _ := by rw [genusState_mul]
  exact key _

end Monoid

section Symmetric

variable [SymmetricCategory C]

/-- Exchanging twice does nothing. -/
@[reassoc (attr := simp)]
theorem swapHead_swapHead (n : ℕ) : swapHead A n ≫ swapHead A n = 𝟙 _ := by
  have h (P : C) : tensorCrossing A A P ≫ tensorCrossing A A P = 𝟙 _ := by
    simp [tensorCrossing, ← comp_whiskerRight_assoc]
  exact h _

/-- The exchange passes any morphism behind the first two factors. -/
@[reassoc]
theorem lift_lift_swapHead (f : tensorPow A a ⟶ tensorPow A b) :
    lift A (lift A f) ≫ swapHead A b = swapHead A a ≫ lift A (lift A f) := by
  have h {P Q : C} (f : P ⟶ Q) :
      A ◁ A ◁ f ≫ tensorCrossing A A Q = tensorCrossing A A P ≫ A ◁ A ◁ f := by
    simpa using tensorCrossing_naturality (𝟙 A) (𝟙 A) f
  exact h f

/-- The braid relation of neighbouring exchanges. -/
@[reassoc]
theorem braid (n : ℕ) :
    swapHead A (n + 1) ≫ lift A (swapHead A n) ≫ swapHead A (n + 1) =
      lift A (swapHead A n) ≫ swapHead A (n + 1) ≫ lift A (swapHead A n) := by
  have h (P : C) : tensorCrossing A A (A ⊗ P) ≫ A ◁ tensorCrossing A A P ≫
      tensorCrossing A A (A ⊗ P) = A ◁ tensorCrossing A A P ≫ tensorCrossing A A (A ⊗ P) ≫
        A ◁ tensorCrossing A A P := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom) ▷ P ⊗≫
          𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
          (α_ A A A).hom ≫ A ◁ (β_ A A).hom) ▷ P ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.yang_baxter]
      _ = _ := by monoidal
  exact h _

section Comonoid

variable [ComonObj A]

/-- A coproduct on the second factor, moved to the first. -/
@[reassoc]
theorem lift_comulHead_swap (n : ℕ) :
    lift A (comulHead A n) ≫ swapHead A (n + 1) ≫ lift A (swapHead A n) =
      swapHead A n ≫ comulHead A (n + 1) := by
  have h (P : C) : A ◁ (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ tensorCrossing A A (A ⊗ P) ≫
      A ◁ tensorCrossing A A P =
        tensorCrossing A A P ≫ Δ[A] ▷ (A ⊗ P) ≫ (α_ A A (A ⊗ P)).hom := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ Δ[A] ≫ (β_ A (A ⊗ A)).hom) ▷ P ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]
      _ = _ := by rw [BraidedCategory.braiding_naturality_right]; monoidal
  exact h _

/-- The counit on the second factor, moved to the first. -/
@[reassoc]
theorem swapHead_counitHead (n : ℕ) :
    swapHead A n ≫ counitHead A (n + 1) = lift A (counitHead A n) := by
  have h (P : C) : tensorCrossing A A P ≫ ε[A] ▷ (A ⊗ P) ≫ (λ_ (A ⊗ P)).hom =
      A ◁ (ε[A] ▷ P ≫ (λ_ P).hom) := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ ((β_ A A).hom ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ P := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ε[A] ≫ (ρ_ A).hom) ▷ P := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
      _ = _ := by monoidal
  exact h _

end Comonoid

/-- A product of the second and third factors, moved to the first two. -/
@[reassoc]
theorem lift_mulHead_swap [MonObj A] (n : ℕ) :
    lift A (mulHead A n) ≫ swapHead A n =
      swapHead A (n + 1) ≫ lift A (swapHead A n) ≫ mulHead A (n + 1) := by
  have h (P : C) : A ◁ ((α_ A A P).inv ≫ μ[A] ▷ P) ≫ tensorCrossing A A P =
      tensorCrossing A A (A ⊗ P) ≫ A ◁ tensorCrossing A A P ≫
        (α_ A A (A ⊗ P)).inv ≫ μ[A] ▷ (A ⊗ P) := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ (A ◁ μ[A] ≫ (β_ A A).hom) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ P ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        simp only [Category.assoc]
      _ = _ := by monoidal
  exact h _

/-- A new first factor exchanged with the next is a new second factor. -/
@[reassoc]
theorem cons_swapHead [MonObj A] [ComonObj A] (g n : ℕ) :
    cons A g (n + 1) ≫ swapHead A n = lift A (cons A g n) := by
  have h (P : C) : ((λ_ (A ⊗ P)).inv ≫ genusState A g ▷ (A ⊗ P)) ≫ tensorCrossing A A P =
      A ◁ ((λ_ P).inv ≫ genusState A g ▷ P) := by
    simp only [tensorCrossing]
    calc _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ genusState A g ▷ A ≫ (β_ A A).hom) ▷ P ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ genusState A g) ▷ P ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left, leftUnitor_inv_braiding_assoc]
      _ = _ := by monoidal
  exact h _

section Commutative

variable [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

omit [ComonObj A] [IsFrobeniusObj A] in
/-- The product is unchanged by exchanging its factors. -/
@[reassoc (attr := simp)]
theorem swapHead_mulHead (n : ℕ) : swapHead A n ≫ mulHead A n = mulHead A n := by
  have h (P : C) : tensorCrossing A A P ≫ (α_ A A P).inv ≫ μ[A] ▷ P =
      (α_ A A P).inv ≫ μ[A] ▷ P := by
    simp [tensorCrossing, ← comp_whiskerRight]
  exact h _

/-- The coproduct is unchanged by exchanging its legs. -/
@[reassoc (attr := simp)]
theorem comulHead_swapHead (n : ℕ) : comulHead A n ≫ swapHead A n = comulHead A n := by
  have := IsFrobeniusObj.isCommComonObj A
  have h (P : C) : (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ tensorCrossing A A P =
      Δ[A] ▷ P ≫ (α_ A A P).hom := by
    simp [tensorCrossing, ← comp_whiskerRight_assoc]
  exact h _

end Commutative

end Symmetric

end Canon.FrobeniusWord
