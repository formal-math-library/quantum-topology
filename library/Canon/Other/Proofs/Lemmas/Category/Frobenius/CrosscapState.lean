import Canon.Other.Proofs.Lemmas.Category.Frobenius.Pointwise

/-!
# States of connected surfaces with crosscaps

A commutative Frobenius object with an involution `φ` and a crosscap state `θ` has one state for
each closed connected type of surface: orientable of genus `g`, or non-orientable with `j + 1`
crosscaps. The states multiply as connected sums, are fixed by `φ`, and `φ` is invisible beside a
non-orientable one.

## Main definitions

* `FrobeniusWord.IsCrosscap`: the relations of an involution and a crosscap.
* `FrobeniusWord.CrosscapLabel`: the types of connected surfaces, with connected sum.
* `FrobeniusWord.CrosscapLabel.state`: the state of a type.

## Main results

* `FrobeniusWord.CrosscapLabel.state_mul`, `state_fixed`, `mulBy_state_absorb`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section States

variable {A : C} [MonObj A]

/-- Multiplying by a product is multiplying twice. -/
theorem mulBy_mulBy (x y : 𝟙_ C ⟶ A) : mulBy (y ≫ mulBy x) = mulBy y ≫ mulBy x := by
  simp only [mulBy]
  calc _ = (λ_ A).inv ≫ (λ_ (𝟙_ C)).inv ▷ A ≫ (x ▷ 𝟙_ C ≫ A ◁ y) ▷ A ≫ μ[A] ▷ A ≫ μ[A] := by
        rw [← whisker_exchange]; monoidal
    _ = (λ_ A).inv ≫ (λ_ (𝟙_ C)).inv ▷ A ≫ (x ▷ 𝟙_ C ≫ A ◁ y) ▷ A ≫ (α_ A A A).hom ≫
        A ◁ μ[A] ≫ μ[A] := by rw [MonObj.mul_assoc]
    _ = (λ_ A).inv ≫ 𝟙_ C ◁ ((λ_ A).inv ≫ y ▷ A ≫ μ[A]) ≫ x ▷ A ≫ μ[A] := by
        rw [whisker_exchange_assoc]; monoidal
    _ = _ := by
        rw [← leftUnitor_inv_naturality_assoc]

variable [ComonObj A] [SymmetricCategory C] [IsCommMonObj A]

omit [ComonObj A] in
/-- The product of two states does not depend on their order. -/
theorem mulBy_comm (x y : 𝟙_ C ⟶ A) : y ≫ mulBy x = x ≫ mulBy y := by
  conv_rhs => rw [← rightUnitor_inv_mul]
  rw [mulBy, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, unitors_inv_equal,
    whisker_exchange_assoc]

omit [SymmetricCategory C] [IsCommMonObj A] in
theorem genusState_add [IsFrobeniusObj A] (a b : ℕ) :
    genusState A b ≫ mulBy (genusState A a) = genusState A (a + b) := by
  rw [← genusState_mul, tensorHom_def', mulBy, leftUnitor_inv_naturality_assoc, Category.assoc]

end States

/-- The relations of an involution `φ` and a crosscap `θ`: the involution fixes the crosscap and is
invisible beside it, and two crosscaps are a handle with one leg reflected. -/
structure IsCrosscap {A : C} [MonObj A] [ComonObj A] (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) : Prop where
  involutive : φ ≫ φ = 𝟙 A
  fixed : θ ≫ φ = θ
  absorb : φ ≫ mulBy θ = mulBy θ
  sq : θ ≫ mulBy θ = η ≫ Δ ≫ A ◁ φ ≫ μ

/-- The types of connected surfaces: orientable of some genus, or non-orientable with one more
crosscap than the number given. -/
inductive CrosscapLabel : Type
  /-- Orientable of genus `g`. -/
  | orientable (g : ℕ)
  /-- Non-orientable with `j + 1` crosscaps. -/
  | nonorientable (j : ℕ)
  deriving DecidableEq

namespace CrosscapLabel

instance : One CrosscapLabel := ⟨orientable 0⟩

/-- The connected sum. -/
instance : Mul CrosscapLabel :=
  ⟨fun
    | orientable a, orientable b => orientable (a + b)
    | orientable a, nonorientable j => nonorientable (j + 2 * a)
    | nonorientable i, orientable b => nonorientable (i + 2 * b)
    | nonorientable i, nonorientable j => nonorientable (i + j + 1)⟩

/-- The type is non-orientable. -/
def IsNonorientable : CrosscapLabel → Prop
  | orientable _ => False
  | nonorientable _ => True

/-- The state of `j + 1` crosscaps. -/
def crosscaps {A : C} [MonObj A] (θ : 𝟙_ C ⟶ A) : ℕ → (𝟙_ C ⟶ A)
  | 0 => θ
  | j + 1 => crosscaps θ j ≫ mulBy θ

/-- The state of a type. -/
def state {A : C} [MonObj A] [ComonObj A] (θ : 𝟙_ C ⟶ A) : CrosscapLabel → (𝟙_ C ⟶ A)
  | orientable g => genusState A g
  | nonorientable j => crosscaps θ j

variable {A : C} [MonObj A] {θ : 𝟙_ C ⟶ A}

theorem crosscaps_add (i : ℕ) : ∀ j,
    crosscaps θ i ≫ mulBy (crosscaps θ j) = crosscaps θ (i + j + 1)
  | 0 => rfl
  | j + 1 => by rw [crosscaps, mulBy_mulBy, ← Category.assoc, crosscaps_add i j]; rfl

variable [ComonObj A] [SymmetricCategory C] [IsCommMonObj A]

omit [SymmetricCategory C] [IsCommMonObj A] in
theorem state_one : state θ 1 = η[A] := rfl

variable [IsFrobeniusObj A] {φ : A ⟶ A}

theorem handle_eq_mulBy : handle A = mulBy (η[A] ≫ handle A) := by
  have h := comul_whiskerLeft_mul (A := A) (𝟙 A)
  simpa [handle] using h

omit [SymmetricCategory C] [IsCommMonObj A] [IsFrobeniusObj A] in
theorem mulBy_crosscap_map [IsMonHom φ] (h : IsCrosscap φ θ) : mulBy θ ≫ φ = mulBy θ := by
  rw [mulBy_hom, h.fixed, h.absorb]

/-- Beside a crosscap a handle is two further crosscaps. -/
theorem mulBy_crosscap_handle [IsMonHom φ] (h : IsCrosscap φ θ) :
    mulBy θ ≫ handle A = mulBy θ ≫ mulBy θ ≫ mulBy θ := by
  have hΔ := mulBy_comul_right (A := A) θ
  rw [id_tensorHom] at hΔ
  calc _ = mulBy θ ≫ Δ ≫ A ◁ φ ≫ μ := by
        rw [handle, reassoc_of% hΔ, reassoc_of% hΔ, ← MonoidalCategory.whiskerLeft_comp_assoc,
          mulBy_crosscap_map h]
    _ = _ := by rw [comul_whiskerLeft_mul, ← h.sq, mulBy_mulBy]

theorem crosscaps_genus [IsMonHom φ] (h : IsCrosscap φ θ) (j : ℕ) : ∀ g,
    crosscaps θ j ≫ mulBy (genusState A g) = crosscaps θ (j + 2 * g)
  | 0 => by rw [mulBy_comm, genusState, one_mulBy]; rfl
  | g + 1 => by
    have key : ∀ i, crosscaps θ i ≫ handle A = crosscaps θ (i + 2) := fun i ↦ by
      cases i with
      | zero =>
        conv_lhs => rw [crosscaps, ← one_mulBy θ, Category.assoc, mulBy_crosscap_handle h]
        rw [← Category.assoc, one_mulBy]
        simp [crosscaps]
      | succ i => rw [crosscaps, Category.assoc, mulBy_crosscap_handle h]; simp [crosscaps]
    rw [genusState, handle_eq_mulBy, mulBy_mulBy, ← handle_eq_mulBy, ← Category.assoc,
      crosscaps_genus h j g, key]
    rfl

/-- The states multiply as the connected sums. -/
theorem state_mul [IsMonHom φ] (h : IsCrosscap φ θ) (a b : CrosscapLabel) :
    state θ (a * b) = state θ b ≫ mulBy (state θ a) := by
  cases a <;> cases b
  · exact (genusState_add _ _).symm
  · exact (crosscaps_genus h _ _).symm
  · exact (mulBy_comm _ _).trans (crosscaps_genus h _ _) |>.symm
  · exact (mulBy_comm _ _).trans (crosscaps_add _ _) |>.symm

/-- The handle is the multiplication by the state of the torus. -/
theorem handle_state : handle A = mulBy (state θ (orientable 1)) :=
  handle_eq_mulBy

/-- A handle with a leg reflected is the multiplication by the state of two crosscaps. -/
theorem twisted_state (h : IsCrosscap φ θ) :
    Δ ≫ A ◁ φ ≫ μ = mulBy (state θ (nonorientable 1)) := by
  rw [comul_whiskerLeft_mul, ← h.sq]
  rfl

omit [IsCommMonObj A] [SymmetricCategory C] [IsFrobeniusObj A] in
theorem crosscaps_fixed [IsMonHom φ] (h : IsCrosscap φ θ) : ∀ j, crosscaps θ j ≫ φ = crosscaps θ j
  | 0 => h.fixed
  | j + 1 => by rw [crosscaps, Category.assoc, mulBy_crosscap_map h]

omit [IsCommMonObj A] [SymmetricCategory C] [IsFrobeniusObj A] in
/-- The involution fixes every state. -/
theorem state_fixed [IsMonHom φ] [IsComonHom φ] (h : IsCrosscap φ θ) :
    ∀ a, state θ a ≫ φ = state θ a
  | nonorientable j => crosscaps_fixed h j
  | orientable g => by
    induction g with
    | zero => exact IsMonHom.one_hom φ
    | succ g ih =>
      have hh : handle A ≫ φ = φ ≫ handle A := by
        rw [handle, Category.assoc, IsMonHom.mul_hom, reassoc_of% (IsComonHom.hom_comul φ)]
      rw [state, genusState, Category.assoc, hh, ← Category.assoc]
      exact congrArg (· ≫ handle A) ih

omit [IsCommMonObj A] [SymmetricCategory C] [IsFrobeniusObj A] in
/-- The involution is invisible beside a non-orientable state. -/
theorem mulBy_state_absorb [IsMonHom φ] (h : IsCrosscap φ θ) :
    ∀ {a : CrosscapLabel}, a.IsNonorientable → mulBy (state θ a) ≫ φ = mulBy (state θ a)
  | nonorientable 0, _ => mulBy_crosscap_map h
  | nonorientable (j + 1), _ => by
    rw [state, crosscaps, mulBy_mulBy, Category.assoc, mulBy_crosscap_map h]

end CrosscapLabel

end Canon.FrobeniusWord
