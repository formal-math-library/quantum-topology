/-
Nilpotent categories through sequences of categories.
-/
import Canon.Lemmas.FurtherNotions.UpperCentral.Chain
import Canon.TensorCat.Nilpotent

/-!
# Nilpotent categories through sequences of categories

For a semisimple nilpotent tensor category `C` there are a number `n`, categories `E 0`, …, `E n`
and groups such that `E 0` is tensor equivalent to the vector spaces, `E n` is tensor equivalent to
`C`, and each `E (i + 1)` has a faithful grading by a group whose component of degree `1` is tensor
equivalent to `E i` (`TensorCat.IsNilpotent.exists_sequence`). For a cyclically nilpotent category
the groups are cyclic (`TensorCat.IsCyclicallyNilpotent.exists_sequence`).

The induction on nilpotent categories lists the categories from the top
(`TensorCat.IsNilpotent.exists_descending_sequence`); the sequence is then reversed
(`TensorCat.exists_reverse_sequence`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A sequence of categories listed from the top can be listed from the bottom: if each
`E i` with `i < n` is related to `E (i + 1)` by `R`, then each `E (n - (i + 1))` is related
to `E (n - i)`. -/
theorem exists_reverse_sequence (n : ℕ) (E : ℕ → Type u) [∀ i, Category.{v} (E i)]
    [∀ i, Preadditive (E i)] [∀ i, Linear k (E i)] [∀ i, MonoidalCategory (E i)]
    (R : ∀ (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
      (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B], Prop)
    (h0 : IsTensorEquivalent k (E 0) C) (hn : IsTensorEquivalent k (E n) (FGModuleCat.{w} k))
    (hstep : ∀ i < n, R (E i) (E (i + 1))) :
    ∃ (E' : ℕ → Type u) (_ : ∀ i, Category.{v} (E' i)) (_ : ∀ i, Preadditive (E' i))
      (_ : ∀ i, Linear k (E' i)) (_ : ∀ i, MonoidalCategory (E' i)),
      IsTensorEquivalent k (E' 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E' n) C ∧
      ∀ i < n, R (E' (i + 1)) (E' i) := by
  refine ⟨fun i => E (n - i), fun i => inferInstance, fun i => inferInstance,
    fun i => inferInstance, fun i => inferInstance, hn, ?_, ?_⟩
  · have key : ∀ m, m = 0 → IsTensorEquivalent k (E m) C := by
      rintro m rfl
      exact h0
    exact key _ (Nat.sub_self n)
  · intro i hi
    have key : ∀ m, n - (i + 1) + 1 = m → R (E (n - (i + 1))) (E m) := by
      rintro m rfl
      exact hstep _ (by omega)
    exact key _ (by omega)

/-- The chain of a semisimple nilpotent tensor category, listed from the top: a sequence of
categories from a category tensor equivalent to `C` down to one tensor equivalent to the vector
spaces, each with a faithful grading by a group whose component of degree `1` is tensor
equivalent to the next category. -/
theorem IsNilpotent.exists_descending_sequence [IsSemisimple C] (h : IsNilpotent k C) :
    ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
      (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) C ∧ IsTensorEquivalent k (E n) (FGModuleCat.{w} k) ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (γ : Grading G (E i)),
        γ.IsFaithful ∧ IsTensorEquivalent k (E (i + 1)) (γ.component 1).FullSubcategory := by
  refine h.induction_of_isSemisimple (motive := fun C _ _ _ _ =>
    ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
      (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) C ∧ IsTensorEquivalent k (E n) (FGModuleCat.{w} k) ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (γ : Grading G (E i)),
        γ.IsFaithful ∧ IsTensorEquivalent k (E (i + 1)) (γ.component 1).FullSubcategory) ?_ ?_
  · intro C _ _ _ _ h
    exact ⟨0, fun _ => C, inferInstance, inferInstance, inferInstance, inferInstance,
      IsTensorEquivalent.refl k C, h, by simp⟩
  · intro C _ _ _ _ _ _ G _ γ hγ _ _ ih
    obtain ⟨n, E, i₁, i₂, i₃, i₄, h0, hn, hstep⟩ := ih
    refine ⟨n + 1, fun i => Nat.rec C (fun j _ => E j) i,
      fun i => Nat.rec (inferInstanceAs (Category.{v} C)) (fun j _ => i₁ j) i,
      fun i => Nat.rec (inferInstanceAs (Preadditive C)) (fun j _ => i₂ j) i,
      fun i => Nat.rec (inferInstanceAs (Linear k C)) (fun j _ => i₃ j) i,
      fun i => Nat.rec (inferInstanceAs (MonoidalCategory C)) (fun j _ => i₄ j) i,
      IsTensorEquivalent.refl k C, hn, ?_⟩
    rintro (_ | i) hi
    · exact ⟨G, inferInstance, γ, hγ, h0⟩
    · exact hstep i (by omega)

/-- The chain of a semisimple nilpotent tensor category: a sequence of categories `E 0`, …, `E n`
from one tensor equivalent to the vector spaces up to one tensor equivalent to `C`, each
`E (i + 1)` with a faithful grading by a group whose component of degree `1` is tensor equivalent
to `E i`. -/
theorem IsNilpotent.exists_sequence [IsSemisimple C] (h : IsNilpotent k C) :
    ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
      (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory := by
  obtain ⟨n, E, _, _, _, _, h0, hn, hstep⟩ := h.exists_descending_sequence
  exact ⟨n, exists_reverse_sequence n E
    (fun A _ _ _ _ B _ _ _ _ => ∃ (G : Type u) (_ : Group G) (γ : Grading G A),
      γ.IsFaithful ∧ IsTensorEquivalent k B (γ.component 1).FullSubcategory) h0 hn hstep⟩

/-- The chain of a cyclically nilpotent category, listed from the top: a sequence of
categories from a category tensor equivalent to `C` down to one tensor equivalent to the
vector spaces, each with a faithful grading by a cyclic group whose component of
degree `1` is tensor equivalent to the next category. -/
theorem IsCyclicallyNilpotent.exists_descending_sequence (h : IsCyclicallyNilpotent k C) :
    ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
      (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) C ∧ IsTensorEquivalent k (E n) (FGModuleCat.{w} k) ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G) (γ : Grading G (E i)),
        γ.IsFaithful ∧ IsTensorEquivalent k (E (i + 1)) (γ.component 1).FullSubcategory := by
  induction h with
  | vec C h =>
    exact ⟨0, fun _ => C, inferInstance, inferInstance, inferInstance, inferInstance,
      IsTensorEquivalent.refl k C, h, by simp⟩
  | extension C D G γ hγ hD _ ih =>
    obtain ⟨n, E, i₁, i₂, i₃, i₄, h0, hn, hstep⟩ := ih
    refine ⟨n + 1, fun i => Nat.rec C (fun j _ => E j) i,
      fun i => Nat.rec (inferInstanceAs (Category.{v} C)) (fun j _ => i₁ j) i,
      fun i => Nat.rec (inferInstanceAs (Preadditive C)) (fun j _ => i₂ j) i,
      fun i => Nat.rec (inferInstanceAs (Linear k C)) (fun j _ => i₃ j) i,
      fun i => Nat.rec (inferInstanceAs (MonoidalCategory C)) (fun j _ => i₄ j) i,
      IsTensorEquivalent.refl k C, hn, ?_⟩
    rintro (_ | i) hi
    · exact ⟨G, inferInstance, inferInstance, γ, hγ, h0.trans hD⟩
    · exact hstep i (by omega)

/-- The chain of a cyclically nilpotent category: a sequence of categories `E 0`, …, `E n`
from one tensor equivalent to the vector spaces up to one tensor equivalent to `C`, each
`E (i + 1)` with a faithful grading by a cyclic group whose component of degree `1`
is tensor equivalent to `E i`. -/
theorem IsCyclicallyNilpotent.exists_sequence (h : IsCyclicallyNilpotent k C) :
    ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
      (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G) (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory := by
  obtain ⟨n, E, _, _, _, _, h0, hn, hstep⟩ := h.exists_descending_sequence
  exact ⟨n, exists_reverse_sequence n E
    (fun A _ _ _ _ B _ _ _ _ => ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G)
      (γ : Grading G A), γ.IsFaithful ∧ IsTensorEquivalent k B (γ.component 1).FullSubcategory)
    h0 hn hstep⟩

end TensorCat
