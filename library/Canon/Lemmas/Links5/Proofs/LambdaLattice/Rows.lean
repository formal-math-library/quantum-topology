import Canon.Lemmas.LambdaLattice.Associated.Standard
import Canon.Lemmas.Links5.Proofs.LambdaLattice.UnitaryAction

/-!
# The rows of the λ-lattice of an object of a module category
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u}
  [Category.{v} M] [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]

/-- The second row: the algebra `A 1 (n + 1)` consists of the endomorphisms of `X^(n + 1)` that
commute with the action of `X ⊗ X̄`. -/
theorem mem_alg_one_iff {φ : ∀ j : ℕ, End (altObj C X conj j) → 𝔄}
    (hφ : ∀ j, Function.Injective (φ j))
    (halg : ∀ i n, (L.alg i (i + n) : Set 𝔄) = φ (i + n) '' altTailEnd C X conj i n)
    {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X} {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m} (h : IsSplitPair X conj r s)
    (n : ℕ) (f : End (altObj C X conj (n + 1))) : φ (n + 1) f ∈ L.alg 1 (n + 1) ↔
      conj.obj X ⊴ₗ (f : altObj C X conj (n + 1) ⟶ altObj C X conj (n + 1)) ≫ altAct (s X) n =
        altAct (s X) n ≫ f := by
  have h1 : (L.alg 1 (n + 1) : Set 𝔄) = φ (n + 1) '' (firstTail C X conj n).endSet := by
    rw [show L.alg 1 (n + 1) = L.alg 1 (1 + n) by rw [Nat.add_comm], halg 1 n]
    exact (extends_altTail' C X conj 1 n).image_endSet φ (extends_firstTail n)
  rw [endSet_firstTail h] at h1
  refine (Set.ext_iff.1 h1 (φ (n + 1) f)).trans ⟨?_, fun hf => ⟨f, hf, rfl⟩⟩
  rintro ⟨g, hg, e⟩
  rwa [← hφ _ e]

/-- The algebra `A (i + 2) (j + 2)` consists of the endomorphisms `1 ⊗ f` of `X^(j + 2)` with `f` in
`A i j`. -/
theorem mem_alg_add_two_iff {φ : ∀ j : ℕ, End (altObj C X conj j) → 𝔄}
    (hφ : ∀ j, Function.Injective (φ j))
    (halg : ∀ i n, (L.alg i (i + n) : Set 𝔄) = φ (i + n) '' altTailEnd C X conj i n)
    (i j : ℕ) (x : 𝔄) : x ∈ L.alg (i + 2) (j + 2) ↔
      ∃ f : End (altObj C X conj j), φ j f ∈ L.alg i j ∧ φ (j + 2) (leftEnd C X conj j f) = x := by
  have key : ∀ i j : ℕ, i ≤ j → (x ∈ L.alg (i + 2) (j + 2) ↔ ∃ f : End (altObj C X conj j),
      φ j f ∈ L.alg i j ∧ φ (j + 2) (leftEnd C X conj j f) = x) := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have h1 : (L.alg (i + 2) (i + m + 2) : Set 𝔄) =
        (fun f => φ (i + m + 2) (leftEnd C X conj (i + m) f)) '' altTailEnd C X conj i m := by
      rw [← image_altTailEnd_add_two φ i m, ← halg (i + 2) m, Nat.add_right_comm]
    have h2 : ∀ f : End (altObj C X conj (i + m)), φ (i + m) f ∈ L.alg i (i + m) ↔
        f ∈ altTailEnd C X conj i m := by
      intro f
      refine (Set.ext_iff.1 (halg i m) (φ (i + m) f)).trans ⟨?_, fun hf => ⟨f, hf, rfl⟩⟩
      rintro ⟨g, hg, e⟩
      rwa [← hφ _ e]
    refine (Set.ext_iff.1 h1 x).trans ⟨?_, ?_⟩
    · rintro ⟨f, hf, e⟩
      exact ⟨f, (h2 f).2 hf, e⟩
    · rintro ⟨f, hf, e⟩
      exact ⟨f, (h2 f).1 hf, e⟩
  rcases Nat.le_total i j with hij | hji
  · exact key i j hij
  · have h := key j j le_rfl
    rwa [show L.alg (j + 2) (j + 2) = L.alg (i + 2) (j + 2) by
        rw [L.alg_eq_bot _ _ le_rfl, L.alg_eq_bot _ _ (by omega)],
      show L.alg j j = L.alg i j by rw [L.alg_eq_bot _ _ le_rfl, L.alg_eq_bot _ _ hji]] at h

end Links5
