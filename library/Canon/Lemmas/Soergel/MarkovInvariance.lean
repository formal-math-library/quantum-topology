import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.TraceWord

/-!
# Triply graded homology and Markov equivalence

The triply graded homology of the Rouquier complex of a braid word only depends, up to a shift of
its three gradings, on the Markov class of the braid of the word
(`Soergel.exists_shift_of_markovEquiv`).
-/

namespace Soergel

/-- If the braids of two words are Markov equivalent, then the triply graded homology of the
Rouquier complexes of the words agrees up to a shift of the three gradings. -/
theorem exists_shift_of_markovEquiv {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)}
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    ∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (rouquierEH ℚ n w) i p k ≃ₗ[ℚ]
        tripleHomology (rouquierEH ℚ n' w') (i + a) (p + b) (k + c)) := by
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => ∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (rouquierEH ℚ x.1 x.2) i p k ≃ₗ[ℚ]
        tripleHomology (rouquierEH ℚ y.1 y.2) (i + a) (p + b) (k + c))
  have hzero : ∀ (x y : Σ n, List (Fin (n - 1) × Bool)),
      (∀ i p k : ℤ, Nonempty (tripleHomology (rouquierEH ℚ x.1 x.2) i p k ≃ₗ[ℚ]
        tripleHomology (rouquierEH ℚ y.1 y.2) i p k)) → R x y := fun x y hxy =>
    ⟨0, 0, 0, fun i p k => by
      rw [add_zero, add_zero, add_zero]
      exact hxy i p k⟩
  have hR : Equivalence R := by
    refine ⟨fun x => hzero x x fun i p k => ⟨LinearEquiv.refl _ _⟩, ?_, ?_⟩
    · rintro x y ⟨a, b, c, hxy⟩
      refine ⟨-a, -b, -c, fun i p k => ?_⟩
      have e := hxy (i + -a) (p + -b) (k + -c)
      rw [neg_add_cancel_right, neg_add_cancel_right, neg_add_cancel_right] at e
      exact e.elim fun e => ⟨e.symm⟩
    · rintro x y z ⟨a, b, c, hxy⟩ ⟨a', b', c', hyz⟩
      refine ⟨a + a', b + b', c + c', fun i p k => ?_⟩
      obtain ⟨e₁⟩ := hxy i p k
      have e₂ := hyz (i + a) (p + b) (k + c)
      rw [add_assoc, add_assoc, add_assoc] at e₂
      exact e₂.elim fun e₂ => ⟨e₁.trans e₂⟩
  have h_mk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)),
      Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w') →
        R ⟨n, w⟩ ⟨n, w'⟩ := fun n w w' hww' =>
    hzero ⟨n, w⟩ ⟨n, w'⟩ fun i p k =>
      BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
        (homotopyEquivalent_rouquierEH_of_mk_eq ℚ n w w' hww') i p k
  have h_comm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)),
      R ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ := fun n w₁ w₂ =>
    hzero ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ fun i p k =>
      tripleHomology_rouquierEH_append_comm w₁ w₂ i p k
  have h_stab : ∀ (n : ℕ) (_ : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool),
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ ⟨n, w⟩ := by
    intro n hn w e
    cases e
    · refine ⟨0, 1, 0, fun i p k => ?_⟩
      rw [add_zero, add_zero]
      exact nonempty_tripleHomology_rouquierEH_stabilisation_neg n hn w i p k
    · refine ⟨-1, 1, -1, fun i p k => ?_⟩
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]
      exact nonempty_tripleHomology_rouquierEH_stabilisation_pos n hn w i p k
  exact Braid.rel_of_markovEquiv R hR h_mk h_comm h_stab w w' h

end Soergel
