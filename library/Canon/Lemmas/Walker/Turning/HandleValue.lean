/-
Crossed homomorphisms with given values at the handles.
-/
import Canon.Lemmas.Walker.Turning.Frame

/-!
# Crossed homomorphisms with given values at the handles

A crossed homomorphism on the free group of a surface with one boundary circle has a pair of complex
numbers at each handle, `ComparisonTheorems.Walker.handleValue`.  These pairs are arbitrary, and they
determine the crossed homomorphism.
-/

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] (B : FreeGroupBasis (Fin g ⊕ Fin g) F)

/-- The crossed homomorphism with the values `u i` at the handles, in the sense of `handleValue`. -/
def ofHandleValue (χ : F →* Circle) (u : Fin g → ℂ × ℂ) : F → ℂ :=
  let α i := squareCharacter χ (B (Sum.inl i))
  let β i := squareCharacter χ (B (Sum.inr i))
  let r i := (∑ j with j < i, ((1 - β j) * (u j).1 + (α j - 1) * (u j).2)) / 2
  crossedHom B χ (Sum.elim (fun i => (u i).1 + r i * (α i - 1)) fun i => (u i).2 + r i * (β i - 1))

/-- `ofHandleValue` is a crossed homomorphism. -/
lemma isCrossed_ofHandleValue (χ : F →* Circle) (u : Fin g → ℂ × ℂ) :
    IsCrossed χ (ofHandleValue B χ u) :=
  isCrossed_crossedHom _ _ _

/-- The value of `ofHandleValue` on the boundary of the first `k` handles. -/
lemma ofHandleValue_commutatorProd (χ : F →* Circle) (u : Fin g → ℂ × ℂ) {k : ℕ} (hk : k ≤ g) :
    ofHandleValue B χ u
        (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin g => (j : ℕ) < k),
        ((1 - squareCharacter χ (B (Sum.inr j))) * (u j).1 +
          (squareCharacter χ (B (Sum.inl j)) - 1) * (u j).2) := by
  have hz := isCrossed_ofHandleValue B χ u
  induction k with
  | zero =>
    have h1 : ofHandleValue B χ u 1 = 0 := by simpa using hz 1 1
    simpa [SU2Rep.commutatorProd] using h1
  | succ k ih =>
    have h1 := crossed_commutatorProd_succ (a := fun i => B (Sum.inl i))
      (b := fun i => B (Sum.inr i)) hz ⟨k, hk⟩
    have h2 : (Finset.univ.filter fun j : Fin g => (j : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin g => (j : ℕ) < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [h1, ih (by omega), h2, Finset.sum_insert (by simp), add_comm, add_left_inj]
    simp only [ofHandleValue, crossedHom_basis, Sum.elim_inl, Sum.elim_inr]
    ring

/-- The values of `ofHandleValue` at the handles. -/
lemma handleValue_ofHandleValue (χ : F →* Circle) (u : Fin g → ℂ × ℂ) (i : Fin g) :
    handleValue (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ (ofHandleValue B χ u) i =
      u i := by
  rw [handleValue, ofHandleValue_commutatorProd B χ u i.2.le]
  simp only [ofHandleValue, crossedHom_basis, Sum.elim_inl, Sum.elim_inr, Fin.lt_def,
    add_sub_cancel_right, Prod.mk.eta]

/-- A crossed homomorphism is determined by its values at the handles. -/
lemma ofHandleValue_handleValue {χ : F →* Circle} {z : F → ℂ} (hz : IsCrossed χ z) :
    ofHandleValue B χ
      (handleValue (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ z) = z := by
  set a : Fin g → F := fun i => B (Sum.inl i)
  set b : Fin g → F := fun i => B (Sum.inr i)
  set w := ofHandleValue B χ (handleValue a b χ z)
  have hw : IsCrossed χ w := isCrossed_ofHandleValue B χ _
  have h1 (i : Fin g) : handleValue a b χ w i = handleValue a b χ z i :=
    handleValue_ofHandleValue B χ _ i
  have h2 (k : ℕ) (hk : k ≤ g) :
      w (SU2Rep.commutatorProd a b k) = z (SU2Rep.commutatorProd a b k) := by
    induction k with
    | zero =>
      have h3 : w 1 = 0 := by simpa using hw 1 1
      have h4 : z 1 = 0 := by simpa using hz 1 1
      simpa [SU2Rep.commutatorProd] using h3.trans h4.symm
    | succ k ih =>
      have h3 := h1 ⟨k, hk⟩
      simp only [handleValue, ih (by omega), Prod.mk.injEq, sub_left_inj] at h3
      have h4 := crossed_commutatorProd_succ (a := a) (b := b) hw ⟨k, hk⟩
      have h5 := crossed_commutatorProd_succ (a := a) (b := b) hz ⟨k, hk⟩
      rw [h4, h5, ih (by omega), h3.1, h3.2]
  refine isCrossed_ext B hw hz fun i => ?_
  rcases i with i | i
  · have h3 := congrArg Prod.fst (h1 i)
    simpa only [handleValue, h2 i i.2.le, sub_left_inj] using h3
  · have h3 := congrArg Prod.snd (h1 i)
    simpa only [handleValue, h2 i i.2.le, sub_left_inj] using h3

end ComparisonTheorems.Walker
