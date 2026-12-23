import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Evaluation

/-!
# States with an inverse are the unit

An invariant is trivial if it has no closed component and every output lies on a component of genus
zero. No operation makes a nontrivial invariant trivial: genera are only added and a closed
component stays. So if states are values of words and values determine invariants, the only state
with an inverse under the product is the unit.

## Main results

* `FrobeniusWord.isTrivial_of_act`: words reflect triviality.
* `FrobeniusWord.eq_one_of_whiskerLeft_mul_eq_one`: the only invertible state is the unit.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

/-- No closed component, and genus zero at every output. -/
def Invariant.IsTrivial {m : ℕ} (U : Invariant m) : Prop :=
  U.closed = 0 ∧ ∀ i, U.genus i = 0

/-- Words reflect triviality. -/
theorem isTrivial_of_act {a b : ℕ} (w : FrobeniusWord a b) (U : Invariant a)
    (h : (w.act U).IsTrivial) : U.IsTrivial := by
  induction w with
  | id n => exact h
  | unit n => exact ⟨h.1, fun i ↦ by simpa [act, Invariant.cons] using h.2 i.succ⟩
  | counit n =>
    by_cases h0 : ∃ i : Fin n, U.rel 0 i.succ
    · simp only [act, Invariant.counit, if_pos h0] at h
      obtain ⟨j, hj⟩ := h0
      refine ⟨h.1, fun i ↦ ?_⟩
      induction i using Fin.cases with
      | zero => rw [U.genus_congr hj]; exact h.2 j
      | succ i => exact h.2 i
    · simp only [act, Invariant.counit, if_neg h0] at h
      exact absurd h.1 (Multiset.cons_ne_zero)
  | mul n =>
    classical
    obtain ⟨hc, hg⟩ := h
    have h' : ∀ x, (U.merge 0 1).genus (Fin.succ x) = 0 := hg
    have h01 : U.genus 0 = 0 ∧ U.genus 1 = 0 := by
      have h1 : (if U.rel 0 1 ∨ U.rel 1 1 then
          (if U.rel 0 1 then U.genus 0 + 1 else U.genus 0 + U.genus 1) else U.genus 1) = 0 := h' 0
      rw [if_pos (Or.inr (U.rel.refl 1))] at h1
      split_ifs at h1
      omega
    refine ⟨hc, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero => exact h01.1
    | succ i =>
      by_cases hi : U.rel 0 i.succ ∨ U.rel 1 i.succ
      · rcases hi with hi | hi <;> rw [← U.genus_congr hi]
        exacts [h01.1, h01.2]
      · exact (if_neg hi).symm.trans (h' i)
  | comul n => exact ⟨h.1, fun i ↦ h.2 i.succ⟩
  | swap k =>
    refine ⟨h.1, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (Equiv.swap k.castSucc k.succ).surjective i
    exact h.2 j
  | comp f g hf hg => exact hf U (hg _ h)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
variable [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

/-- If every state is the value of a word and words with equal values have equal invariants, a
state which another state multiplies to the unit is the unit. -/
theorem eq_one_of_whiskerLeft_mul_eq_one
    (hval : ∀ x : tensorPow A 0 ⟶ tensorPow A 1, ∃ w : FrobeniusWord 0 1, w.eval A = x)
    (hsep : ∀ {w w' : FrobeniusWord 0 1}, w.eval A = w'.eval A → w.invariant = w'.invariant)
    {x y : 𝟙_ C ⟶ A} (h : x ≫ (ρ_ A).inv ≫ A ◁ y ≫ μ[A] = η[A]) : x = η[A] := by
  obtain ⟨w, hw⟩ := hval (x ≫ (ρ_ A).inv)
  obtain ⟨w', hw'⟩ := hval (y ≫ (ρ_ A).inv)
  have hr : ((w'.inFront).comp (mul 0)).eval A = (A ◁ y ≫ μ[A]) ≫ (ρ_ A).inv := by
    rw [eval, eval_inFront, hw', eval]
    show A ◁ (y ≫ (ρ_ A).inv) ≫ (α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C = _
    simp
  have hone : (unit 0).eval A = η[A] ≫ (ρ_ A).inv := by
    show (λ_ (𝟙_ C)).inv ≫ η[A] ▷ 𝟙_ C = _
    simp [← unitors_equal]
  have hv : (w.comp ((w'.inFront).comp (mul 0))).eval A = (unit 0).eval A := by
    show w.eval A ≫ ((w'.inFront).comp (mul 0)).eval A = (unit 0).eval A
    rw [hw, hr, hone, ← h]
    simp
  have ht : w.invariant.IsTrivial := by
    refine isTrivial_of_act ((w'.inFront).comp (mul 0)) _ ?_
    rw [show ((w'.inFront).comp (mul 0)).act w.invariant =
      (unit 0).invariant from hsep hv]
    exact ⟨rfl, fun i ↦ by fin_cases i; rfl⟩
  have hU : w.invariant = (unit 0).invariant := by
    refine Invariant.ext ht.1 (Setoid.ext fun a b ↦ ?_) (funext fun i ↦ ?_)
    · rw [Subsingleton.elim a b]
      exact iff_of_true (w.invariant.rel.refl b) ((unit 0).invariant.rel.refl b)
    · rw [ht.2 i]
      fin_cases i
      rfl
  have := (hw.symm.trans (eval_eq_of_invariant_eq hU)).trans hone
  exact (cancel_mono (ρ_ A).inv).1 this

end Canon.FrobeniusWord
