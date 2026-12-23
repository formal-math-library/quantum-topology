/-
Bijections of reflections that keep chains give bijections of circles.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Chains from their neighbours

A bijection of the reflections in chains that carries neighbours to reflections of one chain, in
both directions, comes from a bijection of the chains, which keeps the lengths.

## Main results

* `LowDimensionalTopology.Fibred.exists_chainEquiv`: the bijection of the chains.
-/

namespace LowDimensionalTopology.Fibred

variable {n n' : ℕ} {len : Fin n → ℕ} {len' : Fin n' → ℕ}

/-- A function on a chain that agrees on neighbours is constant. -/
theorem eq_of_neighbours {β : Type*} {j : Fin n} (h : 0 < len j) (F : Fin (len j) → β)
    (hF : ∀ i : ℤ, F (chainIndex h i) = F (chainIndex h (i + 1))) (i l : Fin (len j)) :
    F i = F l := by
  have key : ∀ k : ℤ, F (chainIndex h k) = F (chainIndex h 0) := fun k => by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [← hF, ih]
    | pred k ih => rw [← ih, hF, sub_add_cancel]
  have hi : ∀ i : Fin (len j), chainIndex h (i : ℤ) = i := fun i =>
    Fin.ext (by
      have := i.isLt
      simp [chainIndex, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (i : ℕ))
        (by omega : ((i : ℕ) : ℤ) < len j)])
  rw [← hi i, ← hi l]
  exact (key _).trans (key _).symm

variable {C : Fin n → Prop} {C' : Fin n' → Prop}

/-- **The bijection of the chains.** -/
theorem exists_chainEquiv (hC : ∀ j, C j → 0 < len j) (hC' : ∀ j, C' j → 0 < len' j)
    (e : {p : Σ j, Fin (len j) // C p.1} ≃ {p : Σ j, Fin (len' j) // C' p.1})
    (he : ∀ (j : Fin n) (hj : C j) (i : ℤ),
      (e ⟨⟨j, chainIndex (hC j hj) i⟩, hj⟩).1.1 = (e ⟨⟨j, chainIndex (hC j hj) (i + 1)⟩, hj⟩).1.1)
    (he' : ∀ (j : Fin n') (hj : C' j) (i : ℤ),
      (e.symm ⟨⟨j, chainIndex (hC' j hj) i⟩, hj⟩).1.1 =
        (e.symm ⟨⟨j, chainIndex (hC' j hj) (i + 1)⟩, hj⟩).1.1) :
    ∃ σ : {j // C j} ≃ {j // C' j}, (∀ p, (e p).1.1 = (σ ⟨p.1.1, p.2⟩).1) ∧
      ∀ j, len' (σ j).1 = len j.1 := by
  classical
  have h₁ : ∀ (j : Fin n) (hj : C j) (i l : Fin (len j)),
      (e ⟨⟨j, i⟩, hj⟩).1.1 = (e ⟨⟨j, l⟩, hj⟩).1.1 := fun j hj =>
    eq_of_neighbours (hC j hj) (fun i => (e ⟨⟨j, i⟩, hj⟩).1.1) (he j hj)
  have h₂ : ∀ (j : Fin n') (hj : C' j) (i l : Fin (len' j)),
      (e.symm ⟨⟨j, i⟩, hj⟩).1.1 = (e.symm ⟨⟨j, l⟩, hj⟩).1.1 := fun j hj =>
    eq_of_neighbours (hC' j hj) (fun i => (e.symm ⟨⟨j, i⟩, hj⟩).1.1) (he' j hj)
  let f : {j // C j} → {j // C' j} := fun j =>
    ⟨(e ⟨⟨j.1, ⟨0, hC j.1 j.2⟩⟩, j.2⟩).1.1, (e ⟨⟨j.1, ⟨0, hC j.1 j.2⟩⟩, j.2⟩).2⟩
  have hf : ∀ p, (e p).1.1 = (f ⟨p.1.1, p.2⟩).1 := fun ⟨⟨j, i⟩, hp⟩ => h₁ j hp i _
  let f' : {j // C' j} → {j // C j} := fun j =>
    ⟨(e.symm ⟨⟨j.1, ⟨0, hC' j.1 j.2⟩⟩, j.2⟩).1.1, (e.symm ⟨⟨j.1, ⟨0, hC' j.1 j.2⟩⟩, j.2⟩).2⟩
  have hf' : ∀ p, (e.symm p).1.1 = (f' ⟨p.1.1, p.2⟩).1 := fun ⟨⟨j, i⟩, hp⟩ => h₂ j hp i _
  let σ : {j // C j} ≃ {j // C' j} :=
    { toFun := f
      invFun := f'
      left_inv := fun j => Subtype.ext <| (hf' (e ⟨⟨j.1, ⟨0, hC j.1 j.2⟩⟩, j.2⟩)).symm.trans
        (by rw [Equiv.symm_apply_apply])
      right_inv := fun j => Subtype.ext <| (hf (e.symm ⟨⟨j.1, ⟨0, hC' j.1 j.2⟩⟩, j.2⟩)).symm.trans
        (by rw [Equiv.apply_symm_apply]) }
  refine ⟨σ, hf, fun j => ?_⟩
  have k₁ := (Equiv.subtypeSubtypeEquivSubtype (p := fun p : Σ j, Fin (len j) => C p.1)
    (q := fun p => p.1 = j.1) fun {p} hp => hp ▸ j.2).trans (Equiv.sigmaSubtype j.1)
  have k₂ := (Equiv.subtypeSubtypeEquivSubtype (p := fun p : Σ j, Fin (len' j) => C' p.1)
    (q := fun p => p.1 = (σ j).1) fun {p} hp => hp ▸ (σ j).2).trans (Equiv.sigmaSubtype (σ j).1)
  have k₃ := e.subtypeEquiv (p := fun p => p.1.1 = j.1) (q := fun p => p.1.1 = (σ j).1) fun p => by
    rw [hf p]
    refine ⟨fun h => congrArg (fun x => (σ x).1) (Subtype.ext h : (⟨p.1.1, p.2⟩ : {j // C j}) = j),
      fun h => congrArg Subtype.val (σ.injective (Subtype.ext h))⟩
  simpa using Fintype.card_congr ((k₂.symm.trans k₃.symm).trans k₁)

end LowDimensionalTopology.Fibred
