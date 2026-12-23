import Canon.Lemmas.StrandChord.Completed
import Canon.StrandChord.Associator

/-!
# An associator has no part of degree one

A chord joins at most two of three strands, so an element of degree one on three strands that
every deletion of a strand kills is zero.  Strong invertibility says this of the part of degree
one of an associator.

## Main result

* `StrandChord.IsAssociator.component_one_eq_zero`
-/

namespace StrandChord

noncomputable section

variable (R : Type*) [CommRing R]

namespace ChordAlgebra

/-- Emptying a strand keeps the diagrams with one chord that avoid it and kills the others. -/
theorem pull_insertNth_of_degree_one {n : ℕ} (k : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    {u v : Fin (n + 1) × ℕ} (hD : D.chords = {s(u, v)}) :
    pull R (fun a => if a = k then none else some a) (of R _ D) =
      if u.1 = k ∨ v.1 = k then 0 else of R _ D := by
  have huv : u ≠ v := fun h => D.not_isDiag s(u, v) (by simp [hD]) (Sym2.mk_isDiag_iff.2 h)
  have hf : ∀ j : Fin (n + 1),
      Finset.univ.filter (fun a => (if a = k then none else some a) = some j) =
        if j = k then ∅ else {j} := by
    intro j
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a = k <;> by_cases hj : j = k <;> simp_all [eq_comm]
  rw [pull_of, Diagram.sum_map_lifts, hD, Diagram.sum_rawLifts_singleton _ huv, hf, hf]
  by_cases hu : u.1 = k <;> by_cases hv : v.1 = k <;> simp [hu, hv, ← hD, Diagram.ofRaw_chords]

end ChordAlgebra

open GradedCompletion CompletedChordAlgebra

variable {R} [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **An associator has no part of degree one.** -/
theorem IsAssociator.component_one_eq_zero (h : IsAssociator R Φ) :
    component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = 0 := by
  let E : Fin 3 → ChordAlgebra R (Fin 3) →ₐ[R] ChordAlgebra R (Fin 3) :=
    fun k => ChordAlgebra.pull R fun a => if a = k then none else some a
  let P : ChordAlgebra R (Fin 3) →ₗ[R] ChordAlgebra R (Fin 3) :=
    (LinearMap.id - (E 2).toLinearMap).comp
      ((LinearMap.id - (E 1).toLinearMap).comp (LinearMap.id - (E 0).toLinearMap))
  have hd : ∀ k, delete R k Φ = 1 := fun k => by
    fin_cases k
    exacts [h.delete_zero, h.delete_one, h.delete_two]
  have hE : ∀ k, E k (component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ) = 0 := fun k => by
    have h₁ : component (ChordAlgebra.degreePart R (Fin 2)) 1 (delete R k Φ) = 0 := by
      rw [hd, component_one, if_neg one_ne_zero]
    rw [delete, component_pull] at h₁
    have hk : (fun a : Fin 3 => (Fin.insertNth (α := fun _ => Option (Fin 2)) k none
        (fun b => some b) a).bind fun b => some (k.succAbove b)) =
        fun a => if a = k then none else some a := by
      funext a
      rcases Fin.eq_self_or_eq_succAbove k a with rfl | ⟨b, rfl⟩
      · simp
      · simp [Fin.succAbove_ne]
    have h₂ := congrArg (ChordAlgebra.pull R
      (Fin.insertNth (α := fun _ => Option (Fin 2)) k none fun b => some b)) h₁
    rw [ChordAlgebra.pull_pull, hk, map_zero] at h₂
    exact h₂
  have hP : ∀ x ∈ ChordAlgebra.degreePart R (Fin 3) 1, P x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨D, hD, rfl⟩ := hx
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hD
      induction c using Sym2.ind with
      | _ u v =>
        obtain ⟨k, hku, hkv⟩ : ∃ k : Fin 3, u.1 ≠ k ∧ v.1 ≠ k := by
          revert hc; generalize u.1 = i; generalize v.1 = j; intro _; revert i j; decide
        have e : ∀ l, E l (ChordAlgebra.of R _ D) =
            if u.1 = l ∨ v.1 = l then 0 else ChordAlgebra.of R _ D :=
          fun l => ChordAlgebra.pull_insertNth_of_degree_one R l hc
        fin_cases k <;>
          simp [P, e, apply_ite] <;> simp_all
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have hx := hP _ (component_mem 1 Φ)
  revert hE hx
  generalize component (ChordAlgebra.degreePart R (Fin 3)) 1 Φ = x
  intro hE hx
  simpa [P, hE] using hx

end

end StrandChord
