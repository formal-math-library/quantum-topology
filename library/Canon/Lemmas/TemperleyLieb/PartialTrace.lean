/-
The right partial trace on Temperley–Lieb diagrams: bending the last strand and closing it.
-/
import Canon.Lemmas.TemperleyLieb.GramForm
import Canon.Lemmas.TemperleyLieb.MarkovTrace

/-!
# The partial trace

The right partial trace `ptrace δ s` sends a combination of diagrams on `s + 1` strands to one on
`s` strands: the last bottom point is bent to the top and joined to the last top point, and a
closed loop gives a factor `δ`. It is built from bending (`bendLin`) and the reflected bent
identity diagram.

* `stack_tensorPartner_bendPartner`, `compose_bendLin`: bending is natural for stacking below;
* `ptrace_tensorLin_id`: the partial trace of `b ⊗ 1` is `δ • b`;
* `ptrace_compose`: the partial trace is a bimodule map over the morphisms `b ⊗ 1`;
* `ptrace_single_cupCap`: the partial trace of the last generator is the identity;
* `ptrace_wenzl`: the partial trace of one step of Wenzl's recursion;
* `markovTrace_ptrace`: the Markov trace of the partial trace is the Markov trace.
-/

namespace TemperleyLiebB

open Sum

section raw

variable {a s n : ℕ}

/-- Bending commutes with stacking below: stacking a bent pairing on a pairing is bending the
stack on that pairing with one more strand on the right, with the same closed loops. -/
theorem stack_tensorPartner_bendPartner {B : Fin a ⊕ Fin s → Fin a ⊕ Fin s}
    {w : Fin (s + 1) ⊕ Fin n → Fin (s + 1) ⊕ Fin n} (hB : IsPairing B ∅) (hw : IsPairing w ∅) :
    (stack B (bendPartner w)).2 = (stack (tensorPartner B (idPartner 1)) w).2 ∧
      (stack B (bendPartner w)).1 = bendPartner (stack (tensorPartner B (idPartner 1)) w).1 := by
  classical
  have hT := isPairing_tensorPartner hB (isPairing_idPartner 1)
  have hbw := isPairing_bendPartner hw
  have e1 := colMatrix_mul (C := Bool) hB hbw
  have e2 : colMatrix Bool B * colMatrix Bool (bendPartner w) =
      2 ^ (stack (tensorPartner B (idPartner 1)) w).2 •
        colMatrix Bool (bendPartner (stack (tensorPartner B (idPartner 1)) w).1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_bendPartner]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) hT hw)
      (Fin.snoc X (Z (Fin.last n)))) (Fin.init Z)
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1
    rw [← k1]
    simp only [colMatrix_bendPartner, colMatrix_tensorPartner, colMatrix_idPartner]
    have k2 := sum_fin_add_pi (C := Bool) (m := s) (m' := 1) (fun Y₁ Y₂ =>
      colMatrix Bool B X Y₁ *
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ) (fun _ => Z (Fin.last n)) Y₂ *
        colMatrix Bool w (Fin.snoc Y₁ (Y₂ 0)) (Fin.init Z))
    have k3 : ∀ Y : Fin (s + 1) → Bool,
        colMatrix Bool B (fun i => (Fin.snoc X (Z (Fin.last n)) : Fin (a + 1) → Bool)
            (Fin.castAdd 1 i)) (fun j => Y (Fin.castAdd 1 j)) *
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ)
            (fun i => (Fin.snoc X (Z (Fin.last n)) : Fin (a + 1) → Bool) (Fin.natAdd a i))
            (fun j => Y (Fin.natAdd s j)) * colMatrix Bool w Y (Fin.init Z) =
        colMatrix Bool B X (fun j => Y (Fin.castAdd 1 j)) *
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℕ) (fun _ => Z (Fin.last n))
            (fun j => Y (Fin.natAdd s j)) *
          colMatrix Bool w (Fin.snoc (fun j => Y (Fin.castAdd 1 j)) (Y (Fin.natAdd s 0)))
            (Fin.init Z) := by
      intro Y
      have h1 : (fun i => (Fin.snoc X (Z (Fin.last n)) : Fin (a + 1) → Bool) (Fin.castAdd 1 i)) =
          X := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Bool) _ _ i
      have h2 : (fun i : Fin 1 => (Fin.snoc X (Z (Fin.last n)) : Fin (a + 1) → Bool)
          (Fin.natAdd a i)) = fun _ => Z (Fin.last n) := by
        funext i
        have hi : Fin.natAdd a i = Fin.last a := Fin.ext (by simp)
        rw [hi]
        exact Fin.snoc_last (α := fun _ => Bool) _ _
      have h3 : (Fin.snoc (fun j => Y (Fin.castAdd 1 j)) (Y (Fin.natAdd s 0)) :
          Fin (s + 1) → Bool) = Y :=
        Fin.snoc_init_self Y
      rw [h1, h2, h3]
    rw [Finset.sum_congr rfl fun Y _ => k3 Y]
    refine Eq.symm (Eq.trans k2 ?_)
    refine Finset.sum_congr rfl fun Y₁ _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin 1 => Z (Fin.last n))]
    · rw [Matrix.one_apply_eq, mul_one]
    · intro Y₂ _ hne
      rw [Matrix.one_apply_ne (Ne.symm hne), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e1, Fintype.card_bool] at e2
  exact eq_of_pow_smul_colMatrix_eq (isPairing_stack hB hbw)
    (isPairing_bendPartner (isPairing_stack hT hw)) e2

end raw

namespace Diagram

variable {a s n : ℕ}

/-- Bending commutes with stacking below: a bent diagram stacked on a diagram is the bent stack
of the diagram on that diagram with one more strand on the right. -/
theorem comp_bend (B : Diagram a s) (w : Diagram (s + 1) n) :
    B.comp w.bend = ((B.tensor (Diagram.id 1)).comp w).bend :=
  Subtype.ext (stack_tensorPartner_bendPartner B.isPairing w.isPairing).2

/-- Stacking a bent diagram on a diagram closes the same loops as stacking the diagram on that
diagram with one more strand on the right. -/
theorem loops_bend (B : Diagram a s) (w : Diagram (s + 1) n) :
    B.loops w.bend = (B.tensor (Diagram.id 1)).loops w :=
  (stack_tensorPartner_bendPartner B.isPairing w.isPairing).1

end Diagram

section linear

variable {k : Type*} [CommRing k] {a s n : ℕ}

/-- Bending commutes with composition below: a morphism composed with a bent combination is the
bent composite of the morphism with one more strand on the right and the combination. -/
theorem compose_bendLin (δ : k) (b : Diagram a s →₀ k) (w : Diagram (s + 1) n →₀ k) :
    compose δ b (bendLin w) =
      bendLin (compose δ (tensorLin b (Finsupp.single (Diagram.id 1) 1)) w) := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b₁ b₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
    | single e r' =>
      rw [bendLin_single, tensorLin_single_single, compose_single_single, compose_single_single,
        bendLin_single, Diagram.comp_bend, Diagram.loops_bend, mul_one]

/-- Reflection commutes with adding a strand on the right. -/
theorem flipLin_tensorLin_id (x : Diagram a s →₀ k) :
    flipLin (tensorLin x (Finsupp.single (Diagram.id 1) 1)) =
      tensorLin (flipLin x) (Finsupp.single (Diagram.id 1) 1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single d r =>
    rw [tensorLin_single_single, flipLin_single, flipLin_single, tensorLin_single_single,
      Diagram.flip_tensor, Diagram.flip_id]

/-- The bent identity diagram is natural: a morphism with two more strands on the right composed
with it is it composed with the morphism. -/
theorem compose_bend_id_tensorLin (δ : k) (c : Diagram a s →₀ k) :
    compose δ (Finsupp.single (Diagram.id (a + 1)).bend 1)
        (tensorLin (tensorLin c (Finsupp.single (Diagram.id 1) 1))
          (Finsupp.single (Diagram.id 1) 1)) =
      compose δ c (Finsupp.single (Diagram.id (s + 1)).bend 1) := by
  rw [← bendLin_single, compose_bendLin_tensorLin, compose_id_left, ← bendLin_single,
    compose_bendLin, compose_id_right]

/-- The reflected bent identity diagram is natural. -/
theorem compose_tensorLin_flip_bend_id (δ : k) (b : Diagram a s →₀ k) :
    compose δ (tensorLin (tensorLin b (Finsupp.single (Diagram.id 1) 1))
        (Finsupp.single (Diagram.id 1) 1)) (Finsupp.single (Diagram.id (s + 1)).bend.flip 1) =
      compose δ (Finsupp.single (Diagram.id (a + 1)).bend.flip 1) b := by
  have h := congrArg flipLin (compose_bend_id_tensorLin δ (flipLin b))
  rw [flipLin_compose, flipLin_compose, flipLin_tensorLin_id, flipLin_tensorLin_id,
    flipLin_flipLin, flipLin_single, flipLin_single] at h
  exact h

/-- The right partial trace of a combination of diagrams on `s + 1` strands: the last strand is
bent and closed with the reflected bent identity diagram; a closed loop gives a factor `δ`. -/
noncomputable def ptrace (δ : k) (s : ℕ) :
    (Diagram (s + 1) (s + 1) →₀ k) →ₗ[k] (Diagram s s →₀ k) :=
  ((compose δ).flip (Finsupp.single (Diagram.id (s + 1)).bend.flip 1)).comp bendLin

/-- The partial trace as a composite. -/
theorem ptrace_apply (δ : k) (z : Diagram (s + 1) (s + 1) →₀ k) :
    ptrace δ s z = compose δ (bendLin z) (Finsupp.single (Diagram.id (s + 1)).bend.flip 1) :=
  rfl

/-- The partial trace of a morphism with one more strand on the right is the loop value times
the morphism. -/
theorem ptrace_tensorLin_id (δ : k) (b : Diagram s s →₀ k) :
    ptrace δ s (tensorLin b (Finsupp.single (Diagram.id 1) 1)) = δ • b := by
  have h1 : bendLin (tensorLin b (Finsupp.single (Diagram.id 1) (1 : k))) =
      compose δ b (Finsupp.single (Diagram.id (s + 1)).bend 1) := by
    rw [← bendLin_single, compose_bendLin, compose_id_right]
  rw [ptrace_apply, h1, compose_assoc, compose_single_single, Diagram.bend_id_comp_flip,
    Diagram.bend_id_loops_flip, pow_one, one_mul, one_mul, ← Finsupp.smul_single_one, map_smul,
    compose_id_right]

/-- The partial trace is a bimodule map over the morphisms with one more strand on the right. -/
theorem ptrace_compose (δ : k) (b' b : Diagram s s →₀ k) (z : Diagram (s + 1) (s + 1) →₀ k) :
    ptrace δ s (compose δ (tensorLin b' (Finsupp.single (Diagram.id 1) 1))
        (compose δ z (tensorLin b (Finsupp.single (Diagram.id 1) 1)))) =
      compose δ b' (compose δ (ptrace δ s z) b) := by
  rw [ptrace_apply, ← compose_bendLin, ← compose_bendLin_tensorLin, compose_assoc, compose_assoc,
    compose_tensorLin_flip_bend_id, ← compose_assoc (δ := δ) (bendLin z), ← ptrace_apply]

/-- The partial trace of the last generator is the identity. -/
theorem ptrace_single_cupCap (δ : k) (s : ℕ) :
    ptrace δ (s + 1) (Finsupp.single (Diagram.cupCap s (Nat.lt_succ_self (s + 1))) 1) =
      Finsupp.single (Diagram.id (s + 1)) 1 := by
  rw [ptrace_apply, bendLin_single, compose_single_single, Diagram.bend_cupCap_comp_flip,
    Diagram.bend_cupCap_loops_flip, pow_zero, mul_one, mul_one]

/-- The partial trace of one step of Wenzl's recursion: if `J` is an idempotent on `s + 1`
strands, then the partial trace of `J ⊗ 1 - c • (J ⊗ 1) e (J ⊗ 1)`, with `e` the last
generator, is `(δ - c) • J`. -/
theorem ptrace_wenzl (δ c : k) (J : Diagram (s + 1) (s + 1) →₀ k) (hJ : compose δ J J = J) :
    ptrace δ (s + 1) (tensorLin J (Finsupp.single (Diagram.id 1) 1) -
        c • compose δ (tensorLin J (Finsupp.single (Diagram.id 1) 1))
          (compose δ (Finsupp.single (Diagram.cupCap s (Nat.lt_succ_self (s + 1))) 1)
            (tensorLin J (Finsupp.single (Diagram.id 1) 1)))) = (δ - c) • J := by
  rw [map_sub, map_smul, ptrace_tensorLin_id, ptrace_compose, ptrace_single_cupCap,
    compose_id_left, hJ, sub_smul]

end linear

section markov

variable {s : ℕ}

/-- The closure of a pairing, computed by closing the last strand first: bend the last strand
and close it with the reflected bent identity pairing, then close the remaining strands. -/
theorem closureLoops_eq_stack_bendPartner {a : Fin (s + 1) ⊕ Fin (s + 1) →
    Fin (s + 1) ⊕ Fin (s + 1)}
    (ha : IsPairing a ∅) :
    closureLoops a =
      (stack (bendPartner a) (flipPartner (bendPartner (idPartner (s + 1))))).2 +
        closureLoops (stack (bendPartner a) (flipPartner (bendPartner (idPartner (s + 1))))).1 := by
  classical
  have hba := isPairing_bendPartner ha
  have hκ := isPairing_flipPartner (isPairing_bendPartner (isPairing_idPartner (s + 1)))
  have hP := isPairing_stack hba hκ
  have e1 := colMatrix_mul (C := Bool) hba hκ
  -- the diagonal entries of the product
  have e2 : ∀ X : Fin s → Bool,
      (colMatrix Bool (bendPartner a) *
        colMatrix Bool (flipPartner (bendPartner (idPartner (s + 1))))) X X =
      ∑ Y₂ : Fin 1 → Bool, colMatrix Bool a (Fin.snoc X (Y₂ 0)) (Fin.snoc X (Y₂ 0)) := by
    intro X
    rw [Matrix.mul_apply, colMatrix_flipPartner]
    simp only [Matrix.transpose_apply, colMatrix_bendPartner, colMatrix_idPartner]
    have k2 := sum_fin_add_pi (C := Bool) (m := s + 1) (m' := 1) (fun Y₁ Y₂ =>
      colMatrix Bool a (Fin.snoc X (Y₂ 0)) Y₁ *
        (1 : Matrix (Fin (s + 1) → Bool) (Fin (s + 1) → Bool) ℕ) (Fin.snoc X (Y₂ 0)) Y₁)
    refine Eq.trans k2 ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y₂ _ => ?_
    rw [Finset.sum_eq_single (Fin.snoc X (Y₂ 0))]
    · rw [Matrix.one_apply_eq, mul_one]
    · intro Y₁ _ hne
      rw [Matrix.one_apply_ne (Ne.symm hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- summing over the diagonal
  have e3 : ∑ X : Fin s → Bool, (colMatrix Bool (bendPartner a) *
        colMatrix Bool (flipPartner (bendPartner (idPartner (s + 1))))) X X =
      ∑ W : Fin (s + 1) → Bool, colMatrix Bool a W W := by
    rw [Finset.sum_congr rfl fun X _ => e2 X]
    have k := sum_fin_add_pi (C := Bool) (m := s) (m' := 1) (fun X Y₂ =>
      colMatrix Bool a (Fin.snoc X (Y₂ 0)) (Fin.snoc X (Y₂ 0)))
    rw [← k]
    refine Finset.sum_congr rfl fun W _ => ?_
    have hW : (Fin.snoc (fun i => W (Fin.castAdd 1 i)) (W (Fin.natAdd s 0)) : Fin (s + 1) → Bool) =
        W := Fin.snoc_init_self W
    rw [hW]
  rw [e1] at e3
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_colMatrix_diag ha,
    sum_colMatrix_diag hP, Fintype.card_bool, ← pow_add] at e3
  exact (Nat.pow_right_injective (le_refl 2) e3).symm

/-- The closure of a diagram, computed by closing the last strand first. -/
theorem Diagram.closureLoops_eq_bend (d : Diagram (s + 1) (s + 1)) :
    d.closureLoops = d.bend.loops (Diagram.id (s + 1)).bend.flip +
      (d.bend.comp (Diagram.id (s + 1)).bend.flip).closureLoops :=
  closureLoops_eq_stack_bendPartner d.isPairing

variable {k : Type*} [CommRing k]

/-- **Markov property.** The Markov trace of the partial trace of a combination of diagrams is
its Markov trace. -/
theorem markovTrace_ptrace (δ : k) (a : Diagram (s + 1) (s + 1) →₀ k) :
    markovTrace k δ s (ptrace δ s a) = markovTrace k δ (s + 1) a := by
  have key : ∀ a : Diagram (s + 1) (s + 1) →₀ k,
      (Finsupp.lift k k (Diagram s s) fun d => δ ^ d.closureLoops) (ptrace δ s a) =
        (Finsupp.lift k k (Diagram (s + 1) (s + 1)) fun d => δ ^ d.closureLoops) a := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single d r =>
      rw [ptrace_apply, bendLin_single, compose_single_single]
      simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_mul, smul_eq_mul]
      rw [Diagram.closureLoops_eq_bend d, pow_add]
      ring
  exact key a

end markov

end TemperleyLiebB
