/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Lemmas.StrandChord.ClosureExpChord
import Canon.Lemmas.StrandChord.GlueBead

/-!
# The twist of a single strand under turning and closing

Turning strands carries a factor on one strand to that factor turned, and keeps the element `R` of
that strand and its powers.  These powers close to the framing series, so factors of this kind on
strands of one circle come out of the closures as one framing series on that circle.

## Main results

* `SkeinStructure.LoopExpansion.glue_turn_mul_pull_beadOn`: a bead comes out of turning strands.
* `SkeinStructure.LoopExpansion.circleClosure_rMatrix_zpow`: powers of `R` close to framing series.
* `SkeinStructure.LoopExpansion.closures_component_glue_mul_selfTwists`: twists of single strands
  on one circle come out of the closures.
-/

open StrandChord GradedCompletion
open StrandChord.CompletedChordAlgebra (glue pull rMatrix halfChord)
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **A bead comes out of turning strands**, turned with its strand. -/
theorem glue_turn_mul_pull_beadOn (u : ι → Bool) (a : ι) (X : CompletedChordAlgebra R ι)
    (b : CompletedChordAlgebra R (Fin 1)) :
    glue R (fun x => (x, 0)) u (X * pull R (beadOn a) b) =
      glue R (fun x => (x, 0)) u X *
        pull R (beadOn a) (glue R (fun x => (x, 0)) (fun _ => u a) b) := by
  have hb : glue R (fun x => (x, 0)) u (pull R (beadOn a) b) =
      pull R (beadOn a) (glue R (fun x : Fin 1 => (x, 0)) (fun _ => u a) b) := by
    refine (CompletedChordAlgebra.pull_glue R (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => (Prod.mk.inj h).1) (fun x i h => ?_) (fun i x h => ⟨x, h, rfl⟩) b).symm
    by_cases hx : x = a
    · exact ⟨h, rfl, by rw [hx]⟩
    · exact absurd h (by simp [beadOn, hx])
  rw [← hb]
  cases hu : u a with
  | false =>
    exact CompletedChordAlgebra.glue_mul_of_first (fun _ _ h => (Prod.mk.inj h).1)
      (fun e he => ⟨(Set.mem_singleton_iff.1 he).symm ▸ hu, fun _ hne h => absurd h hne⟩) X
      (CompletedChordAlgebra.supportedOn_pull_beadOn a b)
  | true =>
    rw [CompletedChordAlgebra.glue_mul_of_last_turned (fun _ _ h => (Prod.mk.inj h).1)
      (fun e he => ⟨(Set.mem_singleton_iff.1 he).symm ▸ hu, fun _ hne h => absurd h hne⟩) X
      (CompletedChordAlgebra.supportedOn_pull_beadOn a b), hb]
    exact (CompletedChordAlgebra.commute_pull_beadOn a _ _).eq.symm

variable [Algebra ℚ R]

/-- Turning keeps the powers of the element `R` of one strand. -/
theorem glue_turn_rMatrix_zpow (v : Bool) (n : ℤ) :
    glue R (fun x : Fin 1 => (x, 0)) (fun _ => v) (rMatrix R 0 0 ^ n).val =
      (rMatrix R 0 0 ^ n).val := by
  cases v with
  | false => exact CompletedChordAlgebra.glue_self R _ _
  | true =>
    have hcomm : ∀ x y : CompletedChordAlgebra R (Fin 1), x * y = y * x := fun x y => by
      have h := (CompletedChordAlgebra.commute_pull_beadOn (0 : Fin 1) x y).eq
      rw [show beadOn (0 : Fin 1) = some from
          funext fun a => by simp [beadOn, Subsingleton.elim a 0],
        CompletedChordAlgebra.pull_some] at h
      exact h.symm
    set f : CompletedChordAlgebra R (Fin 1) →* CompletedChordAlgebra R (Fin 1) :=
      { toFun := glue R (fun x : Fin 1 => (x, 0)) fun _ => true
        map_one' := CompletedChordAlgebra.glue_turnAll_one
        map_mul' := fun x y => (CompletedChordAlgebra.glue_turnAll_mul x y).trans (hcomm _ _) }
    have hhalf : glue R (fun x : Fin 1 => (x, 0)) (fun _ => true) (halfChord R 0 0) =
        halfChord R 0 0 := by
      refine GradedCompletion.ext fun d => ?_
      rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_halfChord]
      split_ifs
      · rw [map_smul, ChordAlgebra.glue_of R (fun _ _ h => (Prod.mk.inj h).1),
          show (Diagram.chord (0 : Fin 1) 0).glue (fun x => (x, 0)) (fun _ => true) =
            Diagram.chord 0 0 by decide,
          show (Diagram.chord (0 : Fin 1) 0).glueSign (fun _ => true) = 1 by decide, one_smul]
      · exact map_zero _
    have hfix : Units.map f (rMatrix R 0 0) = rMatrix R 0 0 := by
      refine Units.ext (GradedCompletion.ext fun d => ?_)
      change component _ d (glue R _ _ (exp (halfChord R 0 0))) =
        component _ d (exp (halfChord R 0 0))
      rw [CompletedChordAlgebra.component_glue, component_exp, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, ← CompletedChordAlgebra.component_glue,
        CompletedChordAlgebra.glue_turnAll_pow, hhalf]
    exact congrArg Units.val ((map_zpow (Units.map f) _ n).trans (by rw [hfix]))

/-- The powers of the element `R` of one strand are exponentials of its chord. -/
theorem val_rMatrix_zpow (n : ℤ) :
    (rMatrix R (0 : Fin 1) 0 ^ n).val = exp (algebraMap ℚ R ((n : ℚ) / 2) •
      CompletedChordAlgebra.ofDiagram R (Diagram.chord (0 : Fin 1) 0)) := by
  have h0 : ∀ c : R, component (ChordAlgebra.degreePart R (Fin 1)) 0
      (c • CompletedChordAlgebra.ofDiagram R (Diagram.chord (0 : Fin 1) 0)) = 0 := fun c => by
    rw [map_smul, component_zero_ofDiagram_chord, smul_zero]
  induction n with
  | zero => simp [exp_zero]
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change _ * exp (halfChord R 0 0) = _
    rw [CompletedChordAlgebra.halfChord,
      ← exp_add (h0 _) (h0 _) (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
      ← map_add]
    congr 3
    push_cast
    ring
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * exp (-halfChord R 0 0) = _
    rw [CompletedChordAlgebra.halfChord, ← neg_smul, ← map_neg,
      ← exp_add (h0 _) (h0 _) (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
      ← map_add]
    congr 3
    push_cast
    ring

/-- **The powers of the element `R` of one strand close to framing series.** -/
theorem circleClosure_rMatrix_zpow (n : ℤ) :
    circleClosure R (rMatrix R (0 : Fin 1) 0 ^ n).val =
      framingSeries R (algebraMap ℚ R ((n : ℚ) / 2)) := by
  funext d
  refine Subtype.ext ?_
  rw [circleClosure_apply, framingSeries_apply, val_rMatrix_zpow, ← one_mul (exp _),
    closure_component_mul_exp_smul_chord, Finset.sum_eq_single (0, d)]
  · rw [component_one, if_pos rfl, ChordAlgebra.closure_single_one, mul_one]
  · intro p hp hne
    rw [component_one, if_neg fun e => hne (Prod.ext e ?_), map_zero, mul_zero, smul_zero]
    simp only [Finset.mem_antidiagonal] at hp
    omega
  · exact fun hd => absurd (Finset.mem_antidiagonal.2 (zero_add d)) hd

/-- Framing series multiply. -/
theorem framingSeries_half_add (m n : ℤ) :
    framingSeries R (algebraMap ℚ R ((m : ℚ) / 2)) *
        framingSeries R (algebraMap ℚ R ((n : ℚ) / 2)) =
      framingSeries R (algebraMap ℚ R (((m + n : ℤ) : ℚ) / 2)) := by
  rw [← circleClosure_rMatrix_zpow, ← circleClosure_rMatrix_zpow, ← circleClosure_mul,
    ← Units.val_mul, ← zpow_add, circleClosure_rMatrix_zpow]

variable {k : ℕ} {u : ι → Bool} {comp : ι → Fin k} {o : Fin k → List ι}

/-- **Twists of single strands on one circle come out of the closures.** The element `R` of the
strand `x.1`, to the power `x.2`, for every item `x` of a list of strands of the circle `c`, gives
the connected sum along `c` with the framing series of half the sum of the powers. -/
theorem closures_component_glue_mul_selfTwists (ho : ∀ t i, t ∈ o i ↔ comp t = i)
    (hnd : ∀ i, (o i).Nodup) (c : Fin k) :
    ∀ (l : List (ι × ℤ)), (∀ x ∈ l, comp x.1 = c) → ∀ (X : CompletedChordAlgebra R ι)
      (G : Space.Completed R k),
      (∀ d, (G d : Space R k) = ChordAlgebra.closures R comp o
        (component (ChordAlgebra.degreePart R ι) d (glue R (fun x => (x, 0)) u X))) →
      ∀ d, ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R ι) d
          (glue R (fun x => (x, 0)) u
            (X * (l.map fun x => pull R (beadOn x.1) (rMatrix R 0 0 ^ x.2).val).prod))) =
        (Space.Completed.connectedSum c
          (framingSeries R (algebraMap ℚ R (((l.map Prod.snd).sum : ℚ) / 2))) G d :
            Space R k) := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ X G hG d
    have h1 : framingSeries R (algebraMap ℚ R ((((0 : ℤ)) : ℚ) / 2)) = 1 := by
      rw [← circleClosure_rMatrix_zpow, zpow_zero, Units.val_one, circleClosure_one]
    simp only [List.map_nil, List.sum_nil, List.prod_nil, mul_one]
    rw [← hG, h1, Space.Completed.connectedSum_one]
  | append_singleton l x ih =>
    intro hl X G hG d
    obtain ⟨G', hG'⟩ : ∃ G' : Space.Completed R k, G' = Space.Completed.connectedSum c
        (framingSeries R (algebraMap ℚ R (((l.map Prod.snd).sum : ℚ) / 2))) G := ⟨_, rfl⟩
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
      glue_turn_mul_pull_beadOn, glue_turn_rMatrix_zpow,
      closures_component_mul_pull_beadOn R ho hnd _ _ _ G' (fun d => by
        rw [hG', ih (fun y hy => hl y (by simp [hy])) X G hG d]),
      hl x (by simp), circleClosure_rMatrix_zpow, hG', ← Space.Completed.connectedSum_mul,
      framingSeries_half_add, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, add_comm]

end SkeinStructure.LoopExpansion

end
