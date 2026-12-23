/-
The element of a ring round one strand, closed on the two sides of the ring.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Value
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.RingBundle
import Canon.Lemmas.StrandChord.ClosuresTurn

/-!
# A ring round a strand, closed

The element of a ring round one strand lives on three places: the strand and the two sides of the
ring.  With the side directed upwards turned, and the two sides joined to a circle, its closure is
that of the element of a ring put round a strand of a diagram, which lives on the fifteen strands
of five cuts.

## Main results

* `SkeinStructure.LoopExpansion.closures_ringComposite`: the two closures agree.
* `SkeinStructure.LoopExpansion.combinatorialIntegral_hopfRing_apply`: so the integral of the ring
  round the planar unknot is the closure of the element of a ring round one strand.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix SupportedOn)
open Kontsevich

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

omit [Algebra ℚ R] in
/-- Gluing strands onto other strands, one piece each and none turned, is cabling along the
inverse map. -/
theorem glue_single_eq_pull {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ] {e : ι → κ}
    {f : κ → Option ι} (hf : ∀ k i, f k = some i ↔ e i = k) (c : κ → ℕ)
    (x : CompletedChordAlgebra R ι) :
    glue R (fun s => (e s, c (e s))) (fun _ => false) x = pull R f x := by
  rw [← CompletedChordAlgebra.glue_self R c (pull R f x),
    CompletedChordAlgebra.glue_pull_of_injective hf (fun a b h => (Prod.mk.inj h).1)]

/-- The crossing element on the first two of three strands. -/
theorem rMatrix_eq_pullU_crossElement :
    rMatrix R (0 : Fin 3) 1 = pullU R ![some 0, some 1, none] (crossElement R true) := by
  rw [crossElement, if_pos rfl]
  exact (pullU_rMatrix_of_filter R _ (by decide) (by decide) (by decide)).symm

/-- The three places of a cut of a ring, as strand, left side and right side. -/
def ringPlace (x : Fin 5 × Fin 3) : Fin 3 :=
  if x.1 = 2 then ![1, 0, 2] x.2 else x.2

/-- The five cuts of a ring glued to three strands give the element of a ring round one strand. -/
theorem glue_prod_ringFactor (h : IsAssociator R Φ) :
    glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false)
        (List.ofFn fun a => pull R (ringSlot a) (ringFactor R Φ a)).prod =
      (ringElement h true).val := by
  have hp : Function.Injective fun x : Fin 5 × Fin 3 => (ringPlace x, 4 - (x.1 : ℕ)) := by
    unfold Function.Injective
    decide
  have hsup : ∀ a y, SupportedOn R {x : Fin 5 × Fin 3 | x.1 = a}
      (pull R (ringSlot a) y) := fun a y =>
    (CompletedChordAlgebra.supportedOn_pull _ y).mono fun x hx => by
      simp only [Set.mem_ofPred_eq, ringSlot] at hx ⊢
      by_contra hne
      exact hx (if_neg hne)
  have hsup' : ∀ (a : Fin 5) y, ∀ S : Set (Fin 5 × Fin 3), (∀ x, x.1 = a → x ∈ S) →
      SupportedOn R S (pull R (ringSlot a) y) := fun a y S hS => (hsup a y).mono fun x hx => hS x hx
  have hone : ∀ a : Fin 5, ∀ y, a ≠ 2 →
      glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false)
        (pull R (ringSlot a) y) = y := by
    intro a y ha
    rw [CompletedChordAlgebra.glue_pull_of_injective (e := fun i => (a, i))
      (fun k i => ringSlot_eq_some_iff.trans eq_comm) hp]
    simp only [ringPlace, ha, if_false]
    exact CompletedChordAlgebra.glue_self R (fun _ => 4 - (a : ℕ)) y
  have htwo : glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false)
      (pull R (ringSlot 2) (rMatrix R (0 : Fin 3) 1).val) = (rMatrix R (0 : Fin 3) 1).val := by
    rw [CompletedChordAlgebra.glue_pull_of_injective (e := fun i => ((2 : Fin 5), i))
      (fun k i => ringSlot_eq_some_iff.trans eq_comm) hp]
    simp only [ringPlace, if_true]
    rw [glue_single_eq_pull (e := ![1, 0, 2]) (f := ![some 1, some 0, some 2]) (by decide)
      (fun _ => 4 - ((2 : Fin 5) : ℕ))]
    refine congrArg Units.val (show pullU R ![some 1, some 0, some 2] (rMatrix R (0 : Fin 3) 1) =
      rMatrix R (0 : Fin 3) 1 from ?_)
    exact (pullU_rMatrix_of_filter R _ (by decide) (a := 1) (b := 0) (by decide)
      (by decide)).trans (rMatrix_comm R (by decide))
  have hsplit : ∀ (a : Fin 5) (y : CompletedChordAlgebra R (Fin 3))
      (z : CompletedChordAlgebra R (Fin 5 × Fin 3)),
      SupportedOn R {x | a < x.1} z →
      glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false)
          (pull R (ringSlot a) y * z) =
        glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false) (pull R (ringSlot a) y) *
          glue R (fun x => (ringPlace x, 4 - (x.1 : ℕ))) (fun _ => false) z := by
    intro a y z hz
    refine CompletedChordAlgebra.glue_mul_of_supportedOn hp (fun x hx x' hx' _ => Or.inl ?_)
      (hsup a y) hz
    simp only [Set.mem_ofPred_eq] at hx hx'
    have := x'.1.isLt
    subst hx
    simp only
    omega
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, ringFactor,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one, map_one, mul_one]
  rw [show (Fin.succ (Fin.succ (1 : Fin 3)) : Fin 5) = 3 from rfl,
    show (Fin.succ (1 : Fin 4) : Fin 5) = 2 from rfl]
  have h3 : ∀ y, SupportedOn R {x : Fin 5 × Fin 3 | (2 : Fin 5) < x.1}
      (pull R (ringSlot 3) y) := fun y => hsup' 3 y _ fun x hx => by simp [hx]
  have h2 : ∀ y, SupportedOn R {x : Fin 5 × Fin 3 | (1 : Fin 5) < x.1}
      (pull R (ringSlot 2) y) := fun y => hsup' 2 y _ fun x hx => by simp [hx]
  have h1 : ∀ y, SupportedOn R {x : Fin 5 × Fin 3 | (0 : Fin 5) < x.1}
      (pull R (ringSlot 1) y) := fun y => hsup' 1 y _ fun x hx => by simp [hx]
  have lift : ∀ {a b : Fin 5}, a ≤ b → ∀ {z}, SupportedOn R {x : Fin 5 × Fin 3 | b < x.1} z →
      SupportedOn R {x : Fin 5 × Fin 3 | a < x.1} z := fun hab _ hz =>
    hz.mono fun x hx => lt_of_le_of_lt hab hx
  rw [hsplit 0 _ _ ((h1 _).mul ((lift (by decide) (h2 _)).mul (lift (by decide) (h3 _)))),
    hsplit 1 _ _ ((h2 _).mul (lift (by decide) (h3 _))), hsplit 2 _ _ (h3 _),
    hone 0 _ (by decide), hone 1 _ (by decide), hone 3 _ (by decide), htwo]
  rw [ringElement, map_mul, ← rMatrix_eq_pullU_crossElement]
  simp only [Units.val_mul, mul_assoc]
  congr 3
  exact Ring.inverse_unit h.unit

/-- **The ring closed**: the closure of the element of a ring put round a strand of a diagram is
that of the element of a ring round one strand, its upward side turned and its two sides joined
to the second circle. -/
theorem closures_ringComposite (h : IsAssociator R Φ) (d : ℕ) :
    ChordAlgebra.closures R ringComponent ringAlong
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 5 × Fin 3)) d
          (ringComposite Φ)) =
      ChordAlgebra.closures R (![0, 1, 1] : Fin 3 → Fin 2) ![[0], [1, 2]]
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d
          (glue R (fun a : Fin 3 => (a, 0)) ![false, false, true] (ringElement h true).val)) := by
  have hq : Function.Injective fun x : Fin 5 × Fin 3 =>
      (ringPlace x, if x.2 = 2 then (x.1 : ℕ) else 4 - (x.1 : ℕ)) := by
    unfold Function.Injective
    decide
  have hp : Function.Injective fun x : Fin 5 × Fin 3 => (ringPlace x, 4 - (x.1 : ℕ)) := by
    unfold Function.Injective
    decide
  rw [← glue_prod_ringFactor h, CompletedChordAlgebra.glue_glue R hp
      (fun a b hab => (Prod.mk.inj hab).1) _ _ hq (t := ringTurn) (by decide) (by decide)
      (by decide), ringComposite, CompletedChordAlgebra.component_glue,
    CompletedChordAlgebra.component_glue]
  exact (ChordAlgebra.closures_glue_turn R hq (comp := ringComponent) (o := ringAlong)
    (by decide) (by decide) (by decide) (by decide) _ _).symm

/-- **The integral of the ring round the planar unknot** is the closure of the element of a ring
round one strand. -/
theorem combinatorialIntegral_hopfRing_apply (h : IsAssociator R Φ) (d : ℕ) :
    (ParenthesizedDiagram.hopfRing.combinatorialIntegral Φ d : ChordDiagram.Space R 2) =
      ChordAlgebra.closures R (![0, 1, 1] : Fin 3 → Fin 2) ![[0], [1, 2]]
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) d
          (glue R (fun a : Fin 3 => (a, 0)) ![false, false, true] (ringElement h true).val)) := by
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures R ringComponent ringAlong
    (ringComposite Φ)
  rw [ParenthesizedDiagram.combinatorialIntegral_hopfRing hG, hG, closures_ringComposite h]

end SkeinStructure.LoopExpansion

end
