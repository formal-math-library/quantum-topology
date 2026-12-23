/-
The partial trace of a crossing of cables.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableSlide
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands
import Canon.Lemmas.StatementNotions.ColouredTangle.TraceClasses

/-!
# The trace of a crossing of cables

A crossing of two cables with the strands of the second one traced is a full twist on the strands
of the first one, moved in the quantum degree.  The strands are traced one at a time: each closes
one crossing with its neighbour, and what is left of its crossings with the first cable slides
through to the bottom.

## Main definitions

* `StatementNotions.ColouredTangle.letter`: the crossings of one kind as invertible classes.

## Main results

* `StatementNotions.ColouredTangle.partialTrace_blockProd`: the trace of a crossing of cables.
-/

open BarNatan CategoryTheory ArtinFamily

noncomputable section

namespace StatementNotions

namespace ColouredTangle

variable {R : Type} [CommRing R]

/-- A homomorphism that respects the first members of two families respects the crossing of two
cables. -/
theorem map_blockProd {G H : Type*} [Group G] [Group H] (φ : G →* H) {s : ℕ → G} {t : ℕ → H}
    {m n : ℕ} (h : ∀ i, i + 1 < m + n → φ (s i) = t i) : φ (blockProd s m n) = blockProd t m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : ∀ k ≤ n, φ (descProd (shift m s) k) = descProd (shift m t) k := fun k hk => by
      induction k with
      | zero => simp
      | succ k ihk => rw [descProd_succ, map_mul, ihk (by omega), descProd_succ, shift_apply,
          shift_apply, h _ (by omega)]
    rw [blockProd_succ_left, map_mul, ih fun i hi => h i (by omega), hd n le_rfl,
      blockProd_succ_left]

/-- The same for ascending products. -/
theorem map_ascProd {G H : Type*} [Group G] [Group H] (φ : G →* H) {s : ℕ → G} {t : ℕ → H} {k : ℕ}
    (h : ∀ i < k, φ (s i) = t i) : φ (Garside.ascProd s k) = Garside.ascProd t k := by
  induction k with
  | zero => exact map_one φ
  | succ k ih => rw [Garside.ascProd_succ, map_mul, ih fun i hi => h i (by omega),
      Garside.ascProd_succ, h k (by omega)]

variable (R) in
/-- The crossings of the kind `o` on `N` strands as invertible classes. -/
def letter (o : Bool) (N i : ℕ) : (StackClass R N)ˣ :=
  bif o then (letterMoves R N).unit i else ((letterMoves R N).unit i)⁻¹

/-- The value of a crossing. -/
theorem val_letter (o : Bool) {N : ℕ} (i : Fin (N - 1)) :
    (letter R o N i : StackClass R N) = StackClass.mk (signedLetter R (i, o)) := by
  cases o
  · exact (letterMoves R N).val_inv_unit i
  · exact (letterMoves R N).val_unit i

/-- The crossings satisfy the braid relations. -/
theorem letter_rel (o : Bool) (N : ℕ) : Rel (letter R o N) (N - 1) := by
  cases o
  · exact (letterMoves R N).rel.inv
  · exact (letterMoves R N).rel

/-- The crossing of the first two cables. -/
theorem cableUnit_eq (o : Bool) {m N : ℕ} (h : m + m ≤ N) :
    (letterMoves R N).cableUnit m 0 o = blockProd (letter R o N) m m := by
  have e : ∀ s : ℕ → (StackClass R N)ˣ, blockProd s m m = cableGen s m 0 := fun s => by
    rw [cableGen_def, Nat.mul_zero, shift_zero]
  rw [e]
  cases o
  · exact ((letterMoves R N).rel.inv_cableGen (by omega)).symm
  · rfl

/-- Crossings with more strands. -/
theorem map_pad_letter (o : Bool) {N : ℕ} (l : ℕ) {i : ℕ} (h : i + 1 < N) :
    Units.map (pad l) (letter R o N i) = letter R o (N + l) i :=
  Units.ext ((congrArg (pad l) (val_letter o ⟨i, by omega⟩)).trans
    ((pad_letter l (i := ⟨i, by omega⟩) (j := ⟨i, by omega⟩) rfl o).trans
      (val_letter o ⟨i, by omega⟩).symm))

variable (R) in
/-- **The crossing of a cable with `n` strands that are traced**: `n` equal parts of a full twist,
moved in the quantum degree. -/
theorem partialTrace_blockProd (o : Bool) (m n : ℕ) :
    partialTrace n ((blockProd (letter R o (m + 1 + n)) (m + 1) n : (StackClass R (m + 1 + n))ˣ) :
        StackClass R (m + 1 + n)) =
      quantumClass R (m + 1) (n * bif o then 1 else -1) *
        (Garside.ascProd (letter R o (m + 1)) m ^ n : (StackClass R (m + 1))ˣ) := by
  set d : ℤ := bif o then 1 else -1
  induction n with
  | zero => simp [partialTrace_zero, quantumClass_zero]
  | succ n ih =>
    let s := letter R o (m + 1 + n)
    let B := blockProd s (m + 1) n
    let A := Garside.ascProd (shift n s) m
    let T := Garside.ascProd (letter R o (m + 1)) m
    have hA : Units.map (pad 1) A = Garside.ascProd (shift n (letter R o (m + 1 + n + 1))) m :=
      map_ascProd _ fun i hi => map_pad_letter o 1 (by omega)
    have hB : Units.map (pad 1) B = blockProd (letter R o (m + 1 + n + 1)) (m + 1) n :=
      map_blockProd _ fun i hi => map_pad_letter o 1 hi
    have hs : Units.map (pad n) T = Garside.ascProd s m :=
      map_ascProd _ fun i hi => map_pad_letter o n (by omega)
    have hAB : A * B = B * Units.map (pad n) T := by
      rw [hs]
      exact (letter_rel o _).ascProd_mul_blockProd (by omega) (by omega)
    have h : blockProd (letter R o (m + 1 + n + 1)) (m + 1) (n + 1) =
        Units.map (pad 1) A * letter R o (m + 1 + n + 1) (n + m) * Units.map (pad 1) B := by
      rw [(letter_rel o _).blockProd_succ_right (by omega), Garside.ascProd_succ, hA, hB]
      rfl
    have hl := val_letter (R := R) o (N := m + 1 + n + 1) ⟨n + m, by omega⟩
    have h₁ : partialTrace 1 ((blockProd (letter R o (m + 1 + n + 1)) (m + 1) (n + 1) :
        (StackClass R (m + 1 + n + 1))ˣ) : StackClass R (m + 1 + n + 1)) =
        pad n (quantumClass R (m + 1) d) * (B * pad n (T : StackClass R (m + 1))) := by
      rw [h, Units.val_mul, Units.val_mul, hl]
      refine (partialTrace_mul_pad 1 _ (B : StackClass R (m + 1 + n))).trans ?_
      refine (congrArg (· * (B : StackClass R (m + 1 + n)))
        ((partialTrace_pad_mul 1 (A : StackClass R _) _).trans (congrArg _ (partialTrace_letter
          (i := ⟨n + m, by omega⟩) (show n + m + 1 = m + 1 + n by omega) o)))).trans ?_
      rw [pad_quantumClass, ← (quantumClass_commute d _).eq, mul_assoc]
      exact congrArg (_ * ·) (congrArg Units.val hAB)
    refine (partialTrace_succ n _).trans ((congrArg (partialTrace n) h₁).trans ?_)
    rw [partialTrace_pad_mul, partialTrace_mul_pad, ih, pow_succ, Units.val_mul, mul_assoc,
      ← mul_assoc, ← quantumClass_add]
    congr 2
    push_cast
    ring

section Killed

variable [Nontrivial R] {N : ℕ} {x : StackClass R N} (hx : ∀ i, i + 1 < N → x.KilledAt i)

include hx in
/-- **A crossing is absorbed** by what all caps kill. -/
theorem letter_mul (o : Bool) {i : ℕ} (hi : i + 1 < N) :
    (letter R o N i : StackClass R N) * x = x := by
  have h : (letter R true N i : StackClass R N) * x = x := by
    obtain ⟨X⟩ := x
    obtain ⟨⟨p, z⟩, hp, hs, hz, hy⟩ := exists_identity_crossingComplex R i hi
    obtain rfl : p = 0 := hp
    rw [val_letter true ⟨i, by omega⟩]
    refine StackClass.mk_eq_mk.2 ((signedLetter R (⟨i, by omega⟩, true)).nonempty_stack_of_arcs X
      (fun p hp => HomologicalComplex.isZero_double_X _
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) p (by omega) (by omega))
      ⟨z, hs, hz, fun y hne => ?_⟩)
    obtain ⟨a, b, hab⟩ := (hy y hne).2.both.1
    obtain ⟨j, hj, harc⟩ :=
      (((crossingComplex R i hi).X y.1).X y.2).smoothing.toDiagram.2.exists_inl_succ hab
    exact ⟨j, hj, StackClass.killedAt_mk.1 (hx j hj), harc⟩
  cases o
  · exact (Units.inv_mul_eq_iff_eq_mul (letter R true N i)).2 h.symm
  · exact h

include hx in
/-- Products of crossings of one kind are absorbed as well. -/
theorem ascProd_pow_mul (o : Bool) {k : ℕ} (hk : k < N) (n : ℕ) :
    ((Garside.ascProd (letter R o N) k ^ n : (StackClass R N)ˣ) : StackClass R N) * x = x := by
  have h : ∀ k < N, ((Garside.ascProd (letter R o N) k : (StackClass R N)ˣ) : StackClass R N) * x =
      x := fun k hk => by
    induction k with
    | zero => exact one_mul x
    | succ k ih => rw [Garside.ascProd_succ, Units.val_mul, mul_assoc, letter_mul hx o hk,
        ih (by omega)]
  induction n with
  | zero => exact one_mul x
  | succ n ih => rw [pow_succ, Units.val_mul, mul_assoc, h k hk, ih]

end Killed

section Cable

variable [Nontrivial R] {m : ℕ} {x : StackClass R m} (hx : ∀ i, i + 1 < m → x.KilledAt i)

include hx in
/-- **The crossing of a cable with itself** after a turn of the cable is absorbed by what all caps
kill, up to a move in the quantum degree. -/
theorem partialTrace_cableUnit_mul (o : Bool) (hL : LetterMoves R (m + m)) :
    partialTrace m (hL.cableUnit m 0 o : StackClass R (m + m)) * x =
      quantumClass R m (m * bif o then 1 else -1) * x := by
  rcases m with - | m
  · rw [show hL.cableUnit 0 0 o = 1 by cases o <;> simp [LetterMoves.cableUnit, cableGen_def],
      Units.val_one]
    simp [partialTrace_zero, quantumClass_zero]
  · rw [cableUnit_eq o le_rfl, partialTrace_blockProd, mul_assoc,
      ascProd_pow_mul hx o m.lt_succ_self]

end Cable

end ColouredTangle

end StatementNotions

end
