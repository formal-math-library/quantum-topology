/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.ZeroFramed

/-!
# The rings of a value on edges with beads

A series on circles that is the value on edges of a product with the factors of rings, with one
bead joined to each circle, is the value on edges of the product in which every ring's factor takes
its bead, and the knot keeps its own.  So its pairing at all rings is that of these factors.

## Main results

* `SkeinStructure.LoopExpansion.factorsProd_mul_bead`: the beads of the rings go to their factors.
* `SkeinStructure.LoopExpansion.circlesPairing_foldr_connectedSum`: the pairing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {ι : Type} [DecidableEq ι] [Fintype ι] {m : ℕ}
  {L : List (CompletedChordAlgebra k ι ⊕ Fin m)}
  (hL : ∀ i : Fin m, ∃ L₁ L₂, L = L₁ ++ Sum.inr i :: L₂ ∧
    Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂)

omit [CharZero k] in
include hL in
/-- Beads commute with everything, so the beads of the rings go to the factors of the rings. -/
theorem factorsProd_mul_bead (Y : Fin m → CompletedChordAlgebra k ι) (t : Fin m → ι)
    (b : Fin m → CompletedChordAlgebra k (Fin 1)) :
    factorsProd L (fun i => Y i * CompletedChordAlgebra.pull k (beadOn (t i)) (b i)) =
      factorsProd L Y *
        ((List.finRange m).map fun i => CompletedChordAlgebra.pull k (beadOn (t i))
            (b i)).prod := by
  set β := fun i => CompletedChordAlgebra.pull k (beadOn (t i)) (b i)
  have key : ∀ l : List (Fin m), l.Nodup →
      factorsProd L (fun j => if j ∈ l then Y j * β j else Y j) =
        factorsProd L Y * (l.map β).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro hl
      obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
      set Z := fun j => if j ∈ l then Y j * β j else Y j with hZ
      obtain ⟨L₁, L₂, -, -, hP⟩ := exists_factorsProd_eq hL i Z
      have e : (fun j => if j ∈ i :: l then Y j * β j else Y j) =
          Function.update Z i (Z i * β i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hZ, hi]
        · simp [hZ, hj]
      have h1 := hP (Z i)
      rw [Function.update_eq_self] at h1
      have hc : ∀ X, Commute (β i) X := fun X =>
          (CompletedChordAlgebra.commute_pull_beadOn _ _ X).symm
      rw [e, hP, List.map_cons, List.prod_cons, (hc (l.map β).prod).eq,
          ← mul_assoc (factorsProd L Y),
        ← ih hl, h1]
      simp only [mul_assoc, (hc (factorsProd L₂ Z)).eq]
  have h := key (List.finRange m) (List.nodup_finRange m)
  simpa only [List.mem_finRange, if_true] using h

variable {u : ι → Bool} {comp : ι → Fin (m + 1)} {o : Fin (m + 1) → List ι}
  (ho : ∀ t i, t ∈ o i ↔ comp t = i) (hnd : ∀ i, (o i).Nodup)
  {s : Fin (m + 1) → ι} (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
  {Y : Fin m → CompletedChordAlgebra k ι} {T : Fin m → ℕ → CompletedChordAlgebra k ι}
  (hA : ∀ a, Sum.inl a ∈ L → ∀ i : Fin m,
    CompletedChordAlgebra.SupportedOn k {e | comp e ≠ i.succ} a)
  (hY : ∀ i j : Fin m, i ≠ j →
    CompletedChordAlgebra.SupportedOn k {e | comp e ≠ i.succ} (Y j))
  (hT : ∀ i j : Fin m, i ≠ j → ∀ n,
    CompletedChordAlgebra.SupportedOn k {e | comp e ≠ i.succ} (T j n))
  (b : Fin (m + 1) → CompletedChordAlgebra k (Fin 1))
  (hring : ∀ i, IsRingFactor u comp o i
    (Y i * CompletedChordAlgebra.pull k (beadOn (s i.succ)) (b i.succ)) (T i))
  {X : CompletedChordAlgebra k ι} (hX : X = factorsProd L Y) (G :
      ChordDiagram.Space.Completed k (m + 1))
  (hG : ∀ d, (G d : ChordDiagram.Space k (m + 1)) = ChordAlgebra.closures k comp o
    (component (ChordAlgebra.degreePart k ι) d
      (CompletedChordAlgebra.glue k (fun e => (e, 0)) u X)))

include hL ho hnd hs hu hA hY hT hring hX hG in
/-- **The rings of a value on edges with beads paired.** -/
theorem circlesPairing_foldr_connectedSum (a : Fin m → k) {E : Fin m → CompletedChordAlgebra k ι}
    (hTdeg : ∀ i n e, e ≠ n → component (ChordAlgebra.degreePart k ι) e (T i n) = 0)
    (hE : ∀ i e, component (ChordAlgebra.degreePart k ι) e (E i) =
      (a i ^ e / e.factorial) • component (ChordAlgebra.degreePart k ι) e (T i e))
    {N d : ℕ} (hN : d ≤ N) :
    circlesPairing a N d (fun e => circleClass k (m + 1)
        ((List.finRange (m + 1)).foldr
          (fun c y => ChordDiagram.Space.Completed.connectedSum c (circleClosure k (b c)) y) G e :
            ChordDiagram.Space k (m + 1))) =
      TangleSpace.restrictSites k (allCircles (Fin 1)) (allCircles (Fin (m + 1)))
        (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
        (fun _ => rfl) (edgesValue u comp o d
          (factorsProd L E * CompletedChordAlgebra.pull k (beadOn (s 0)) (b 0))) := by
  set β := fun c => CompletedChordAlgebra.pull k (beadOn (s c)) (b c) with hβ
  have hL' : ∀ i : Fin m, ∃ L₁ L₂, L ++ [Sum.inl (β 0)] = L₁ ++ Sum.inr i :: L₂ ∧
      Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂ := fun i => by
    obtain ⟨L₁, L₂, e, h₁, h₂⟩ := hL i
    exact ⟨L₁, L₂ ++ [Sum.inl (β 0)], by simp [e], h₁, by simp [h₂]⟩
  have happ : ∀ Z, factorsProd (L ++ [Sum.inl (β 0)]) Z = factorsProd L Z * β 0 := fun Z => by
    simp [factorsProd]
  have hval : ∀ e, circleClass k (m + 1) ((List.finRange (m + 1)).foldr
      (fun c y => ChordDiagram.Space.Completed.connectedSum c (circleClosure k (b c)) y) G e :
        ChordDiagram.Space k (m + 1)) =
      edgesValue u comp o e
        (factorsProd (L ++ [Sum.inl (β 0)]) fun i => Y i * β i.succ) := fun e => by
    rw [← edgesValue_mul_beads ho hnd hs hu b X G hG e, happ,
      factorsProd_mul_bead hL Y (fun i => s i.succ) (fun i => b i.succ), hX, beads,
      List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    exact (CompletedChordAlgebra.commute_pull_beadOn _ _ _).eq.symm
  have hsupp : ∀ i : Fin m, ∀ c : Fin (m + 1), c ≠ i.succ →
      CompletedChordAlgebra.SupportedOn k {e | comp e ≠ i.succ} (β c) := fun i c hc =>
    (CompletedChordAlgebra.supportedOn_pull_beadOn (s c) (b c)).mono fun e he => by
      rw [Set.mem_singleton_iff.1 he]
      exact fun h => hc ((hs c).symm.trans h)
  rw [funext hval, circlesPairing_edgesValue u comp o hL' (T := T) (fun x hx i => ?_)
    (fun i j hij => CompletedChordAlgebra.SupportedOn.mul (hY i j hij)
      (hsupp i j.succ fun h => hij (Fin.succ_injective _ h).symm))
    hT hring a hTdeg hE hN, happ]
  rcases List.mem_append.1 hx with hx | hx
  · exact hA x hx i
  · obtain rfl : x = β 0 := by simpa using hx
    exact hsupp i 0 (Fin.succ_ne_zero i).symm

end SkeinStructure.LoopExpansion

end
