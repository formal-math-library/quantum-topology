/-
Lists of lists of numbers written as words of bits.
-/
import Canon.Lemmas.Complexity.CoordinateBound
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.NormalSurfaces.Verifier.BlockLetters

/-!
# Certificates as words of bits

A list of numbers is written in bits as the blocks of three bits of its word, and a list of lists
as one list, every number raised by one and every member closed by a zero.

## Main results

* `NormalSurfaces.certificateNumbers`, `NormalSurfaces.readGroups`: the readers, computed in
  polynomial time.
* `NormalSurfaces.exists_certificate_of_bound`: numbers below `2 ^ k` have a short word of bits.
* `NormalSurfaces.length_writeGroups_le`: the length of a written list of lists.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity Complexity.PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

namespace NormalSurfaces

/-- The members of a list of lists, every number raised by one and every member closed by zero. -/
def writeGroups (L : List (List ℕ)) : List ℕ := L.flatMap fun G => G.map (· + 1) ++ [0]

/-- One number read: it extends the member at hand or closes it. -/
def groupStep (s : List ℕ × List (List ℕ)) (a : ℕ) : List ℕ × List (List ℕ) :=
  bif a == 0 then ([], s.2 ++ [s.1]) else (s.1 ++ [a - 1], s.2)

/-- The members that a list writes. -/
def readGroups (l : List ℕ) : List (List ℕ) := (l.foldl groupStep ([], [])).2

/-- Reading gives the written lists back. -/
theorem readGroups_writeGroups (L : List (List ℕ)) : readGroups (writeGroups L) = L := by
  have hmember : ∀ (G cur : List ℕ) (acc : List (List ℕ)),
      (G.map (· + 1)).foldl groupStep (cur, acc) = (cur ++ G, acc) := by
    intro G
    induction G with
    | nil => simp
    | cons a G ih =>
      intro cur acc
      simp only [List.map_cons, List.foldl_cons, groupStep]
      rw [beq_eq_false_iff_ne.2 (Nat.succ_ne_zero a), cond_false, ih]
      simp
  have key : ∀ (L : List (List ℕ)) (acc : List (List ℕ)),
      (writeGroups L).foldl groupStep ([], acc) = ([], acc ++ L) := by
    intro L
    induction L with
    | nil => simp [writeGroups]
    | cons G L ih =>
      intro acc
      simp only [writeGroups, List.flatMap_cons, List.foldl_append, hmember,
        List.nil_append] at ih ⊢
      rw [show List.foldl groupStep (G, acc) [0] = ([], acc ++ [G]) from rfl, ih,
        List.append_assoc]
      rfl
  rw [readGroups, key]
  rfl

/-- Lists of lists are read in polynomial time. -/
theorem polyTime_readGroups : PolyTime readGroups := by
  have hstep : PolyTime fun p : List ℕ × (List ℕ × List (List ℕ)) × ℕ =>
      groupStep p.2.1 p.2.2 := by
    have hs : PolyTime fun p : List ℕ × (List ℕ × List (List ℕ)) × ℕ => p.2.1 :=
      PolyTime.fst'.comp PolyTime.snd'
    have ha : PolyTime fun p : List ℕ × (List ℕ × List (List ℕ)) × ℕ => p.2.2 :=
      PolyTime.snd'.comp PolyTime.snd'
    exact (PolyTime.bif (ha.natEq (polyTime_const 0))
      ((polyTime_const []).prodMk (hs.snd.append (hs.fst.cons (polyTime_const []))))
      ((hs.fst.append ((PolyTime.natSub ha (polyTime_const 1)).cons (polyTime_const []))).prodMk
        hs.snd)).congr fun p => by rw [groupStep, beq_eq_decide]
  refine (PolyTime.foldl_of_size_le_add (f := fun _ : List ℕ => groupStep)
    (init := fun _ => (([] : List ℕ), ([] : List (List ℕ)))) (l := fun l => l) hstep
    (polyTime_const _) polyTime_id (Polynomial.X + 2) fun c b a ha => ?_).snd
  have h1 : size (a - 1) ≤ size a := by
    rw [size_nat, size_nat]
    exact Nat.size_le_size (Nat.sub_le _ _)
  have h2 := size_le_of_mem ha
  cases h : a == 0 <;>
    simp only [groupStep, h, cond_true, cond_false, size_prod, size_append, size_cons, size_nil,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] <;> omega

/-- The length of a written list of lists. -/
theorem length_writeGroups_le {L : List (List ℕ)} {A B : ℕ} (hL : L.length ≤ A)
    (hG : ∀ G ∈ L, G.length ≤ B) : (writeGroups L).length ≤ A * (B + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ hL)
  clear hL
  induction L with
  | nil => simp [writeGroups]
  | cons G L ih =>
    have h1 := hG G List.mem_cons_self
    have h2 := ih fun H hH => hG H (List.mem_cons_of_mem _ hH)
    simp only [writeGroups, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil, Nat.succ_mul] at h2 ⊢
    omega

/-- The numbers of a written list of lists. -/
theorem mem_writeGroups_le {L : List (List ℕ)} {V : ℕ} (hG : ∀ G ∈ L, ∀ v ∈ G, v ≤ V) :
    ∀ v ∈ writeGroups L, v ≤ V + 1 := by
  intro v hv
  obtain ⟨G, hGL, hv⟩ := List.mem_flatMap.1 hv
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact Nat.succ_le_succ (hG G hGL w hw)
  · simp_all

/-- The numbers that a word of bits writes. -/
def certificateNumbers (b : List Bool) : List ℕ := (readNatsBits (unblock b)).1

/-- The numbers of a word of bits are read in polynomial time. -/
theorem polyTime_certificateNumbers : PolyTime certificateNumbers :=
  (polyTime_readNatsBits.comp polyTime_unblock).fst

/-- Numbers below `2 ^ k` are written by a word of at most `3 * (k + 2)` bits for each. -/
theorem exists_certificate_of_bound {l : List ℕ} {k : ℕ} (h : ∀ v ∈ l, v < 2 ^ k) :
    ∃ b : List Bool, certificateNumbers b = l ∧ b.length ≤ 3 * (l.length * (k + 2)) := by
  refine ⟨(natListCode l).flatMap letterBlock,
    by rw [certificateNumbers, unblock_flatMap, readNatsBits_natListCode], ?_⟩
  rw [length_flatMap_letterBlock]
  refine Nat.mul_le_mul_left _ ?_
  induction l with
  | nil => simp [natListCode]
  | cons a l ih =>
    have ha := length_binaryNat_le (h a List.mem_cons_self)
    have hl := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [natListCode, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, Nat.succ_mul] at hl ⊢
    omega

end NormalSurfaces
