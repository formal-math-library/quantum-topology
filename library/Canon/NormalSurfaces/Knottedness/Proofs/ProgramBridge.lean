import Canon.Lemmas.NormalSurfaces.PolyTimeTools
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.NormalSurfaces.Complexity.Proofs.PolyTimeVerifier
import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList

/-!
# Lists of numbers computed by programs, read in the typed layer

A program writes numbers in unary and the typed layer writes them in binary.  A list of numbers,
or a list of such lists, that a program computes from a string of bits is computed from that string
in the typed layer too.

## Main results

* `NormalSurfaces.polyTime_of_isPolyTimeFun_list`, `polyTime_of_isPolyTimeFun_lists`.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode
open Canon.Complexity (Word IsPolyTimeFun pairCode)

/-- One bit of the code of a list of unary numbers: a doubled digit, or the end of an item. -/
def unaryReadStep (s : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  if b then (s.1 + 1, s.2) else (0, s.2 ++ [s.1 / 2])

/-- The numbers that the code of a list of unary numbers writes. -/
def readUnaryList (w : List Bool) : List ℕ :=
  (w.foldl unaryReadStep (0, [])).2

/-- Reading the code of a list of numbers gives the list back. -/
theorem readUnaryList_code (l : List ℕ) : readUnaryList (Canon.Complexity.code l) = l := by
  have hones : ∀ (m k : ℕ) (acc : List ℕ),
      (List.replicate m true).foldl unaryReadStep (k, acc) = (k + m, acc) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k acc
      rw [List.replicate_succ, List.foldl_cons, show unaryReadStep (k, acc) true = (k + 1, acc) by
        simp [unaryReadStep], ih]
      simp only [Prod.mk.injEq, and_true]
      omega
  have key : ∀ (l : List ℕ) (acc : List ℕ),
      (Canon.Complexity.code l).foldl unaryReadStep (0, acc) = (0, acc ++ l) := by
    intro l
    induction l with
    | nil => simp [Canon.Complexity.code_nil]
    | cons a l ih =>
      intro acc
      have hd : (List.replicate a true).flatMap (fun b => [true, b]) =
          List.replicate (2 * a) true := by
        induction a with
        | zero => rfl
        | succ a iha =>
          rw [List.replicate_succ, List.flatMap_cons, iha,
            show 2 * (a + 1) = 2 * a + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
          rfl
      rw [Canon.Complexity.code_cons, Canon.Complexity.code_nat, pairCode, hd, List.foldl_append,
        hones, List.foldl_cons,
        show unaryReadStep (0 + 2 * a, acc) false = (0, acc ++ [a]) by simp [unaryReadStep], ih]
      simp
  simp [readUnaryList, key]

/-- The code of a list of unary numbers is read in polynomial time. -/
theorem polyTime_readUnaryList : PolyTime readUnaryList := by
  have hstep : PolyTime fun p : List Bool × (ℕ × List ℕ) × Bool => unaryReadStep p.2.1 p.2.2 := by
    have hk : PolyTime fun p : List Bool × (ℕ × List ℕ) × Bool => p.2.1.1 := by fun_prop
    have hacc : PolyTime fun p : List Bool × (ℕ × List ℕ) × Bool => p.2.1.2 := by fun_prop
    refine (PolyTime.bif (c := fun p : List Bool × (ℕ × List ℕ) × Bool => p.2.2) (by fun_prop)
      ((hk.add (polyTime_const 1)).prodMk hacc) ((polyTime_const 0).prodMk (hacc.append
        ((hk.natDiv (polyTime_const 2)).cons (polyTime_const []))))).congr fun p => ?_
    cases p.2.2 <;> simp [unaryReadStep]
  refine (PolyTime.foldl_of_size_le_add (f := fun _ : List Bool => unaryReadStep)
    (init := fun _ => (0, [])) (l := fun w => w) hstep (polyTime_const _) polyTime_id
    (Polynomial.C 2) fun c b a _ => ?_).snd
  rw [Polynomial.eval_C]
  cases a
  · have h : (b.1 / 2).size ≤ b.1.size := Nat.size_le_size (Nat.div_le_self _ _)
    simp only [unaryReadStep, size_prod, size_append, size_cons, size_nil, size_nat, Nat.size_zero,
      Bool.false_eq_true, if_false]
    omega
  · have h := size_add_le b.1 1
    simp only [size_nat, Nat.size_one] at h
    simp only [unaryReadStep, size_prod, size_nat, if_true]
    omega

/-- A list of numbers computed by a program from a string of bits is computed in the typed layer. -/
theorem polyTime_of_isPolyTimeFun_list {f : Word → List ℕ} (hf : IsPolyTimeFun f) :
    PolyTime fun x : List Bool => f ⟨x⟩ := by
  obtain ⟨g, hg, hg'⟩ := hf
  refine (polyTime_readUnaryList.comp (polyTime_of_programComputable hg)).congr fun x => ?_
  rw [show g x = Canon.Complexity.code (f ⟨x⟩) from hg' ⟨x⟩, readUnaryList_code]

/-- A list cut into pieces of the given lengths. -/
def splitByLengths (lens flat : List ℕ) : List (List ℕ) :=
  (lens.foldl (fun (s : List ℕ × List (List ℕ)) k => (s.1.drop k, s.2 ++ [s.1.take k]))
    (flat, [])).2

/-- Cutting a concatenation at the lengths of its parts gives the parts back. -/
theorem splitByLengths_flatten (L : List (List ℕ)) :
    splitByLengths (L.map List.length) L.flatten = L := by
  have key : ∀ (L : List (List ℕ)) (acc : List (List ℕ)),
      (L.map List.length).foldl
        (fun (s : List ℕ × List (List ℕ)) k => (s.1.drop k, s.2 ++ [s.1.take k]))
        (L.flatten, acc) = ([], acc ++ L) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro acc
      simp [ih]
  simp [splitByLengths, key]

/-- Cutting into pieces of given lengths is computed in polynomial time. -/
theorem polyTime_splitByLengths :
    PolyTime fun p : List ℕ × List ℕ => splitByLengths p.1 p.2 := by
  have hu : PolyTime fun p : (List ℕ × List ℕ) × (List ℕ × List (List ℕ)) × ℕ =>
      List.replicate (min p.2.2 p.2.1.1.length) () :=
    PolyTime.snd'.snd.unaryMin PolyTime.snd'.fst.fst.length
  have hl : PolyTime fun p : (List ℕ × List ℕ) × (List ℕ × List (List ℕ)) × ℕ => p.2.1.1 := by
    fun_prop
  have hstep : PolyTime fun p : (List ℕ × List ℕ) × (List ℕ × List (List ℕ)) × ℕ =>
      (p.2.1.1.drop p.2.2, p.2.1.2 ++ [p.2.1.1.take p.2.2]) := by
    have hd := PolyTime.drop hu hl
    have ht := PolyTime.take hu hl
    refine (hd.prodMk ((PolyTime.snd'.fst.snd).append (ht.cons (polyTime_const [])))).congr
      fun p => ?_
    rcases le_or_gt p.2.1.1.length p.2.2 with h | h
    · simp [h, List.drop_eq_nil_of_le, List.take_of_length_le]
    · simp [h.le]
  refine (PolyTime.foldl_of_size_le_add
    (f := fun (_ : List ℕ × List ℕ) (s : List ℕ × List (List ℕ)) k =>
      (s.1.drop k, s.2 ++ [s.1.take k]))
    (init := fun p => (p.2, [])) (l := fun p => p.1) hstep (by fun_prop) (by fun_prop) 1
    fun c b a _ => ?_).snd
  have h : size (b.1.drop a) + size (b.1.take a) = size b.1 := by
    conv_rhs => rw [← List.take_append_drop a b.1, size_append]
    omega
  simp only [size_prod, size_append, size_cons, size_nil, Polynomial.eval_one]
  omega

/-- A list of lists of numbers computed by a program from a string of bits is computed in the
typed layer. -/
theorem polyTime_of_isPolyTimeFun_lists {f : Word → List (List ℕ)} (hf : IsPolyTimeFun f) :
    PolyTime fun x : List Bool => f ⟨x⟩ := by
  have hlen := polyTime_of_isPolyTimeFun_list
    (hf.map (g := fun (_ : Word) l => l.length) IsPolyTimeFun.id.snd.listLength)
  have hflat := polyTime_of_isPolyTimeFun_list
    (hf.flatMap (g := fun (_ : Word) l => l) IsPolyTimeFun.id.snd)
  refine (polyTime_splitByLengths.comp (hlen.prodMk hflat)).congr fun x => ?_
  rw [List.flatMap_id', splitByLengths_flatten]

end NormalSurfaces
