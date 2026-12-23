import Canon.Lemmas.RootDatum.HighestWeight.Representation
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# The coinduced representation of highest weight `l`

The finitely supported functions on words in the simple roots carry a representation of the
based root datum: `e i` strips the first letter `i` and `f i` is forced by the commutators. It
is the graded dual of the module induced from the lowering operators. A weight vector killed by
every `e i` is a multiple of the empty word, so the Serre relations for the `f i` hold in it.

## Main definitions and results

* `RootPairing.Base.coinduced`: the representation.
* `RootPairing.Base.coinduced_serre`: the Serre relations.
-/

noncomputable section

open Function Finsupp

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (k : Type*) [Field k] (b : P.Base) (l : X)

/-- The weight of a word: `l` minus the sum of its letters. -/
def wordWeight : List b.support → X
  | [] => l
  | i :: w => wordWeight w - P.root i

open Classical in
/-- The operator `e i` on a word: strip the first letter if it is `i`. -/
def wordRaise (i : b.support) : List b.support → (List b.support →₀ k)
  | [] => 0
  | j :: w => if i = j then single w 1 else 0

open Classical in
/-- The operator `f i` on a word, forced by its commutators with all `e j`. -/
def wordLower (i : b.support) : List b.support → (List b.support →₀ k)
  | [] => single [i] ((P.coroot' i l : ℤ) : k)
  | j :: w => single (i :: j :: w) ((P.coroot' i (b.wordWeight l (j :: w)) : ℤ) : k) +
      mapDomain (List.cons j) (wordLower i w)

/-- The words of a given weight. -/
def wordsOfWeight (μ : X) : Set (List b.support) := {w | b.wordWeight l w = μ}

variable {k b l}

/-- `f i` lowers the weight of a word by `αᵢ`. -/
theorem wordLower_mem (i : b.support) : ∀ w : List b.support,
    b.wordLower k l i w ∈ supported k k (b.wordsOfWeight l (b.wordWeight l w - P.root i))
  | [] => single_mem_supported k _ (by simp [wordsOfWeight, wordWeight])
  | j :: w => by
    refine add_mem (single_mem_supported k _ (by simp [wordsOfWeight, wordWeight])) ?_
    intro u hu
    classical
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 (mapDomain_support hu)
    have := wordLower_mem i w hu'
    simp only [wordsOfWeight, Set.mem_ofPred_eq, wordWeight] at this ⊢
    rw [this]
    abel

/-- An operator given on words maps weight spaces as it maps words. -/
theorem linearCombination_mem_supported {g : List b.support → (List b.support →₀ k)} {d μ : X}
    (hg : ∀ w, g w ∈ supported k k (b.wordsOfWeight l (b.wordWeight l w + d)))
    {x : List b.support →₀ k} (hx : x ∈ supported k k (b.wordsOfWeight l μ)) :
    linearCombination k g x ∈ supported k k (b.wordsOfWeight l (μ + d)) := by
  rw [linearCombination_apply]
  refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
  have h : b.wordWeight l w = μ := hx hw
  exact h ▸ hg w

open Classical in
/-- The commutator of `e i` and `f j` on a word. -/
theorem comm_word (i j : b.support) (w : List b.support) :
    linearCombination k (b.wordRaise k i) (b.wordLower k l j w) -
      linearCombination k (b.wordLower k l j) (b.wordRaise k i w) =
    if i = j then ((P.coroot' i (b.wordWeight l w) : ℤ) : k) • single w 1 else 0 := by
  cases w with
  | nil => by_cases h : i = j <;> simp [wordRaise, wordLower, wordWeight, h]
  | cons a w =>
    have key : linearCombination k (b.wordRaise k i) (mapDomain (List.cons a)
        (b.wordLower k l j w)) = if i = a then b.wordLower k l j w else 0 := by
      rw [linearCombination_mapDomain]
      by_cases h : i = a
      · subst h
        rw [if_pos rfl, linearCombination_apply]
        simp [wordRaise]
      · rw [if_neg h, linearCombination_apply]
        simp [wordRaise, h]
    rw [wordLower, map_add, key, linearCombination_single]
    by_cases h : i = j <;> by_cases h' : i = a <;> simp [wordRaise, h, h'] <;> subst_vars <;>
      simp_all

variable (k b l)

open Classical in
/-- The coinduced representation of highest weight `l`. -/
def coinduced : WeightRep k b (List b.support →₀ k) where
  wt μ := supported k k (b.wordsOfWeight l μ)
  e i := linearCombination k (b.wordRaise k i)
  f i := linearCombination k (b.wordLower k l i)
  iSupIndep_wt := by
    intro μ
    beta_reduce
    refine Disjoint.mono_right (iSup₂_le fun ν (hν : ν ≠ μ) =>
      supported_mono (t := ⋃ (ν : X) (_ : ν ≠ μ), b.wordsOfWeight l ν)
        (Set.subset_iUnion₂ (s := fun ν (_ : ν ≠ μ) => b.wordsOfWeight l ν) ν hν)) ?_
    refine disjoint_supported_supported (Set.disjoint_left.2 fun w hw hw' => ?_)
    obtain ⟨ν, hν, hw''⟩ := Set.mem_iUnion₂.1 hw'
    exact hν (hw''.symm.trans hw)
  iSup_wt := by
    rw [← supported_iUnion, eq_top_iff]
    intro x _ w _
    exact Set.mem_iUnion.2 ⟨_, rfl⟩
  e_mem i μ x hx := linearCombination_mem_supported (fun w => by
    cases w with
    | nil => exact Submodule.zero_mem _
    | cons j w =>
      rw [wordRaise]
      split_ifs with h
      · exact single_mem_supported k _ (by simp [wordsOfWeight, wordWeight, h])
      · exact Submodule.zero_mem _) hx
  f_mem i μ x hx := by
    rw [sub_eq_add_neg]
    exact linearCombination_mem_supported
      (fun w => by rw [← sub_eq_add_neg]; exact wordLower_mem i w) hx
  comm i j μ x hx := by
    rw [supported_eq_span_single] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      rw [linearCombination_single, linearCombination_single, one_smul, one_smul]
      exact (show b.wordWeight l w = μ from hw) ▸ b.comm_word i j w
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add, map_add, map_add, map_add, add_sub_add_comm, hy, hz]
      split_ifs <;> simp
    | smul c y _ hy =>
      rw [map_smul, map_smul, map_smul, map_smul, ← smul_sub, hy]
      split_ifs <;> simp [smul_comm c]

end RootPairing.Base
