/-
The lanes of a stack realise the sorting of the six groups of end points.
-/
import Canon.Lemmas.SLnSkein.TriangleValue
import Canon.Lemmas.Skein.SLnCounit.StackDrawing

/-!
# The braid of a stack

The lanes above two drawings that stand side by side lead the end points into their common
order, those of the upper drawing in front.  When the end points of each fall into three groups
and each common group has those of the lower drawing first, such lanes have the entries of the
two exchanges of middle parts that define the sorted stack.

## Main results

* `Skein.SLnCounit.realises_sortExchange`: the two exchanges are realised by layered lanes.
* `Skein.SLnCounit.realises_stackLanes`: the lanes of a stack are layered lanes.
* `Skein.SLnCounit.sameEntries_sortedStack`: the sorted stack as a juxtaposition and exchanges.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) {ι : Type*} {letter : ι → Bool} {rank : ι → ℝ}

/-- **The two exchanges of middle parts of the sorted stack** are realised by layered lanes. -/
theorem realises_sortExchange {A M C A' M' C' : Word Bool} {a m c a' m' c' : List ι}
    (ha : a.map letter = A.leaves) (hm : m.map letter = M.leaves) (hc : c.map letter = C.leaves)
    (ha' : a'.map letter = A'.leaves) (hm' : m'.map letter = M'.leaves)
    (hc' : c'.map letter = C'.leaves)
    (hr : ∀ p ∈ a ++ (m ++ c), ∀ q ∈ a' ++ (m' ++ c'), rank p < rank q) :
    Realises v letter rank ((a ++ (m ++ c)) ++ (a' ++ (m' ++ c')))
      ((a ++ a') ++ ((m ++ m') ++ (c ++ c')))
      (tensorδ (⟨A⟩ : VectorCat R n v) ⟨A'⟩ ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩)
          ((⟨M'⟩ : VectorCat R n v) ⊗ ⟨C'⟩) ≫
        ((⟨A⟩ : VectorCat R n v) ⊗ ⟨A'⟩) ◁
          tensorδ (⟨M⟩ : VectorCat R n v) ⟨M'⟩ ⟨C⟩ ⟨C'⟩) := by
  have h1 := realises_tensorδ (R := R) (n := n) (v := v) (x₁ := A) (x₂ := A') (y₁ := .tensor M C)
    (y₂ := .tensor M' C') (a₁ := a) (a₂ := a') (b₁ := m ++ c) (b₂ := m' ++ c') ha ha'
    (by simp [Word.leaves, hm, hc]) (by simp [Word.leaves, hm', hc'])
    fun p hp q hq => hr p (List.mem_append_right _ hp) q (List.mem_append_left _ hq)
  have h2 := (Realises.id letter rank (a ++ a') (X := (⟨.tensor A A'⟩ : VectorCat R n v))
    (strandCount_eq_length (letter := letter) (by simp [Word.leaves, ha, ha']))).tensorHom
    (realises_tensorδ (R := R) (n := n) (v := v) hm hm' hc hc' fun p hp q hq =>
      hr p (List.mem_append_right _ (List.mem_append_right _ hp)) q
        (List.mem_append_right _ (List.mem_append_left _ hq)))
  rw [id_tensorHom] at h2
  exact h1.comp h2

variable {v} {N N' : Net n} [NeZero n] {w : Fin N.ends → ℝ} {w' : Fin N'.ends → ℝ}

omit [NeZero n] in
/-- **The lanes of a stack are layered**, those of the upper drawing in front, and so realise
their value. -/
theorem realises_stackLanes (hw : StrictMono w) (hw' : StrictMono w')
    (hm : ∀ i, w i ∈ Ioo (0 : ℝ) 1) (hm' : ∀ k, w' k ∈ Ioo (0 : ℝ) 1) (hne : ∀ i k, w i ≠ w' k)
    (lab : Fin (N'.ends + N.ends) → ι) (hlab : letter ∘ lab = stackLetters N N')
    (hrank : ∀ i k, rank (lab (Fin.castAdd N.ends k)) < rank (lab (Fin.natAdd N'.ends i)))
    (e : Equiv.Perm (Fin (N'.ends + N.ends))) (he : StrictMono fun x => Fin.append w' w (e x)) :
    Realises v letter rank (List.ofFn lab) (List.ofFn (lab ∘ e))
      (lanesVal (R := R) (n := n) v (stackLanes hw hw' hm hm' hne) (stackLetters N N')) := by
  refine ⟨_, stackLanes hw hw' hm hm' hne, lab, e, rfl, rfl, ?_, ?_, ?_,
    by rw [hlab]; exact SameEntries.refl _⟩
  · intro x y hxy
    have h0 : ∀ {a b : ℝ}, a < b → ∀ {t : ℝ}, t ≤ a → smoothStep a b t = 0 := fun h _ ht =>
      smoothStep_of_le h ht
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left k =>
        have := strictMono_slot N'.ends (show i < k from hxy)
        simp (disch := norm_num) [stackLanes, laneTrack, sideShift, smoothStep_of_le]
        linarith
      | right k =>
        have := slot_mem N'.ends i
        have := slot_mem N.ends k
        simp (disch := norm_num) [stackLanes, laneTrack, sideShift, smoothStep_of_le]
        linarith [(slot_mem N'.ends i).2, (slot_mem N.ends k).1]
    | right i =>
      induction y using Fin.addCases with
      | left k =>
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        omega
      | right k =>
        have := strictMono_slot N.ends
          (show i < k from Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 hxy)))
        simp (disch := norm_num) [stackLanes, laneTrack, sideShift, smoothStep_of_le]
        linarith
  · intro x y hxy
    have := he hxy
    have key : ∀ z, ((stackLanes hw hw' hm hm' hne).pos z 1).2 = Fin.append w' w z := fun z => by
      induction z using Fin.addCases <;>
        simp (disch := norm_num) [stackLanes, laneTrack, smoothStep_of_ge]
    simpa [key] using this
  · intro t x y hy hr
    have hmix := smoothStep_mem_Icc (4 / 9) (5 / 9) t
    have same : ∀ {K : Net n} (upper : Bool) {u : Fin K.ends → ℝ}, StrictMono u →
        ∀ i k, (laneTrack upper u i t).2 = (laneTrack upper u k t).2 → i = k := by
      intro K upper u hu i k he
      by_contra hne
      wlog hik : i < k generalizing i k
      · exact this k i he.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hik) (Ne.symm hne))
      have h1 := strictMono_slot K.ends hik
      have h2 := hu hik
      simp only [laneTrack] at he
      rcases hmix.1.eq_or_lt with h0 | h0
      · rw [← h0] at he; linarith
      · nlinarith [hmix.2, mul_pos h0 (sub_pos.2 h2)]
    induction x using Fin.addCases with
    | left i =>
      induction y using Fin.addCases with
      | left k =>
        simp only [stackLanes, Fin.append_left] at hy
        rw [same false hw' i k hy] at hr
        exact absurd hr (lt_irrefl _)
      | right k =>
        simp only [stackLanes, Fin.append_left, Fin.append_right, laneTrack, sideShift, sideSign,
          Bool.false_eq_true, if_false, if_true] at hy ⊢
        have hs := slot_mem N'.ends i
        have hs' := slot_mem N.ends k
        rcases le_or_gt t (4 / 9) with h4 | h4
        · rw [smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h4] at hy
          linarith [hs.2, hs'.1]
        rcases le_or_gt (5 / 9) t with h5 | h5
        · rw [smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) h5] at hy
          exact absurd (by linarith) (hne k i)
        rw [smoothStep_of_ge (show (1 / 9 : ℝ) < 2 / 9 by norm_num) (by linarith),
          smoothStep_of_le (show (7 / 9 : ℝ) < 8 / 9 by norm_num) (by linarith)]
        norm_num
    | right i =>
      induction y using Fin.addCases with
      | left k => exact absurd hr (hrank i k).le.not_gt
      | right k =>
        simp only [stackLanes, Fin.append_right] at hy
        rw [same true hw i k hy] at hr
        exact absurd hr (lt_irrefl _)

variable {A M C A' M' C' : Word Bool}

omit [NeZero n] in
/-- **The sorted stack has the entries of a juxtaposition followed by the exchanges.** -/
theorem sameEntries_sortedStack
    (G' : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A' (.tensor M' C')⟩) :
    SameEntries
      ((show (⟨.unit⟩ : VectorCat R n v) ⊗ ⟨.unit⟩ ⟶
          ((⟨A⟩ : VectorCat R n v) ⊗ ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩)) ⊗
            ((⟨A'⟩ : VectorCat R n v) ⊗ ((⟨M'⟩ : VectorCat R n v) ⊗ ⟨C'⟩)) from G' ⊗ₘ G) ≫
        (tensorδ (⟨A⟩ : VectorCat R n v) ⟨A'⟩ ((⟨M⟩ : VectorCat R n v) ⊗ ⟨C⟩)
            ((⟨M'⟩ : VectorCat R n v) ⊗ ⟨C'⟩) ≫
          ((⟨A⟩ : VectorCat R n v) ⊗ ⟨A'⟩) ◁
            tensorδ (⟨M⟩ : VectorCat R n v) ⟨M'⟩ ⟨C⟩ ⟨C'⟩))
      (VectorCat.sortedStack G' G) := by
  refine SameEntries.symm ?_
  unfold VectorCat.sortedStack
  simp only [Category.assoc]
  exact SameEntries.comp_left (Preserves.inv (Preserves.leftUnitor _)) _

end Skein.SLnCounit

end
