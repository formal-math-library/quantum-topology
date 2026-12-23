/-
Words of strands as retracts of powers of the strand 1⁺.
-/
import Canon.Lemmas.WebCategory.CKM.Powers
import Canon.Lemmas.WebCategory.CKM.Tags
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Words as retracts of powers of `1⁺`

A strand `k⁺` is a retract of `k` strands `1⁺` by split and merge, a strand `k⁻` of `n - k` of
them through a tag.

* `Skein.CKM.wordCount`: the number of strands `1⁺` of which a word is a retract.
* `Skein.CKM.toWord`, `Skein.CKM.fromWord`: the two maps of the retraction.
* `Skein.CKM.exists_toWord_fromWord`: their composite is a nonzero multiple of the identity.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ}

/-- The number of strands `1⁺` of which a strand is a retract. -/
def colourCount (c : (signature n).Colour) : ℕ := if c.2 = 1 then c.1.1 else c.1.compl.1

/-- An upward strand `k` is a retract of `k` strands. -/
@[simp] theorem colourCount_upward (k : Label n) : colourCount (upward k) = k.1 := if_pos rfl

/-- A downward strand `k` is a retract of `n - k` strands. -/
@[simp] theorem colourCount_downward (k : Label n) : colourCount (downward k) = k.compl.1 :=
  if_neg (show (-1 : ℤˣ) ≠ 1 by decide)

/-- A colour points up or down. -/
theorem eq_upward_or_downward (c : (signature n).Colour) :
    (∃ k, c = upward k) ∨ ∃ k, c = downward k := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl
  exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩]

/-- The number of strands `1⁺` of which a word is a retract. -/
def wordCount : List (signature n).Colour → ℕ
  | [] => 0
  | c :: w => colourCount c + wordCount w

/-- The count of a concatenation. -/
theorem wordCount_append : ∀ u w : List (signature n).Colour,
    wordCount (u ++ w) = wordCount u + wordCount w
  | [], w => (Nat.zero_add _).symm
  | c :: u, w => by
    rw [List.cons_append, wordCount, wordCount, wordCount_append u w, Nat.add_assoc]

/-- Powers of `1⁺` are retracts of themselves. -/
theorem wordCount_ones (hn : 1 < n) : ∀ a, wordCount (ones hn a) = a
  | 0 => rfl
  | a + 1 => by
    show colourCount _ + wordCount (ones hn a) = a + 1
    rw [wordCount_ones hn a, colourCount_upward, Nat.add_comm]

section Maps

variable (K : Type u) [CommRing K]

/-- The inclusion of a strand into strands `1⁺`. -/
def toOne (c : (signature n).Colour) : (signature n).Diagram K :=
  if c.2 = 1 then splitOnes n K c.1.1 else cotagWebRight K c.1 * splitOnes n K c.1.compl.1

/-- The projection of strands `1⁺` to a strand. -/
def fromOne (c : (signature n).Colour) : (signature n).Diagram K :=
  if c.2 = 1 then mergeOnes n K c.1.1 else mergeOnes n K c.1.compl.1 * tagWebRight K c.1.compl

/-- An upward strand goes in by the split. -/
@[simp] theorem toOne_upward (k : Label n) : toOne K (upward k) = splitOnes n K k.1 := if_pos rfl

/-- A downward strand goes in by a cotag and the split. -/
@[simp] theorem toOne_downward (k : Label n) :
    toOne K (downward k) = cotagWebRight K k * splitOnes n K k.compl.1 :=
  if_neg (show (-1 : ℤˣ) ≠ 1 by decide)

/-- An upward strand comes out by the merge. -/
@[simp] theorem fromOne_upward (k : Label n) : fromOne K (upward k) = mergeOnes n K k.1 :=
  if_pos rfl

/-- A downward strand comes out by the merge and a tag. -/
@[simp] theorem fromOne_downward (k : Label n) :
    fromOne K (downward k) = mergeOnes n K k.compl.1 * tagWebRight K k.compl :=
  if_neg (show (-1 : ℤˣ) ≠ 1 by decide)

variable {K}

/-- The tag below a downward strand. -/
theorem tagWebRight_compl_mem (k : Label n) :
    tagWebRight K k.compl ∈ webSpan K [upward k.compl] [downward k] := by
  have h := tagWebRight_mem_webSpan (K := K) k.compl
  rwa [k.compl_compl] at h

variable (hn : 1 < n)

/-- The boundary words of the inclusion of a strand. -/
theorem toOne_mem (c : (signature n).Colour) :
    toOne K c ∈ webSpan K [c] (ones hn (colourCount c)) := by
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [toOne_upward, colourCount_upward, ← strand_of_mem k.2]
    exact splitOnes_mem hn _
  · rw [toOne_downward, colourCount_downward]
    refine mul_mem_cells (y := [upward k.compl]) (cotagWebRight_mem k) ?_
    rw [← strand_of_mem k.compl.2]
    exact splitOnes_mem hn _

/-- The boundary words of the projection to a strand. -/
theorem fromOne_mem (c : (signature n).Colour) :
    fromOne K c ∈ webSpan K (ones hn (colourCount c)) [c] := by
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [fromOne_upward, colourCount_upward, ← strand_of_mem k.2]
    exact mergeOnes_mem hn _
  · rw [fromOne_downward, colourCount_downward]
    refine mul_mem_cells (y := [upward k.compl]) ?_ (tagWebRight_compl_mem k)
    rw [← strand_of_mem k.compl.2]
    exact mergeOnes_mem hn _

variable (K)

/-- The inclusion of a word into strands `1⁺`, letter by letter from the left. -/
def toWord : List (signature n).Colour → (signature n).Diagram K
  | [] => 1
  | c :: w => whisk K [] w (toOne K c) * whisk K (ones hn (colourCount c)) [] (toWord w)

/-- The projection of strands `1⁺` to a word. -/
def fromWord : List (signature n).Colour → (signature n).Diagram K
  | [] => 1
  | c :: w => whisk K (ones hn (colourCount c)) [] (fromWord w) * whisk K [] w (fromOne K c)

/-- The inclusion of one strand. -/
@[simp] theorem toWord_singleton (c : (signature n).Colour) : toWord K hn [c] = toOne K c := by
  simp [toWord]

/-- The projection to one strand. -/
@[simp] theorem fromWord_singleton (c : (signature n).Colour) :
    fromWord K hn [c] = fromOne K c := by
  simp [fromWord]

/-- The inclusion of a concatenation. -/
theorem toWord_append : ∀ u w : List (signature n).Colour,
    toWord K hn (u ++ w) =
      whisk K [] w (toWord K hn u) * whisk K (ones hn (wordCount u)) [] (toWord K hn w)
  | [], w => by simp [toWord, wordCount]
  | c :: u, w => by
    rw [List.cons_append, toWord, toWord_append u w, toWord, wordCount, ones_add hn]
    simp [map_mul, whisk_whisk, mul_assoc]

/-- The projection to a concatenation. -/
theorem fromWord_append : ∀ u w : List (signature n).Colour,
    fromWord K hn (u ++ w) =
      whisk K (ones hn (wordCount u)) [] (fromWord K hn w) * whisk K [] w (fromWord K hn u)
  | [], w => by simp [fromWord, wordCount]
  | c :: u, w => by
    rw [List.cons_append, fromWord, fromWord_append u w, fromWord, wordCount, ones_add hn]
    simp [map_mul, whisk_whisk, mul_assoc]

/-- The inclusion of a power of `1⁺` is straight. -/
theorem toWord_ones : ∀ a, toWord K hn (ones hn a) = 1
  | 0 => rfl
  | a + 1 => by
    show whisk K [] (ones hn a) (toOne K (upward ⟨1, Nat.one_pos, hn⟩)) *
      whisk K _ [] (toWord K hn (ones hn a)) = 1
    rw [toWord_ones a, toOne_upward, splitOnes_one hn, map_one, map_one, one_mul]

/-- The projection to a power of `1⁺` is straight. -/
theorem fromWord_ones : ∀ a, fromWord K hn (ones hn a) = 1
  | 0 => rfl
  | a + 1 => by
    show whisk K _ [] (fromWord K hn (ones hn a)) *
      whisk K [] (ones hn a) (fromOne K (upward ⟨1, Nat.one_pos, hn⟩)) = 1
    rw [fromWord_ones a, fromOne_upward, mergeOnes_one hn, map_one, map_one, one_mul]

variable {K}

/-- The boundary words of the inclusion of a word. -/
theorem toWord_mem : ∀ w : List (signature n).Colour,
    toWord K hn w ∈ webSpan K w (ones hn (wordCount w))
  | [] => one_mem_webSpan rfl
  | c :: w => mul_mem_cells (y := ones hn (colourCount c) ++ w)
      (whisk_mem [] w (toOne_mem hn c) rfl (by rw [List.nil_append]))
      (whisk_mem _ [] (toWord_mem w) (by simp) (by rw [List.append_nil, ← ones_add]; rfl))

/-- The boundary words of the projection to a word. -/
theorem fromWord_mem : ∀ w : List (signature n).Colour,
    fromWord K hn w ∈ webSpan K (ones hn (wordCount w)) w
  | [] => one_mem_webSpan rfl
  | c :: w => mul_mem_cells (y := ones hn (colourCount c) ++ w)
      (whisk_mem _ [] (fromWord_mem w) (by rw [List.append_nil, ← ones_add]; rfl) (by simp))
      (whisk_mem [] w (fromOne_mem hn c) (by rw [List.nil_append]) rfl)

end Maps

variable {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n) (hv : ∀ i : ℤ, v ^ i = 1 → i = 0)

include hn hv in
/-- A strand is a retract of strands `1⁺`. -/
theorem exists_toOne_fromOne (c : (signature n).Colour) :
    ∃ r : K, r ≠ 0 ∧ DiagEq (relations n v) [c] [c] (toOne K c * fromOne K c) (r • 1) := by
  rcases eq_upward_or_downward c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨qFactorial v k.1, qFactorial_ne_zero v hv _, ?_⟩
    have h := splitOnes_mergeOnes (K := K) v hn k.1 k.2.2.le
    rw [strand_of_mem k.2] at h
    simpa using h
  · refine ⟨qFactorial v k.compl.1, qFactorial_ne_zero v hv _, ?_⟩
    have h := splitOnes_mergeOnes (K := K) v hn k.compl.1 k.compl.2.2.le
    rw [strand_of_mem k.compl.2] at h
    have e1 := ((DiagEq.refl (rel := relations n v) (cotagWebRight_mem (K := K) k)).mul h).mul
      (DiagEq.refl (rel := relations n v) (tagWebRight_compl_mem (K := K) k))
    have e2 := (cotag_tag (K := K) v k).smul (qFactorial v k.compl.1)
    refine (DiagEq.of_eq ?_ ?_).trans (e1.trans ((DiagEq.of_eq e1.mem_right ?_).trans e2))
    · exact mul_mem_cells (toOne_mem hn _) (fromOne_mem hn _)
    · simp [mul_assoc]
    · simp

include hn hv in
/-- A word is a retract of strands `1⁺`. -/
theorem exists_toWord_fromWord : ∀ x : List (signature n).Colour,
    ∃ r : K, r ≠ 0 ∧ DiagEq (relations n v) x x (toWord K hn x * fromWord K hn x) (r • 1)
  | [] => ⟨1, one_ne_zero, DiagEq.of_eq (mul_mem_cells (toWord_mem hn []) (fromWord_mem hn []))
      (by simp [toWord, fromWord])⟩
  | c :: w => by
    obtain ⟨r, hr, h⟩ := exists_toWord_fromWord w
    obtain ⟨s, hs, h'⟩ := exists_toOne_fromOne v hn hv c
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    have hto := whisk_mem [] w (toOne_mem (K := K) hn c) (x' := c :: w)
      (y' := ones hn (colourCount c) ++ w ++ []) rfl (by simp)
    have hfr := whisk_mem [] w (fromOne_mem (K := K) hn c) (y' := c :: w)
      (x' := ones hn (colourCount c) ++ w ++ []) (by simp) rfl
    have e1 := ((DiagEq.refl (rel := relations n v) hto).mul
      (h.whisk (ones hn (colourCount c)) [])).mul (DiagEq.refl (rel := relations n v) hfr)
    have e2 := ((h'.whisk [] w).cast rfl rfl).smul r
    refine (DiagEq.of_eq ?_ ?_).trans (e1.trans ((DiagEq.of_eq e1.mem_right ?_).trans
      (e2.trans (DiagEq.of_eq e2.mem_right ?_))))
    · exact mul_mem_cells (toWord_mem hn _) (fromWord_mem hn _)
    · simp [toWord, fromWord, map_mul, mul_assoc]
    · simp [map_mul, map_smul]
    · simp [map_smul, smul_smul]

end Skein.CKM
