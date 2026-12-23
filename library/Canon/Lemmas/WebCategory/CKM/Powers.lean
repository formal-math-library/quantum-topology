/-
Merging and splitting strands labelled one in the spider of SL_n.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.WebCategory.CKM.Webs

/-!
# The merge of `k` strands labelled one

* `Skein.CKM.mergeOnes`, `Skein.CKM.splitOnes`: the merge of `k` strands `1⁺` into one strand
  `k⁺` and the split back.
* `Skein.CKM.mergeOnes_add`, `Skein.CKM.splitOnes_add`: independence of the order of merging.
* `Skein.CKM.splitOnes_mergeOnes`: merging after splitting is multiplication by `[k]!`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K]

/-- The word of `k` upward strands labelled one. -/
abbrev ones (hn : 1 < n) (k : ℕ) : List (signature n).Colour :=
  List.replicate k (upward ⟨1, Nat.one_pos, hn⟩)

/-- Words of strands labelled one add up. -/
theorem ones_add (hn : 1 < n) (a b : ℕ) : ones hn (a + b) = ones hn a ++ ones hn b :=
  (List.replicate_append_replicate ..).symm

/-- The word of one strand labelled one. -/
theorem ones_one (hn : 1 < n) : ones hn 1 = strand n 1 := (strand_of_mem ⟨Nat.one_pos, hn⟩).symm

variable (n K) in
/-- The merge of `k` strands labelled one. -/
def mergeOnes : ℕ → (signature n).Diagram K
  | 0 => 1
  | k + 1 => whisk K [] (strand n 1) (mergeOnes k) * mergeWeb K k 1

variable (n K) in
/-- The split into `k` strands labelled one. -/
def splitOnes : ℕ → (signature n).Diagram K
  | 0 => 1
  | k + 1 => splitWeb K k 1 * whisk K [] (strand n 1) (splitOnes k)

/-- Merging one strand is the identity. -/
theorem mergeOnes_one (hn : 1 < n) : mergeOnes n K 1 = 1 := by
  simp [mergeOnes, mergeWeb, show ¬ n < 1 by omega]

/-- Splitting one strand is the identity. -/
theorem splitOnes_one (hn : 1 < n) : splitOnes n K 1 = 1 := by
  simp [splitOnes, splitWeb, show ¬ n < 1 by omega]

/-- The boundary words of the merge of strands labelled one. -/
theorem mergeOnes_mem (hn : 1 < n) : ∀ k, mergeOnes n K k ∈ webSpan K (ones hn k) (strand n k)
  | 0 => one_mem_webSpan strand_zero.symm
  | k + 1 => mul_mem_cells (y := strand n k ++ strand n 1)
      (whisk_mem _ _ (mergeOnes_mem hn k) (by rw [ones_add hn k 1, ones_one]; rfl) rfl)
      (mergeWeb_mem k 1)

/-- The boundary words of the split into strands labelled one. -/
theorem splitOnes_mem (hn : 1 < n) : ∀ k, splitOnes n K k ∈ webSpan K (strand n k) (ones hn k)
  | 0 => one_mem_webSpan strand_zero
  | k + 1 => mul_mem_cells (y := strand n k ++ strand n 1)
      (splitWeb_mem k 1)
      (whisk_mem _ _ (splitOnes_mem hn k) rfl (by rw [ones_add hn k 1, ones_one]; rfl))

variable (v : Kˣ)

/-- The bigon. -/
theorem bigon_diagEq {a b : ℕ} (h : a + b ≤ n) :
    DiagEq (relations n v) (strand n (a + b)) (strand n (a + b))
      (splitWeb K a b * mergeWeb K a b) (qBinomial v (a + b) a • 1) :=
  baseRelation_diagEq v (.bigon a b h) (mul_mem_cells (splitWeb_mem a b) (mergeWeb_mem a b))
    (Submodule.smul_mem _ _ (one_mem_webSpan rfl))

/-- Associativity of merges. -/
theorem mergeAssoc_diagEq {a b c : ℕ} (h : a + b + c ≤ n) :
    DiagEq (relations n v) (strand n a ++ strand n b ++ strand n c) (strand n (a + b + c))
      (whisk K [] (strand n c) (mergeWeb K a b) * mergeWeb K (a + b) c)
      (whisk K (strand n a) [] (mergeWeb K b c) * mergeWeb K a (b + c)) := by
  refine baseRelation_diagEq v (.mergeAssoc a b c h) ?_ ?_
  · exact mul_mem_cells (y := strand n (a + b) ++ strand n c)
      (whisk_mem _ _ (mergeWeb_mem a b) rfl rfl) (mergeWeb_mem _ c)
  · rw [show a + b + c = a + (b + c) by omega]
    exact mul_mem_cells (y := strand n a ++ strand n (b + c))
      (whisk_mem _ _ (mergeWeb_mem b c) (by simp) (by simp)) (mergeWeb_mem a _)

/-- Associativity of splits. -/
theorem splitAssoc_diagEq {a b c : ℕ} (h : a + b + c ≤ n) :
    DiagEq (relations n v) (strand n (a + b + c)) (strand n a ++ strand n b ++ strand n c)
      (splitWeb K (a + b) c * whisk K [] (strand n c) (splitWeb K a b))
      (splitWeb K a (b + c) * whisk K (strand n a) [] (splitWeb K b c)) := by
  refine baseRelation_diagEq v (.splitAssoc a b c h) ?_ ?_
  · exact mul_mem_cells (y := strand n (a + b) ++ strand n c)
      (splitWeb_mem _ c) (whisk_mem _ _ (splitWeb_mem a b) rfl rfl)
  · rw [show a + b + c = a + (b + c) by omega]
    exact mul_mem_cells (y := strand n a ++ strand n (b + c))
      (splitWeb_mem a _) (whisk_mem _ _ (splitWeb_mem b c) (by simp) (by simp))

/-- The binomial coefficient of a bigon with a strand labelled one. -/
theorem qBinomial_succ_self (k : ℕ) : qBinomial v (k + 1) k = qInt v ((k : ℤ) + 1) := by
  induction k with
  | zero => simp [qBinomial, qInt_one]
  | succ k ih =>
    rw [qBinomial, qBinomial_self, ih]
    push_cast
    rw [qInt_add_one v ((k : ℤ) + 1), show (k : ℤ) + 1 - k = 1 by ring, zpow_one]
    ring

/-- Splitting into strands labelled one and merging back. -/
theorem splitOnes_mergeOnes (hn : 1 < n) : ∀ k, k ≤ n →
    DiagEq (relations n v) (strand n k) (strand n k) (splitOnes n K k * mergeOnes n K k)
      (qFactorial v k • 1)
  | 0, _ => DiagEq.of_eq (mul_mem_cells (splitOnes_mem hn 0) (mergeOnes_mem hn 0))
      (by simp [splitOnes, mergeOnes, qFactorial_zero])
  | k + 1, h => by
    have e1 := ((splitOnes_mergeOnes hn k (by omega)).whisk [] (strand n 1))
    rw [map_mul, map_smul, map_one] at e1
    have e2 := ((DiagEq.refl (rel := relations n v) (splitWeb_mem (K := K) k 1)).mul e1).mul
      (DiagEq.refl (rel := relations n v) (mergeWeb_mem (K := K) k 1))
    have e3 := (bigon_diagEq v (K := K) h).smul (qFactorial v k)
    rw [smul_smul, qBinomial_succ_self] at e3
    refine DiagEq.trans (DiagEq.of_eq ?_ ?_) (e2.trans ?_)
    · exact mul_mem_cells (splitOnes_mem hn _) (mergeOnes_mem hn _)
    · simp only [splitOnes, mergeOnes, mul_assoc]
    · refine DiagEq.trans (DiagEq.of_eq e2.mem_right ?_) (e3.trans (DiagEq.of_eq e3.mem_right ?_))
      · rw [mul_smul_comm, mul_one, smul_mul_assoc]
      · rw [qFactorial_succ]

/-- Merging `a + b` strands labelled one is merging `a`, merging `b` and merging the results. -/
theorem mergeOnes_add (hn : 1 < n) (a : ℕ) : ∀ b, a + b ≤ n →
    DiagEq (relations n v) (ones hn (a + b)) (strand n (a + b)) (mergeOnes n K (a + b))
      (whisk K [] (ones hn b) (mergeOnes n K a) * whisk K (strand n a) [] (mergeOnes n K b) *
        mergeWeb K a b)
  | 0, h => DiagEq.of_eq (mergeOnes_mem hn a) (by
      simp [mergeOnes, mergeWeb, show ¬ n < a by omega])
  | b + 1, h => by
    have e1 := (mergeOnes_add hn a b (by omega)).whisk [] (strand n 1)
    have hx : [] ++ ones hn (a + b) ++ strand n 1 = ones hn (a + (b + 1)) := by
      rw [← Nat.add_assoc, ones_add hn (a + b) 1, ones_one]; rfl
    have e2 := (e1.cast hx rfl).mul
      (DiagEq.refl (rel := relations n v) (mergeWeb_mem (K := K) (a + b) 1))
    refine (DiagEq.of_eq e2.mem_left (by rfl)).trans (e2.trans ?_)
    have hb : ones hn (b + 1) = ones hn b ++ strand n 1 := by rw [ones_add, ones_one]
    have e3 := (DiagEq.refl (rel := relations n v)
      (mul_mem_cells
        (whisk_mem [] (ones hn b ++ strand n 1) (mergeOnes_mem (K := K) hn a)
          (show _ = ones hn (a + (b + 1)) by rw [← hb, List.nil_append, ← ones_add]) rfl)
        (whisk_mem (strand n a) (strand n 1) (mergeOnes_mem (K := K) hn b)
          (show _ = [] ++ strand n a ++ (ones hn b ++ strand n 1) by simp) rfl))).mul
      (mergeAssoc_diagEq v (K := K) (a := a) (b := b) (c := 1) (by omega))
    refine (DiagEq.of_eq e2.mem_right ?_).trans (e3.trans (DiagEq.of_eq e3.mem_right ?_))
    · simp [map_mul, whisk_whisk, mul_assoc]
    · rw [hb]
      simp [mergeOnes, map_mul, whisk_whisk, mul_assoc]

/-- Splitting into `a + b` strands labelled one is splitting into `a` and `b`, then each. -/
theorem splitOnes_add (hn : 1 < n) (a : ℕ) : ∀ b, a + b ≤ n →
    DiagEq (relations n v) (strand n (a + b)) (ones hn (a + b)) (splitOnes n K (a + b))
      (splitWeb K a b *
        (whisk K (strand n a) [] (splitOnes n K b) * whisk K [] (ones hn b) (splitOnes n K a)))
  | 0, h => DiagEq.of_eq (splitOnes_mem hn a) (by
      simp [splitOnes, splitWeb, show ¬ n < a by omega])
  | b + 1, h => by
    have e1 := (splitOnes_add hn a b (by omega)).whisk [] (strand n 1)
    have hx : [] ++ ones hn (a + b) ++ strand n 1 = ones hn (a + (b + 1)) := by
      rw [← Nat.add_assoc, ones_add hn (a + b) 1, ones_one]; rfl
    have e2 := (DiagEq.refl (rel := relations n v) (splitWeb_mem (K := K) (a + b) 1)).mul
      (e1.cast rfl hx)
    refine (DiagEq.of_eq e2.mem_left (by rfl)).trans (e2.trans ?_)
    have hb : ones hn (b + 1) = ones hn b ++ strand n 1 := by rw [ones_add, ones_one]
    have e3 := (splitAssoc_diagEq v (K := K) (a := a) (b := b) (c := 1) (by omega)).mul
      (DiagEq.refl (rel := relations n v)
        (mul_mem_cells (z := ones hn (a + (b + 1)))
          (whisk_mem (strand n a) (strand n 1) (splitOnes_mem (K := K) hn b) rfl
            (show _ = [] ++ strand n a ++ (ones hn b ++ strand n 1) by simp))
          (whisk_mem [] (ones hn b ++ strand n 1) (splitOnes_mem (K := K) hn a) rfl
            (by rw [← hb, List.nil_append, ← ones_add]))))
    refine (DiagEq.of_eq e2.mem_right ?_).trans (e3.trans (DiagEq.of_eq e3.mem_right ?_))
    · simp [map_mul, whisk_whisk, mul_assoc]
    · rw [hb]
      simp [splitOnes, map_mul, whisk_whisk, mul_assoc]

end Skein.CKM
