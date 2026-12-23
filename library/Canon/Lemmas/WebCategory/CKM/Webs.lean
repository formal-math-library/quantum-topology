/-
The generating webs of the spider of SL_n as diagrams between strand words.
-/
import Canon.Skein.Spider.CKMWeb
import Canon.Lemmas.WebCategory.DiagEq

/-!
# Merges, splits and rungs

* `Skein.CKM.mergeWeb_mem`, `Skein.CKM.splitWeb_mem`: the boundary words of merge and split.
* `Skein.CKM.rungE_mem`, `Skein.CKM.rungF_mem`: the boundary words of the rungs.
* `Skein.CKM.baseRelation_diagEq`: the relations as equalities of webs.
-/

universe u

open PresentedBicategory Skein Skein.PlanarWebSignature Skein.PlanarWebCategory

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K]

/-- Strands labelled zero are erased. -/
theorem strand_zero : strand n 0 = [] := dif_neg (by omega)

/-- Strands labelled `n` or more are erased. -/
theorem strand_of_le {a : ℕ} (h : n ≤ a) : strand n a = [] := dif_neg (by omega)

/-- The word of a strand with a label in range. -/
theorem strand_of_mem {a : ℕ} (h : 0 < a ∧ a < n) : strand n a = [upward ⟨a, h⟩] := dif_pos h

/-- The empty list of layers between equal words. -/
theorem one_mem_webSpan {x y : List (signature n).Colour} (h : x = y) :
    (1 : (signature n).Diagram K) ∈ webSpan K x y := one_mem_cells_of_eq () h

/-- One layer. -/
theorem layer_mem_webSpan {l r x y : List (signature n).Colour} {p : (signature n).Piece}
    (hx : x = l ++ p.dom ++ r) (hy : y = l ++ p.cod ++ r) : layer K l p r ∈ webSpan K x y :=
  ι_mem_cells ⟨rfl, rfl, hx, hy.symm⟩

/-- Strands beside a combination of diagrams. -/
theorem whisk_mem {x y x' y' : List (signature n).Colour} {m : (signature n).Diagram K}
    (u v : List (signature n).Colour) (h : m ∈ webSpan K x y) (hx : u ++ x ++ v = x')
    (hy : u ++ y ++ v = y') : whisk K u v m ∈ webSpan K x' y' := by
  subst hx hy
  exact whisk_mem_cells u v h

/-- The tag with its distinguished side on the right joins `k` up to `n - k` down. -/
theorem tagWebRight_mem_webSpan (k : Label n) :
    tagWebRight K k ∈ webSpan K [upward k] [downward k.compl] := by
  refine mul_mem_cells (y := [upward k, downward k, downward k.compl])
    (layer_mem_webSpan rfl ?_) (layer_mem_webSpan rfl rfl)
  simp [Piece.cod, signature, VertexKind.baseLegs, k.compl_compl]; rfl

/-- The tag on a downward strand. -/
theorem cotagWebRight_mem (k : Label n) :
    cotagWebRight K k ∈ webSpan K [downward k] [upward k.compl] := by
  refine mul_mem_cells (y := [downward k, upward k, upward k.compl])
    (layer_mem_webSpan rfl ?_) (layer_mem_webSpan ?_ rfl)
  · simp [Piece.cod, signature, VertexKind.baseLegs, k.compl_compl]; rfl
  · simp [Piece.dom, signature]; rfl

/-- Labels add up to `n`. -/
theorem upward_compl {a b : ℕ} (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) (h : a + b = n) :
    Label.compl (n := n) ⟨b, hb⟩ = (⟨a, ha⟩ : Label n) := Subtype.ext (show n - b = a by omega)

/-- The boundary words of a merge. -/
theorem mergeWeb_mem (a b : ℕ) :
    mergeWeb (n := n) K a b ∈ webSpan K (strand n a ++ strand n b) (strand n (a + b)) := by
  unfold mergeWeb
  by_cases h0 : n < a + b
  · rw [if_pos h0]; exact zero_mem _
  rw [if_neg h0]
  by_cases h : 0 < a ∧ 0 < b
  · rw [dif_pos h]
    by_cases h' : a + b < n
    · rw [dif_pos h', strand_of_mem ⟨h.1, by omega⟩, strand_of_mem ⟨h.2, by omega⟩,
        strand_of_mem ⟨by omega, h'⟩]
      let k : Label n := ⟨a, h.1, by omega⟩
      let l : Label n := ⟨b, h.2, by omega⟩
      refine mul_mem_cells (y := [upward k, downward k, upward (k.add l h')])
        (mul_mem_cells (y := [upward k, upward l, downward l, downward k,
          upward (k.add l h')]) ?_ ?_) ?_
      · exact layer_mem_webSpan rfl rfl
      · exact layer_mem_webSpan rfl rfl
      · exact layer_mem_webSpan rfl rfl
    · have hab : a + b = n := by omega
      have h'' : a < n ∧ b < n := by omega
      rw [dif_neg h', dif_pos h'', strand_of_mem ⟨h.1, h''.1⟩, strand_of_mem ⟨h.2, h''.2⟩,
        strand_of_le (by omega)]
      refine mul_mem_cells (whisk_mem _ _ (tagWebRight_mem_webSpan _) rfl rfl) (layer_mem_webSpan ?_ rfl)
      rw [upward_compl ⟨h.1, h''.1⟩ ⟨h.2, h''.2⟩ hab]
      rfl
  · rw [dif_neg h]
    refine one_mem_webSpan ?_
    rcases (show a = 0 ∨ b = 0 by omega) with rfl | rfl
    · rw [strand_zero, List.nil_append, Nat.zero_add]
    · rw [strand_zero, List.append_nil, Nat.add_zero]

/-- The boundary words of a split. -/
theorem splitWeb_mem (a b : ℕ) :
    splitWeb (n := n) K a b ∈ webSpan K (strand n (a + b)) (strand n a ++ strand n b) := by
  unfold splitWeb
  by_cases h0 : n < a + b
  · rw [if_pos h0]; exact zero_mem _
  rw [if_neg h0]
  by_cases h : 0 < a ∧ 0 < b
  · rw [dif_pos h]
    by_cases h' : a + b < n
    · rw [dif_pos h', strand_of_mem ⟨h.1, by omega⟩, strand_of_mem ⟨h.2, by omega⟩,
        strand_of_mem ⟨by omega, h'⟩]
      let k : Label n := ⟨a, h.1, by omega⟩
      let l : Label n := ⟨b, h.2, by omega⟩
      exact mul_mem_cells (y := [upward (k.add l h'), downward (k.add l h'), upward k, upward l])
        (layer_mem_webSpan rfl rfl) (layer_mem_webSpan rfl rfl)
    · have hab : a + b = n := by omega
      have h'' : a < n ∧ b < n := by omega
      rw [dif_neg h', dif_pos h'', strand_of_mem ⟨h.1, h''.1⟩, strand_of_mem ⟨h.2, h''.2⟩,
        strand_of_le (by omega)]
      refine mul_mem_cells (layer_mem_webSpan rfl rfl) (whisk_mem _ _ (cotagWebRight_mem _) rfl ?_)
      rw [upward_compl ⟨h.2, h''.2⟩ ⟨h.1, h''.1⟩ (by omega)]
      rfl
  · rw [dif_neg h]
    refine one_mem_webSpan ?_
    rcases (show a = 0 ∨ b = 0 by omega) with rfl | rfl
    · rw [strand_zero, List.nil_append, Nat.zero_add]
    · rw [strand_zero, List.append_nil, Nat.add_zero]

/-- The boundary words of a rung to the left. -/
theorem rungE_mem {r a b a' b' : ℕ} (h₁ : a' = a + r) (h₂ : b' + r = b) :
    rungE (n := n) K r a b ∈
      webSpan K (strand n a ++ strand n b) (strand n a' ++ strand n b') := by
  unfold rungE
  split_ifs with h
  · exact zero_mem _
  obtain rfl : b' = b - r := by omega
  subst h₁
  refine mul_mem_cells (y := strand n a ++ strand n r ++ strand n (b - r))
    (whisk_mem _ _ (splitWeb_mem r (b - r)) ?_ ?_) (whisk_mem _ _ (mergeWeb_mem a r) rfl ?_)
  · rw [List.append_nil, show r + (b - r) = b by omega]
  · simp
  · rfl

/-- The boundary words of a rung to the right. -/
theorem rungF_mem {s a b a' b' : ℕ} (h₁ : a' + s = a) (h₂ : b' = b + s) :
    rungF (n := n) K s a b ∈
      webSpan K (strand n a ++ strand n b) (strand n a' ++ strand n b') := by
  unfold rungF
  split_ifs with h
  · exact zero_mem _
  obtain rfl : a' = a - s := by omega
  subst h₂
  refine mul_mem_cells (y := strand n (a - s) ++ strand n s ++ strand n b)
    (whisk_mem _ _ (splitWeb_mem (a - s) s) ?_ rfl) (whisk_mem _ _ (mergeWeb_mem s b) ?_ ?_)
  · rw [List.nil_append, show a - s + s = a by omega]
  · simp
  · rw [List.append_nil, Nat.add_comm b s]

variable (v : Kˣ)

/-- A relation is an equality of webs. -/
theorem baseRelation_diagEq {x y : List (signature n).Colour}
    {m m' : (signature n).Diagram K} (h : baseRelation n v x y (m - m'))
    (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K x y) :
    DiagEq (relations n v) x y m m' :=
  diagEq_of_rel (Or.inl h) hm hm'

end Skein.CKM
