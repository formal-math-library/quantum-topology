import Canon.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.ArrowDiagram
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic

/-!
# The space of arrow diagrams: relations, augmentation, degrees

The TC, RI and 6T relations as equations between classes of diagrams, the augmentation and
the functionals that count the diagrams of a given degree, and the independence of the parts
of different degrees.
-/

namespace WKnot.ArrowSpace

open List

/-- The quotient map from formal combinations of diagrams to the space of arrow diagrams. -/
noncomputable def proj : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ArrowSpace :=
  (Submodule.span ℚ arrowRelations).mkQ

theorem proj_single (D : ArrowDiagram) (c : ℚ) : proj (Finsupp.single D c) = c • of D := by
  have h : Finsupp.single D c = c • Finsupp.single D (1 : ℚ) := by simp
  rw [h, map_smul]
  rfl

theorem proj_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) : proj r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)

theorem proj_surjective : Function.Surjective proj :=
  Submodule.mkQ_surjective _

/-- A TC relation holds in the space of arrow diagrams. -/
theorem of_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') : of D = of D' := by
  have key := proj_eq_zero_of_mem (Or.inl ⟨D, D', Or.inl h, rfl⟩)
  rwa [map_sub, proj_single, proj_single, one_smul, one_smul, sub_eq_zero] at key

/-- An RI relation holds in the space of arrow diagrams. -/
theorem of_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') : of D = of D' := by
  have key := proj_eq_zero_of_mem (Or.inl ⟨D, D', Or.inr h, rfl⟩)
  rwa [map_sub, proj_single, proj_single, one_smul, one_smul, sub_eq_zero] at key

/-- A 6T relation holds in the space of arrow diagrams. -/
theorem sum_sixTerms_eq_zero {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    ((sixTerms D.word a b c).map fun p => (p.1 : ℚ) • of p.2).sum = 0 := by
  have key := proj_eq_zero_of_mem (Or.inr ⟨D, a, b, c, h, rfl⟩)
  rw [map_list_sum, map_map] at key
  rw [← key]
  congr 1
  exact map_congr_left fun p _ => (proj_single p.2 p.1).symm

/-- The classes of the diagrams span the space of arrow diagrams. -/
theorem span_range_of : Submodule.span ℚ (Set.range of) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := proj_surjective x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single D c =>
    rw [proj_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

/-- The functional on formal combinations of diagrams that counts the diagrams with `m`
arrows. -/
noncomputable def count (m : ℕ) : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun D : ArrowDiagram => if D.degree = m then (1 : ℚ) else 0

/-- The functional on formal combinations of diagrams that counts all diagrams. -/
noncomputable def total : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ : ArrowDiagram => (1 : ℚ)

theorem total_single (D : ArrowDiagram) (c : ℚ) : total (Finsupp.single D c) = c := by
  simp [total, Finsupp.linearCombination_single]

theorem count_single (m : ℕ) (D : ArrowDiagram) (c : ℚ) :
    count m (Finsupp.single D c) = if D.degree = m then c else 0 := by
  simp [count, Finsupp.linearCombination_single]

theorem degree_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') : D'.degree = D.degree := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h
  exact ArrowDiagram.degree_ofWord_swapLetters D (mem_tails.1 ha) (mem_tails.1 hb)

theorem degree_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') : D'.degree = D.degree := by
  obtain ⟨a, ha, -, rfl⟩ := h
  exact ArrowDiagram.degree_ofWord_swapLetters D (mem_tails.1 ha)
    (D.valid_word.inr_mem_iff.2 (mem_tails.1 ha))

/-- The six terms of a 6T relation all have one arrow less than the diagram of the triangle. -/
theorem degree_sixTerms {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    ∀ p ∈ sixTerms D.word a b c, p.2.degree + 1 = D.degree := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have hv := D.valid_word
  have ha : a ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have hb : b ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have hc : c ∈ tails D.word := mem_tails.2 (h2.subset (by simp))
  have hv' := hv.triangleSwap ha hb hc
  have ht : tails (triangleSwap a b c D.word) ~ tails D.word :=
    Perm.tails (triangleSwap_perm hv ha hb hc)
  intro p hp
  simp only [sixTerms, mem_cons, not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv hc
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv hb
  · exact ArrowDiagram.degree_ofWord_deleteArrow hv ha
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 hc), ht.length_eq]; rfl
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 hb), ht.length_eq]; rfl
  · rw [ArrowDiagram.degree_ofWord_deleteArrow hv' (ht.mem_iff.2 ha), ht.length_eq]; rfl

/-- The relations are homogeneous: the count of the diagrams with `m` arrows vanishes on
them. -/
theorem count_eq_zero_of_mem (m : ℕ) {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    count m r = 0 := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · have hd : D'.degree = D.degree := h.elim degree_eq_of_tcPair degree_eq_of_riPair
    rw [map_sub, count_single, count_single, hd, sub_self]
  · have hd := degree_sixTerms h
    simp only [sixTerms, mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    simp only [sixTerms, map_cons, map_nil, sum_cons, sum_nil, map_add, map_zero, count_single]
    have e : ∀ E : ArrowDiagram, E.degree + 1 = D.degree → (E.degree = m ↔ D.degree = m + 1) :=
      fun E hE => by omega
    simp only [e _ d1, e _ d2, e _ d3, e _ d4, e _ d5, e _ d6]
    split_ifs <;> norm_num

/-- The sum of the coefficients vanishes on the relations. -/
theorem total_eq_zero_of_mem {r : ArrowDiagram →₀ ℚ} (hr : r ∈ arrowRelations) :
    total r = 0 := by
  rcases hr with ⟨D, D', -, rfl⟩ | ⟨D, a, b, c, -, rfl⟩
  · rw [map_sub, total_single, total_single, sub_self]
  · simp only [sixTerms, map_cons, map_nil, sum_cons, sum_nil, map_add, map_zero, total_single]
    norm_num

/-- The augmentation of the space of arrow diagrams: every diagram is sent to `1`. -/
noncomputable def augmentation : ArrowSpace →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ total
    (Submodule.span_le.2 fun _ hr => total_eq_zero_of_mem hr)

/-- The coefficient of degree `m` on the space of arrow diagrams: a diagram is sent to `1`
if it has `m` arrows and to `0` otherwise. -/
noncomputable def degreeCount (m : ℕ) : ArrowSpace →ₗ[ℚ] ℚ :=
  (Submodule.span ℚ arrowRelations).liftQ (count m)
    (Submodule.span_le.2 fun _ hr => count_eq_zero_of_mem m hr)

@[simp]
theorem augmentation_of (D : ArrowDiagram) : augmentation (of D) = 1 :=
  total_single D 1

theorem degreeCount_of (m : ℕ) (D : ArrowDiagram) :
    degreeCount m (of D) = if D.degree = m then 1 else 0 :=
  count_single m D 1

/-- No diagram vanishes in the space of arrow diagrams. -/
theorem of_ne_zero (D : ArrowDiagram) : of D ≠ 0 := by
  intro h
  have := augmentation_of D
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem of_mem_degreePart (D : ArrowDiagram) : of D ∈ degreePart D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- The coefficient of degree `n` vanishes on the part of degree `m ≠ n`. -/
theorem degreeCount_eq_zero_of_mem {m n : ℕ} (h : m ≠ n) {x : ArrowSpace}
    (hx : x ∈ degreePart m) : degreeCount n x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degreeCount_of, if_neg (by omega)]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- A diagram lies in the part of its own degree only. -/
theorem of_mem_degreePart_iff (D : ArrowDiagram) (m : ℕ) :
    of D ∈ degreePart m ↔ D.degree = m := by
  refine ⟨fun h => ?_, fun h => h ▸ of_mem_degreePart D⟩
  by_contra hne
  have := degreeCount_eq_zero_of_mem (n := D.degree) (fun e => hne e.symm) h
  rw [degreeCount_of, if_pos rfl] at this
  exact one_ne_zero this

/-- The parts of all degrees together span the space of arrow diagrams. -/
theorem iSup_degreePart : ⨆ m, degreePart m = ⊤ := by
  rw [eq_top_iff, ← span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  exact Submodule.mem_iSup_of_mem D.degree (of_mem_degreePart D)

namespace Completion

/-- An element of the graded completion is determined by its terms. -/
theorem ext {x y : Completion} (h : ∀ m, x m = y m) : x = y :=
  funext h

theorem zero_apply (m : ℕ) : (0 : Completion) m = 0 :=
  rfl

theorem add_apply (x y : Completion) (m : ℕ) : (x + y) m = x m + y m :=
  rfl

theorem neg_apply (x : Completion) (m : ℕ) : (-x) m = -x m :=
  rfl

theorem sub_apply (x y : Completion) (m : ℕ) : (x - y) m = x m - y m :=
  rfl

theorem smul_apply (c : ℚ) (x : Completion) (m : ℕ) : (c • x) m = c • x m :=
  rfl

/-- The term of degree `m` of an element of the graded completion, as a linear map. -/
def term (m : ℕ) : Completion →ₗ[ℚ] degreePart m where
  toFun x := x m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Completion

end WKnot.ArrowSpace
