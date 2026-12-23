import Canon.Lemmas.WKnot.ArrowSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module

/-!
# Appending the words of two arrow diagrams without renaming the arrows

The juxtaposition of two arrow diagrams renames the arrows of the second diagram before its
word is appended to the word of the first. If the second word is appended as it stands, two
diagrams that both have arrows share the arrow `0`, the result is not the word of a diagram,
and `ArrowDiagram.ofWord` returns the empty diagram. This degenerate operation still respects
the relations among arrow diagrams, because the sum of the coefficients and the coefficient
of the empty diagram vanish on them. It is not the juxtaposition product: it shows that the product
`WKnot.ArrowSpace.mul` has to keep the arrows apart.
-/

namespace WKnot

open List

namespace ArrowDiagram

/-- A diagram has no arrow exactly when its word is empty. -/
theorem degree_eq_zero_iff (D : ArrowDiagram) : D.degree = 0 ↔ D.word = [] := by
  refine ⟨fun h => ?_, fun h => by rw [degree, h]; rfl⟩
  have ht : tails D.word = [] := List.length_eq_zero_iff.1 h
  have hh : heads D.word = [] := by
    have hp := D.isArrowWord.2
    rw [ht] at hp
    exact hp.eq_nil
  refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
  cases x with
  | inl a =>
    have ha : a ∈ tails D.word := mem_tails.2 hx
    rw [ht] at ha
    exact List.not_mem_nil ha
  | inr a =>
    have ha : a ∈ heads D.word := mem_heads.2 hx
    rw [hh] at ha
    exact List.not_mem_nil ha

/-- A diagram with arrows has an arrow numbered `0`. -/
theorem zero_mem_tails (D : ArrowDiagram) (h : D.word ≠ []) : 0 ∈ tails D.word := by
  rw [D.isArrowWord.1, List.mem_range]
  exact Nat.pos_of_ne_zero fun h0 => h (D.degree_eq_zero_iff.1 h0)

/-- The diagram of the two words of two diagrams, the second appended to the first without
renaming its arrows: it is the other diagram if one of the two has no arrow, and the empty
diagram otherwise, because the two words then share the arrow `0`. -/
theorem ofWord_word_append_word (D E : ArrowDiagram) :
    ofWord (D.word ++ E.word) =
      if D.word = [] then E else if E.word = [] then D else ⟨[], by decide⟩ := by
  split_ifs with hD hE
  · rw [hD, nil_append, ofWord_word]
  · rw [hE, append_nil, ofWord_word]
  · refine ofWord_of_not_valid fun hv => ?_
    have hn := hv.nodup_tails
    rw [tails_append] at hn
    exact (List.nodup_append.1 hn).2.2 0 (D.zero_mem_tails hD) 0 (E.zero_mem_tails hE) rfl

end ArrowDiagram

namespace ArrowSpace

/-- The bilinear map on formal combinations of arrow diagrams that appends the word of the
second diagram to the word of the first without renaming its arrows. -/
noncomputable def appendMul :
    (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (ArrowDiagram →₀ ℚ) :=
  Finsupp.lsum ℚ fun D =>
    LinearMap.toSpanSingleton ℚ _
      (Finsupp.lmapDomain ℚ ℚ fun E => ArrowDiagram.ofWord (D.word ++ E.word))

/-- On two diagrams the unrenamed append is the diagram of the two words, one after the
other. -/
theorem appendMul_single_single (D E : ArrowDiagram) (a b : ℚ) :
    appendMul (Finsupp.single D a) (Finsupp.single E b) =
      Finsupp.single (ArrowDiagram.ofWord (D.word ++ E.word)) (a * b) := by
  simp [appendMul, Finsupp.smul_single]

/-- The class of the unrenamed append of two formal combinations: a combination without
arrows acts as a scalar, and two diagrams with arrows give the empty diagram. -/
theorem proj_appendMul (x y : ArrowDiagram →₀ ℚ) :
    proj (appendMul x y) = count 0 y • proj x + count 0 x • proj y +
      ((total x - count 0 x) * (total y - count 0 y) - count 0 x * count 0 y) •
        of ⟨[], by decide⟩ := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']
    module
  | single D a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, hy, hy']
      module
    | single E b =>
      rw [appendMul_single_single, ArrowDiagram.ofWord_word_append_word]
      simp only [proj_single, count_single, total_single, ArrowDiagram.degree_eq_zero_iff]
      split_ifs with hD hE hE
      · have e : D = ⟨[], by decide⟩ := ArrowDiagram.ext_word hD
        subst e
        module
      · have e : D = ⟨[], by decide⟩ := ArrowDiagram.ext_word hD
        subst e
        module
      · have e : E = ⟨[], by decide⟩ := ArrowDiagram.ext_word hE
        subst e
        module
      · module

/-- The sum of the coefficients vanishes on the span of the relations. -/
theorem total_eq_zero_of_mem_span {r : ArrowDiagram →₀ ℚ}
    (hr : r ∈ Submodule.span ℚ arrowRelations) : total r = 0 :=
  (Submodule.span_le (p := LinearMap.ker total)).2 (fun _ h => total_eq_zero_of_mem h) hr

/-- The count of the diagrams with `m` arrows vanishes on the span of the relations. -/
theorem count_eq_zero_of_mem_span (m : ℕ) {r : ArrowDiagram →₀ ℚ}
    (hr : r ∈ Submodule.span ℚ arrowRelations) : count m r = 0 :=
  (Submodule.span_le (p := LinearMap.ker (count m))).2 (fun _ h => count_eq_zero_of_mem m h) hr

/-- The unrenamed append respects the relations among arrow diagrams in its first
argument. -/
theorem span_le_ker_appendMul :
    Submodule.span ℚ arrowRelations ≤
      LinearMap.ker (appendMul.compr₂ (Submodule.mkQ (Submodule.span ℚ arrowRelations))) := by
  intro r hr
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun y => ?_
  change proj (appendMul r y) = 0
  rw [proj_appendMul, total_eq_zero_of_mem_span hr, count_eq_zero_of_mem_span 0 hr,
    show proj r = 0 from (Submodule.Quotient.mk_eq_zero _).2 hr]
  simp

/-- The unrenamed append respects the relations among arrow diagrams in its second
argument. -/
theorem span_le_ker_appendMul_flip :
    Submodule.span ℚ arrowRelations ≤
      LinearMap.ker
        (appendMul.compr₂ (Submodule.mkQ (Submodule.span ℚ arrowRelations))).flip := by
  intro r hr
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun x => ?_
  change proj (appendMul x r) = 0
  rw [proj_appendMul, total_eq_zero_of_mem_span hr, count_eq_zero_of_mem_span 0 hr,
    show proj r = 0 from (Submodule.Quotient.mk_eq_zero _).2 hr]
  simp

end ArrowSpace

end WKnot
