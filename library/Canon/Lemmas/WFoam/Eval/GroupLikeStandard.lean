import Canon.Lemmas.WFoam.Eval.GroupLike
import Canon.Lemmas.WFoam.Eval.Standard
import Canon.Lemmas.WFoam.StrandMap.CoproductSwitch

/-!
# The boxes of an expansion are group-like

The series `e^{±a}` of a crossing is group-like, and so are the boxes built from group-like
series of the vertices and caps; so the value of a foam diagram at these boxes is group-like.

## Main results

* `WFoamB.ArrowAlgebra.isGroupLike_crossingSeries`.
* `WFoamB.ArrowSpace.isGroupLike_of_value_standard`.
-/

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The arrow between two strands is connected. -/
theorem of_arrow_mem_connected :
    of K (StrandDiagram.arrow 0 1 : StrandDiagram 2) ∈ StrandWords.connected K ∅ 0 1 := by
  have hw : (fun i => FreeMonoid.ofList ((StrandDiagram.arrow 0 1 : StrandDiagram 2).1 i)) =
      StrandWords.point (0 : Fin 2) (Sum.inl 0) * StrandWords.point 1 (Sum.inr 0) := by
    funext i
    fin_cases i <;> rfl
  have h := StrandWords.connected_le_connected (K := K) (μ' := 0) (by simp) 1
    (StrandWords.arrow_mem_connected (R := ∅) 0 (0 : Fin 2) 1)
  rwa [← hw, StrandWords.wordClass_diagram] at h

/-- The series of a crossing is group-like. -/
theorem isGroupLike_crossingSeries (s : Bool) :
    StrandWords.IsGroupLike (crossingSeries K s) := by
  refine StrandWords.isGroupLike_exp fun d => ?_
  have h : GradedCompletion.component (degreePart K 2) d (arrowSeries K) ∈
      StrandWords.connected K ∅ 0 d := by
    rw [arrowSeries, GradedCompletion.component_ofHomogeneous]
    split_ifs with hd
    · subst hd
      simpa [homogeneous, show (StrandDiagram.arrow 0 1 : StrandDiagram 2).degree = 1 by decide]
        using of_arrow_mem_connected (K := K)
    · exact Submodule.zero_mem _
  cases s
  · rw [if_neg Bool.false_ne_true, map_neg]
    exact Submodule.neg_mem _ h
  · exact h

omit [CharZero K] in
theorem component_zero_switchSeries {n : ℕ} (S : Fin n → Bool) {X : Series K n}
    (hX : GradedCompletion.component (degreePart K n) 0 X = 1) :
    GradedCompletion.component (degreePart K n) 0 (switchSeries K S X) = 1 := by
  rw [component_switchSeries, hX, show (1 : ArrowAlgebra K n) = of K (1 : StrandDiagram n) by
    rw [of, ← MonoidAlgebra.one_def, map_one], switchStrands_of]
  have h1 : StrandDiagram.endsOn S (1 : StrandDiagram n) = 0 := by
    rw [StrandDiagram.endsOn, show (1 : StrandDiagram n).1 = fun _ => [] from rfl]
    simp
  rw [h1, pow_zero, one_smul]
  congr 1
  apply Subtype.ext
  rw [StrandDiagram.reverseOn_val]
  funext i
  rw [show (1 : StrandDiagram n).1 = fun _ => [] from rfl]
  simp

end ArrowAlgebra

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K] (o : Bool)

/-- The value at the boxes of group-like vertex and cap series is group-like. -/
theorem isGroupLike_of_value_standard {W : ℕ → Series K 2} {C : Series K 1}
    (hW : ∀ v, StrandWords.IsGroupLike (W v))
    (hW0 : ∀ v, GradedCompletion.component (degreePart K 2) 0 (W v) = 1)
    (hC : StrandWords.IsGroupLike C)
    (hC0 : GradedCompletion.component (degreePart K 1) 0 C = 1)
    {d : Diagram Bool} (hd : d.Valid) {s : (foamSig o).Kind}
    (hs : IsOnSkeleton o s d.skeleton) {x : ∀ m, ArrowSpace K o s m}
    (hx : ∀ m, (x m).1 = value K o (BoxValues.standard W C) d m) : IsGroupLike K o x := by
  refine isGroupLike_of_value o _ hd ?_ ?_ ?_ ?_ hs hx
  · rintro (c | v)
    · exact isGroupLike_crossingSeries _
    · refine StrandWords.IsGroupLike.switchSeries ?_ _
      split_ifs
      · exact hW _
      · exact (hW _).tailSignSeries _
  · exact fun k => hC.switchSeries _
  · rintro (c | v)
    · exact GradedCompletion.component_zero_exp _
    · refine component_zero_switchSeries _ ?_
      split_ifs
      · exact hW0 _
      · rw [component_tailSignSeries, hW0, map_one]
  · exact fun k => component_zero_switchSeries _ hC0

end ArrowSpace

end WFoamB
