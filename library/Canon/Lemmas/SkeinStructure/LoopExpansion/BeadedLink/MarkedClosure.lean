/-
The closure of diagrams on pieces of strands with the marks of the windings.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.Closure
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.Split
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.Unsymmetrise
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Push

/-!
# The marked closure

A number `P t` for each piece `t` is the winding before the piece.  The marked closure of degree
`N` of a diagram on the pieces is the term of degree `N` in the new colour of the diagram with the
pieces joined and every leg on the piece `t` marked `exp (P t x)`.  It is defined on classes, as
a conjugation by struts followed by joining.

## Main definitions

* `SkeinStructure.LoopExpansion.markedClosure k hc P N`: the closure.
* `SkeinStructure.LoopExpansion.closureSeries k hc P y`: the series of all degrees of a series.

## Main results

* `SkeinStructure.LoopExpansion.markedClosure_of`: the value on a diagram.
* `SkeinStructure.LoopExpansion.markedClosure_mem_markedSpan`: it is a combination of series of
  marked diagrams.
* `SkeinStructure.LoopExpansion.splitMap_markedClosure`: it commutes with splitting.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Finset

namespace SkeinStructure.LoopExpansion

open Beads

/-- The sites of strands beside the colour carry no link relations. -/
theorem withColour_interval_ne {S : Type} (s : Option S) :
    withColour (fun _ : S => SiteKind.interval) s ≠ SiteKind.circledAsterisk := by
  cases s <;> simp [withColour]

variable (k : Type*) [Field k] [CharZero k] {ι σ : Type} [Fintype ι] [DecidableEq ι]
  {c : σ → List ι} (hc : IsCutting c) (P : ι → k)

/-- The term of degree `N` in the new colour of the marked closure. -/
def markedClosure (N : ℕ) : TangleSpace k (fun _ : ι => SiteKind.interval) →ₗ[k]
    TangleSpace k (withColour fun _ : σ => SiteKind.interval) :=
  joinColours k (isColouredJoining_cutColour hc) ∘ₗ colourLift k _ P N ∘ₗ besideColour k _

/-- **The value on a diagram.** -/
theorem markedClosure_of (D : TangleDiagram ι) (N : ℕ) :
    markedClosure k hc P N (TangleSpace.of k _ D) =
      expand k _ (D.join c hc) (legMarks P D) (D.degree + N) := by
  rw [markedClosure, LinearMap.comp_apply, LinearMap.comp_apply, besideColour_of,
    colourLift_term_zero D fun _ _ => rfl]
  exact joinColours_expand k hc D _ _

/-- The empty diagram has no further terms. -/
theorem markedClosure_empty (N : ℕ) :
    markedClosure k hc P N (TangleSpace.of k _ (TangleDiagram.empty ι)) =
      if N = 0 then term k _ ((TangleDiagram.empty ι).join c hc) 0 else 0 := by
  have h : legMarks P (TangleDiagram.empty ι) = fun _ => 1 :=
    funext fun h => h.elim (fun v => v.1.elim) fun l => l.elim
  rw [markedClosure_of, h]
  refine (expand_one k _ _ _).trans (ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl)
  change (TangleDiagram.empty ι).degree = _ ↔ N = 0
  omega

/-- The degree. -/
theorem markedClosure_mem_degreePart {δ : ℕ} {y : TangleSpace k fun _ : ι => SiteKind.interval}
    (hy : y ∈ TangleSpace.degreePart k _ δ) (N : ℕ) :
    markedClosure k hc P N y ∈ TangleSpace.degreePart k _ (δ + N) := by
  refine (Submodule.span_le (p := (TangleSpace.degreePart k _ (δ + N)).comap
    (markedClosure k hc P N))).2 ?_ hy
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, markedClosure_of, ← hD]
  exact expand_mem_degreePart k _ _ _ _

omit [DecidableEq ι] in
/-- The marks of the legs are the exponentials of the windings. -/
theorem legMarks_mem {M : Set (PowerSeries k)} (h1 : 1 ∈ M)
    (hM : ∀ t, PowerSeries.rescale (P t) (PowerSeries.exp k) ∈ M) (D : TangleDiagram ι)
    (h : HalfEdge D.V D.L) : legMarks P D h ∈ M := by
  rcases h with v | q
  · exact h1
  · obtain ⟨t, ht⟩ := D.legs_cover q
    change PowerSeries.rescale (legWeight P D q) _ ∈ M
    rw [legWeight_eq P D ht]
    exact hM t

/-- **The marked closure of a homogeneous element is a combination of marked diagrams.** -/
theorem markedClosure_mem_markedSpan {M : Set (PowerSeries k)} (h1 : 1 ∈ M)
    (hM : ∀ t, PowerSeries.rescale (P t) (PowerSeries.exp k) ∈ M) {δ : ℕ}
    {y : TangleSpace k fun _ : ι => SiteKind.interval} (hy : y ∈ TangleSpace.degreePart k _ δ) :
    (fun d => if δ ≤ d then markedClosure k hc P (d - δ) y else 0) ∈
      markedSpan k (fun _ : σ => SiteKind.interval) M δ := by
  let Φ : TangleSpace k (fun _ : ι => SiteKind.interval) →ₗ[k]
      ℕ → TangleSpace k (withColour fun _ : σ => SiteKind.interval) :=
    LinearMap.pi fun d => if δ ≤ d then markedClosure k hc P (d - δ) else 0
  have e : (fun d => if δ ≤ d then markedClosure k hc P (d - δ) y else 0) = Φ y :=
    funext fun d => by
      change _ = (if δ ≤ d then markedClosure k hc P (d - δ) else 0) y
      split_ifs <;> rfl
  rw [e]
  refine (Submodule.span_le (p := (markedSpan k _ M δ).comap Φ)).2 ?_ hy
  rintro _ ⟨D, hD, rfl⟩
  refine Submodule.subset_span ⟨D.join c hc, legMarks P D, hD, legMarks_mem k P h1 hM D,
    funext fun d => ?_⟩
  change (if δ ≤ d then markedClosure k hc P (d - δ) else 0) _ = _
  split_ifs with h
  · rw [markedClosure_of, hD, Nat.add_sub_cancel' h]
  · exact (expand_eq_zero_of_lt k _ (D.join c hc) (legMarks P D)
      (hD.symm ▸ not_le.1 h : d < D.degree)).symm

/-- Diagrams with equal graphs and lists of legs are equal. -/
theorem mk_eq_mk {S V L : Type} {iV : Fintype V} {dV : DecidableEq V} {iL : Fintype L}
    {dL : DecidableEq L} {G G' : Diagram V L} {l l' : S → List L} (hG : G = G') (hl : l = l')
    (h1 h2 h3 h4 h1' h2' h3' h4') :
    (@TangleDiagram.mk S V L iV dV iL dL G l h1 h2 h3 h4 : TangleDiagram S) =
      @TangleDiagram.mk S V L iV dV iL dL G' l' h1' h2' h3' h4' := by
  subst hG hl
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Joining a part is the part of the joined diagram. -/
theorem part_join (D : TangleDiagram ι) {C : D.V ⊕ D.L → Fin 2} (hC : D.IsNodeColoring C)
    (i : Fin 2) :
    (D.part C hC i).join c hc =
      (D.join c hc).part C (show (D.join c hc).IsNodeColoring C from hC) i := by
  have e : ∀ s, ((D.part C hC i).join c hc).legs s =
      ((D.join c hc).part C (show (D.join c hc).IsNodeColoring C from hC) i).legs s := fun _ =>
    List.filterMap_flatMap.symm
  let X := (D.part C hC i).join c hc
  let Y := (D.join c hc).part C (show (D.join c hc).IsNodeColoring C from hC) i
  have hi : ∀ z, (D.join c hc).partIncl (fun a => C a = i) z = D.partIncl (fun a => C a = i) z := by
    rintro (⟨v, j⟩ | l) <;> rfl
  have e6 : Y.graph = X.graph := Diagram.ext fun x => (D.join c hc).partIncl_injective _
    (((D.join c hc).partIncl_restrictGraph_pair _ (IsNodeColoring.isPart (D := D.join c hc) hC i)
      x).trans ((congrArg D.graph.pair (hi x)).trans
        ((D.partIncl_restrictGraph_pair _ (hC.isPart i) x).symm.trans (hi _).symm)))
  exact mk_eq_mk (iV := X.fintypeV) (dV := X.decEqV) (iL := X.fintypeL) (dL := X.decEqL) e6.symm
    (funext e) X.legs_nodup X.legs_disjoint X.legs_cover X.linked_leg Y.legs_nodup Y.legs_disjoint
    Y.legs_cover Y.linked_leg

omit [DecidableEq ι] in
/-- The marks of a part are those of the diagram. -/
theorem legMarks_part (D : TangleDiagram ι) {C : D.V ⊕ D.L → Fin 2} (hC : D.IsNodeColoring C)
    (i : Fin 2) :
    legMarks P (D.part C hC i) = fun h => legMarks P D (partHalf hC i h) := by
  funext h
  rcases h with ⟨v, j⟩ | q
  · rfl
  · obtain ⟨t, ht⟩ := (D.part C hC i).legs_cover q
    obtain ⟨a, ha, ha'⟩ := List.mem_filterMap.1 ht
    split_ifs at ha' with h
    cases ha'
    change PowerSeries.rescale _ _ = PowerSeries.rescale _ _
    rw [legWeight_eq P _ ht, legWeight_eq P D (q := a) ha]

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- **The marked closure commutes with splitting.** -/
theorem splitMap_markedClosure
    (β : TangleSpace k (withColour fun _ : σ => SiteKind.interval) →ₗ[k]
      TangleSpace k (withColour fun _ : σ => SiteKind.interval) →ₗ[k] M)
    (hι : ∀ _ : ι, SiteKind.interval ≠ SiteKind.circledAsterisk) (N : ℕ)
    (y : TangleSpace k fun _ : ι => SiteKind.interval) :
    TangleSpace.splitMap withColour_interval_ne β (markedClosure k hc P N y) =
      ∑ p ∈ antidiagonal N, TangleSpace.splitMap hι
        (β.compl₁₂ (markedClosure k hc P p.1) (markedClosure k hc P p.2)) y := by
  induction y using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  | hsmul r a ha => simp only [map_smul, ha, Finset.smul_sum]
  | hof D =>
    rw [markedClosure_of]
    refine (splitMap_expand (D := D.join c hc) withColour_interval_ne β (legMarks P D) N).trans ?_
    simp only [TangleSpace.splitMap_of, splitSum, LinearMap.compl₁₂_apply, markedClosure_of]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hC : D.IsNodeColoring C
    · rw [dif_pos (show (D.join c hc).IsNodeColoring C from hC)]
      simp only [dif_pos hC]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine congrArg₂ (fun x y => β x y) ?_ ?_ <;>
      · refine congrFun (expand_congr (part_join hc D hC _).symm (heq_of_eq ?_)) _
        rw [legMarks_part k P D hC]
        funext h
        rcases h with ⟨v, j⟩ | q <;> rfl
    · rw [dif_neg (show ¬(D.join c hc).IsNodeColoring C from hC)]
      simp only [dif_neg hC, Finset.sum_const_zero]

end SkeinStructure.LoopExpansion

end
