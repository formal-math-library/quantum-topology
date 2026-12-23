/-
Values of curve diagrams: existence, invariance under ambient isotopy, sizes of the reductions.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Value
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction

/-!
# Existence and isotopy invariance of values of curve diagrams

On a Hausdorff space with a closed set of marked points every curve diagram has a value along
the relations of the skein algebra, because every diagram is reduced to irreducible diagrams by
these relations.  The values of a diagram are the values of every diagram that is ambient
isotopic to it: the homeomorphism at the end of the isotopy carries resolutions, removable
loops, monogons and irreducible diagrams to the same, and an irreducible diagram to one of the
same class.

Each reduction lowers the size on which the uniqueness of the value inducts: a resolution has
one crossing less than the diagram, and the removal of a loop creates no crossing and leaves
fewer parts that are closed with closed complement.

## Main results

* `MarkedSurface.IsCurveDiagram.exists_isStateValue`: every curve diagram has a value.
* `MarkedSurface.IsStateValue.of_ambientIsotopic`: values are invariant under ambient isotopy.
* `MarkedSurface.IsResolution.reductionSize_lt`, `MarkedSurface.IsLoopRemoval.reductionSize_lt`:
  the two resolutions at a crossing, and what is left when a loop is removed, are smaller than
  the diagram.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- On a Hausdorff space with a closed set of marked points, every curve diagram has a value. -/
theorem IsCurveDiagram.exists_isStateValue [T2Space S] (hM : IsClosed M) {K : Set S}
    (hK : IsCurveDiagram M K) : ∃ v, IsStateValue M K v := by
  refine IsCurveDiagram.induction_reduction hM (P := fun K => ∃ v, IsStateValue M K v)
    (fun K h => ⟨_, IsStateValue.irreducible h⟩)
    (fun K K₁ K₂ p hK hK₁ hK₂ h h₁ h₂ => ?_) (fun K K' Q hK hK' h hQ hv => ?_)
    (fun K hK h => ⟨0, IsStateValue.monogon hK h⟩) K hK
  · obtain ⟨v₁, h₁⟩ := h₁
    obtain ⟨v₂, h₂⟩ := h₂
    exact ⟨v₁ + v₂, IsStateValue.resolution hK hK₁ hK₂ h h₁ h₂⟩
  · obtain ⟨v, hv⟩ := hv
    rcases hQ with rfl | ⟨p, rfl⟩
    · exact ⟨_, IsStateValue.loop hK hK' h hv⟩
    · exact ⟨_, IsStateValue.puncture hK hK' h hv⟩

/-- A value of a curve diagram is a value of every diagram that is ambient isotopic to it. -/
theorem IsStateValue.of_ambientIsotopic {K K' : Set S} {v : StateModule M}
    (h : IsStateValue M K v) (hKK' : AmbientIsotopic M K K') : IsStateValue M K' v := by
  obtain ⟨g, hc, h0, hg, rfl⟩ := hKK'
  have hiso : ∀ A : Set S, AmbientIsotopic M A (g 1 '' A) := fun A => ⟨g, hc, h0, hg, rfl⟩
  have hgM : g 1 '' M = M := image_marked_eq_of_fixed (g 1) (hg 1)
  induction h with
  | irreducible h =>
    have h' : IsIrreducible M (g 1 '' _) := (hiso _).isIrreducible h
    rw [(StateModule.of_eq_of_iff h h').2 (hiso _)]
    exact IsStateValue.irreducible h'
  | resolution hK hK₁ hK₂ h _ _ ih₁ ih₂ =>
    exact IsStateValue.resolution ((hiso _).isCurveDiagram hK) ((hiso _).isCurveDiagram hK₁)
      ((hiso _).isCurveDiagram hK₂) (h.image_of_forall_eq (g 1) (hg 1)) ih₁ ih₂
  | loop hK hK' h _ ih =>
    have h1 := h.image (g 1)
    rw [hgM, image_empty] at h1
    exact IsStateValue.loop ((hiso _).isCurveDiagram hK) ((hiso _).isCurveDiagram hK') h1 ih
  | puncture hK hK' h _ ih =>
    have h1 := h.image (g 1)
    rw [hgM, image_singleton] at h1
    exact IsStateValue.puncture ((hiso _).isCurveDiagram hK) ((hiso _).isCurveDiagram hK') h1 ih
  | monogon hK h =>
    have h1 := h.image (g 1)
    rw [hgM] at h1
    exact IsStateValue.monogon ((hiso _).isCurveDiagram hK) h1

/-- The point at which a diagram is resolved is a crossing of the diagram. -/
theorem IsResolution.isCrossing_center {K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) :
    IsCrossing M K p := by
  obtain ⟨e, hp, hp0, -, hM, hKe, -⟩ := h
  refine ⟨((image_inter_source_eq_iff e).1 hKe p hp).2 ?_, fun hpM => ?_, e, hp, hp0, hKe⟩
  · rw [hp0]
    exact Or.inl Complex.zero_re
  · have h1 := hM p ⟨hp, hpM⟩
    rw [hp0] at h1
    norm_num at h1

/-- On a Hausdorff space, each of the two resolutions of a curve diagram at a crossing is
smaller than the diagram: it has one crossing less. -/
theorem IsResolution.reductionSize_lt [T2Space S] {K K₁ K₂ : Set S} {p : S}
    (hK : IsCurveDiagram M K) (h : IsResolution M K p K₁ K₂) :
    reductionSize M K₁ < reductionSize M K ∧ reductionSize M K₂ < reductionSize M K :=
  ⟨Prod.Lex.toLex_lt_toLex.2
      (Or.inl (ncard_setOf_isCrossing_lt hK h.isCrossing_center h.isCrossing_left)),
    Prod.Lex.toLex_lt_toLex.2
      (Or.inl (ncard_setOf_isCrossing_lt hK h.isCrossing_center h.isCrossing_right))⟩

/-- On a Hausdorff space, what is left of a curve diagram when a loop is removed is smaller than
the diagram: its crossings are crossings of the diagram, and it has fewer parts that are closed
with closed complement, the loop being closed. -/
theorem IsLoopRemoval.reductionSize_lt [T2Space S] {K K' P : Set S} (hK : IsCurveDiagram M K)
    (h : IsLoopRemoval M K K' P) : reductionSize M K' < reductionSize M K := by
  have hsub : K' ⊂ K := h.left_ssubset
  obtain ⟨B, C, hD, rfl, hBK', -, -⟩ := h
  have hCcl : IsClosed C := hD.isCompact_circle.isClosed
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  have hdisj : ∀ x ∈ C, x ∉ K' := fun x hxC hxK' =>
    (eq_empty_iff_forall_notMem.1 hBK') x ⟨hCB hxC, hxK'⟩
  -- a crossing of what is left is a crossing of the diagram
  have hcr : {q | IsCrossing M K' q} ⊆ {q | IsCrossing M (K' ∪ C) q} := fun q hq => by
    obtain ⟨e, hqe, hq0, hKe⟩ := hq.2.2
    refine ⟨Or.inl hq.1, hq.2.1, e.restrOpen Cᶜ hCcl.isOpen_compl,
      ⟨hqe, fun hqC => hdisj q hqC hq.1⟩, hq0,
      (image_inter_source_eq_iff _).2 fun x hx => ?_⟩
    have hx' : x ∈ e.source ∧ x ∉ C := hx
    have hxe := (image_inter_source_eq_iff e).1 hKe x hx'.1
    exact ⟨fun h => hxe.1 (Or.resolve_right h hx'.2), fun h => Or.inl (hxe.2 h)⟩
  -- a part of what is left is a part of the diagram, and the diagram is not a part of the rest
  have hparts : {A : Set S | A ⊆ K' ∧ IsClosed A ∧ IsClosed (K' \ A)}.ncard <
      {A : Set S | A ⊆ K' ∪ C ∧ IsClosed A ∧ IsClosed ((K' ∪ C) \ A)}.ncard := by
    refine ncard_lt_ncard ⟨fun A hA => ⟨hA.1.trans subset_union_left, hA.2.1, ?_⟩, fun hle => ?_⟩
      hK.finite_setOf_isClosed_diff
    · have hu : (K' ∪ C) \ A = K' \ A ∪ C := by
        ext x
        constructor
        · rintro ⟨hx | hx, hxA⟩
          · exact Or.inl ⟨hx, hxA⟩
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact ⟨Or.inl hx.1, hx.2⟩
          · exact ⟨Or.inr hx, fun hxA => hdisj x hx (hA.1 hxA)⟩
      rw [hu]
      exact hA.2.2.union hCcl
    · have hmem : K' ∪ C ∈ {A : Set S | A ⊆ K' ∪ C ∧ IsClosed A ∧ IsClosed ((K' ∪ C) \ A)} :=
        ⟨subset_rfl, hK.isCompact.isClosed, by rw [Set.sdiff_self]; exact isClosed_empty⟩
      exact hsub.2 (hle hmem).1
  exact Prod.Lex.toLex_lt_toLex'.2
    ⟨ncard_le_ncard hcr hK.finite_crossings, fun _ => hparts⟩

end MarkedSurface
