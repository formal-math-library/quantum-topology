/-
Induction on curve diagrams along the relations of the skein algebra.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.ClopenParts
import Canon.Lemmas.MarkedSurface.CircleOnLine
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# Reducing a curve diagram to irreducible diagrams

On a Hausdorff space with a closed set of marked points, every curve diagram is reduced to
irreducible diagrams by finitely many steps of four kinds: resolving a crossing, removing a loop
that bounds a disc with at most one marked point and misses the rest of the diagram, and
discarding a diagram with a monogon.  `MarkedSurface.IsCurveDiagram.induction_reduction` states
this as an induction principle: a property of subsets that holds for the irreducible diagrams and
for the diagrams with a monogon, and that passes from the two resolutions of a diagram at a
crossing to the diagram and from a diagram without such a loop to the diagram with the loop,
holds for all curve diagrams.

The crossings are resolved first, by induction on their number.  A diagram without crossings is
treated by induction on the number of its parts that are closed with closed complement in it: a
loop that can be removed is such a part, so removing it leaves fewer of them.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A loop that is removed from a diagram is not contained in what is left: the rest is a proper
subset of the diagram. -/
theorem IsLoopRemoval.left_ssubset {K K' Q : Set S} (h : IsLoopRemoval M K K' Q) : K' ⊂ K := by
  obtain ⟨B, C, hD, rfl, hBK', -, -⟩ := h
  obtain ⟨c, hc⟩ := SkeinAlgebra.nonempty_of_isDisk hD
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  refine ⟨subset_union_left, fun hsub => ?_⟩
  have hmem : c ∈ B ∩ K' := ⟨hCB hc, hsub (Or.inr hc)⟩
  rw [hBK'] at hmem
  exact hmem

/-- The boundary circle of a closed disc is compact. -/
theorem IsDisk.isCompact_circle {B C : Set S} (h : IsDisk B C) : IsCompact C := by
  obtain ⟨f, hf, -, rfl⟩ := h
  have hcompact : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl : IsClosed {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  exact hcl.isCompact.image hf.continuous

/-- A curve diagram without crossings to which none of the relations (U), (P) and (M) applies is
irreducible: no loop of it bounds a disc with at most one marked point that misses the rest of
the diagram, and it has no monogon. -/
theorem IsCurveDiagram.isIrreducible_of_not_isCrossing {K : Set S} (hK : IsCurveDiagram M K)
    (hc : ∀ p, ¬ IsCrossing M K p)
    (hl : ∀ K' Q : Set S, Q.Subsingleton → ¬ IsLoopRemoval M K K' Q) (hm : ¬ HasMonogon M K) :
    IsIrreducible M K :=
  ⟨hK, fun p hp hpM => (hK.unmarked p hp hpM).resolve_right fun hx => hc p ⟨hp, hpM, hx⟩,
    fun K' => hl K' ∅ subsingleton_empty, fun K' p => hl K' {p} subsingleton_singleton, hm⟩

variable [T2Space S]

/-- In a curve diagram without crossings, a loop that bounds a disc which misses the rest of the
diagram and has no marked point on it is a part of the diagram that is closed with closed
complement: both the rest of the diagram and the loop are closed. -/
theorem IsLoopRemoval.isClosed_and_isClosed_diff {K K' Q : Set S} (hK : IsCurveDiagram M K)
    (hc : ∀ p, ¬ IsCrossing M K p) (h : IsLoopRemoval M K K' Q) :
    IsClosed K' ∧ IsClosed (K \ K') := by
  obtain ⟨B, C, hD, rfl, hBK, hBM, hQC⟩ := h
  have hCB : C ⊆ B := by
    obtain ⟨f, -, rfl, rfl⟩ := hD
    exact image_subset_range _ _
  have hCcl : IsClosed C := hD.isCompact_circle.isClosed
  have hdisj : ∀ p ∈ C, p ∉ K' := fun p hpC hpK => by
    have hmem : p ∈ B ∩ K' := ⟨hCB hpC, hpK⟩
    rw [hBK] at hmem
    exact hmem
  have hCM : ∀ c ∈ C, c ∉ M := fun c hcC hcM => by
    have hmem : c ∈ Q ∩ C := ⟨hBM ▸ ⟨hCB hcC, hcM⟩, hcC⟩
    rw [hQC] at hmem
    exact hmem
  -- near a point of the loop the diagram is the loop
  have hopen : ∀ c ∈ C, ∃ U : Set S, IsOpen U ∧ c ∈ U ∧ (K' ∪ C) ∩ U ⊆ C := fun c hcC => by
    refine hD.exists_isOpen_inter_subset subset_union_right hcC ?_
    exact (hK.unmarked c (Or.inr hcC) (hCM c hcC)).resolve_right fun hx =>
      hc c ⟨Or.inr hcC, hCM c hcC, hx⟩
  choose! U hU hcU hKU using hopen
  have hdiff : (K' ∪ C) \ K' = C := by
    ext x
    exact ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨Or.inr hx, hdisj x hx⟩⟩
  have heq : K' = (K' ∪ C) ∩ (⋃ c ∈ C, U c)ᶜ := by
    ext x
    constructor
    · refine fun hx => ⟨Or.inl hx, fun hxU => ?_⟩
      obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.1 hxU
      exact hdisj x (hKU c hcC ⟨Or.inl hx, hxc⟩) hx
    · rintro ⟨hx, hxU⟩
      exact hx.resolve_right fun hxC => hxU (mem_iUnion₂.2 ⟨x, hxC, hcU x hxC⟩)
  refine ⟨?_, by rw [hdiff]; exact hCcl⟩
  rw [heq]
  exact hK.isCompact.isClosed.inter (isOpen_biUnion fun c hc => hU c hc).isClosed_compl

/-- Induction on curve diagrams without crossings: a property that holds for the irreducible
diagrams and for the diagrams with a monogon, and that passes to a diagram from what is left of
it when a loop bounding a disc with at most one marked point is removed, holds for every curve
diagram without crossings. -/
theorem IsCurveDiagram.induction_loop {P : Set S → Prop}
    (hirr : ∀ K, IsIrreducible M K → P K)
    (hloop : ∀ K K' Q, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' Q →
      (Q = ∅ ∨ ∃ p, Q = {p}) → P K' → P K)
    (hmono : ∀ K, IsCurveDiagram M K → HasMonogon M K → P K) :
    ∀ K, IsCurveDiagram M K → (∀ p, ¬ IsCrossing M K p) → P K := by
  intro K hK hc
  induction hn : {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)}.ncard
    using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  by_cases hm : HasMonogon M K
  · exact hmono K hK hm
  by_cases hl : ∀ K' Q : Set S, Q.Subsingleton → ¬ IsLoopRemoval M K K' Q
  · exact hirr K (hK.isIrreducible_of_not_isCrossing hc hl hm)
  push Not at hl
  obtain ⟨K', Q, hQ, hl⟩ := hl
  obtain ⟨hK'cl, hdiff⟩ := hl.isClosed_and_isClosed_diff hK hc
  have hsub : K' ⊂ K := hl.left_ssubset
  have hK' : IsCurveDiagram M K' := hK.of_isClosed_diff hsub.subset hK'cl hdiff
  -- what is left has no crossing
  have hc' : ∀ p, ¬ IsCrossing M K' p := fun p hp => by
    have hpK : p ∉ K \ K' := fun h => h.2 hp.1
    obtain ⟨e, hpe, hp0, hKe⟩ := hp.2.2
    refine hc p ⟨hsub.subset hp.1, hp.2.1, e.restrOpen _ hdiff.isOpen_compl, ⟨hpe, hpK⟩, hp0, ?_⟩
    ext z
    constructor
    · rintro ⟨x, ⟨hxK, hxs, hxW⟩, rfl⟩
      have hxK' : x ∈ K' := by_contra fun h => hxW ⟨hxK, h⟩
      have h : e x ∈ e '' (K' ∩ e.source) := ⟨x, ⟨hxK', hxs⟩, rfl⟩
      rw [hKe] at h
      exact ⟨h.1, (e.restrOpen _ hdiff.isOpen_compl).map_source ⟨hxs, hxW⟩⟩
    · rintro ⟨hzA, hzt, -⟩
      have h : z ∈ e '' (K' ∩ e.source) := by
        rw [hKe]
        exact ⟨hzA, hzt⟩
      obtain ⟨x, ⟨hxK', hxs⟩, rfl⟩ := h
      exact ⟨x, ⟨hsub.subset hxK', hxs, fun h => h.2 hxK'⟩, rfl⟩
  -- and fewer parts that are closed with closed complement
  have hlt : {A : Set S | A ⊆ K' ∧ IsClosed A ∧ IsClosed (K' \ A)}.ncard < n := by
    rw [← hn]
    refine ncard_lt_ncard ⟨fun A hA => ⟨hA.1.trans hsub.subset, hA.2.1, ?_⟩, fun hle => ?_⟩
      hK.finite_setOf_isClosed_diff
    · have hu : K \ A = K' \ A ∪ K \ K' := by
        ext x
        constructor
        · intro hx
          by_cases hxK' : x ∈ K'
          · exact Or.inl ⟨hxK', hx.2⟩
          · exact Or.inr ⟨hx.1, hxK'⟩
        · rintro (hx | hx)
          · exact ⟨hsub.subset hx.1, hx.2⟩
          · exact ⟨hx.1, fun hxA => hx.2 (hA.1 hxA)⟩
      rw [hu]
      exact hA.2.2.union hdiff
    · have hKmem : K ∈ {A : Set S | A ⊆ K ∧ IsClosed A ∧ IsClosed (K \ A)} :=
        ⟨subset_rfl, hK.isCompact.isClosed, by rw [sdiff_self]; exact isClosed_empty⟩
      exact hsub.2 (hle hKmem).1
  exact hloop K K' Q hK hK' hl (hQ.eq_empty_or_singleton.imp_right fun ⟨p, hp⟩ => ⟨p, hp⟩)
    (ih _ hlt K' hK' hc' rfl)

/-- Induction on curve diagrams along the relations of the skein algebra, on a Hausdorff space
with a closed set of marked points.  A property of subsets holds for every curve diagram if it
holds for the irreducible diagrams and for the diagrams with a monogon, passes to a diagram from
its two resolutions at a crossing, and passes to a diagram from what is left of it when a loop
bounding a disc with at most one marked point is removed. -/
theorem IsCurveDiagram.induction_reduction (hM : IsClosed M) {P : Set S → Prop}
    (hirr : ∀ K, IsIrreducible M K → P K)
    (hres : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
      IsResolution M K p K₁ K₂ → P K₁ → P K₂ → P K)
    (hloop : ∀ K K' Q, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' Q →
      (Q = ∅ ∨ ∃ p, Q = {p}) → P K' → P K)
    (hmono : ∀ K, IsCurveDiagram M K → HasMonogon M K → P K) :
    ∀ K, IsCurveDiagram M K → P K := by
  intro K hK
  induction hn : {p : S | IsCrossing M K p}.ncard generalizing K with
  | zero =>
    refine IsCurveDiagram.induction_loop hirr hloop hmono K hK fun p hp => ?_
    have hempty := (ncard_eq_zero hK.finite_crossings).1 hn
    exact (eq_empty_iff_forall_notMem.1 hempty) p hp
  | succ n ih =>
    obtain ⟨p, hp⟩ : {p : S | IsCrossing M K p}.Nonempty := by
      rw [← ncard_pos hK.finite_crossings]
      omega
    obtain ⟨K₁, K₂, hr, hK₁, hK₂, h₁, h₂⟩ := hK.exists_resolution hM hp
    have hcount : ∀ K' : Set S, (∀ q, IsCrossing M K' q ↔ IsCrossing M K q ∧ q ≠ p) →
        {q : S | IsCrossing M K' q}.ncard = n := fun K' h' => by
      have heq : {q : S | IsCrossing M K' q} = {q : S | IsCrossing M K q} \ {p} := by
        ext q
        exact h' q
      rw [heq, ncard_sdiff_singleton_of_mem hp, hn]
      rfl
    exact hres K K₁ K₂ p hK hK₁ hK₂ hr (ih K₁ hK₁ (hcount K₁ h₁)) (ih K₂ hK₂ (hcount K₂ h₂))

end MarkedSurface
