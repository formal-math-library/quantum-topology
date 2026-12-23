/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Surface.Curve
import Canon.Skein.MullerBasis

/-!
# Simple diagrams and corner charts under an open and closed embedding

Let `j : S → S'` be an embedding whose range is open and closed and which keeps and reflects
boundary points, as the inclusion of a union of components and every diffeomorphism are.  The
predicates that make up Müller's condition on a diagram are then the same in `S` and in the range
of `j`: relative multicurves, trivial arcs, charts at boundary punctures and the corner arcs at
them.  A connected picture that meets the range lies in it, and lifts.

## Main statements

* `Skein.isRelMulticurve_image`, `Skein.isRelMulticurve_preimage`,
  `Surface.IsRelMulticurve.union`: relative multicurves of a summand.
* `Skein.isTrivialArc_image_iff`: trivial arcs.
* `Skein.exists_isCornerChart_lift`, `Skein.isCornerCurveAt_image_iff`: charts at boundary
  punctures and corner arcs at them.
-/

open Set Function Topology
open Skein.PuncturedBoundary (ne_zero_of_mem_cornerCurve)
open Skein.PuncturedHalfPlane (pt ne_zero_of_val)
open Skein.TwoPunctures (isPreconnected_compl_zero)
open scoped Manifold ContDiff

/-! ### Disjoint unions of relative multicurves -/

namespace Surface

/-- The union of two disjoint relative multicurves is a relative multicurve. -/
theorem IsRelMulticurve.union {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] {P P' C C' : Set F} (h : IsRelMulticurve J P C)
    (h' : IsRelMulticurve J P' C') (hd : Disjoint C C') :
    IsRelMulticurve J (P ∪ P') (C ∪ C') := by
  obtain ⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, rfl, rfl⟩ := h
  obtain ⟨n', m', c', γ', hc', hγ', hcd', hγd', hcγ', rfl, rfl⟩ := h'
  simp only [disjoint_union_left, disjoint_union_right, disjoint_iUnion_left,
    disjoint_iUnion_right] at hd
  have hcc : ∀ i k, Disjoint (c i) (c' k) := fun i k => (hd.1 k).1 i
  have hgc : ∀ i k, Disjoint (range (γ i)) (c' k) := fun i k => (hd.1 k).2 i
  have hcg : ∀ i k, Disjoint (c i) (range (γ' k)) := fun i k => (hd.2 k).1 i
  have hgg : ∀ i k, Disjoint (range (γ i)) (range (γ' k)) := fun i k => (hd.2 k).2 i
  refine ⟨n + n', m + m', Fin.append c c', Fin.append γ γ', fun i => ?_, fun i => ?_,
    fun i k hik => ?_, fun i k hik => ?_, fun i k => ?_, ?_, ?_⟩
  · cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hc i
    | right i => simpa only [Fin.append_right] using hc' i
  · cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hγ i
    | right i => simpa only [Fin.append_right] using hγ' i
  · cases i using Fin.addCases <;> cases k using Fin.addCases <;>
      simp only [onFun, Fin.append_left, Fin.append_right]
    exacts [hcd fun h => hik (congrArg (Fin.castAdd n') h), hcc _ _, (hcc _ _).symm,
      hcd' fun h => hik (congrArg (Fin.natAdd n) h)]
  · cases i using Fin.addCases <;> cases k using Fin.addCases <;>
      simp only [onFun, Fin.append_left, Fin.append_right]
    exacts [hγd fun h => hik (congrArg (Fin.castAdd m') h), hgg _ _, (hgg _ _).symm,
      hγd' fun h => hik (congrArg (Fin.natAdd m) h)]
  · cases i using Fin.addCases <;> cases k using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    exacts [hcγ _ _, hcg _ _, (hgc _ _).symm, hcγ' _ _]
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact Or.inl ⟨Fin.castAdd n' i, by rwa [Fin.append_left]⟩
      · exact Or.inr ⟨Fin.castAdd m' i, by rwa [Fin.append_left]⟩
      · exact Or.inl ⟨Fin.natAdd n i, by rwa [Fin.append_right]⟩
      · exact Or.inr ⟨Fin.natAdd m i, by rwa [Fin.append_right]⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> cases i using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right] at hi
      exacts [Or.inl (Or.inl ⟨_, hi⟩), Or.inr (Or.inl ⟨_, hi⟩), Or.inl (Or.inr ⟨_, hi⟩),
        Or.inr (Or.inr ⟨_, hi⟩)]
  · ext x
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Fin.castAdd m' i, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd m i, by rwa [Fin.append_right]⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] at hi
      exacts [Or.inl ⟨_, hi⟩, Or.inr ⟨_, hi⟩]

end Surface

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  {j : S → S'}

/-! ### Relative multicurves -/

/-- The image of a relative multicurve is a relative multicurve. -/
theorem isRelMulticurve_image (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) {P C : Set S}
    (h : Surface.IsRelMulticurve I P C) : Surface.IsRelMulticurve I' (j '' P) (j '' C) := by
  obtain ⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, rfl, rfl⟩ := h
  refine ⟨n, m, fun i => j '' c i, fun k => j ∘ γ k, fun i => ⟨(hc i).1.image hj, fun hd => ?_, ?_⟩,
    fun k => ⟨hj.comp (hγ k).1, fun t => (hb _).trans ((hγ k).2 t)⟩, fun i k hik => ?_,
    fun i k hik => ?_, fun i k => ?_, ?_, ?_⟩
  · obtain ⟨f, hf, himg⟩ := hd
    have hall : ∀ z, f z ∈ range j := by
      have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
        Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
      let z₁ : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
      have h1 : f z₁ ∈ range j :=
        by
        have h2 : f z₁ ∈ f '' {z | ‖(z : ℂ)‖ = 1} := ⟨z₁, by simp [z₁], rfl⟩
        rw [himg] at h2
        exact image_subset_range j (c i) h2
      exact forall_mem_of_isClopen hf.continuous hcl (x₀ := z₁) h1
    choose g hg using hall
    have hfg : j ∘ g = f := funext hg
    refine (hc i).2.1 ⟨g, IsEmbedding.of_comp (hj.isInducing.continuous_iff.2
      (hfg ▸ hf.continuous)) hj.continuous (hfg ▸ hf), hj.injective.image_injective ?_⟩
    rw [← image_comp, hfg, himg]
  · exact disjoint_left.2 fun _ ⟨x, hx, hxy⟩ hy =>
      disjoint_left.1 (hc i).2.2 hx ((hb x).1 (hxy ▸ hy))
  · exact (disjoint_image_iff hj.injective).2 (hcd hik)
  · simpa only [onFun, range_comp] using (disjoint_image_iff hj.injective).2 (hγd hik)
  · simpa only [range_comp] using (disjoint_image_iff hj.injective).2 (hcγ i k)
  · simp only [image_union, image_iUnion, range_comp]
  · ext y
    constructor
    · rintro ⟨x, ⟨k, hk | hk⟩, rfl⟩
      · exact ⟨k, Or.inl (congrArg j hk)⟩
      · exact ⟨k, Or.inr (congrArg j hk)⟩
    · rintro ⟨k, hk | hk⟩
      · exact ⟨γ k 0, ⟨k, Or.inl rfl⟩, hk⟩
      · exact ⟨γ k 1, ⟨k, Or.inr rfl⟩, hk⟩

/-- The part over a summand of a relative multicurve is a relative multicurve. -/
theorem isRelMulticurve_preimage (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) {P C : Set S'}
    (h : Surface.IsRelMulticurve I' P C) :
    Surface.IsRelMulticurve I (j ⁻¹' P) (j ⁻¹' C) := by
  classical
  obtain ⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, rfl, rfl⟩ := h
  -- the curves that lie in the summand
  have hcsub : ∀ i x, j x ∈ c i → c i ⊆ range j := fun i x hx => by
    obtain ⟨δ, hδ, hr⟩ := (hc i).1
    rw [← hr] at hx ⊢
    obtain ⟨z, hz⟩ := hx
    exact range_subset_iff.2 (forall_mem_of_isClopen hδ.continuous hcl (x₀ := z) ⟨x, hz.symm⟩)
  have hγsub : ∀ k x, j x ∈ range (γ k) → ∀ t, γ k t ∈ range j := by
    rintro k x ⟨t, ht⟩
    exact forall_mem_of_isClopen (hγ k).1.continuous hcl (x₀ := t) ⟨x, ht.symm⟩
  obtain ⟨n₁, e, he, herange⟩ : ∃ (n₁ : ℕ) (e : Fin n₁ → Fin n), Injective e ∧
      range e = {i | c i ⊆ range j} := by
    obtain ⟨n₁, e, he⟩ := (toFinite {i | c i ⊆ range j}).fin_param
    exact ⟨n₁, e, he.1, he.2⟩
  obtain ⟨m₁, e', he', herange'⟩ : ∃ (m₁ : ℕ) (e' : Fin m₁ → Fin m), Injective e' ∧
      range e' = {k | ∀ t, γ k t ∈ range j} := by
    obtain ⟨m₁, e', he⟩ := (toFinite {k | ∀ t, γ k t ∈ range j}).fin_param
    exact ⟨m₁, e', he.1, he.2⟩
  have hin : ∀ i, c (e i) ⊆ range j := fun i => by
    have h : e i ∈ range e := mem_range_self i
    rwa [herange] at h
  have hin' : ∀ k t, γ (e' k) t ∈ range j := fun k => by
    have h : e' k ∈ range e' := mem_range_self k
    rwa [herange'] at h
  choose δ hδ using hin'
  have hjδ : ∀ k, j ∘ δ k = γ (e' k) := fun k => funext (hδ k)
  refine ⟨n₁, m₁, fun i => j ⁻¹' c (e i), δ, fun i => ⟨?_, fun hd => ?_, ?_⟩,
    fun k => ⟨IsEmbedding.of_comp (hj.isInducing.continuous_iff.2
      (hjδ k ▸ (hγ (e' k)).1.continuous)) hj.continuous (hjδ k ▸ (hγ (e' k)).1),
      fun t => by rw [← hb, hδ]; exact (hγ (e' k)).2 t⟩,
    fun i k hik => (hcd (he.ne hik)).preimage j, fun i k hik => ?_, fun i k => ?_, ?_, ?_⟩
  · obtain ⟨δ', hδ', hr⟩ := (hc (e i)).1
    have hall : ∀ z, δ' z ∈ range j := fun z => hin i (hr ▸ mem_range_self z)
    choose g hg using hall
    have hjg : j ∘ g = δ' := funext hg
    refine ⟨g, IsEmbedding.of_comp (hj.isInducing.continuous_iff.2
      (hjg ▸ hδ'.continuous)) hj.continuous (hjg ▸ hδ'), hj.injective.image_injective ?_⟩
    rw [image_preimage_eq_of_subset (hin i), ← range_comp, hjg, hr]
  · refine (hc (e i)).2.1 ?_
    simpa only [image_preimage_eq_of_subset (hin i)] using hd.image hj
  · exact disjoint_left.2 fun x hx hxb => disjoint_left.1 (hc (e i)).2.2 hx ((hb x).2 hxb)
  · refine (disjoint_image_iff hj.injective).1 ?_
    simpa only [← range_comp, hjδ] using hγd (he'.ne hik)
  · refine (disjoint_image_iff hj.injective).1 ?_
    simpa only [← range_comp, hjδ, image_preimage_eq_of_subset (hin i)] using hcγ (e i) (e' k)
  · ext x
    simp only [mem_preimage, mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · obtain ⟨l, rfl⟩ : i ∈ range e := herange ▸ hcsub i x hi
        exact Or.inl ⟨l, hi⟩
      · obtain ⟨l, rfl⟩ : k ∈ range e' := herange' ▸ hγsub k x hk
        obtain ⟨t, ht⟩ := hk
        exact Or.inr ⟨l, t, hj.injective ((hδ l t).trans ht)⟩
    · rintro (⟨i, hi⟩ | ⟨k, t, rfl⟩)
      · exact Or.inl ⟨e i, hi⟩
      · exact Or.inr ⟨e' k, t, (hδ k t).symm⟩
  · ext x
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hmem : j x ∈ range (γ k) := hk.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
      obtain ⟨l, rfl⟩ : k ∈ range e' := herange' ▸ hγsub k x hmem
      exact ⟨l, hk.imp (fun h => hj.injective ((hδ l 0).trans h))
        fun h => hj.injective ((hδ l 1).trans h)⟩
    · rintro ⟨k, hk⟩
      exact ⟨e' k, hk.imp (fun h => by rw [← h, hδ]) fun h => by rw [← h, hδ]⟩

/-! ### Trivial arcs -/

/-- A trivial arc of a summand is one of the surface, and conversely. -/
theorem isTrivialArc_image_iff (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (α : Set S) :
    IsTrivialArc I' (j '' α) ↔ IsTrivialArc I α := by
  constructor
  · rintro ⟨ψ, hψ, hinj, hbd, himg⟩
    have hne : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hmem : ψ (pt (1 / 4) 0 hne) ∈ range j :=
      image_subset_range j α (himg ▸ mem_image_of_mem ψ (by norm_num [cornerCurve]))
    have hall : ∀ x, ψ x ∈ range j := forall_mem_of_isClopen hψ hcl (x₀ := pt (1 / 4) 0 hne) hmem
    choose g hg using hall
    have hjg : j ∘ g = ψ := funext hg
    refine ⟨g, hj.isInducing.continuous_iff.2 (hjg ▸ hψ), fun x hx y hy h => hinj hx hy ?_,
      fun x => ?_, hj.injective.image_injective ?_⟩
    · rw [← hg x, ← hg y, h]
    · rw [← hb, hg]
      exact hbd x
    · rw [← image_comp, hjg, himg]
  · rintro ⟨ψ, hψ, hinj, hbd, rfl⟩
    exact ⟨j ∘ ψ, hj.continuous.comp hψ, hj.injective.comp_injOn hinj,
      fun x => (hb _).trans (hbd x), image_comp j ψ _⟩

/-! ### Charts at boundary punctures -/

/-- A chart at a boundary puncture keeps being one after a change at the origin. -/
theorem IsCornerChart.congr {ψ ψ' : EuclideanHalfSpace 2 → S} (h : IsCornerChart I ψ)
    (he : EqOn ψ' ψ {0}ᶜ) : IsCornerChart I ψ' := by
  refine ⟨h.1.congr he, ?_, fun x hx => by rw [he hx]; exact h.2.2 x hx⟩
  have heq : (standardHalfDisc \ {0}).domRestrict ψ' = (standardHalfDisc \ {0}).domRestrict ψ :=
    funext fun x => he x.2.2
  rw [heq]
  exact h.2.1

/-- The corner arcs at a puncture depend on the chart only away from the origin. -/
theorem IsCornerCurveAt.congr {ψ ψ' : EuclideanHalfSpace 2 → S} {α : Set S}
    (h : IsCornerCurveAt I ψ α) (he : EqOn ψ' ψ {0}ᶜ) : IsCornerCurveAt I ψ' α := by
  obtain ⟨φ, hφ, hnear, himg⟩ := h
  refine ⟨φ, hφ, ?_, himg⟩
  rwa [image_congr fun x hx => he hx.2]

/-- The image of a chart at a boundary puncture of a summand is one of the surface. -/
theorem IsCornerChart.image_summand (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) {ψ : EuclideanHalfSpace 2 → S}
    (h : IsCornerChart I ψ) : IsCornerChart I' (j ∘ ψ) :=
  ⟨hj.continuous.comp_continuousOn h.1,
    (IsClosedEmbedding.mk hj hcl.1).comp h.2.1, fun x hx => (hb _).trans (h.2.2 x hx)⟩

/-- A chart at a boundary puncture that meets a summand is, away from the origin, the image of a
chart at a boundary puncture of the summand. -/
theorem exists_isCornerChart_lift (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) {ψ : EuclideanHalfSpace 2 → S'}
    (h : IsCornerChart I' ψ) {z : EuclideanHalfSpace 2} (hz : z ≠ 0) (hzj : ψ z ∈ range j) :
    ∃ φ : EuclideanHalfSpace 2 → S, IsCornerChart I φ ∧ EqOn (j ∘ φ) ψ {0}ᶜ := by
  classical
  have hall : ∀ x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)), ψ x ∈ range j := by
    have : PreconnectedSpace ({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
      Subtype.preconnectedSpace isPreconnected_compl_zero
    exact fun x hx => forall_mem_of_isClopen h.1.domRestrict hcl (x₀ := ⟨z, hz⟩) hzj ⟨x, hx⟩
  obtain ⟨x₀, -⟩ := hzj
  have : Nonempty S := ⟨x₀⟩
  choose! φ hφ using hall
  refine ⟨φ, ⟨?_, ?_, fun x hx => ?_⟩, hφ⟩
  · rw [hj.isInducing.continuousOn_iff]
    exact h.1.congr hφ
  · have heq : j ∘ (standardHalfDisc \ {0}).domRestrict φ =
        (standardHalfDisc \ {0}).domRestrict ψ := funext fun x => hφ x x.2.2
    refine ⟨IsEmbedding.of_comp (hj.isInducing.continuous_iff.2 (heq ▸ h.2.1.continuous))
      hj.continuous (heq ▸ h.2.1.isEmbedding), ?_⟩
    have h1 := h.2.1.isClosed_range.preimage hj.continuous
    rwa [← heq, range_comp, preimage_image_eq _ hj.injective] at h1
  · rw [← hb, hφ x hx]
    exact h.2.2 x hx

/-- A corner arc of a summand, at the image of the puncture, is one of the surface, and
conversely. -/
theorem isCornerCurveAt_image_iff (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (ψ : EuclideanHalfSpace 2 → S)
    (α : Set S) : IsCornerCurveAt I' (j ∘ ψ) (j '' α) ↔ IsCornerCurveAt I ψ α := by
  constructor
  · rintro ⟨φ', hφ', hnear, himg⟩
    have hne : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hz : pt (1 / 4) 0 hne ≠ 0 := ne_zero_of_val (Or.inl (by simp))
    obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift hj hcl hb hφ' hz
      (image_subset_range j α (himg ▸ mem_image_of_mem φ' (by norm_num [cornerCurve])))
    refine ⟨φ, hφ, ?_, hj.injective.image_injective ?_⟩
    · filter_upwards [hnear, self_mem_nhdsWithin] with x hx hx0
      rw [image_comp, ← he hx0] at hx
      exact hj.injective.mem_set_image.1 hx
    · rw [← image_comp, image_congr fun x hx => he (ne_zero_of_mem_cornerCurve hx), himg]
  · rintro ⟨φ, hφ, hnear, rfl⟩
    refine ⟨j ∘ φ, hφ.image_summand hj hcl hb, hnear.mono fun x hx => ?_, image_comp j φ _⟩
    rw [image_comp]
    exact mem_image_of_mem j hx

/-- The existence of a puncture at which a set is a corner arc is the same in a summand. -/
theorem exists_isCornerCurveAt_image_iff (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S) (α : Set S) :
    (∃ ψ, IsCornerCurveAt I' ψ (j '' α)) ↔ ∃ ψ, IsCornerCurveAt I ψ α := by
  constructor
  · rintro ⟨ψ, φ', hφ', hnear, himg⟩
    have hne : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have hz : pt (1 / 4) 0 hne ≠ 0 := ne_zero_of_val (Or.inl (by simp))
    obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift hj hcl hb hφ' hz
      (image_subset_range j α (himg ▸ mem_image_of_mem φ' (by norm_num [cornerCurve])))
    have hsmall : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2),
        φ x ∈ φ '' (standardHalfDisc \ {0}) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds HalfPlaneBoundary.standardHalfDisc_mem_nhds_zero]
        with x hx0 hx
      exact ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨φ, φ, hφ, hsmall, hj.injective.image_injective ?_⟩
    rw [← image_comp, image_congr fun x hx => he (ne_zero_of_mem_cornerCurve hx), himg]
  · rintro ⟨ψ, h⟩
    exact ⟨j ∘ ψ, (isCornerCurveAt_image_iff hj hcl hb ψ α).2 h⟩

end Skein
