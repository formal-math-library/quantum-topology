/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.SimpleDiagram
import Canon.Lemmas.Skein.StatedDisjointSum

/-!
# Müller diagrams under diffeomorphisms and in summands

An orientation preserving open and closed embedding through which the charts at boundary points
lift carries Müller diagrams to Müller diagrams.  The part of a Müller diagram over a summand is
a Müller diagram, and a stated tangle of a surface with two complementary summands is a Müller
diagram if its two parts are.

## Main statements

* `Skein.StatedTangle.IsMullerDiagram.mapEmbedding`: images.
* `Skein.StatedTangle.IsMullerDiagram.boundaryPart`: parts over a summand.
* `Skein.StatedTangle.isMullerDiagram_of_boundaryPart`: two complementary summands.
-/

open Set Function Topology
open Skein.PuncturedHalfPlane (pt ne_zero_of_val)
open scoped Manifold ContDiff

namespace Skein

/-- The standard curve passes through the point `(1/4, 0)`. -/
theorem pt_mem_cornerCurve : pt (1 / 4) 0 (by norm_num) ∈ cornerCurve := by
  norm_num [cornerCurve]

/-- The point `(1/4, 0)` of the half-plane is not the origin. -/
theorem pt_ne_zero : pt (1 / 4) 0 (by norm_num) ≠ 0 :=
  ne_zero_of_val (Or.inl (by simp))

section Nonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {α : Set S}

/-- A trivial arc has a point. -/
theorem IsTrivialArc.nonempty (h : IsTrivialArc I α) : α.Nonempty := by
  obtain ⟨ψ, -, -, -, rfl⟩ := h
  exact ⟨_, mem_image_of_mem ψ pt_mem_cornerCurve⟩

/-- A corner arc has a point. -/
theorem IsCornerCurveAt.nonempty {ψ : EuclideanHalfSpace 2 → S} (h : IsCornerCurveAt I ψ α) :
    α.Nonempty := by
  obtain ⟨φ, -, -, rfl⟩ := h
  exact ⟨_, mem_image_of_mem φ pt_mem_cornerCurve⟩

/-- A chart at a puncture at which a set in an open and closed part of the surface is a corner
arc meets that part. -/
theorem IsCornerCurveAt.exists_mem {ψ : EuclideanHalfSpace 2 → S} (h : IsCornerCurveAt I ψ α)
    {C : Set S} (hC : IsClopen C) (hα : α ⊆ C) :
    ∃ z : EuclideanHalfSpace 2, z ≠ 0 ∧ ψ z ∈ C := by
  obtain ⟨φ, hφ, hnear, rfl⟩ := h
  have hall : ∀ x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)), φ x ∈ C := by
    have : PreconnectedSpace ({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
      Subtype.preconnectedSpace TwoPunctures.isPreconnected_compl_zero
    exact fun x hx => forall_mem_of_isClopen hφ.1.domRestrict hC (x₀ := ⟨_, pt_ne_zero⟩)
      (hα (mem_image_of_mem φ pt_mem_cornerCurve)) ⟨x, hx⟩
  have : (𝓝[≠] (0 : EuclideanHalfSpace 2)).NeBot := TwoPunctures.neBot_nhdsNE_zero
  obtain ⟨x, hx, hx0⟩ := (hnear.and eventually_mem_nhdsWithin).exists
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz.2, hzx ▸ hall x hx0⟩

end Nonempty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-! ### Images -/

section Image

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' : Manifold.Orientation I' S'} {j : S → S'}

/-- **The image of a Müller diagram** under an orientation preserving open and closed embedding,
through which the charts at boundary points lift, is a Müller diagram. -/
theorem StatedTangle.IsMullerDiagram.mapEmbedding
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) (hj : IsEmbedding j)
    (hcl : IsClopen (range j))
    (hlift : ∀ ψ, IsOrientedHalfDisc o' ψ → ψ 0 ∈ range j →
      ∃ φ, IsOrientedHalfDisc o φ ∧ ψ = j ∘ φ)
    {T : StatedSurfaceTangle I S} (hT : T.IsMullerDiagram o) :
    (T.mapEmbedding h).IsMullerDiagram o' := by
  obtain ⟨hD, hconn, hord, hplus, hsign⟩ := hT
  have hb : ∀ x, j x ∈ I'.boundary S' ↔ x ∈ I.boundary S := fun _ => h.mem_boundary_iff
  have himg : Prod.fst '' (T.mapEmbedding h).1.1 = j '' (Prod.fst '' T.1.1) := by
    rw [StatedTangle.mapEmbedding_fst, ← image_comp, ← image_comp]
    rfl
  have hcomp : ∀ x, (connectedComponentIn (j '' (Prod.fst '' T.1.1)) x).Nonempty →
      ∃ x₀, x = j x₀ ∧ connectedComponentIn (j '' (Prod.fst '' T.1.1)) x =
        j '' connectedComponentIn (Prod.fst '' T.1.1) x₀ := by
    intro x hx
    obtain ⟨x₀, -, rfl⟩ := connectedComponentIn_nonempty_iff.1 hx
    refine ⟨x₀, rfl, ?_⟩
    rw [connectedComponentIn_image_of_isClopen_range hj.isInducing hcl,
      preimage_image_eq _ hj.injective]
  refine ⟨⟨?_, fun x hx => ?_⟩, fun z => ?_, ?_, fun x hx l p hp hpx => ?_, fun ψ hψ => ?_⟩
  · rw [himg]
    have hinter : j '' (Prod.fst '' T.1.1) ∩ I'.boundary S' =
        j '' (Prod.fst '' T.1.1 ∩ I.boundary S) := by
      rw [image_inter hj.injective]
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨mem_image_of_mem j hx, mem_image_of_mem j ((hb x).1 hy)⟩
      · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
        exact ⟨hy, (hb x).2 hx⟩
    rw [hinter]
    exact isRelMulticurve_image hj hcl hb hD.1
  · rw [himg] at hx
    obtain ⟨x₀, rfl, he⟩ := hcomp x hx.nonempty
    rw [he, isTrivialArc_image_iff hj hcl hb] at hx
    exact hD.2 x₀ hx
  · by_cases hz : z ∈ range j
    · obtain ⟨z₀, rfl⟩ := hz
      have heq : {t : ℝ | (j z₀, t) ∈ (T.mapEmbedding h).1.1} =
          {t : ℝ | (z₀, t) ∈ T.1.1} := by
        ext t
        exact (hj.injective.prodMap injective_id).mem_set_image (a := (z₀, t))
      rw [heq]
      exact hconn z₀
    · have heq : {t : ℝ | (z, t) ∈ (T.mapEmbedding h).1.1} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro t ⟨q, -, hq⟩
        exact hz ⟨q.1, congrArg Prod.fst hq⟩
      rw [heq]
      exact ordConnected_empty
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpre
    obtain ⟨ψ, hψ, a, ha, b, hb', ha0, hb0, hlt, hva, hwb⟩ := hpre
    have h0 : ψ 0 ∈ range j :=
      forall_mem_of_isClopen hψ.1.continuous hcl (x₀ := a) ⟨p.1, hva.symm⟩ 0
    obtain ⟨φ, hφ, rfl⟩ := hlift ψ hψ h0
    exact hord p hp q hq
      ⟨φ, hφ, a, ha, b, hb', ha0, hb0, hlt, hj.injective hva, hj.injective hwb⟩
  · rw [himg] at hx hpx
    obtain ⟨x₀, rfl, he⟩ := hcomp x ⟨_, hpx⟩
    rw [he] at hx hpx
    obtain ⟨q, hq, rfl⟩ := hp
    exact hplus x₀ (fun hc => hx ((exists_isCornerCurveAt_image_iff hj hcl hb _).2 hc)) l q hq
      (hj.injective.mem_set_image.1 hpx)
  · rw [himg]
    by_cases hmeet : ∃ z, z ≠ 0 ∧ ψ z ∈ range j
    · obtain ⟨z, hz, hzj⟩ := hmeet
      obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift hj hcl hb hψ hz hzj
      obtain ⟨ε, hε⟩ := hsign φ hφ
      refine ⟨ε, fun x hx l p hp hpx => ?_⟩
      obtain ⟨x₀, rfl, hxe⟩ := hcomp x ⟨_, hpx⟩
      rw [hxe] at hx hpx
      obtain ⟨q, hq, rfl⟩ := hp
      exact hε x₀ ((isCornerCurveAt_image_iff hj hcl hb φ _).1 (hx.congr he)) l q hq
        (hj.injective.mem_set_image.1 hpx)
    · refine ⟨1, fun x hx l p hp hpx => absurd (hx.exists_mem hcl ?_) hmeet⟩
      exact (connectedComponentIn_subset _ _).trans (image_subset_range _ _)

end Image

/-! ### Summands -/

section Summand

variable {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {o₁ : Manifold.Orientation I S₁} {j : S₁ → S} {r : S → S₁}

omit [FiniteDimensional ℝ E] in
/-- The inclusion of a summand is a topological embedding. -/
theorem IsSummand.isEmbedding (h : IsSummand o₁ o j r) : IsEmbedding j :=
  LeftInverse.isEmbedding h.leftInverse h.contMDiff_retraction.continuous h.contMDiff.continuous

omit [FiniteDimensional ℝ E] in
/-- The projection of the part of a tangle over a summand is the part of the projection. -/
theorem StatedTangle.fst_image_boundaryPart (h : IsSummand o₁ o j r)
    (T : StatedSurfaceTangle I S) :
    Prod.fst '' (T.boundaryPart h).1.1 = j ⁻¹' (Prod.fst '' T.1.1) := by
  rw [StatedTangle.boundaryPart_fst]
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, hy, rfl⟩
    exact ⟨(j y, t), hy, rfl⟩
  · rintro ⟨⟨y, t⟩, hy, hyx⟩
    exact ⟨(x, t), by simpa [← show y = j x from hyx] using hy, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **The part of a Müller diagram over a summand is a Müller diagram.** -/
theorem StatedTangle.IsMullerDiagram.boundaryPart (h : IsSummand o₁ o j r)
    {T : StatedSurfaceTangle I S} (hT : T.IsMullerDiagram o) :
    (T.boundaryPart h).IsMullerDiagram o₁ := by
  obtain ⟨hD, hconn, hord, hplus, hsign⟩ := hT
  have hb : ∀ x, j x ∈ I.boundary S ↔ x ∈ I.boundary S₁ := fun _ => h.mem_boundary_iff
  have hj := h.isEmbedding
  have hcl := h.isClopen_range
  have hcomp : ∀ x, j '' connectedComponentIn (j ⁻¹' (Prod.fst '' T.1.1)) x =
      connectedComponentIn (Prod.fst '' T.1.1) (j x) :=
    fun x => (connectedComponentIn_image_of_isClopen_range h.isInducing hcl _ x).symm
  refine ⟨⟨?_, fun x hx => ?_⟩, fun z => hconn (j z), ?_, fun x hx l p hp hpx => ?_,
    fun ψ hψ => ?_⟩
  · rw [StatedTangle.fst_image_boundaryPart]
    have h1 := isRelMulticurve_preimage hj hcl hb hD.1
    rwa [preimage_inter, h.preimage_boundary] at h1
  · rw [StatedTangle.fst_image_boundaryPart] at hx
    have h1 := (isTrivialArc_image_iff hj hcl hb _).2 hx
    rw [hcomp] at h1
    exact hD.2 _ h1
  · rintro p hp q hq ⟨φ, hφ, a, ha, b, hb', ha0, hb0, hlt, hva, hwb⟩
    exact hord (Prod.map j id p) hp (Prod.map j id q) hq ⟨j ∘ φ,
      hφ.mapEmbedding h.isMarkedEmbedding_boundary, a, ha, b, hb', ha0, hb0, hlt,
      congrArg j hva, congrArg j hwb⟩
  · rw [StatedTangle.fst_image_boundaryPart] at hx hpx
    refine hplus (j x) (fun hc => hx ?_) l (Prod.map j id p) hp ?_
    · rw [← hcomp] at hc
      exact (exists_isCornerCurveAt_image_iff hj hcl hb _).1 hc
    · rw [← hcomp]
      exact mem_image_of_mem j hpx
  · obtain ⟨ε, hε⟩ := hsign (j ∘ ψ) (hψ.image_summand hj hcl hb)
    refine ⟨ε, fun x hx l p hp hpx => ?_⟩
    rw [StatedTangle.fst_image_boundaryPart] at hx hpx
    refine hε (j x) ?_ l (Prod.map j id p) hp ?_
    · rw [← hcomp]
      exact (isCornerCurveAt_image_iff hj hcl hb ψ _).2 hx
    · rw [← hcomp]
      exact mem_image_of_mem j hpx

variable {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o₂ : Manifold.Orientation I S₂} {j₂ : S₂ → S} {r₂ : S → S₂}

omit [FiniteDimensional ℝ E] in
/-- **A stated tangle is a Müller diagram if its parts over two complementary summands are.** -/
theorem StatedTangle.isMullerDiagram_of_boundaryPart (h₁ : IsSummand o₁ o j r)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j) (range j₂))
    {T : StatedSurfaceTangle I S} (hT₁ : (T.boundaryPart h₁).IsMullerDiagram o₁)
    (hT₂ : (T.boundaryPart h₂).IsMullerDiagram o₂) : T.IsMullerDiagram o := by
  obtain ⟨hD₁, hc₁, ho₁, hp₁, hs₁⟩ := hT₁
  obtain ⟨hD₂, hc₂, ho₂, hp₂, hs₂⟩ := hT₂
  have hb₁ : ∀ x, j x ∈ I.boundary S ↔ x ∈ I.boundary S₁ := fun _ => h₁.mem_boundary_iff
  have hb₂ : ∀ x, j₂ x ∈ I.boundary S ↔ x ∈ I.boundary S₂ := fun _ => h₂.mem_boundary_iff
  rw [StatedTangle.fst_image_boundaryPart] at hD₁ hp₁ hs₁ hD₂ hp₂ hs₂
  have hcomp : ∀ x, j '' connectedComponentIn (j ⁻¹' (Prod.fst '' T.1.1)) x =
      connectedComponentIn (Prod.fst '' T.1.1) (j x) :=
    fun x => (connectedComponentIn_image_of_isClopen_range h₁.isInducing h₁.isClopen_range _ x).symm
  have hcomp₂ : ∀ x, j₂ '' connectedComponentIn (j₂ ⁻¹' (Prod.fst '' T.1.1)) x =
      connectedComponentIn (Prod.fst '' T.1.1) (j₂ x) :=
    fun x => (connectedComponentIn_image_of_isClopen_range h₂.isInducing h₂.isClopen_range _ x).symm
  refine ⟨⟨?_, fun x hx => ?_⟩, fun z => ?_, ?_, fun x hx l p hp hpx => ?_, fun ψ hψ => ?_⟩
  · have h1 := (isRelMulticurve_image h₁.isEmbedding h₁.isClopen_range hb₁ hD₁.1).union
      (isRelMulticurve_image h₂.isEmbedding h₂.isClopen_range hb₂ hD₂.1)
      (hcompl.disjoint.mono (image_subset_range _ _) (image_subset_range _ _))
    have hsplit : ∀ X : Set S, j '' (j ⁻¹' X) ∪ j₂ '' (j₂ ⁻¹' X) = X := fun X => by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left]
      have htop : range j ∪ range j₂ = univ := hcompl.sup_eq_top
      rw [htop, inter_univ]
    rwa [← h₁.preimage_boundary, ← h₂.preimage_boundary, ← preimage_inter, ← preimage_inter,
      hsplit, hsplit] at h1
  · rcases mem_range_or_of_isCompl hcompl x with ⟨⟨y, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
    · rw [← hcomp, isTrivialArc_image_iff h₁.isEmbedding h₁.isClopen_range hb₁] at hx
      exact hD₁.2 y hx
    · rw [← hcomp₂, isTrivialArc_image_iff h₂.isEmbedding h₂.isClopen_range hb₂] at hx
      exact hD₂.2 y hx
  · rcases mem_range_or_of_isCompl hcompl z with ⟨⟨y, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
    exacts [hc₁ y, hc₂ y]
  · rintro ⟨v, s⟩ hp ⟨w, t⟩ hq ⟨φ, hφ, a, ha, b, hb', ha0, hb0, hlt, hva, hwb⟩
    rcases mem_range_or_of_isCompl hcompl (φ 0) with ⟨h0, -⟩ | ⟨h0, -⟩
    · obtain ⟨φ₁, hφ₁, rfl⟩ := h₁.exists_isOrientedHalfDisc hφ h0
      obtain rfl : j (φ₁ a) = v := hva
      obtain rfl : j (φ₁ b) = w := hwb
      exact ho₁ (φ₁ a, s) hp (φ₁ b, t) hq ⟨φ₁, hφ₁, a, ha, b, hb', ha0, hb0, hlt, rfl, rfl⟩
    · obtain ⟨φ₂, hφ₂, rfl⟩ := h₂.exists_isOrientedHalfDisc hφ h0
      obtain rfl : j₂ (φ₂ a) = v := hva
      obtain rfl : j₂ (φ₂ b) = w := hwb
      exact ho₂ (φ₂ a, s) hp (φ₂ b, t) hq ⟨φ₂, hφ₂, a, ha, b, hb', ha0, hb0, hlt, rfl, rfl⟩
  · obtain ⟨v, s⟩ := p
    rcases mem_range_or_of_isCompl hcompl x with ⟨⟨y, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
    · rw [← hcomp] at hx hpx
      obtain ⟨v', hv', rfl⟩ := hpx
      exact hp₁ y (fun hc => hx
        ((exists_isCornerCurveAt_image_iff h₁.isEmbedding h₁.isClopen_range hb₁ _).2 hc))
        l (v', s) hp hv'
    · rw [← hcomp₂] at hx hpx
      obtain ⟨v', hv', rfl⟩ := hpx
      exact hp₂ y (fun hc => hx
        ((exists_isCornerCurveAt_image_iff h₂.isEmbedding h₂.isClopen_range hb₂ _).2 hc))
        l (v', s) hp hv'
  · rcases mem_range_or_of_isCompl hcompl (ψ (pt (1 / 4) 0 (by norm_num)))
      with ⟨h0, -⟩ | ⟨h0, -⟩
    · obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift h₁.isEmbedding h₁.isClopen_range hb₁ hψ
        pt_ne_zero h0
      obtain ⟨ε, hε⟩ := hs₁ φ hφ
      refine ⟨ε, fun x hx l p hp hpx => ?_⟩
      obtain ⟨v, s⟩ := p
      rcases mem_range_or_of_isCompl hcompl x with ⟨⟨y, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
      · rw [← hcomp] at hx hpx
        obtain ⟨v', hv', rfl⟩ := hpx
        exact hε y ((isCornerCurveAt_image_iff h₁.isEmbedding h₁.isClopen_range hb₁ φ _).1
          (hx.congr he)) l (v', s) hp hv'
      · rw [← hcomp₂] at hx
        obtain ⟨z, hz, hzj⟩ := (hx.congr he).exists_mem h₂.isClopen_range (image_subset_range _ _)
        exact absurd hzj fun hz2 => disjoint_left.1 hcompl.disjoint ⟨φ z, rfl⟩ hz2
    · obtain ⟨φ, hφ, he⟩ := exists_isCornerChart_lift h₂.isEmbedding h₂.isClopen_range hb₂ hψ
        pt_ne_zero h0
      obtain ⟨ε, hε⟩ := hs₂ φ hφ
      refine ⟨ε, fun x hx l p hp hpx => ?_⟩
      obtain ⟨v, s⟩ := p
      rcases mem_range_or_of_isCompl hcompl x with ⟨⟨y, rfl⟩, -⟩ | ⟨⟨y, rfl⟩, -⟩
      · rw [← hcomp] at hx
        obtain ⟨z, hz, hzj⟩ := (hx.congr he).exists_mem h₁.isClopen_range (image_subset_range _ _)
        exact absurd ⟨φ z, rfl⟩ fun hz2 => disjoint_left.1 hcompl.disjoint hzj hz2
      · rw [← hcomp₂] at hx hpx
        obtain ⟨v', hv', rfl⟩ := hpx
        exact hε y ((isCornerCurveAt_image_iff h₂.isEmbedding h₂.isClopen_range hb₂ φ _).1
          (hx.congr he)) l (v', s) hp hv'

end Summand

end Skein
