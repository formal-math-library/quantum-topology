/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleSummand
import Canon.Lemmas.Skein.StatedEmbedding

/-!
# The boundary relations over a summand of a surface

Let `j : S₁ → S` be the inclusion of a summand of the oriented surface `S`
(`Skein.IsSummand`): an open and closed piece of `S`.  The boundary of the summand is the part of
the boundary of `S` in it, so the part of a stated tangle of `S` over the summand
(`Skein.StatedTangle.part`) is a stated tangle of the summand.  A chart of `S` at a boundary
point lies in the summand or does not meet it.  Hence a picture of a boundary relation of the
stated skein module of `S`, a trivial arc or an exchange of states, is either a picture of the
same kind in the summand, or it is not seen in the summand at all.

## Main definitions

* `Skein.StatedTangle.copy`: a stated boundary tangle read with another name of its end locus.
* `Skein.StatedTangle.boundaryPart`: the part over a summand of a stated boundary tangle with
  ends over the boundary of the surface, with ends over the boundary of the summand.

## Main statements

* `Skein.IsSummand.preimage_boundary`: the boundary of a summand.
* `Skein.IsSummand.exists_isOrientedHalfDisc`: a chart at a boundary point whose centre lies in
  the summand is a chart of the summand.
* `Skein.IsSummand.isTrivialArcUnion_boundaryPart`,
  `Skein.IsSummand.isStateExchange_boundaryPart`: the parts of the tangles of a boundary
  relation in a chart of the summand.
* `Skein.IsSummand.boundaryPart_eq_of_trivialArc`,
  `Skein.IsSummand.boundaryPart_eq_of_stateExchange`: the parts of the tangles of a boundary
  relation in a chart that does not meet the summand coincide.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}
  {L : Type*}

/-! ### Another name of the end locus -/

namespace StatedTangle

variable {X X' : Set S}

/-- A stated boundary tangle with end locus `X`, read as a stated boundary tangle with end locus
`X'`, for a set `X'` equal to `X`: the same bands and the same labelled ends. -/
def copy (T : StatedTangle I X L) (hX : X = X') : StatedTangle I X' L :=
  ⟨T.1, hX ▸ T.2⟩

omit [IsManifold I ∞ S] in
/-- Isotopic stated tangles stay isotopic under another name of their end locus. -/
theorem IsotopicB.copy {T T' : StatedTangle I X L} (hT : T.IsotopicB T') (hX : X = X') :
    (T.copy hX).IsotopicB (T'.copy hX) := by
  subst hX
  exact hT

end StatedTangle

/-! ### The boundary of a summand -/

namespace IsSummand

/-- A point of a summand is a boundary point exactly when its image in the surface is a boundary
point. -/
theorem mem_boundary_iff (h : IsSummand o₁ o j r) {x : S₁} :
    j x ∈ I.boundary S ↔ x ∈ I.boundary S₁ :=
  (h.isMarkedEmbedding univ).mem_boundary_iff

/-- The boundary of a summand is the part of the boundary of the surface in it. -/
theorem preimage_boundary (h : IsSummand o₁ o j r) : j ⁻¹' I.boundary S = I.boundary S₁ :=
  Set.ext fun _ => h.mem_boundary_iff

end IsSummand

/-- The part over a summand of a stated boundary tangle with ends over the boundary of the
surface `S`: the points of its bands, and of its ends with each label, that lie over the summand
`S₁`; a stated boundary tangle with ends over the boundary of `S₁`. -/
def StatedTangle.boundaryPart (h : IsSummand o₁ o j r) (T : StatedTangle I (I.boundary S) L) :
    StatedTangle I (I.boundary S₁) L :=
  (T.part h).copy h.preimage_boundary

/-- The bands of the part over a summand. -/
theorem StatedTangle.boundaryPart_fst (h : IsSummand o₁ o j r)
    (T : StatedTangle I (I.boundary S) L) :
    (T.boundaryPart h).1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 :=
  rfl

/-- The ends with a given label of the part over a summand. -/
theorem StatedTangle.boundaryPart_snd (h : IsSummand o₁ o j r)
    (T : StatedTangle I (I.boundary S) L) (l : L) :
    (T.boundaryPart h).1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l :=
  rfl

/-- Isotopic stated tangles have isotopic parts over a summand. -/
theorem StatedTangle.IsotopicB.boundaryPart (h : IsSummand o₁ o j r)
    {T T' : StatedTangle I (I.boundary S) L} (hT : T.IsotopicB T') :
    (T.boundaryPart h).IsotopicB (T'.boundaryPart h) :=
  (hT.part h).copy _

/-- Two stated tangles whose bands coincide outside a set that does not meet the thickened
summand, and whose ends have the same labels, have the same part over the summand. -/
theorem IsSummand.boundaryPart_eq_of_diff_eq (h : IsSummand o₁ o j r)
    {T T' : StatedTangle I (I.boundary S) L} {B : Set (S × ℝ)}
    (hB : Disjoint B (range (Prod.map j (id : ℝ → ℝ)))) (hd : T.1.1 \ B = T'.1.1 \ B)
    (hl : T.1.2 = T'.1.2) : T.boundaryPart h = T'.boundaryPart h :=
  congrArg (fun K => StatedTangle.copy K h.preimage_boundary) (h.part_eq_of_diff_eq hB hd hl)

/-! ### Charts at the boundary and the boundary relations -/

section Relations

variable [FiniteDimensional ℝ E]

/-- A skein triple stays a skein triple under another name of the end locus. -/
theorem StatedTangle.IsSkeinTriple.copy {X X' : Set S} {Tp TA TB : StatedTangle I X L}
    (hT : StatedTangle.IsSkeinTriple o Tp TA TB) (hX : X = X') :
    StatedTangle.IsSkeinTriple o (Tp.copy hX) (TA.copy hX) (TB.copy hX) := by
  subst hX
  exact hT

/-- A union with a trivial loop stays one under another name of the end locus. -/
theorem StatedTangle.IsTrivialLoopUnion.copy {X X' : Set S} {T T' : StatedTangle I X L}
    (hT : StatedTangle.IsTrivialLoopUnion o T T') (hX : X = X') :
    StatedTangle.IsTrivialLoopUnion o (T.copy hX) (T'.copy hX) := by
  subst hX
  exact hT

omit [FiniteDimensional ℝ E] in
/-- The retraction onto a summand preserves orientation at the points of the summand. -/
theorem IsSummand.preservesAt_retraction (h : IsSummand o₁ o j r) (x : S₁) :
    o.PreservesAt o₁ r (j x) := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (h.preserves x) ?_
    (h.contMDiff_retraction.mdifferentiableAt (by simp))
    (h.contMDiff.mdifferentiableAt (by simp))
  have hid : r ∘ j = id := funext h.leftInverse
  rw [hid]
  exact Manifold.Orientation.preservesAt_id _ x

omit [FiniteDimensional ℝ E] in
/-- **A chart at a boundary point whose centre lies in a summand is a chart of the summand.** -/
theorem IsSummand.exists_isOrientedHalfDisc (h : IsSummand o₁ o j r)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 ∈ range j) :
    ∃ ψ₁ : EuclideanHalfSpace 2 → S₁, IsOrientedHalfDisc o₁ ψ₁ ∧ ψ = j ∘ ψ₁ := by
  have hall : ∀ x, ψ x ∈ range j :=
    forall_mem_of_isClopen hψ.1.continuous h.isClopen_range (x₀ := 0) h0
  have hJ : ∀ x, j (r (ψ x)) = ψ x := fun x => by
    obtain ⟨y, hy⟩ := hall x
    rw [← hy, h.leftInverse]
  refine ⟨r ∘ ψ, ⟨h.contMDiff_retraction.comp hψ.1, fun x => ?_, fun x hx y hy hxy => ?_,
    fun x => ?_⟩, funext fun x => (hJ x).symm⟩
  · obtain ⟨y, hy⟩ := hall x
    have h1 : o.PreservesAt o₁ r (ψ x) := hy ▸ h.preservesAt_retraction y
    exact h1.comp (hψ.2.1 x) (h.contMDiff_retraction.mdifferentiableAt (by simp))
      (hψ.1.mdifferentiableAt (by simp))
  · refine hψ.2.2.1 hx hy ?_
    rw [← hJ x, ← hJ y]
    exact congrArg j hxy
  · rw [← h.mem_boundary_iff]
    change j (r (ψ x)) ∈ I.boundary S ↔ _
    rw [hJ x]
    exact hψ.2.2.2 x

omit [FiniteDimensional ℝ E] in
/-- The preimage in the thickened summand of the image of a standard picture under a chart of
the summand followed by the inclusion. -/
theorem IsSummand.preimage_image_prodMap_comp (h : IsSummand o₁ o j r)
    (ψ₁ : EuclideanHalfSpace 2 → S₁) (f : ℝ → ℝ) (A : Set (EuclideanHalfSpace 2 × ℝ)) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map (j ∘ ψ₁) f '' A) = Prod.map ψ₁ f '' A := by
  rw [image_prodMap_comp, preimage_image_eq _ h.injective_prodMap]

/-- The preimage of a state with two more ends is the preimage of the state with the preimages
of the two ends. -/
theorem preimage_addEnds {M M' : Type*} (g : M → M') (e : L → Set M') (U V : Set M') (μ ν l : L) :
    g ⁻¹' addEnds e U V μ ν l = addEnds (fun l => g ⁻¹' e l) (g ⁻¹' U) (g ⁻¹' V) μ ν l :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Two ends over a boundary component of the surface between which no end of `B` lies, seen in
a summand: no end of the part of `B` over the summand lies between them. -/
theorem IsSummand.noEndBetween_preimage (h : IsSummand o₁ o j r) {B : Set (S × ℝ)} {x : S₁}
    {V U : Set (S₁ × ℝ)}
    (hB : NoEndBetween I B (j x) (Prod.map j (id : ℝ → ℝ) '' V) (Prod.map j (id : ℝ → ℝ) '' U)) :
    NoEndBetween I (Prod.map j (id : ℝ → ℝ) ⁻¹' B) x V U := by
  intro p hp hpb hcomp q hq q' hq'
  refine hB (Prod.map j (id : ℝ → ℝ) p) hp (h.mem_boundary_iff.2 hpb) ?_
    (Prod.map j (id : ℝ → ℝ) q) (mem_image_of_mem _ hq) (Prod.map j (id : ℝ → ℝ) q')
    (mem_image_of_mem _ hq')
  change connectedComponentIn (I.boundary S) (j p.1) = connectedComponentIn (I.boundary S) (j x)
  rw [connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
    connectedComponentIn_image_of_isClopen_range h.isInducing h.isClopen_range,
    h.preimage_boundary, hcomp]

omit [FiniteDimensional ℝ E] in
/-- **A trivial arc in a chart of a summand.**  If a stated tangle of the surface is the union
of another one with a trivial arc at the boundary in a chart whose centre lies in a summand,
then the same holds for their parts over the summand. -/
theorem IsSummand.isTrivialArcUnion_boundaryPart (h : IsSummand o₁ o j r) {μ ν : L}
    {T T' : StatedTangle I (I.boundary S) L} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 ∈ range j) (hf : IsHeightChange f)
    (hT : Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1 ∧
      NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
      T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc ∧
      T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) :
    StatedTangle.IsTrivialArcUnion o₁ μ ν (T.boundaryPart h) (T'.boundaryPart h) := by
  obtain ⟨ψ₁, hψ₁, rfl⟩ := h.exists_isOrientedHalfDisc hψ h0
  obtain ⟨hd, hno, hT', he⟩ := hT
  refine ⟨ψ₁, f, hψ₁, hf, ?_, ?_, ?_, ?_⟩
  · rw [StatedTangle.boundaryPart_fst, ← h.preimage_image_prodMap_comp ψ₁ f standardHalfBall]
    exact hd.preimage _
  · rw [image_prodMap_comp, image_prodMap_comp] at hno
    exact h.noEndBetween_preimage hno
  · rw [StatedTangle.boundaryPart_fst, StatedTangle.boundaryPart_fst, hT', preimage_union,
      h.preimage_image_prodMap_comp]
  · funext l
    rw [StatedTangle.boundaryPart_snd, he, preimage_addEnds, h.preimage_image_prodMap_comp,
      h.preimage_image_prodMap_comp]
    rfl

omit [FiniteDimensional ℝ E] in
/-- **An exchange of states in a chart of a summand.**  If three stated tangles of the surface
are related by an exchange of states at the boundary in a chart whose centre lies in a summand,
then so are their parts over the summand. -/
theorem IsSummand.isStateExchange_boundaryPart (h : IsSummand o₁ o j r) {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (h0 : ψ 0 ∈ range j) (hf : IsHeightChange f)
    (hT : T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
      T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
      T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T₃.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      T₂.1.1 = T₁.1.1 ∧
      NoEndBetween I T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) ∧
      T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν ∧
      T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ) :
    StatedTangle.IsStateExchange o₁ μ ν (T₁.boundaryPart h) (T₂.boundaryPart h)
      (T₃.boundaryPart h) := by
  obtain ⟨ψ₁, hψ₁, rfl⟩ := h.exists_isOrientedHalfDisc hψ h0
  obtain ⟨h1, h3, h13, h21, hno, he1, he2⟩ := hT
  refine ⟨ψ₁, f, hψ₁, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [StatedTangle.boundaryPart_fst, ← h.preimage_image_prodMap_comp ψ₁ f standardHalfBall,
      ← preimage_inter, h1, h.preimage_image_prodMap_comp]
  · rw [StatedTangle.boundaryPart_fst, ← h.preimage_image_prodMap_comp ψ₁ f standardHalfBall,
      ← preimage_inter, h3, h.preimage_image_prodMap_comp]
  · rw [StatedTangle.boundaryPart_fst, StatedTangle.boundaryPart_fst,
      ← h.preimage_image_prodMap_comp ψ₁ f standardHalfBall, ← preimage_sdiff, ← preimage_sdiff,
      h13]
  · rw [StatedTangle.boundaryPart_fst, StatedTangle.boundaryPart_fst, h21]
  · rw [image_prodMap_comp, image_prodMap_comp] at hno
    exact h.noEndBetween_preimage hno
  · funext l
    rw [StatedTangle.boundaryPart_snd, he1, preimage_addEnds, h.preimage_image_prodMap_comp,
      h.preimage_image_prodMap_comp]
    rfl
  · funext l
    rw [StatedTangle.boundaryPart_snd, he2, preimage_addEnds, h.preimage_image_prodMap_comp,
      h.preimage_image_prodMap_comp]
    rfl

omit [FiniteDimensional ℝ E] in
/-- A continuous map of the half-plane into the surface whose value at the origin does not lie
in a summand takes no value in the summand, whatever the heights. -/
theorem IsSummand.disjoint_range_prodMap_of_notMem (h : IsSummand o₁ o j r)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : Continuous ψ) (h0 : ψ 0 ∉ range j) (f : ℝ → ℝ) :
    Disjoint (range (Prod.map ψ f)) (range (Prod.map j (id : ℝ → ℝ))) := by
  have hall : ∀ x, ψ x ∈ (range j)ᶜ :=
    forall_mem_of_isClopen hψ h.isClopen_range.compl (x₀ := 0) h0
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
  exact hall x.1 ⟨p.1, congrArg Prod.fst hp⟩

/-- The preimage of a state with two more ends that do not meet the range of the map is the
preimage of the state. -/
theorem preimage_addEnds_of_disjoint {M M' : Type*} (g : M → M') (e : L → Set M')
    {U V : Set M'} (hU : Disjoint U (range g)) (hV : Disjoint V (range g)) (μ ν l : L) :
    g ⁻¹' addEnds e U V μ ν l = g ⁻¹' e l := by
  ext p
  constructor
  · rintro ((hp | ⟨hp, -⟩) | ⟨hp, -⟩)
    · exact hp
    · exact absurd (mem_range_self p) (disjoint_left.1 hU hp)
    · exact absurd (mem_range_self p) (disjoint_left.1 hV hp)
  · exact fun hp => Or.inl (Or.inl hp)

omit [FiniteDimensional ℝ E] in
/-- **A trivial arc in a chart off a summand.**  If a stated tangle of the surface is the union
of another one with a trivial arc at the boundary in a chart whose centre does not lie in a
summand, then the two tangles have the same part over the summand. -/
theorem IsSummand.boundaryPart_eq_of_trivialArc (h : IsSummand o₁ o j r) {μ ν : L}
    {T T' : StatedTangle I (I.boundary S) L} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : Continuous ψ) (h0 : ψ 0 ∉ range j)
    (hT' : T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc)
    (he : T'.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) :
    T'.boundaryPart h = T.boundaryPart h := by
  have hd := h.disjoint_range_prodMap_of_notMem hψ h0 f
  have hsub : ∀ A : Set (EuclideanHalfSpace 2 × ℝ),
      Disjoint (Prod.map ψ f '' A) (range (Prod.map j (id : ℝ → ℝ))) := fun A =>
    hd.mono_left (image_subset_range _ _)
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1
    rw [hT', preimage_union, preimage_eq_empty (hsub returnArc), union_empty]
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l
    rw [he, preimage_addEnds_of_disjoint _ _ (hsub upperEnd) (hsub lowerEnd)]

omit [FiniteDimensional ℝ E] in
/-- **An exchange of states in a chart off a summand.**  If three stated tangles of the surface
are related by an exchange of states at the boundary in a chart whose centre does not lie in a
summand, then the three tangles have the same part over the summand. -/
theorem IsSummand.boundaryPart_eq_of_stateExchange (h : IsSummand o₁ o j r) {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : Continuous ψ) (h0 : ψ 0 ∉ range j)
    (h13 : T₁.1.1 \ Prod.map ψ f '' standardHalfBall =
      T₃.1.1 \ Prod.map ψ f '' standardHalfBall)
    (h21 : T₂.1.1 = T₁.1.1)
    (he1 : T₁.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    (he2 : T₂.1.2 = addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ) :
    T₂.boundaryPart h = T₁.boundaryPart h ∧ T₃.boundaryPart h = T₁.boundaryPart h := by
  have hd := h.disjoint_range_prodMap_of_notMem hψ h0 f
  have hsub : ∀ A : Set (EuclideanHalfSpace 2 × ℝ),
      Disjoint (Prod.map ψ f '' A) (range (Prod.map j (id : ℝ → ℝ))) := fun A =>
    hd.mono_left (image_subset_range _ _)
  have hl1 : ∀ l, Prod.map j (id : ℝ → ℝ) ⁻¹' T₁.1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T₃.1.2 l :=
    fun l => by rw [he1, preimage_addEnds_of_disjoint _ _ (hsub upperEnd) (hsub lowerEnd)]
  have hl2 : ∀ l, Prod.map j (id : ℝ → ℝ) ⁻¹' T₂.1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T₃.1.2 l :=
    fun l => by rw [he2, preimage_addEnds_of_disjoint _ _ (hsub upperEnd) (hsub lowerEnd)]
  have hb : Prod.map j (id : ℝ → ℝ) ⁻¹' T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T₃.1.1 :=
    preimage_eq_of_diff_eq h13 (hsub standardHalfBall)
  refine ⟨Subtype.ext (Prod.ext ?_ (funext fun l => ?_)),
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' T₂.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T₁.1.1
    rw [h21]
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' T₂.1.2 l = Prod.map j (id : ℝ → ℝ) ⁻¹' T₁.1.2 l
    rw [hl2, hl1]
  · exact hb.symm
  · exact (hl1 l).symm

end Relations

end Skein
