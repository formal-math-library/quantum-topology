/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.StatedSummand

/-!
# The stated skein module of a disjoint union of two surfaces

For two non-empty oriented surfaces `S₁`, `S₂` with the same model, the stated skein module of
the disjoint union `S₁ ⊕ S₂`, oriented by `Manifold.Orientation.sum`, is the tensor product of
the stated skein modules of `S₁` and of `S₂`: a stated tangle of `S₁ ⊕ S₂` is the union of a
stated tangle of `S₁` and one of `S₂`, and its class corresponds to the tensor product of their
classes.  This is the natural isomorphism (14) of Lê, *Triangular decomposition of skein
algebras*.

The module without the boundary relations is treated in
`Canon/Lemmas/Skein/TangleDisjointSum.lean`, and the boundary relations over a summand in
`Canon/Lemmas/Skein/StatedSummand.lean`.  Here the two are put together: the chart of a
relation is a continuous map of a connected space, so its picture lies over one of the two
surfaces, and the parts of the tangles over the other surface coincide.

## Main statements

* `Skein.StatedTangle.IsSkeinTriple.boundaryPart_cases`,
  `Skein.StatedTangle.IsTrivialLoopUnion.boundaryPart_cases`,
  `Skein.StatedTangle.IsTrivialArcUnion.boundaryPart_cases`,
  `Skein.StatedTangle.IsStateExchange.boundaryPart_cases`: a relation of a surface with two
  complementary summands is a relation over one of them.
* `Skein.StatedSkein.exists_linearEquiv_sum`, `Skein.StatedSkein.existsUnique_linearEquiv_sum`:
  the linear equivalence, and its uniqueness.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The inclusion of a summand is an embedding of surfaces with boundary. -/
theorem IsSummand.isMarkedEmbedding_boundary {o₁ : Manifold.Orientation I S₁}
    {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁} (h : IsSummand o₁ o j r) :
    IsMarkedEmbedding o₁ o (I.boundary S₁) (I.boundary S) j :=
  h.preimage_boundary ▸ h.isMarkedEmbedding (I.boundary S)

/-! ### Two complementary summands -/

section Complementary

variable [FiniteDimensional ℝ E]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j₁ : S₁ → S} {r₁ : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂}
  {L : Type*}

/-- A point lies in the range of one of two maps with complementary ranges, and not in both. -/
theorem mem_range_or_of_isCompl {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hcompl : IsCompl (range f) (range g)) (x : γ) :
    (x ∈ range f ∧ x ∉ range g) ∨ (x ∈ range g ∧ x ∉ range f) := by
  have hx : x ∈ range f ∪ range g := by
    have htop : range f ∪ range g = univ := hcompl.sup_eq_top
    rw [htop]
    exact mem_univ x
  rcases hx with hx | hx
  · exact Or.inl ⟨hx, fun hx' => disjoint_left.1 hcompl.disjoint hx hx'⟩
  · exact Or.inr ⟨hx, fun hx' => disjoint_left.1 hcompl.disjoint hx' hx⟩

/-- **A skein triple of a surface with two complementary summands**, for stated tangles with
ends over the boundary: the parts of the three tangles over one of the summands form a skein
triple, and their parts over the other summand coincide. -/
theorem StatedTangle.IsSkeinTriple.boundaryPart_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂))
    {Tp TA TB : StatedTangle I (I.boundary S) L} (hT : IsSkeinTriple o Tp TA TB) :
    (IsSkeinTriple o₁ (Tp.boundaryPart h₁) (TA.boundaryPart h₁) (TB.boundaryPart h₁) ∧
        TA.boundaryPart h₂ = Tp.boundaryPart h₂ ∧ TB.boundaryPart h₂ = Tp.boundaryPart h₂) ∨
      (IsSkeinTriple o₂ (Tp.boundaryPart h₂) (TA.boundaryPart h₂) (TB.boundaryPart h₂) ∧
        TA.boundaryPart h₁ = Tp.boundaryPart h₁ ∧ TB.boundaryPart h₁ = Tp.boundaryPart h₁) := by
  rcases hT.part_cases h₁ h₂ hcompl with ⟨ht, eA, eB⟩ | ⟨ht, eA, eB⟩
  · exact Or.inl ⟨ht.copy _, congrArg (fun K => StatedTangle.copy K h₂.preimage_boundary) eA,
      congrArg (fun K => StatedTangle.copy K h₂.preimage_boundary) eB⟩
  · exact Or.inr ⟨ht.copy _, congrArg (fun K => StatedTangle.copy K h₁.preimage_boundary) eA,
      congrArg (fun K => StatedTangle.copy K h₁.preimage_boundary) eB⟩

/-- **A union with a trivial loop in a surface with two complementary summands**, for stated
tangles with ends over the boundary: the parts of the two tangles over one of the summands
differ by a trivial loop, and their parts over the other summand coincide. -/
theorem StatedTangle.IsTrivialLoopUnion.boundaryPart_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂))
    {T T' : StatedTangle I (I.boundary S) L} (hT : IsTrivialLoopUnion o T T') :
    (IsTrivialLoopUnion o₁ (T.boundaryPart h₁) (T'.boundaryPart h₁) ∧
        T'.boundaryPart h₂ = T.boundaryPart h₂) ∨
      (IsTrivialLoopUnion o₂ (T.boundaryPart h₂) (T'.boundaryPart h₂) ∧
        T'.boundaryPart h₁ = T.boundaryPart h₁) := by
  rcases hT.part_cases h₁ h₂ hcompl with ⟨ht, e⟩ | ⟨ht, e⟩
  · exact Or.inl ⟨ht.copy _, congrArg (fun K => StatedTangle.copy K h₂.preimage_boundary) e⟩
  · exact Or.inr ⟨ht.copy _, congrArg (fun K => StatedTangle.copy K h₁.preimage_boundary) e⟩

omit [FiniteDimensional ℝ E] in
/-- **A trivial arc at the boundary of a surface with two complementary summands**: the parts of
the two tangles over one of the summands differ by a trivial arc with the same states, and their
parts over the other summand coincide. -/
theorem StatedTangle.IsTrivialArcUnion.boundaryPart_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂)) {μ ν : L}
    {T T' : StatedTangle I (I.boundary S) L} (hT : IsTrivialArcUnion o μ ν T T') :
    (IsTrivialArcUnion o₁ μ ν (T.boundaryPart h₁) (T'.boundaryPart h₁) ∧
        T'.boundaryPart h₂ = T.boundaryPart h₂) ∨
      (IsTrivialArcUnion o₂ μ ν (T.boundaryPart h₂) (T'.boundaryPart h₂) ∧
        T'.boundaryPart h₁ = T.boundaryPart h₁) := by
  obtain ⟨ψ, f, hψ, hf, hdata⟩ := hT
  rcases mem_range_or_of_isCompl hcompl (ψ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · exact Or.inl ⟨h₁.isTrivialArcUnion_boundaryPart hψ h0 hf hdata,
      h₂.boundaryPart_eq_of_trivialArc hψ.1.continuous h0' hdata.2.2.1 hdata.2.2.2⟩
  · exact Or.inr ⟨h₂.isTrivialArcUnion_boundaryPart hψ h0 hf hdata,
      h₁.boundaryPart_eq_of_trivialArc hψ.1.continuous h0' hdata.2.2.1 hdata.2.2.2⟩

omit [FiniteDimensional ℝ E] in
/-- **An exchange of states at the boundary of a surface with two complementary summands**: the
parts of the three tangles over one of the summands are related by an exchange of states, with
the same states, and their parts over the other summand coincide. -/
theorem StatedTangle.IsStateExchange.boundaryPart_cases (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j₁) (range j₂)) {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L} (hT : IsStateExchange o μ ν T₁ T₂ T₃) :
    (IsStateExchange o₁ μ ν (T₁.boundaryPart h₁) (T₂.boundaryPart h₁) (T₃.boundaryPart h₁) ∧
        T₂.boundaryPart h₂ = T₁.boundaryPart h₂ ∧ T₃.boundaryPart h₂ = T₁.boundaryPart h₂) ∨
      (IsStateExchange o₂ μ ν (T₁.boundaryPart h₂) (T₂.boundaryPart h₂) (T₃.boundaryPart h₂) ∧
        T₂.boundaryPart h₁ = T₁.boundaryPart h₁ ∧ T₃.boundaryPart h₁ = T₁.boundaryPart h₁) := by
  obtain ⟨ψ, f, hψ, hf, hdata⟩ := hT
  have h13 := hdata.2.2.1
  have h21 := hdata.2.2.2.1
  have he1 := hdata.2.2.2.2.2.1
  have he2 := hdata.2.2.2.2.2.2
  rcases mem_range_or_of_isCompl hcompl (ψ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · exact Or.inl ⟨h₁.isStateExchange_boundaryPart hψ h0 hf hdata,
      h₂.boundaryPart_eq_of_stateExchange hψ.1.continuous h0' h13 h21 he1 he2⟩
  · exact Or.inr ⟨h₂.isStateExchange_boundaryPart hψ h0 hf hdata,
      h₁.boundaryPart_eq_of_stateExchange hψ.1.continuous h0' h13 h21 he1 he2⟩

end Complementary

/-! ### Stated tangles of a disjoint union -/

section SumTangles

variable [FiniteDimensional ℝ E]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  {L : Type*}

/-- **The stack of a stated tangle of the first surface above a stated tangle of the second
surface is isotopic to their union**, for tangles with ends over the boundaries: no point of the
first stands over a point of the second, and no end of the first lies over the same boundary
component as an end of the second. -/
theorem StatedTangle.stack_mapEmbedding_boundary_isotopic
    (T₁ : StatedTangle I (I.boundary S₁) L) (T₂ : StatedTangle I (I.boundary S₂) L)
    {T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) L}
    (hT : T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)
    (hT' : ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) :
    ((T₁.mapEmbedding (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary).stack
      (T₂.mapEmbedding (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary)).IsotopicB T := by
  refine StatedTangle.stack_isotopic_union ?_ ?_ (Prod.ext hT (funext hT'))
  · rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
    exact absurd h Sum.inl_ne_inr
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, -, rfl⟩ hpb - h
    exact absurd h (connectedComponentIn_inl_ne_inr
      ((T₁.mapEmbedding (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary).fst_mem_of_mem_boundary
        (mem_image_of_mem _ hp) hpb) q.1)

omit [FiniteDimensional ℝ E] in
/-- **Every stated tangle of the disjoint union is the union of its two parts**, the part over
the first surface and the part over the second, each end with its label. -/
theorem StatedTangle.sum_boundaryParts (T : StatedTangle I (I.boundary (S₁ ⊕ S₂)) L) :
    T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T.boundaryPart (isSummand_inl o₁ o₂)).1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T.boundaryPart (isSummand_inr o₁ o₂)).1.1 ∧
      ∀ l, T.1.2 l =
        Prod.map Sum.inl (id : ℝ → ℝ) '' (T.boundaryPart (isSummand_inl o₁ o₂)).1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' (T.boundaryPart (isSummand_inr o₁ o₂)).1.2 l :=
  ⟨(image_preimage_prodMap_union isCompl_range_inl_range_inr _).symm,
    fun _ => (image_preimage_prodMap_union isCompl_range_inl_range_inr _).symm⟩

/-- The part over the first surface of the stack of a stated tangle of the first surface above a
stated tangle of the second is the stack of the first tangle above the empty tangle. -/
theorem StatedTangle.boundaryPart_inl_stack (T₁ : StatedTangle I (I.boundary S₁) L)
    (T₂ : StatedTangle I (I.boundary S₂) L) :
    ((T₁.mapEmbedding (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary).stack
        (T₂.mapEmbedding (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary)).boundaryPart
        (isSummand_inl o₁ o₂) = T₁.stack (StatedTangle.empty I (I.boundary S₁) L) := by
  have hd : Disjoint (range (Sum.inl : S₁ → S₁ ⊕ S₂)) (range (Sum.inr : S₂ → S₁ ⊕ S₂)) :=
    isCompl_range_inl_range_inr.disjoint
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image Sum.inl_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map Sum.inl (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image Sum.inl_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]

/-- The part over the second surface of the stack of a stated tangle of the first surface above
a stated tangle of the second is the stack of the empty tangle above the second tangle. -/
theorem StatedTangle.boundaryPart_inr_stack (T₁ : StatedTangle I (I.boundary S₁) L)
    (T₂ : StatedTangle I (I.boundary S₂) L) :
    ((T₁.mapEmbedding (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary).stack
        (T₂.mapEmbedding (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary)).boundaryPart
        (isSummand_inr o₁ o₂) = (StatedTangle.empty I (I.boundary S₂) L).stack T₂ := by
  have hd : Disjoint (range (Sum.inr : S₂ → S₁ ⊕ S₂)) (range (Sum.inl : S₁ → S₁ ⊕ S₂)) :=
    isCompl_range_inl_range_inr.disjoint.symm
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.1
    rw [preimage_union, preimage_prodMap_push_image Sum.inr_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map Sum.inr (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.2 l
    rw [preimage_union, preimage_prodMap_push_image Sum.inr_injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]

end SumTangles

/-! ### The stated skein module of a disjoint union -/

namespace StatedSkein

section SumModule

variable [FiniteDimensional ℝ E]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  (R : Type*) [CommRing R] (r : Rˣ)

/-- There is a linear map from the stated skein module of a disjoint union to the tensor product
of the stated skein modules of the two surfaces which sends the class of a stated tangle to the
tensor product of the classes of its parts over the two surfaces. -/
theorem exists_sumSplit :
    ∃ F : StatedSkein (o₁.sum o₂) R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r,
      ∀ T : StatedSurfaceTangle I (S₁ ⊕ S₂), F (mk (o₁.sum o₂) R r T) =
        mk o₁ R r (T.boundaryPart (isSummand_inl o₁ o₂)) ⊗ₜ[R]
          mk o₂ R r (T.boundaryPart (isSummand_inr o₁ o₂)) := by
  have hc : IsCompl (range (Sum.inl : S₁ → S₁ ⊕ S₂)) (range (Sum.inr : S₂ → S₁ ⊕ S₂)) :=
    isCompl_range_inl_range_inr
  refine exists_lift (o₁.sum o₂) R r _ (fun T T' h => ?_) (fun Tp TA TB h => ?_)
    (fun T T' h => ?_) (fun T T' h => ?_) (fun T T' h => ?_) (fun T₁ T₂ T₃ h => ?_)
  · rw [mk_eq_of_isotopic (h.boundaryPart (isSummand_inl o₁ o₂)),
      mk_eq_of_isotopic (h.boundaryPart (isSummand_inr o₁ o₂))]
  · rcases h.boundaryPart_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂) hc with
      ⟨ht, eA, eB⟩ | ⟨ht, eA, eB⟩
    · rw [eA, eB, mk_skein ht, TensorProduct.add_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
    · rw [eA, eB, mk_skein ht, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]
  · rcases h.boundaryPart_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂) hc with
      ⟨ht, e⟩ | ⟨ht, e⟩
    · rw [e, mk_loop ht, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
    · rw [e, mk_loop ht, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
  · rcases h.boundaryPart_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂) hc with
      ⟨ht, e⟩ | ⟨ht, e⟩
    · rw [e, mk_trivialArc ht, TensorProduct.smul_tmul']
    · rw [e, mk_trivialArc ht, TensorProduct.tmul_smul]
  · have hcases : ∀ μ : ℤˣ, StatedTangle.IsTrivialArcUnion (o₁.sum o₂) μ μ T T' →
        (StatedTangle.IsTrivialArcUnion o₁ μ μ (T.boundaryPart (isSummand_inl o₁ o₂))
            (T'.boundaryPart (isSummand_inl o₁ o₂)) ∧
          T'.boundaryPart (isSummand_inr o₁ o₂) = T.boundaryPart (isSummand_inr o₁ o₂)) ∨
        (StatedTangle.IsTrivialArcUnion o₂ μ μ (T.boundaryPart (isSummand_inr o₁ o₂))
            (T'.boundaryPart (isSummand_inr o₁ o₂)) ∧
          T'.boundaryPart (isSummand_inl o₁ o₂) = T.boundaryPart (isSummand_inl o₁ o₂)) :=
      fun μ hμ => hμ.boundaryPart_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂) hc
    rcases h with h | h
    · rcases hcases 1 h with ⟨ht, -⟩ | ⟨ht, -⟩
      · rw [mk_trivialArc_eq_zero (Or.inl ht), TensorProduct.zero_tmul]
      · rw [mk_trivialArc_eq_zero (Or.inl ht), TensorProduct.tmul_zero]
    · rcases hcases (-1) h with ⟨ht, -⟩ | ⟨ht, -⟩
      · rw [mk_trivialArc_eq_zero (Or.inr ht), TensorProduct.zero_tmul]
      · rw [mk_trivialArc_eq_zero (Or.inr ht), TensorProduct.tmul_zero]
  · rcases h.boundaryPart_cases (isSummand_inl o₁ o₂) (isSummand_inr o₁ o₂) hc with
      ⟨ht, e₁, e₂⟩ | ⟨ht, e₁, e₂⟩
    · rw [e₁, e₂, mk_stateExchange ht, TensorProduct.add_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul']
    · rw [e₁, e₂, mk_stateExchange ht, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul]

/-- There is a linear map from the tensor product of the stated skein modules of two surfaces to
the stated skein module of their disjoint union which sends the tensor product of the classes of
two stated tangles to the class of the stack of their images. -/
theorem exists_sumUnion :
    ∃ G : StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r →ₗ[R] StatedSkein (o₁.sum o₂) R r,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂),
        G (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂) =
          mk (o₁.sum o₂) R r
            ((T₁.mapEmbedding (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary).stack
              (T₂.mapEmbedding (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary)) := by
  obtain ⟨ι₁, hι₁⟩ := exists_linearMap_mapEmbedding R r
    (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary
  obtain ⟨ι₂, hι₂⟩ := exists_linearMap_mapEmbedding R r
    (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary
  refine ⟨TensorProduct.lift (((mul (o₁.sum o₂) R r).comp ι₁).compl₂ ι₂), fun T₁ T₂ => ?_⟩
  rw [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, hι₁, hι₂,
    mul_apply, mk_mul_mk]

/-- **The stated skein module of a disjoint union is the tensor product** of the stated skein
modules of the two surfaces: there is a linear equivalence which sends the tensor product of the
classes of a stated tangle `T₁` of the first surface and of a stated tangle `T₂` of the second
to the class of their union, for every stated tangle `T` of the disjoint union which is this
union, each end with its state. -/
theorem exists_linearEquiv_sum :
    ∃ e : (StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r) ≃ₗ[R] StatedSkein (o₁.sum o₂) R r,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂) = mk (o₁.sum o₂) R r T := by
  obtain ⟨F, hF⟩ := exists_sumSplit o₁ o₂ R r
  obtain ⟨G, hG⟩ := exists_sumUnion o₁ o₂ R r
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine linearMap_ext (o₁.sum o₂) R r fun T => ?_
    rw [LinearMap.comp_apply, hF, hG, LinearMap.id_apply]
    exact mk_eq_of_isotopic (StatedTangle.stack_mapEmbedding_boundary_isotopic o₁ o₂ _ _
      (StatedTangle.sum_boundaryParts o₁ o₂ T).1 (StatedTangle.sum_boundaryParts o₁ o₂ T).2)
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine TensorProduct.ext (linearMap_ext o₁ R r fun T₁ => linearMap_ext o₂ R r fun T₂ => ?_)
    change F (G (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂)) = mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂
    rw [hG, hF, StatedTangle.boundaryPart_inl_stack, StatedTangle.boundaryPart_inr_stack,
      mk_eq_of_isotopic (StatedTangle.stack_empty_isotopic T₁),
      mk_eq_of_isotopic (StatedTangle.empty_stack_isotopic T₂)]
  refine ⟨LinearEquiv.ofLinearMap G F hGF hFG, fun T₁ T₂ T hT hT' => ?_⟩
  change G (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂) = _
  rw [hG]
  exact mk_eq_of_isotopic (StatedTangle.stack_mapEmbedding_boundary_isotopic o₁ o₂ T₁ T₂ hT hT')

/-- **The isomorphism of the disjoint union is natural**: exactly one linear equivalence between
the tensor product of the stated skein modules of two non-empty oriented surfaces and the stated
skein module of their disjoint union sends the tensor product of the classes of a stated tangle
of the first surface and of a stated tangle of the second to the class of every stated tangle of
the disjoint union which is their union, each end with its state.  This is the isomorphism (14)
of Lê, *Triangular decomposition of skein algebras*. -/
theorem existsUnique_linearEquiv_sum :
    ∃! e : (StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r) ≃ₗ[R] StatedSkein (o₁.sum o₂) R r,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂) = mk (o₁.sum o₂) R r T := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sum o₁ o₂ R r
  refine ⟨e, he, fun e' he' => ?_⟩
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext
    (linearMap_ext o₁ R r fun T₁ => linearMap_ext o₂ R r fun T₂ => ?_))
  obtain ⟨T, hT, hT'⟩ := StatedTangle.exists_sum_union_boundary o₁ o₂ T₁ T₂
  exact (he' T₁ T₂ T hT hT').trans (he T₁ T₂ T hT hT').symm

end SumModule

end StatedSkein

end Skein
