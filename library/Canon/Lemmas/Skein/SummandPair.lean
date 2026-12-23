/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SummandFamilyBijective
import Canon.Lemmas.Skein.SummandParam

/-!
# The stated skein module of a surface with two complementary summands

Let `j₁ : S₁ → S` and `j₂ : S₂ → S` be the inclusions of two summands of the oriented surface
`S` (`Skein.IsSummand`) whose ranges are complementary: `S` is the disjoint union of a copy of
`S₁` and a copy of `S₂`, which may be two different surfaces.  A stated tangle of `S` is the
union of its parts over the two summands, and the stated skein module of `S` is the tensor
product of the stated skein modules of `S₁` and `S₂`, the class of a tangle going to the tensor
product of the classes of its parts.  For the disjoint union `S₁ ⊕ S₂` itself this is
`Skein.StatedSkein.exists_linearEquiv_sum`; here the surface `S` is any surface with two
complementary summands, for instance a surface with an open and closed subset and its
complement.

## Main statements

* `Skein.StatedTangle.exists_union_of_isSummand`: a stated tangle of `S₁` and one of `S₂` form
  together a stated tangle of `S`.
* `Skein.StatedTangle.eq_of_boundaryPart_eq`: a stated tangle of `S` is determined by its two
  parts.
* `Skein.StatedSkein.exists_linearEquiv_tmul_boundaryPart`: the linear equivalence
  `[T] ↦ [T over S₁] ⊗ [T over S₂]`.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o₂ : Manifold.Orientation I S₂}
  {o : Manifold.Orientation I S} {j₁ : S₁ → S} {r₁ : S → S₁} {j₂ : S₂ → S} {r₂ : S → S₂}

/-! ### Stated tangles and their two parts -/

section Tangles

variable {L : Type*}

/-- **Unions exist.**  A stated tangle of a summand `S₁` of the surface `S` and a stated tangle
of a summand `S₂` disjoint from the first form together a stated tangle of `S`, each end with
its label. -/
theorem StatedTangle.exists_union_of_isSummand (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hd : Disjoint (range j₁) (range j₂))
    (T₁ : StatedTangle I (I.boundary S₁) L) (T₂ : StatedTangle I (I.boundary S₂) L) :
    ∃ T : StatedTangle I (I.boundary S) L,
      T.1.1 = Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.1 ∪ Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.1 ∧
      ∀ l, T.1.2 l = Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.2 l ∪
        Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.2 l := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hc₁, hB₁, he₁⟩ :=
    (T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, hc₂, hB₂, he₂⟩ :=
    (T₂.mapEmbedding h₂.isMarkedEmbedding_boundary).2
  rw [StatedTangle.mapEmbedding_fst] at hB₁ hB₂
  have hpar : IsTangleParam I (I.boundary S) (Fin.append c₁ c₂) (Fin.append a₁ a₂) := by
    refine TangleStack.isTangleParam_append_of_ends hc₁ hc₂ ?_ ?_
    · rw [← hB₁, ← hB₂]
      refine disjoint_left.2 ?_
      rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
      exact disjoint_left.1 hd ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst h⟩
    · rw [← hB₁, ← hB₂]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb h
      exact absurd h (connectedComponentIn_ne_of_isClopen h₁.isClopen_range
        ((T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).fst_mem_of_mem_boundary
          (mem_image_of_mem _ hp) hpb)
        ((T₂.mapEmbedding h₂.isMarkedEmbedding_boundary).fst_mem_of_mem_boundary
          (mem_image_of_mem _ hq) hqb)
        ⟨p.1, rfl⟩ fun hq' => disjoint_left.1 hd hq' ⟨q.1, rfl⟩)
  refine ⟨⟨(Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.1 ∪ Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.1,
    fun l => Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.2 l ∪ Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.2 l),
    n₁ + n₂, m₁ + m₂, Fin.append c₁ c₂, Fin.append a₁ a₂, Fin.append σ₁ σ₂, hpar, ?_, ?_⟩,
    rfl, fun _ => rfl⟩
  · rw [TangleStack.bandSystemSet_append, hB₁, hB₂]
  · funext l
    rw [TangleStack.bandEnds_append, ← he₁, ← he₂]
    rfl

omit [FiniteDimensional ℝ E] in
/-- **The parts of a union.**  A stated tangle of `S` which is the union of a stated tangle of
the summand `S₁` and one of a summand `S₂` disjoint from the first has these two tangles as its
parts over the summands. -/
theorem StatedTangle.boundaryPart_eq_of_union (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hd : Disjoint (range j₁) (range j₂))
    {T₁ : StatedTangle I (I.boundary S₁) L} {T₂ : StatedTangle I (I.boundary S₂) L}
    {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 = Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.1 ∪ Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.1)
    (hT' : ∀ l, T.1.2 l = Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.2 l ∪
      Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.2 l) :
    T.boundaryPart h₁ = T₁ ∧ T.boundaryPart h₂ = T₂ := by
  have key₁ : ∀ (A : Set (S₁ × ℝ)) (B : Set (S₂ × ℝ)), Prod.map j₁ (id : ℝ → ℝ) ⁻¹'
      (Prod.map j₁ (id : ℝ → ℝ) '' A ∪ Prod.map j₂ (id : ℝ → ℝ) '' B) = A := fun A B => by
    rw [preimage_union, preimage_image_eq _ h₁.injective_prodMap,
      preimage_prodMap_image_of_disjoint hd, union_empty]
  have key₂ : ∀ (A : Set (S₁ × ℝ)) (B : Set (S₂ × ℝ)), Prod.map j₂ (id : ℝ → ℝ) ⁻¹'
      (Prod.map j₁ (id : ℝ → ℝ) '' A ∪ Prod.map j₂ (id : ℝ → ℝ) '' B) = B := fun A B => by
    rw [preimage_union, preimage_image_eq _ h₂.injective_prodMap,
      preimage_prodMap_image_of_disjoint hd.symm, empty_union]
  refine ⟨Subtype.ext (Prod.ext ?_ (funext fun l => ?_)),
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · rw [StatedTangle.boundaryPart_fst, hT, key₁]
  · rw [StatedTangle.boundaryPart_snd, hT', key₁]
  · rw [StatedTangle.boundaryPart_fst, hT, key₂]
  · rw [StatedTangle.boundaryPart_snd, hT', key₂]

omit [FiniteDimensional ℝ E] in
/-- **A stated tangle is determined by its parts** over two complementary summands of the
surface. -/
theorem StatedTangle.eq_of_boundaryPart_eq (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hc : IsCompl (range j₁) (range j₂))
    {T T' : StatedTangle I (I.boundary S) L} (e₁ : T.boundaryPart h₁ = T'.boundaryPart h₁)
    (e₂ : T.boundaryPart h₂ = T'.boundaryPart h₂) : T = T' := by
  have key : ∀ A A' : Set (S × ℝ),
      Prod.map j₁ (id : ℝ → ℝ) ⁻¹' A = Prod.map j₁ (id : ℝ → ℝ) ⁻¹' A' →
      Prod.map j₂ (id : ℝ → ℝ) ⁻¹' A = Prod.map j₂ (id : ℝ → ℝ) ⁻¹' A' → A = A' := by
    intro A A' e e'
    rw [← image_preimage_prodMap_union hc A, ← image_preimage_prodMap_union hc A', e, e']
  refine Subtype.ext (Prod.ext (key _ _ ?_ ?_) (funext fun l => key _ _ ?_ ?_))
  · exact congrArg (fun K : StatedTangle I (I.boundary S₁) L => K.1.1) e₁
  · exact congrArg (fun K : StatedTangle I (I.boundary S₂) L => K.1.1) e₂
  · exact congrArg (fun K : StatedTangle I (I.boundary S₁) L => K.1.2 l) e₁
  · exact congrArg (fun K : StatedTangle I (I.boundary S₂) L => K.1.2 l) e₂

/-- The part over the first summand of the stack of a stated tangle of the first summand above
a stated tangle of a second summand, disjoint from the first, is the stack of the first tangle
above the empty tangle. -/
theorem StatedTangle.boundaryPart_stack_mapEmbedding_left (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hd : Disjoint (range j₁) (range j₂))
    (T₁ : StatedTangle I (I.boundary S₁) L) (T₂ : StatedTangle I (I.boundary S₂) L) :
    ((T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).stack
        (T₂.mapEmbedding h₂.isMarkedEmbedding_boundary)).boundaryPart h₁ =
      T₁.stack (StatedTangle.empty I (I.boundary S₁) L) := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map j₁ (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image h₁.injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]
  · change Prod.map j₁ (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' ∅
    rw [preimage_union, preimage_prodMap_push_image h₁.injective,
      preimage_prodMap_push_image_of_disjoint hd, image_empty]

/-- The part over the second summand of the stack of a stated tangle of a first summand above a
stated tangle of the second summand, disjoint from the first, is the stack of the empty tangle
above the second tangle. -/
theorem StatedTangle.boundaryPart_stack_mapEmbedding_right (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hd : Disjoint (range j₁) (range j₂))
    (T₁ : StatedTangle I (I.boundary S₁) L) (T₂ : StatedTangle I (I.boundary S₂) L) :
    ((T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).stack
        (T₂.mapEmbedding h₂.isMarkedEmbedding_boundary)).boundaryPart h₂ =
      (StatedTangle.empty I (I.boundary S₂) L).stack T₂ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change Prod.map j₂ (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.1) ∪
          Prod.map id Height.down '' (Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.1)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.1
    rw [preimage_union, preimage_prodMap_push_image h₂.injective,
      preimage_prodMap_push_image_of_disjoint hd.symm, image_empty]
  · change Prod.map j₂ (id : ℝ → ℝ) ⁻¹'
        (Prod.map id Height.up '' (Prod.map j₁ (id : ℝ → ℝ) '' T₁.1.2 l) ∪
          Prod.map id Height.down '' (Prod.map j₂ (id : ℝ → ℝ) '' T₂.1.2 l)) =
      Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' T₂.1.2 l
    rw [preimage_union, preimage_prodMap_push_image h₂.injective,
      preimage_prodMap_push_image_of_disjoint hd.symm, image_empty]

end Tangles

/-! ### The stated skein module -/

namespace StatedSkein

/-- **The stated skein module of a surface with two complementary summands is the tensor
product** of the stated skein modules of the summands: there is a linear equivalence which
sends the class of every stated tangle to the tensor product of the classes of its parts over
the two summands. -/
theorem exists_linearEquiv_tmul_boundaryPart (h₁ : IsSummand o₁ o j₁ r₁)
    (h₂ : IsSummand o₂ o j₂ r₂) (hc : IsCompl (range j₁) (range j₂)) (R : Type*) [CommRing R]
    (r : Rˣ) :
    ∃ e : StatedSkein o R r ≃ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r,
      ∀ T : StatedSurfaceTangle I S, e (mk o R r T) =
        mk o₁ R r (T.boundaryPart h₁) ⊗ₜ[R] mk o₂ R r (T.boundaryPart h₂) := by
  -- the tensor product of the classes of the parts
  obtain ⟨F, hF⟩ : ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r,
      ∀ T : StatedSurfaceTangle I S, F (mk o R r T) =
        mk o₁ R r (T.boundaryPart h₁) ⊗ₜ[R] mk o₂ R r (T.boundaryPart h₂) := by
    refine exists_lift o R r _ (fun T T' h => ?_) (fun Tp TA TB h => ?_)
      (fun T T' h => ?_) (fun T T' h => ?_) (fun T T' h => ?_) (fun T₁ T₂ T₃ h => ?_)
    · rw [mk_eq_of_isotopic (h.boundaryPart h₁), mk_eq_of_isotopic (h.boundaryPart h₂)]
    · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, eA, eB⟩ | ⟨ht, eA, eB⟩
      · rw [eA, eB, mk_skein ht, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
      · rw [eA, eB, mk_skein ht, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul]
    · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, e⟩ | ⟨ht, e⟩
      · rw [e, mk_loop ht, TensorProduct.neg_tmul, TensorProduct.smul_tmul']
      · rw [e, mk_loop ht, TensorProduct.tmul_neg, TensorProduct.tmul_smul]
    · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, e⟩ | ⟨ht, e⟩
      · rw [e, mk_trivialArc ht, TensorProduct.smul_tmul']
      · rw [e, mk_trivialArc ht, TensorProduct.tmul_smul]
    · rcases h with h | h
      · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, -⟩ | ⟨ht, -⟩
        · rw [mk_trivialArc_eq_zero (Or.inl ht), TensorProduct.zero_tmul]
        · rw [mk_trivialArc_eq_zero (Or.inl ht), TensorProduct.tmul_zero]
      · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, -⟩ | ⟨ht, -⟩
        · rw [mk_trivialArc_eq_zero (Or.inr ht), TensorProduct.zero_tmul]
        · rw [mk_trivialArc_eq_zero (Or.inr ht), TensorProduct.tmul_zero]
    · rcases h.boundaryPart_cases h₁ h₂ hc with ⟨ht, e₁, e₂⟩ | ⟨ht, e₁, e₂⟩
      · rw [e₁, e₂, mk_stateExchange ht, TensorProduct.add_tmul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul']
      · rw [e₁, e₂, mk_stateExchange ht, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul]
  -- the stack of the images
  obtain ⟨ι₁, hι₁⟩ := exists_linearMap_mapEmbedding R r h₁.isMarkedEmbedding_boundary
  obtain ⟨ι₂, hι₂⟩ := exists_linearMap_mapEmbedding R r h₂.isMarkedEmbedding_boundary
  set G : StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r →ₗ[R] StatedSkein o R r :=
    TensorProduct.lift (((mul o R r).comp ι₁).compl₂ ι₂) with hGdef
  have hG : ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂),
      G (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂) =
        mk o R r ((T₁.mapEmbedding h₁.isMarkedEmbedding_boundary).stack
          (T₂.mapEmbedding h₂.isMarkedEmbedding_boundary)) := fun T₁ T₂ => by
    rw [hGdef, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply, hι₁, hι₂,
      mul_apply, mk_mul_mk]
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine linearMap_ext o R r fun T => ?_
    rw [LinearMap.comp_apply, hF, hG, LinearMap.id_apply]
    refine mk_eq_of_isotopic
      (StatedTangle.stack_isotopic_union_of_isClopen h₁.isClopen_range ?_ ?_ ?_)
    · rintro _ ⟨q, -, rfl⟩
      exact ⟨q.1, rfl⟩
    · rintro _ ⟨q, -, rfl⟩ hq
      exact disjoint_left.1 hc.disjoint hq ⟨q.1, rfl⟩
    · exact Prod.ext (image_preimage_prodMap_union hc T.1.1).symm
        (funext fun l => (image_preimage_prodMap_union hc (T.1.2 l)).symm)
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine TensorProduct.ext (linearMap_ext o₁ R r fun T₁ => linearMap_ext o₂ R r fun T₂ => ?_)
    change F (G (mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂)) = mk o₁ R r T₁ ⊗ₜ[R] mk o₂ R r T₂
    rw [hG, hF, StatedTangle.boundaryPart_stack_mapEmbedding_left h₁ h₂ hc.disjoint,
      StatedTangle.boundaryPart_stack_mapEmbedding_right h₁ h₂ hc.disjoint,
      mk_eq_of_isotopic (StatedTangle.stack_empty_isotopic T₁),
      mk_eq_of_isotopic (StatedTangle.empty_stack_isotopic T₂)]
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, hF⟩

end StatedSkein

end Skein
