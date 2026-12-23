/-
Products with a disjoint union: differentials and orientation-preserving maps.
-/
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Maps out of `P × (M ⊕ M')`

The product `P × (M ⊕ M')` of a manifold with a disjoint union is, near a point `(p, inl x)`,
the product `P × M`: the extended charts agree, so the differential of a map `F` out of
`P × (M ⊕ M')` at `(p, inl x)` is the differential of `F ∘ Prod.map id Sum.inl` at `(p, x)`
(`Manifold.mfderiv_comp_prodMap_id_inl`), and `F` preserves a product orientation exactly when
its two restrictions do (`Manifold.Orientation.preserves_prod_sum_iff`).
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J : ModelWithCorners ℝ E₁ H₁}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]

/-- Read in the extended charts, a map out of `P × (M ⊕ M')` near a point `(p, inl x)` is its
restriction to `P × M` near `(p, x)`. -/
theorem writtenInExtChartAt_prod_inl (F : P × (M ⊕ M') → N) (p : P) (x : M) :
    writtenInExtChartAt (J.prod I) I₂ (p, (Sum.inl x : M ⊕ M')) F =
      writtenInExtChartAt (J.prod I) I₂ (p, x) (F ∘ Prod.map id Sum.inl) := by
  ext y
  simp only [writtenInExtChartAt, extChartAt_prod, Function.comp_apply, PartialEquiv.prod_symm,
    PartialEquiv.prod_coe, extChartAt_inl_symm, Prod.map_apply, id_eq]

/-- The inclusion `P × M → P × (M ⊕ M')` is an open embedding. -/
theorem isOpenEmbedding_prodMap_id_inl :
    Topology.IsOpenEmbedding (Prod.map id Sum.inl : P × M → P × (M ⊕ M')) :=
  Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl

/-- A map out of `P × (M ⊕ M')` is differentiable at `(p, inl x)` exactly when its restriction
to `P × M` is differentiable at `(p, x)`. -/
theorem mdifferentiableAt_comp_prodMap_id_inl (F : P × (M ⊕ M') → N) (p : P) (x : M) :
    MDifferentiableAt (J.prod I) I₂ (F ∘ Prod.map id Sum.inl) (p, x) ↔
      MDifferentiableAt (J.prod I) I₂ F (p, Sum.inl x) := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt (F ∘ Prod.map id Sum.inl) (p, x) ↔
      ContinuousAt F (p, (Sum.inl x : M ⊕ M')) :=
    isOpenEmbedding_prodMap_id_inl.continuousAt_iff
  have h3 : extChartAt (J.prod I) (p, (Sum.inl x : M ⊕ M')) (p, Sum.inl x) =
      extChartAt (J.prod I) (p, x) (p, x) := by
    simp
  rw [h1, writtenInExtChartAt_prod_inl, h3]

/-- The differential of a map out of `P × (M ⊕ M')` at `(p, inl x)` is the differential of its
restriction to `P × M` at `(p, x)`. -/
theorem mfderiv_comp_prodMap_id_inl (F : P × (M ⊕ M') → N) (p : P) (x : M) :
    mfderiv (J.prod I) I₂ (F ∘ Prod.map id Sum.inl) (p, x) =
      mfderiv (J.prod I) I₂ F (p, Sum.inl x) := by
  by_cases h : MDifferentiableAt (J.prod I) I₂ F (p, Sum.inl x)
  · have h3 : extChartAt (J.prod I) (p, (Sum.inl x : M ⊕ M')) (p, Sum.inl x) =
        extChartAt (J.prod I) (p, x) (p, x) := by
      simp
    rw [h.mfderiv, ((mdifferentiableAt_comp_prodMap_id_inl F p x).2 h).mfderiv,
      writtenInExtChartAt_prod_inl, h3]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_comp_prodMap_id_inl F p x).1 h'))]
    rfl

/-- Read in the extended charts, a map out of `P × (M ⊕ M')` near a point `(p, inr x)` is its
restriction to `P × M'` near `(p, x)`. -/
theorem writtenInExtChartAt_prod_inr (F : P × (M ⊕ M') → N) (p : P) (x : M') :
    writtenInExtChartAt (J.prod I) I₂ (p, (Sum.inr x : M ⊕ M')) F =
      writtenInExtChartAt (J.prod I) I₂ (p, x) (F ∘ Prod.map id Sum.inr) := by
  ext y
  simp only [writtenInExtChartAt, extChartAt_prod, Function.comp_apply, PartialEquiv.prod_symm,
    PartialEquiv.prod_coe, extChartAt_inr_symm, Prod.map_apply, id_eq]

/-- The inclusion `P × M' → P × (M ⊕ M')` is an open embedding. -/
theorem isOpenEmbedding_prodMap_id_inr :
    Topology.IsOpenEmbedding (Prod.map id Sum.inr : P × M' → P × (M ⊕ M')) :=
  Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr

/-- A map out of `P × (M ⊕ M')` is differentiable at `(p, inr x)` exactly when its restriction
to `P × M'` is differentiable at `(p, x)`. -/
theorem mdifferentiableAt_comp_prodMap_id_inr (F : P × (M ⊕ M') → N) (p : P) (x : M') :
    MDifferentiableAt (J.prod I) I₂ (F ∘ Prod.map id Sum.inr) (p, x) ↔
      MDifferentiableAt (J.prod I) I₂ F (p, Sum.inr x) := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt (F ∘ Prod.map id Sum.inr) (p, x) ↔
      ContinuousAt F (p, (Sum.inr x : M ⊕ M')) :=
    isOpenEmbedding_prodMap_id_inr.continuousAt_iff
  have h3 : extChartAt (J.prod I) (p, (Sum.inr x : M ⊕ M')) (p, Sum.inr x) =
      extChartAt (J.prod I) (p, x) (p, x) := by
    simp
  rw [h1, writtenInExtChartAt_prod_inr, h3]

/-- The differential of a map out of `P × (M ⊕ M')` at `(p, inr x)` is the differential of its
restriction to `P × M'` at `(p, x)`. -/
theorem mfderiv_comp_prodMap_id_inr (F : P × (M ⊕ M') → N) (p : P) (x : M') :
    mfderiv (J.prod I) I₂ (F ∘ Prod.map id Sum.inr) (p, x) =
      mfderiv (J.prod I) I₂ F (p, Sum.inr x) := by
  by_cases h : MDifferentiableAt (J.prod I) I₂ F (p, Sum.inr x)
  · have h3 : extChartAt (J.prod I) (p, (Sum.inr x : M ⊕ M')) (p, Sum.inr x) =
        extChartAt (J.prod I) (p, x) (p, x) := by
      simp
    rw [h.mfderiv, ((mdifferentiableAt_comp_prodMap_id_inr F p x).2 h).mfderiv,
      writtenInExtChartAt_prod_inr, h3]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_comp_prodMap_id_inr F p x).1 h'))]
    rfl

namespace Orientation

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁]
  [IsManifold I 1 M] [IsManifold I 1 M'] [IsManifold J 1 P] [IsManifold I₂ 1 N]

/-- A map out of `P × (M ⊕ M')` preserves the product orientation exactly when its restrictions
to `P × M` and to `P × M'` do. -/
theorem preserves_prod_sum_iff (oP : Orientation J P) (o : Orientation I M)
    (o' : Orientation I M') (o₂ : Orientation I₂ N) (F : P × (M ⊕ M') → N) :
    (oP.prod (o.sum o')).Preserves o₂ F ↔
      (oP.prod o).Preserves o₂ (F ∘ Prod.map id Sum.inl) ∧
        (oP.prod o').Preserves o₂ (F ∘ Prod.map id Sum.inr) := by
  constructor
  · intro h
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨p, x⟩ := q
      obtain ⟨A, hA, h'⟩ := h (p, Sum.inl x)
      exact ⟨A, fun v ↦ by rw [mfderiv_comp_prodMap_id_inl]; exact hA v, h'⟩
    · obtain ⟨p, x⟩ := q
      obtain ⟨A, hA, h'⟩ := h (p, Sum.inr x)
      exact ⟨A, fun v ↦ by rw [mfderiv_comp_prodMap_id_inr]; exact hA v, h'⟩
  · rintro ⟨h1, h2⟩ ⟨p, x | x⟩
    · obtain ⟨A, hA, h'⟩ := h1 (p, x)
      exact ⟨A, fun v ↦ by rw [← mfderiv_comp_prodMap_id_inl]; exact hA v, h'⟩
    · obtain ⟨A, hA, h'⟩ := h2 (p, x)
      exact ⟨A, fun v ↦ by rw [← mfderiv_comp_prodMap_id_inr]; exact hA v, h'⟩

end Orientation

end Manifold
