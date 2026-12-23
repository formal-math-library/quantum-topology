/-
Integrals of forms which factor over two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PieceWeights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitVector
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Configuration integrals factor over two pieces

A form of top degree which lives over configurations with some numbered points in the image of a
first piece and the others in that of a second, and factors there into forms on the configurations
of the pieces, has as integral the product of their integrals, up to the sign of the numbering.

## Main definitions

* `QuantisationTheory.BVBFV.pointsTangent`: the differentials of two maps at the points.
* `QuantisationTheory.BVBFV.PieceMaps.IsOverPieces`: the form lives over the images.
* `QuantisationTheory.BVBFV.PieceMaps.FactorsOverPieces`: the form factors on the pieces.

## Main results

* `QuantisationTheory.BVBFV.PieceMaps.isConfigurationIntegrable_pieces`
* `QuantisationTheory.BVBFV.PieceMaps.configurationIntegral_pieces`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The differentials of a map of bulk points and one of boundary points at a configuration. -/
def pointsTangent {n K m : ℕ} {A : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) A] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {B : Type*} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : A → M) (g : B → N) (x : Fin K → A)
    (y : Fin m → B) : ConfigurationVector n K m →L[ℝ] ConfigurationVector n K m :=
  (ContinuousLinearMap.pi fun v =>
    (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (x v)).comp
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
  (ContinuousLinearMap.pi fun v =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      mfderiv (𝓡 n) (𝓡 n) g (y v)).comp
        ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.snd ℝ _ _)))

namespace PieceMaps

variable {n K₁ K₂ K m₁ m₂ m : ℕ}
  {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₁] [T2Space A₁] [CompactSpace A₁]
  {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₂] [T2Space A₂] [CompactSpace A₂]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₁]
  [IsManifold (𝓡 n) ∞ B₁] [T2Space B₁] [CompactSpace B₁]
  {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₂]
  [IsManifold (𝓡 n) ∞ B₂] [T2Space B₂] [CompactSpace B₂]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oA₁ : Manifold.Orientation (𝓡∂ (n + 1)) A₁} {oA₂ : Manifold.Orientation (𝓡∂ (n + 1)) A₂}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
  {oB₁ : Manifold.Orientation (𝓡 n) B₁} {oB₂ : Manifold.Orientation (𝓡 n) B₂}
  {oN : Manifold.Orientation (𝓡 n) N}
  (Φ : PieceMaps (𝓡∂ (n + 1)) oA₁ oA₂ oM) (Ψ : PieceMaps (𝓡 n) oB₁ oB₂ oN)
  (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)

/-- The form lives over configurations with the points of each part in the image of its piece. -/
def IsOverPieces (F : (Fin K → M) → (Fin m → N) →
    (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ) : Prop :=
  ∀ x y w, F x y w ≠ 0 →
    ((∀ j, x (σ (Sum.inl j)) ∈ Φ.fst '' Φ.domFst) ∧
        ∀ j, x (σ (Sum.inr j)) ∈ Φ.snd '' Φ.domSnd) ∧
      (∀ j, y (ρ (Sum.inl j)) ∈ Ψ.fst '' Ψ.domFst) ∧
        ∀ j, y (ρ (Sum.inr j)) ∈ Ψ.snd '' Ψ.domSnd

/-- At distinct points of the sets of the pieces the form is the product of two forms. -/
def FactorsOverPieces (F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ)
    (F₁ : (Fin K₁ → A₁) → (Fin m₁ → B₁) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) → ℂ)
    (F₂ : (Fin K₂ → A₂) → (Fin m₂ → B₂) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ) : Prop :=
  ∀ x₁ y₁ x₂ y₂, ((∀ j, x₁ j ∈ Φ.domFst) ∧ ∀ j, y₁ j ∈ Ψ.domFst) →
    ((∀ j, x₂ j ∈ Φ.domSnd) ∧ ∀ j, y₂ j ∈ Ψ.domSnd) →
    Injective x₁ → Injective y₁ → Injective x₂ → Injective y₂ → ∀ w₁ w₂,
      F (splitFamily σ (Φ.fst ∘ x₁) (Φ.snd ∘ x₂)) (splitFamily ρ (Ψ.fst ∘ y₁) (Ψ.snd ∘ y₂))
          (splitVector n σ ρ ∘ pairedFrame n σ ρ (pointsTangent Φ.fst Ψ.fst x₁ y₁ ∘ w₁)
            (pointsTangent Φ.snd Ψ.snd x₂ y₂ ∘ w₂)) =
        F₁ x₁ y₁ w₁ * F₂ x₂ y₂ w₂

/-- The mixed product of charts of two products of charts of the pieces. -/
def splitChart (a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂))) :
    (Fin K → A₁ ⊕ A₂) × (Fin m → B₁ ⊕ B₂) :=
  (splitFamily σ (Sum.inl ∘ a.1.1) (Sum.inr ∘ a.2.1),
    splitFamily ρ (Sum.inl ∘ a.1.2) (Sum.inr ∘ a.2.2))

variable {Φ Ψ σ ρ} {a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂))}
  {z : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂}
  {F : (Fin K → M) → (Fin m → N) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
  {F₁ : (Fin K₁ → A₁) → (Fin m₁ → B₁) →
    (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) → ℂ}
  {F₂ : (Fin K₂ → A₂) → (Fin m₂ → B₂) →
    (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ}

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [T2Space M] [CompactSpace M]
  [T2Space B₁] [CompactSpace B₁] [T2Space B₂] [CompactSpace B₂] [T2Space N] [CompactSpace N] in
/-- The points with given coordinates are those of the parts. -/
theorem points_split :
    Φ.bulkPoints (splitChart σ ρ a).1 (splitVector n σ ρ z) =
        splitFamily σ (Φ.fst ∘ configurationBulkPoint a.1.1 z.1)
          (Φ.snd ∘ configurationBulkPoint a.2.1 z.2) ∧
      Ψ.boundaryPoints (splitChart σ ρ a).2 (splitVector n σ ρ z) =
        splitFamily ρ (Ψ.fst ∘ configurationBoundaryPoint a.1.2 z.1)
          (Ψ.snd ∘ configurationBoundaryPoint a.2.2 z.2) := by
  constructor <;> funext v
  · obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
      simp [bulkPoints, splitChart, splitVector_apply, splitFamily, point, configurationBulkPoint]
  · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
      simp [boundaryPoints, splitChart, splitVector_apply, splitFamily, point,
        configurationBoundaryPoint]

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [T2Space M] [CompactSpace M]
  [T2Space B₁] [CompactSpace B₁] [T2Space B₂] [CompactSpace B₂] [T2Space N] [CompactSpace N] in
/-- The mixed target consists of configurations of the parts in the sets of the pieces. -/
theorem preimage_mixedTarget :
    splitVector n σ ρ ⁻¹' mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 =
      {u | u ∈ configurationTarget a.1.1 a.1.2 ∧ (∀ j, configurationBulkPoint a.1.1 u j ∈ Φ.domFst) ∧
          ∀ j, configurationBoundaryPoint a.1.2 u j ∈ Ψ.domFst} ×ˢ
        {u | u ∈ configurationTarget a.2.1 a.2.2 ∧ (∀ j, configurationBulkPoint a.2.1 u j ∈ Φ.domSnd) ∧
          ∀ j, configurationBoundaryPoint a.2.2 u j ∈ Ψ.domSnd} := by
  ext z
  obtain ⟨hb, hd⟩ := points_split (Φ := Φ) (Ψ := Ψ) (σ := σ) (ρ := ρ) (a := a) (z := z)
  simp only [mem_preimage, mem_prod, mixedTarget, mem_ofPred_eq, hb, hd]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have l1 := fun j => h1 (σ (Sum.inl j))
    have l2 := fun j => h1 (σ (Sum.inr j))
    have l3 := fun j => h2 (ρ (Sum.inl j))
    have l4 := fun j => h2 (ρ (Sum.inr j))
    simp only [splitChart, splitVector_apply, splitFamily_inl, splitFamily_inr, comp_apply,
      domain, mem_inter_iff, mem_preimage] at l1 l2 l3 l4
    refine ⟨⟨⟨fun j => (l1 j).1, fun j => (l3 j).1, fun i j hij => ?_, fun i j hij => ?_⟩,
      fun j => (l1 j).2, fun j => (l3 j).2⟩,
      ⟨⟨fun j => (l2 j).1, fun j => (l4 j).1, fun i j hij => ?_, fun i j hij => ?_⟩,
      fun j => (l2 j).2, fun j => (l4 j).2⟩⟩
    · exact Sum.inl_injective (σ.injective (h3 (by
        simp only [splitFamily_inl, comp_apply]; exact congrArg Φ.fst hij)))
    · exact Sum.inl_injective (ρ.injective (h4 (by
        simp only [splitFamily_inl, comp_apply]; exact congrArg Ψ.fst hij)))
    · exact Sum.inr_injective (σ.injective (h3 (by
        simp only [splitFamily_inr, comp_apply]; exact congrArg Φ.snd hij)))
    · exact Sum.inr_injective (ρ.injective (h4 (by
        simp only [splitFamily_inr, comp_apply]; exact congrArg Ψ.snd hij)))
  · rintro ⟨⟨ht₁, hx₁, hy₁⟩, ⟨ht₂, hx₂, hy₂⟩⟩
    refine ⟨fun v => ?_, fun v => ?_, fun v v' hvv => ?_, fun v v' hvv => ?_⟩
    · obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
        simp only [splitChart, splitVector_apply, splitFamily_inl, splitFamily_inr, comp_apply]
      · exact ⟨ht₁.1 j, hx₁ j⟩
      · exact ⟨ht₂.1 j, hx₂ j⟩
    · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
        simp only [splitChart, splitVector_apply, splitFamily_inl, splitFamily_inr, comp_apply]
      · exact ⟨ht₁.2.1 j, hy₁ j⟩
      · exact ⟨ht₂.2.1 j, hy₂ j⟩
    · obtain ⟨j | j, rfl⟩ := σ.surjective v <;> obtain ⟨i | i, rfl⟩ := σ.surjective v' <;>
        simp only [splitFamily_inl, splitFamily_inr, comp_apply] at hvv
      · rw [ht₁.2.2.1 (Φ.isPointMap_fst.injOn (hx₁ j) (hx₁ i) hvv)]
      · exact absurd hvv (Φ.ne _ (hx₁ j) _ (hx₂ i))
      · exact absurd hvv.symm (Φ.ne _ (hx₁ i) _ (hx₂ j))
      · rw [ht₂.2.2.1 (Φ.isPointMap_snd.injOn (hx₂ j) (hx₂ i) hvv)]
    · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> obtain ⟨i | i, rfl⟩ := ρ.surjective v' <;>
        simp only [splitFamily_inl, splitFamily_inr, comp_apply] at hvv
      · rw [ht₁.2.2.2 (Ψ.isPointMap_fst.injOn (hy₁ j) (hy₁ i) hvv)]
      · exact absurd hvv (Ψ.ne _ (hy₁ j) _ (hy₂ i))
      · exact absurd hvv.symm (Ψ.ne _ (hy₁ i) _ (hy₂ j))
      · rw [ht₂.2.2.2 (Ψ.isPointMap_snd.injOn (hy₂ j) (hy₂ i) hvv)]

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The weight of a mixed product of charts is the product of the weights of the parts. -/
theorem configurationWeight_split {x₁ : Fin K₁ → A₁} {y₁ : Fin m₁ → B₁} {x₂ : Fin K₂ → A₂}
    {y₂ : Fin m₂ → B₂} (h₁ : (∀ j, x₁ j ∈ Φ.domFst) ∧ ∀ j, y₁ j ∈ Ψ.domFst)
    (h₂ : (∀ j, x₂ j ∈ Φ.domSnd) ∧ ∀ j, y₂ j ∈ Ψ.domSnd) :
    configurationWeight Φ Ψ (splitChart σ ρ a) (splitFamily σ (Φ.fst ∘ x₁) (Φ.snd ∘ x₂))
        (splitFamily ρ (Ψ.fst ∘ y₁) (Ψ.snd ∘ y₂)) =
      partitionWeight (n := n) a.1 x₁ y₁ * partitionWeight (n := n) a.2 x₂ y₂ := by
  rw [configurationWeight, ← σ.prod_comp, ← ρ.prod_comp, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [splitChart, splitFamily_inl, splitFamily_inr, comp_apply, partitionWeight]
  rw [Finset.prod_congr rfl fun j _ => weight_inl Φ (h₁.1 j) (a.1.1 j),
    Finset.prod_congr rfl fun j _ => weight_inr Φ (h₂.1 j) (a.2.1 j),
    Finset.prod_congr rfl fun j _ => weight_inl Ψ (h₁.2 j) (a.1.2 j),
    Finset.prod_congr rfl fun j _ => weight_inr Ψ (h₂.2 j) (a.2.2 j)]
  ring

omit [T2Space A₁] [CompactSpace A₁] [T2Space A₂] [CompactSpace A₂] [T2Space M] [CompactSpace M]
  [T2Space B₁] [CompactSpace B₁] [T2Space B₂] [CompactSpace B₂] [T2Space N] [CompactSpace N] in
/-- The differential in mixed coordinates is that of the parts. -/
theorem mixedTangent_split (q : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) :
    mixedTangent Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 (splitVector n σ ρ z)
        (splitVector n σ ρ q) =
      splitVector n σ ρ
        (pointsTangent Φ.fst Ψ.fst (configurationBulkPoint a.1.1 z.1)
            (configurationBoundaryPoint a.1.2 z.1) (chartTangent a.1.1 a.1.2 z.1 q.1),
          pointsTangent Φ.snd Ψ.snd (configurationBulkPoint a.2.1 z.2)
            (configurationBoundaryPoint a.2.2 z.2) (chartTangent a.2.1 a.2.2 z.2 q.2)) := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · obtain ⟨j | j, rfl⟩ := σ.surjective v <;>
      simp [mixedTangent, splitChart, splitVector_apply, splitFamily, tangent, pointsTangent,
        chartTangent, configurationBulkPoint] <;> rfl
  · obtain ⟨j | j, rfl⟩ := ρ.surjective v <;>
      simp [mixedTangent, splitChart, splitVector_apply, splitFamily, tangent, pointsTangent,
        chartTangent, configurationBoundaryPoint] <;> rfl

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- **The coefficient in mixed coordinates**: the weights and signs of the parts times the value of
the form on the frames of the parts. -/
theorem mixedCoefficient_joined (hF : IsTopForm F) {h : ℂ}
    (hz : splitVector n σ ρ z ∈ mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2)
    (hfac : F
      (splitFamily σ (Φ.fst ∘ configurationBulkPoint a.1.1 z.1)
        (Φ.snd ∘ configurationBulkPoint a.2.1 z.2))
      (splitFamily ρ (Ψ.fst ∘ configurationBoundaryPoint a.1.2 z.1)
        (Ψ.snd ∘ configurationBoundaryPoint a.2.2 z.2))
      (splitVector n σ ρ ∘ pairedFrame n σ ρ
        (pointsTangent Φ.fst Ψ.fst (configurationBulkPoint a.1.1 z.1)
            (configurationBoundaryPoint a.1.2 z.1) ∘
          configurationFrame a.1.1 (configurationBulkPoint a.1.1 z.1) a.1.2
            (configurationBoundaryPoint a.1.2 z.1))
        (pointsTangent Φ.snd Ψ.snd (configurationBulkPoint a.2.1 z.2)
            (configurationBoundaryPoint a.2.2 z.2) ∘
          configurationFrame a.2.1 (configurationBulkPoint a.2.1 z.2) a.2.2
            (configurationBoundaryPoint a.2.2 z.2))) = h) :
    mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
        (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (splitVector n σ ρ z) =
      (splitSign n σ ρ : ℂ) *
        (((partitionWeight (n := n) a.1 (configurationBulkPoint a.1.1 z.1)
              (configurationBoundaryPoint a.1.2 z.1) *
            configurationSign oA₁ oB₁ a.1.1 (configurationBulkPoint a.1.1 z.1) a.1.2
              (configurationBoundaryPoint a.1.2 z.1)) *
          (partitionWeight (n := n) a.2 (configurationBulkPoint a.2.1 z.2)
              (configurationBoundaryPoint a.2.2 z.2) *
            configurationSign oA₂ oB₂ a.2.1 (configurationBulkPoint a.2.1 z.2) a.2.2
              (configurationBoundaryPoint a.2.2 z.2)) : ℝ) * h) := by
  have hz' : z ∈ splitVector n σ ρ ⁻¹'
      mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 := hz
  rw [preimage_mixedTarget] at hz'
  obtain ⟨⟨ht₁, hd₁⟩, ⟨ht₂, hd₂⟩⟩ := hz'
  obtain ⟨hb, hd⟩ := points_split (Φ := Φ) (Ψ := Ψ) (σ := σ) (ρ := ρ) (a := a) (z := z)
  set x₁ := configurationBulkPoint a.1.1 z.1
  set y₁ := configurationBoundaryPoint a.1.2 z.1
  set x₂ := configurationBulkPoint a.2.1 z.2
  set y₂ := configurationBoundaryPoint a.2.2 z.2
  have hsign : (∏ v, sign (o₁ := oA₁) (o₂ := oA₂) ((splitChart σ ρ a).1 v)
        ((splitVector n σ ρ z).1 v)) *
      ∏ v, sign (o₁ := oB₁) (o₂ := oB₂) ((splitChart σ ρ a).2 v) ((splitVector n σ ρ z).2 v) =
      configurationSign oA₁ oB₁ a.1.1 x₁ a.1.2 y₁ * configurationSign oA₂ oB₂ a.2.1 x₂ a.2.2 y₂ := by
    rw [← σ.prod_comp, ← ρ.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [splitChart, splitVector_apply, splitFamily_inl, splitFamily_inr, comp_apply]
    unfold configurationSign
    rw [mul_mul_mul_comm]
    rfl
  have hframe : ∀ (c : Fin K₁ → A₁) (e : Fin m₁ → B₁) (u : ConfigurationVector n K₁ m₁),
      configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) =
        ⇑(chartTangent c e u) ∘ ⇑(configurationBasis n K₁ m₁) := fun c e u => funext fun i =>
    (configurationFrame_eq_chartTangent c e u i).trans
      (congrArg (chartTangent c e u) (configurationBasis_apply i).symm)
  have hframe' : ∀ (c : Fin K₂ → A₂) (e : Fin m₂ → B₂) (u : ConfigurationVector n K₂ m₂),
      configurationFrame c (configurationBulkPoint c u) e (configurationBoundaryPoint e u) =
        ⇑(chartTangent c e u) ∘ ⇑(configurationBasis n K₂ m₂) := fun c e u => funext fun i =>
    (configurationFrame_eq_chartTangent c e u i).trans
      (congrArg (chartTangent c e u) (configurationBasis_apply i).symm)
  have hval : F (splitFamily σ (Φ.fst ∘ x₁) (Φ.snd ∘ x₂)) (splitFamily ρ (Ψ.fst ∘ y₁) (Ψ.snd ∘ y₂))
      (⇑(mixedTangent Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 (splitVector n σ ρ z)) ∘
        ⇑(configurationBasis n K m)) =
      (splitSign n σ ρ : ℂ) * h := by
    obtain ⟨Ω, hΩ⟩ := hF (splitFamily σ (Φ.fst ∘ x₁) (Φ.snd ∘ x₂))
      (splitFamily ρ (Ψ.fst ∘ y₁) (Ψ.snd ∘ y₂))
    have halt := alternatingMap_configurationBasis_eq σ ρ (Ω.compLinearMap
      (mixedTangent Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 (splitVector n σ ρ z)).toLinearMap)
    simp only [AlternatingMap.compLinearMap_apply] at halt
    rw [hΩ, ← hfac, hΩ, hframe, hframe']
    refine halt.trans ((Complex.real_smul).trans (congrArg (_ * Ω ·) (funext fun i => ?_)))
    simp only [comp_apply, ContinuousLinearMap.coe_coe, mixedTangent_split]
    obtain ⟨j, rfl⟩ := (finCongr (splitVector_dimension n σ ρ)).symm.surjective i
    refine congrArg (splitVector n σ ρ) ?_
    induction j using Fin.addCases <;> simp [pairedFrame, x₁, y₁, x₂, y₂]
  have hw := configurationWeight_split (σ := σ) (ρ := ρ) (a := a) hd₁ hd₂
  simp only [mixedCoefficient]
  rw [hb, hd, hval, hsign, hw]
  push_cast
  ring

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- **The coefficient in mixed coordinates is the product of the integrands of the parts.** -/
theorem mixedCoefficient_split (hF : IsTopForm F) (hfac : FactorsOverPieces Φ Ψ σ ρ F F₁ F₂)
    (hz : splitVector n σ ρ z ∈ mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2) :
    mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
        (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (splitVector n σ ρ z) =
      (splitSign n σ ρ : ℂ) * (configurationIntegrand oA₁ oB₁ F₁ a.1.1 a.1.2 z.1 *
        configurationIntegrand oA₂ oB₂ F₂ a.2.1 a.2.2 z.2) := by
  have hz' : z ∈ splitVector n σ ρ ⁻¹'
      mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2 := hz
  rw [preimage_mixedTarget] at hz'
  obtain ⟨⟨ht₁, hd₁⟩, ⟨ht₂, hd₂⟩⟩ := hz'
  rw [mixedCoefficient_joined (oA₁ := oA₁) (oB₁ := oB₁) (oA₂ := oA₂) (oB₂ := oB₂) hF hz
    (hfac _ _ _ _ hd₁ hd₂ ht₁.2.2.1 ht₁.2.2.2 ht₂.2.2.1 ht₂.2.2.2 _ _),
    configurationIntegrand_eq_chartCoefficient, configurationIntegrand_eq_chartCoefficient]
  simp only [chartCoefficient]
  push_cast
  ring

omit [CompactSpace M] [CompactSpace N] in
/-- The coefficient over one mixed product of charts. -/
theorem setIntegral_mixedCoefficient_split (hF : IsTopForm F)
    (hfac : FactorsOverPieces Φ Ψ σ ρ F F₁ F₂)
    (h₁ : ∀ x y w, F₁ x y w ≠ 0 → (∀ j, x j ∈ Φ.domFst) ∧ ∀ j, y j ∈ Ψ.domFst)
    (h₂ : ∀ x y w, F₂ x y w ≠ 0 → (∀ j, x j ∈ Φ.domSnd) ∧ ∀ j, y j ∈ Ψ.domSnd) :
    (IntegrableOn (configurationIntegrand oA₁ oB₁ F₁ a.1.1 a.1.2)
          (configurationTarget a.1.1 a.1.2) →
      IntegrableOn (configurationIntegrand oA₂ oB₂ F₂ a.2.1 a.2.2)
          (configurationTarget a.2.1 a.2.2) →
      IntegrableOn (mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
          fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2)) ∧
    ∫ u in mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2,
        mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
          (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w) u =
      (splitSign n σ ρ : ℂ) *
        ((∫ u in configurationTarget a.1.1 a.1.2,
            configurationIntegrand oA₁ oB₁ F₁ a.1.1 a.1.2 u) *
          ∫ u in configurationTarget a.2.1 a.2.2,
            configurationIntegrand oA₂ oB₂ F₂ a.2.1 a.2.2 u) := by
  have hσ : ∀ p q : ℕ, SigmaFinite (volume : Measure (ConfigurationVector n p q)) := fun p q =>
    have := isAddHaarMeasure_volume_configurationVector (n := n) (k := p) (m := q)
    inferInstance
  have := hσ K₁ m₁
  have := hσ K₂ m₂
  set T := mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
  set S₁ := {u : ConfigurationVector n K₁ m₁ | u ∈ configurationTarget a.1.1 a.1.2 ∧
    (∀ j, configurationBulkPoint a.1.1 u j ∈ Φ.domFst) ∧
      ∀ j, configurationBoundaryPoint a.1.2 u j ∈ Ψ.domFst}
  set S₂ := {u : ConfigurationVector n K₂ m₂ | u ∈ configurationTarget a.2.1 a.2.2 ∧
    (∀ j, configurationBulkPoint a.2.1 u j ∈ Φ.domSnd) ∧
      ∀ j, configurationBoundaryPoint a.2.2 u j ∈ Ψ.domSnd}
  have hpre : splitVector n σ ρ ⁻¹' T = S₁ ×ˢ S₂ := preimage_mixedTarget
  have hmp := measurePreserving_splitVector (n := n) σ ρ
  have hme := measurableEmbedding_splitVector (n := n) σ ρ
  have hmeas : MeasurableSet (S₁ ×ˢ S₂) := hpre ▸ hme.measurable measurableSet_mixedTarget
  have heq : EqOn (fun z => mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
      (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (splitVector n σ ρ z))
      (fun z => (splitSign n σ ρ : ℂ) * (configurationIntegrand oA₁ oB₁ F₁ a.1.1 a.1.2 z.1 *
        configurationIntegrand oA₂ oB₂ F₂ a.2.1 a.2.2 z.2)) (S₁ ×ˢ S₂) := fun z hz =>
    mixedCoefficient_split hF hfac (show z ∈ splitVector n σ ρ ⁻¹' T from hpre.symm ▸ hz)
  refine ⟨fun hi₁ hi₂ => ?_, ?_⟩
  · rw [← hmp.integrableOn_comp_preimage hme, hpre]
    refine IntegrableOn.congr_fun ?_ heq.symm hmeas
    refine Integrable.const_mul ?_ _
    rw [← Measure.prod_restrict]
    exact (hi₁.mono_set fun u hu => hu.1).mul_prod (hi₂.mono_set fun u hu => hu.1)
  · rw [← hmp.setIntegral_preimage_emb hme, hpre, setIntegral_congr_fun hmeas heq,
      integral_const_mul, setIntegral_prod_mul]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S₁) measurableSet_target
        (fun u hu => hu.1) fun u hu => ?_,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S₂) measurableSet_target
        (fun u hu => hu.1) fun u hu => ?_]
    · rw [configurationIntegrand_eq_chartCoefficient]
      simp only [chartCoefficient]
      by_contra hne
      exact hu.2 ⟨hu.1, h₂ _ _ _ fun h0 => hne (by rw [h0, mul_zero, mul_zero])⟩
    · rw [configurationIntegrand_eq_chartCoefficient]
      simp only [chartCoefficient]
      by_contra hne
      exact hu.2 ⟨hu.1, h₁ _ _ _ fun h0 => hne (by rw [h0, mul_zero, mul_zero])⟩

omit [TopologicalSpace A₁] [T2Space A₁] [CompactSpace A₁] [TopologicalSpace A₂] [T2Space A₂]
  [CompactSpace A₂] [TopologicalSpace B₁] [T2Space B₁] [CompactSpace B₁] [TopologicalSpace B₂]
  [T2Space B₂] [CompactSpace B₂] in
/-- Two products of charts of the pieces give different mixed products of charts. -/
theorem splitChart_injective :
    Injective (splitChart (A₁ := A₁) (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) σ ρ) := by
  rintro ⟨⟨c₁, e₁⟩, ⟨c₂, e₂⟩⟩ ⟨⟨c₁', e₁'⟩, ⟨c₂', e₂'⟩⟩ h
  simp only [splitChart, Prod.mk.injEq] at h
  refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simpa [splitFamily] using congrFun h.1 (σ (Sum.inl j))
  · simpa [splitFamily] using congrFun h.2 (ρ (Sum.inl j))
  · simpa [splitFamily] using congrFun h.1 (σ (Sum.inr j))
  · simpa [splitFamily] using congrFun h.2 (ρ (Sum.inr j))

omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The charts of the pieces carrying all the weight carry it on the form. -/
theorem sum_configurationWeight (hsupp : IsOverPieces Φ Ψ σ ρ F)
    {S₁ : Finset ((Fin K₁ → A₁) × (Fin m₁ → B₁))} {S₂ : Finset ((Fin K₂ → A₂) × (Fin m₂ → B₂))}
    (hS₁ : ∀ x y, ∑ a ∈ S₁, partitionWeight (n := n) a x y = 1)
    (hS₂ : ∀ x y, ∑ a ∈ S₂, partitionWeight (n := n) a x y = 1)
    {x : Fin K → M} {y : Fin m → N} {w} (hne : F x y w ≠ 0) :
    ∑ a ∈ (S₁ ×ˢ S₂).map ⟨_, splitChart_injective (σ := σ) (ρ := ρ)⟩,
      configurationWeight Φ Ψ a x y = 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsupp x y w hne
  choose p₁ hp₁ hx₁ using h1
  choose p₂ hp₂ hx₂ using h2
  choose q₁ hq₁ hy₁ using h3
  choose q₂ hq₂ hy₂ using h4
  have hx : x = splitFamily σ (Φ.fst ∘ p₁) (Φ.snd ∘ p₂) := funext fun v => by
    obtain ⟨j | j, rfl⟩ := σ.surjective v <;> simp [splitFamily, hx₁, hx₂]
  have hy : y = splitFamily ρ (Ψ.fst ∘ q₁) (Ψ.snd ∘ q₂) := funext fun v => by
    obtain ⟨j | j, rfl⟩ := ρ.surjective v <;> simp [splitFamily, hy₁, hy₂]
  rw [Finset.sum_map, hx, hy]
  simp only [Embedding.coeFn_mk, configurationWeight_split ⟨hp₁, hq₁⟩ ⟨hp₂, hq₂⟩]
  rw [Finset.sum_product]
  refine (Finset.sum_mul_sum S₁ S₂ (fun a => partitionWeight (n := n) a p₁ q₁)
    fun a => partitionWeight (n := n) a p₂ q₂).symm.trans ?_
  rw [hS₁, hS₂, one_mul]

/-- The integral from the integrability of the weighted coefficients. -/
theorem configurationIntegral_pieces_of_mixed (hF : IsTopForm F)
    (hsupp : IsOverPieces Φ Ψ σ ρ F) (hfac : FactorsOverPieces Φ Ψ σ ρ F F₁ F₂)
    (h₁ : ∀ x y w, F₁ x y w ≠ 0 → (∀ j, x j ∈ Φ.domFst) ∧ ∀ j, y j ∈ Ψ.domFst)
    (h₂ : ∀ x y w, F₂ x y w ≠ 0 → (∀ j, x j ∈ Φ.domSnd) ∧ ∀ j, y j ∈ Ψ.domSnd)
    (hi₁ : IsConfigurationIntegrable oA₁ oB₁ F₁) (hi₂ : IsConfigurationIntegrable oA₂ oB₂ F₂)
    (hint : ∀ a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂)),
      IntegrableOn (mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
          fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2)) :
    IsConfigurationIntegrable oM oN F ∧
      configurationIntegral oM oN F = (splitSign n σ ρ : ℂ) *
        (configurationIntegral oA₁ oB₁ F₁ * configurationIntegral oA₂ oB₂ F₂) := by
  classical
  obtain ⟨S₁, hS₁, hS₁1⟩ := exists_finset_partitionWeight n K₁ m₁ A₁ B₁
  obtain ⟨S₂, hS₂, hS₂1⟩ := exists_finset_partitionWeight n K₂ m₂ A₂ B₂
  obtain ⟨hi, hval⟩ := configurationIntegral_eq_sum_mixed (Φ := Φ) (Ψ := Ψ) hF
    (T := (S₁ ×ˢ S₂).map ⟨_, splitChart_injective (σ := σ) (ρ := ρ)⟩)
    (fun x y w hne => sum_configurationWeight hsupp hS₁1 hS₂1 hne) (fun b hb => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hb
      exact hint a)
  refine ⟨hi, hval.trans ?_⟩
  have hfin₁ : configurationIntegral oA₁ oB₁ F₁ = ∑ b ∈ S₁,
      ∫ u in configurationTarget b.1 b.2, configurationIntegrand oA₁ oB₁ F₁ b.1 b.2 u :=
    configurationIntegral_eq_sum hi₁ hS₁
  have hfin₂ : configurationIntegral oA₂ oB₂ F₂ = ∑ b ∈ S₂,
      ∫ u in configurationTarget b.1 b.2, configurationIntegrand oA₂ oB₂ F₂ b.1 b.2 u :=
    configurationIntegral_eq_sum hi₂ hS₂
  rw [hfin₁, hfin₂, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b₂ _ =>
    (setIntegral_mixedCoefficient_split (a := (b₁, b₂)) hF hfac h₁ h₂).2

/-- **A product of integrable forms is integrable.** -/
theorem isConfigurationIntegrable_pieces (hF : IsTopForm F)
    (hsupp : IsOverPieces Φ Ψ σ ρ F) (hfac : FactorsOverPieces Φ Ψ σ ρ F F₁ F₂)
    (h₁ : ∀ x y w, F₁ x y w ≠ 0 → (∀ j, x j ∈ Φ.domFst) ∧ ∀ j, y j ∈ Ψ.domFst)
    (h₂ : ∀ x y w, F₂ x y w ≠ 0 → (∀ j, x j ∈ Φ.domSnd) ∧ ∀ j, y j ∈ Ψ.domSnd)
    (hi₁ : IsConfigurationIntegrable oA₁ oB₁ F₁) (hi₂ : IsConfigurationIntegrable oA₂ oB₂ F₂) :
    IsConfigurationIntegrable oM oN F :=
  (configurationIntegral_pieces_of_mixed hF hsupp hfac h₁ h₂ hi₁ hi₂ fun a =>
    (setIntegral_mixedCoefficient_split (a := a) hF hfac h₁ h₂).1 (hi₁.2 a.1.1 a.1.2)
      (hi₂.2 a.2.1 a.2.2)).1

/-- **The integral of a form which factors over the pieces** is the product of the integrals, up
to the sign of the numbering. -/
theorem configurationIntegral_pieces (hF : IsTopForm F)
    (hsupp : IsOverPieces Φ Ψ σ ρ F) (hfac : FactorsOverPieces Φ Ψ σ ρ F F₁ F₂)
    (h₁ : ∀ x y w, F₁ x y w ≠ 0 → (∀ j, x j ∈ Φ.domFst) ∧ ∀ j, y j ∈ Ψ.domFst)
    (h₂ : ∀ x y w, F₂ x y w ≠ 0 → (∀ j, x j ∈ Φ.domSnd) ∧ ∀ j, y j ∈ Ψ.domSnd)
    (hi₁ : IsConfigurationIntegrable oA₁ oB₁ F₁) (hi₂ : IsConfigurationIntegrable oA₂ oB₂ F₂) :
    configurationIntegral oM oN F = (splitSign n σ ρ : ℂ) *
      (configurationIntegral oA₁ oB₁ F₁ * configurationIntegral oA₂ oB₂ F₂) :=
  have hint : IsConfigurationIntegrable oM oN F :=
    isConfigurationIntegrable_pieces hF hsupp hfac h₁ h₂ hi₁ hi₂
  (configurationIntegral_pieces_of_mixed hF hsupp hfac h₁ h₂ hi₁ hi₂ fun _ =>
    integrableOn_mixedCoefficient_configurationWeight hF hint).2

end PieceMaps

end QuantisationTheory.BVBFV
