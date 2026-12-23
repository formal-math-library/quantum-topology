/-
Configuration integrals of forms that live over two pieces but do not factor.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PieceIntegral

/-!
# Iterated integrals over two pieces

A form of top degree which lives over configurations with given points in given pieces has as
integral, up to the sign of the numbering, the sum over pairs of products of charts of the pieces
of the integrals over the coordinates of both parts.  The form need not be a product.

## Main definitions

* `QuantisationTheory.BVBFV.PieceMaps.piecesTarget`: the coordinates of both parts.
* `QuantisationTheory.BVBFV.PieceMaps.piecesValue`: the weighted value on the frames of both parts.

## Main results

* `QuantisationTheory.BVBFV.PieceMaps.configurationIntegral_joinedPieces`: **the iterated integral.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

namespace PieceMaps

variable {n : ℕ}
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
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oB₁ : Manifold.Orientation (𝓡 n) B₁}
  {oB₂ : Manifold.Orientation (𝓡 n) B₂} {oN : Manifold.Orientation (𝓡 n) N}
  {K₁ K₂ K m₁ m₂ m : ℕ}
  (Φ : PieceMaps (𝓡∂ (n + 1)) oA₁ oA₂ oM) (Ψ : PieceMaps (𝓡 n) oB₁ oB₂ oN)

/-- The coordinates of both parts with the points in the sets of the pieces. -/
def piecesTarget (a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂))) :
    Set (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) :=
  {u | u ∈ configurationTarget a.1.1 a.1.2 ∧
      (∀ j, configurationBulkPoint a.1.1 u j ∈ Φ.domFst) ∧
      ∀ j, configurationBoundaryPoint a.1.2 u j ∈ Ψ.domFst} ×ˢ
    {u | u ∈ configurationTarget a.2.1 a.2.2 ∧
      (∀ j, configurationBulkPoint a.2.1 u j ∈ Φ.domSnd) ∧
      ∀ j, configurationBoundaryPoint a.2.2 u j ∈ Ψ.domSnd}

variable (oA₁ oB₁ oA₂ oB₂) in
/-- A value at configurations of both parts and frames, on the frames of the charts, with the
weights and signs of the charts. -/
def piecesValue (H : (Fin K₁ → A₁) → (Fin m₁ → B₁) → (Fin K₂ → A₂) → (Fin m₂ → B₂) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ)
    (a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂)))
    (z : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) : ℂ :=
  let x₁ := configurationBulkPoint a.1.1 z.1
  let y₁ := configurationBoundaryPoint a.1.2 z.1
  let x₂ := configurationBulkPoint a.2.1 z.2
  let y₂ := configurationBoundaryPoint a.2.2 z.2
  (((partitionWeight (n := n) a.1 x₁ y₁ * configurationSign oA₁ oB₁ a.1.1 x₁ a.1.2 y₁) *
      (partitionWeight (n := n) a.2 x₂ y₂ * configurationSign oA₂ oB₂ a.2.1 x₂ a.2.2 y₂) : ℝ) : ℂ) *
    H x₁ y₁ x₂ y₂ (configurationFrame a.1.1 x₁ a.1.2 y₁) (configurationFrame a.2.1 x₂ a.2.2 y₂)

/-- At distinct points of the sets of the pieces the form has the given value. -/
def JoinsOverPieces (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m)
    (F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ)
    (H : (Fin K₁ → A₁) → (Fin m₁ → B₁) → (Fin K₂ → A₂) → (Fin m₂ → B₂) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ) : Prop :=
  ∀ x₁ y₁ x₂ y₂, ((∀ j, x₁ j ∈ Φ.domFst) ∧ ∀ j, y₁ j ∈ Ψ.domFst) →
    ((∀ j, x₂ j ∈ Φ.domSnd) ∧ ∀ j, y₂ j ∈ Ψ.domSnd) →
    Injective x₁ → Injective y₁ → Injective x₂ → Injective y₂ → ∀ w₁ w₂,
      F (splitFamily σ (Φ.fst ∘ x₁) (Φ.snd ∘ x₂)) (splitFamily ρ (Ψ.fst ∘ y₁) (Ψ.snd ∘ y₂))
          (splitVector n σ ρ ∘ pairedFrame n σ ρ (pointsTangent Φ.fst Ψ.fst x₁ y₁ ∘ w₁)
            (pointsTangent Φ.snd Ψ.snd x₂ y₂ ∘ w₂)) =
        H x₁ y₁ x₂ y₂ w₁ w₂

variable {Φ Ψ} {σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K} {ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m}
  {F : (Fin K → M) → (Fin m → N) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}
  {H : (Fin K₁ → A₁) → (Fin m₁ → B₁) → (Fin K₂ → A₂) → (Fin m₂ → B₂) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ}
  {a : ((Fin K₁ → A₁) × (Fin m₁ → B₁)) × ((Fin K₂ → A₂) × (Fin m₂ → B₂))}

omit [CompactSpace M] [CompactSpace N] in
/-- One mixed product of charts gives the integral over the coordinates of both parts. -/
theorem setIntegral_mixedCoefficient_joined (hF : IsTopForm F)
    (hjoin : JoinsOverPieces Φ Ψ σ ρ F H) :
    (IntegrableOn (piecesValue oA₁ oA₂ oB₁ oB₂ H a) (piecesTarget Φ Ψ a) (volume.prod volume) →
      IntegrableOn (mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
          fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2)) ∧
    ∫ u in mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2,
        mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
          (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w) u =
      (splitSign n σ ρ : ℂ) * ∫ z in piecesTarget Φ Ψ a, piecesValue oA₁ oA₂ oB₁ oB₂ H a z ∂(volume.prod volume) := by
  set T := mixedTarget Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
  have hmp := measurePreserving_splitVector (n := n) σ ρ
  have hme := measurableEmbedding_splitVector (n := n) σ ρ
  have hpre : splitVector n σ ρ ⁻¹' T = piecesTarget Φ Ψ a := preimage_mixedTarget
  have hmeas : MeasurableSet (piecesTarget Φ Ψ a) :=
    hpre ▸ hme.measurable measurableSet_mixedTarget
  have heq : EqOn (fun z => mixedCoefficient Φ Ψ (splitChart σ ρ a).1 (splitChart σ ρ a).2
      (fun x y w => (configurationWeight Φ Ψ (splitChart σ ρ a) x y : ℂ) * F x y w)
        (splitVector n σ ρ z))
      (fun z => (splitSign n σ ρ : ℂ) * piecesValue oA₁ oA₂ oB₁ oB₂ H a z)
      (piecesTarget Φ Ψ a) := fun z hz => by
    obtain ⟨⟨ht₁, hd₁⟩, ⟨ht₂, hd₂⟩⟩ := hz
    exact mixedCoefficient_joined hF (show z ∈ splitVector n σ ρ ⁻¹' T from
      hpre.symm ▸ ⟨⟨ht₁, hd₁⟩, ⟨ht₂, hd₂⟩⟩)
      (hjoin _ _ _ _ hd₁ hd₂ ht₁.2.2.1 ht₁.2.2.2 ht₂.2.2.1 ht₂.2.2.2 _ _)
  refine ⟨fun hi => ?_, ?_⟩
  · rw [← hmp.integrableOn_comp_preimage hme, hpre]
    exact IntegrableOn.congr_fun (Integrable.const_mul hi _) heq.symm hmeas
  · rw [← hmp.setIntegral_preimage_emb hme, hpre, setIntegral_congr_fun hmeas heq,
      integral_const_mul]

/-- **The integral of a form over two pieces is the iterated one**, over any charts carrying the
weight of both parts. -/
theorem configurationIntegral_joinedPieces (hF : IsTopForm F) (hsupp : IsOverPieces Φ Ψ σ ρ F)
    (hjoin : JoinsOverPieces Φ Ψ σ ρ F H)
    {S₁ : Finset ((Fin K₁ → A₁) × (Fin m₁ → B₁))} {S₂ : Finset ((Fin K₂ → A₂) × (Fin m₂ → B₂))}
    (hS₁ : ∀ x y, ∑ a ∈ S₁, partitionWeight (n := n) a x y = 1)
    (hS₂ : ∀ x y, ∑ a ∈ S₂, partitionWeight (n := n) a x y = 1)
    (hint : ∀ a ∈ S₁ ×ˢ S₂,
      IntegrableOn (piecesValue oA₁ oA₂ oB₁ oB₂ H a) (piecesTarget Φ Ψ a) (volume.prod volume)) :
    IsConfigurationIntegrable oM oN F ∧
      configurationIntegral oM oN F = (splitSign n σ ρ : ℂ) *
        ∑ a ∈ S₁ ×ˢ S₂, ∫ z in piecesTarget Φ Ψ a, piecesValue oA₁ oA₂ oB₁ oB₂ H a z ∂(volume.prod volume) := by
  classical
  obtain ⟨hi, hval⟩ := configurationIntegral_eq_sum_mixed (Φ := Φ) (Ψ := Ψ) hF
    (T := (S₁ ×ˢ S₂).map ⟨_, splitChart_injective (σ := σ) (ρ := ρ)⟩)
    (fun x y w hne => sum_configurationWeight hsupp hS₁ hS₂ hne) (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      exact (setIntegral_mixedCoefficient_joined hF hjoin).1 (hint a ha))
  refine ⟨hi, hval.trans ?_⟩
  rw [Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (setIntegral_mixedCoefficient_joined hF hjoin).2

end PieceMaps

end QuantisationTheory.BVBFV
