/-
The variation of the logarithm along a family comes from the full face alone.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceSum
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceTime
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSumFlux
import Canon.Lemmas.Manifold3.KKT.Variation

/-!
# The variation along a family comes from the full face

Given the limits of the forms of the pieces in the coordinates of every scale, with the shape of a
face, the sums over the connected graphs of the integrals of two slices of a family differ, against
the classes, by the integrals of the one block of all vertices alone.

## Main definitions

* `Manifold3.KKT.IsFaceLimit`: limit forms of a piece on a face, for all graphs at once.

## Main results

* `Manifold3.KKT.dual_sum_variation_eq_full`
* `Manifold3.KKT.dual_component_log_slice`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Interval Classical

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations configurationDensity IsConfigurationIntegral)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- Limit forms of the pieces on a face: they have its shape and are the limits of the forms of
every graph without loop. -/
structure IsFaceLimit (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (e : E3 → M) (z : Fin m → M) (ε : ℝ) (I : Set ℝ) (f : BlockMap (place e z))
    (γ : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) : Prop where
  /-- The shape. -/
  shape : f.HasFaceShape γ I (pieceBox e z ε)
  /-- The limits. -/
  limit : ∀ D : Diagram (Fin m) Empty, D.HasNoLoop → f.HasScaledLimit D.tailSlots
    (pieceForms Ω e z D) (pairForms D.slotPair γ) I (pieceBox e z ε)

variable [T2Space M] [CompactSpace M]
  {κ : Type*} [Fintype κ] {z : κ → Fin m → M} {ε : κ → ℝ} {ρ : κ → (Fin m → M) → ℝ}
  (hΩ : IsFamily o e r τ B Ω) (hε : ∀ k, IsRadius e r (z k) (ε k))
  (hε2 : ∀ k, ε k ≤ 1 / 2) (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k))
  (hρK : ∀ k, IsPieceSupported e (z k) (ε k) (ρ k))
  [∀ k, Fintype (BlockMap (place e (z k)))]
  {γ : ∀ k, BlockMap (place e (z k)) → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {a b : ℝ}
  (hγ : ∀ k, ∀ f : BlockMap (place e (z k)), f.Nontrivial →
    IsFaceLimit Ω e (z k) (ε k) [[a, b]] f (γ k f))

include hΩ hε hε2 hρs hρK hγ

omit [CompactSpace M] [Fintype κ] [∀ k, Fintype (BlockMap (place e (z k)))] in
/-- The faces of a graph in a piece are integrable, also in the parameter. -/
theorem integrable_pieceFace {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) (k : κ)
    {f : BlockMap (place e (z k))} (hf : f.Nontrivial) :
    (∀ t ∈ [[a, b]], Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (pieceWeight e (z k) (ε k) (ρ k)) (pairForms D.slotPair (γ k f)) t)) ∧
    IntervalIntegrable (f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) · D) volume a b := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hW := (contDiff_pieceWeight he hr (hε k) (hρs k) (hρK k)).continuous
  have hWc := hasCompactSupport_pieceWeight he hr (hε k) (hρK k)
  have hWU := (tsupport_pieceWeight he hr (hε k) (hρK k)).2
  have hdiam := diam_pieceWeight hΩ (hε k) (hε2 k) (hρK k)
  have hcont := fun h hh t x hx hs =>
    (contDiffAt_one_pieceForms hΩ (hε k) hD h hh t x hx hs).continuousAt
  have hbdd := isTreeBounded_pieceWeight hΩ (hε k) hD (hρK k) (isCompact_uIcc (a := a) (b := b))
  have hlim := fun g hg => (hγ k g hg).limit D hD
  exact ⟨fun t ht => integrable_faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (isOpen_pieceBox _ _ _) hW hWc hWU hdiam hcont hbdd hlim hf ht,
    (intervalIntegrable_integral_faceDensity (slotPair_involutive D) (mem_tailSlots_iff D)
      (isOpen_pieceBox _ _ _) hW hWc hWU hdiam hcont hbdd hlim hf (Subset.refl _)).const_mul _⟩

include hρ1

/-- **Against the classes only the full face varies the integrals of the connected graphs.** -/
theorem dual_sum_variation_eq_full {S : Finset (Diagram (Fin m) Empty)}
    (hS : ∀ D, D ∈ S ↔ D.IsLoopFree ∧ D.Connected) (φ : Module.Dual ℝ (Space ℝ Empty))
    {sa sb : Diagram (Fin m) Empty → ℝ}
    (ha : ∀ D ∈ S, IsIntegralOverConfigurations o (D.configurationDensity (slice Ω a)) (sa D))
    (hb : ∀ D ∈ S, IsIntegralOverConfigurations o (D.configurationDensity (slice Ω b)) (sb D)) :
    ∑ D ∈ S, (sb D - sa D) * φ (Space.of ℝ m D) =
      -∑ k, pieceSign o e (z k) * ∫ t in a..b, ∑ D ∈ S,
        (∑ f : BlockMap (place e (z k)) with f.Nontrivial ∧ f.IsFullFace,
          f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) t D) * φ (Space.of ℝ m D) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hvar : ∀ D ∈ S, sb D - sa D = -∑ k, pieceSign o e (z k) * ∫ t in a..b,
      ∑ f : BlockMap (place e (z k)) with f.Nontrivial,
        f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) t D := fun D hD => by
    have h := variation_eq_sum_faces hΩ hε hε2 hρ1 hρs hρK ((hS D).1 hD).1
      (fun k f hf => (hγ k f hf).limit D ((hS D).1 hD).1) (ha D hD) (hb D hD)
    rw [h, Finset.mul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [← mul_assoc, mul_comm _ (pieceSign o e (z k)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
    simp only [Finset.mul_sum]
    rfl
  calc ∑ D ∈ S, (sb D - sa D) * φ (Space.of ℝ m D)
      = -∑ D ∈ S, ∑ k, pieceSign o e (z k) * ∫ t in a..b,
          (∑ f : BlockMap (place e (z k)) with f.Nontrivial,
            f.graphFace (pieceWeight e (z k) (ε k) (ρ k)) (γ k f) t D) * φ (Space.of ℝ m D) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [hvar D hD, neg_mul, Finset.sum_mul]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
        rw [intervalIntegral.integral_mul_const, mul_assoc]
    _ = _ := by
        rw [Finset.sum_comm]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
        rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun D hD => ?_]
        swap
        · refine IntervalIntegrable.mul_const ?_ _
          rw [← Finset.sum_fn]
          exact IntervalIntegrable.sum _ fun f hf => (integrable_pieceFace hΩ hε hε2 hρs hρK hγ
            ((hS D).1 hD).1 k (Finset.mem_filter.1 hf).2).2
        refine congrArg _ (intervalIntegral.integral_congr fun t ht => ?_)
        have h := congrArg φ (BlockMap.sum_integral_faceDensity_eq_full
          (fun f hf => (hγ k f hf).shape) ht (tsupport_pieceWeight he hr (hε k) (hρK k)).2 hS
          fun f hf D hD => (integrable_pieceFace hΩ hε hε2 hρs hρK hγ ((hS D).1 hD).1 k hf).1 t ht)
        simp only [map_sum, map_smul, smul_eq_mul] at h
        exact h

omit hΩ hρ1 hρs hρK hγ hε hε2 [∀ k, Fintype (BlockMap (place e (z k)))] [Fintype κ] in
/-- The term of the logarithm of a configuration series, read on the slice of a family. -/
theorem dual_component_log_slice {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {Z : Space.Completed ℝ} (hZ : Space.IsConfigurationSeries o η Z) {u : ℝ}
    (hu : ∀ x y : M, x ≠ y → slice Ω u (x, y) = η (x, y)) (φ : Module.Dual ℝ (Space ℝ Empty))
    (d : ℕ) : ∃ s : Diagram (Fin (2 * d)) Empty → ℝ,
      (∀ D ∈ Vacuum.connected (2 * d),
        IsIntegralOverConfigurations o (D.configurationDensity (slice Ω u)) (s D)) ∧
      φ (GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z)) =
        (Diagram.namingCount d : ℝ)⁻¹ *
          ∑ D ∈ Vacuum.connected (2 * d), s D * φ (Space.of ℝ (2 * d) D) := by
  refine ⟨Vacuum.integralValue o η (2 * d), fun D hD => ?_, ?_⟩
  · have hD' := (Vacuum.mem_connected.1 hD).1
    exact isIntegralOverConfigurations_congr hD' (fun x y hxy => (hu x y hxy).symm)
      (Vacuum.exists_integral hZ hD').2.2
  · rw [Vacuum.component_log hZ, Vacuum.connectedSum]
    simp only [map_smul, map_sum, smul_eq_mul]

end Manifold3.KKT

end
