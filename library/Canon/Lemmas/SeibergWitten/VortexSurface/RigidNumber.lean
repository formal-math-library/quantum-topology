/-
The solutions of the linearised equations along a rigid line.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidKernel

/-!
# The number of solutions along a rigid line

Let a solution for a moving one-form be isolated for some clocks. Then the linearised equations
along it have no obstructions. So the number of their decaying solutions is the spectral flow from
one end to the other. It is at most the number of the clocks. If both numbers are equal, then there
is a decaying solution for all values of the derivatives of the clocks.

## Main result

* `SeibergWitten.VortexSurface.IsRigidWith.exists_solvesPath`: solutions for given values.
-/

open Function Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (boundedFlow diracL isFrameChange_one)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (SolvesPath weightedPaths)
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {m : ℕ}
  {W : Fin m → ℝ → Y → SpinorPair} (hW : ∀ i, IsTestField univ (W i))
include hu hu0 hW

/-- Products with test fields are linear on decaying paths. -/
private theorem exists_products (r : ℝ) :
    ∃ Φ : weightedPaths hT (-r) r →ₗ[ℝ] Fin m → ℝ, ∀ v i, Φ v i =
      ∫ p : ℝ × Y, ⟪W i p.1 p.2, v.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun)) := by
  have := isFiniteMeasure_frameVolume e.isFrame
  have hi (i : Fin m) (v : weightedPaths hT (-r) r) :
      Integrable (fun p : ℝ × Y => ⟪W i p.1 p.2, v.1 p.1 p.2⟫)
        (volume.prod (frameVolume e.toFun)) :=
    ((hW i).1.continuous.inner (((isJetScale_freeOperator hu hu0 hn hT).isSmoothFamily_iff
      (hasSmoothCore_freeOperator hu hu0 hn hT)).2
        (contDiff_embed_of_mem v.2)).continuous).integrable_of_hasCompactSupport
          ((hW i).2.1.mono fun p hp h0 => hp (by simp only [h0, inner_zero_left]))
  exact ⟨.pi fun i =>
    { toFun := fun v => ∫ p : ℝ × Y, ⟪W i p.1 p.2, v.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun))
      map_add' := fun v w => by
        rw [← integral_add (hi i v) (hi i w)]
        exact integral_congr_ae (ae_of_all _ fun p => inner_add_right _ _ _)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun p => inner_smul_right _ _ _) }, fun v i => rfl⟩

variable {z : ℝ → MonopoleFloer.Field Y} (h : IsRigidWith e.isFrame u W z) (hz : IsSmoothFamily z)
  {x y : MonopoleFloer.Field Y} {hx : IsSmoothField x} {hy : IsSmoothField y}
  (hE : IsExponentialPath hT (pairSection e.isFrame hx) (pairSection e.isFrame hy) fun t =>
    pairSection e.isFrame (isSmoothField_slice hz t))
  (hxi : Injective (freeOperator hn - pairTerm hn isSmoothMap_zero (pairSection e.isFrame hx)))
  (hyi : Injective (freeOperator hn - pairTerm hn isSmoothMap_zero (pairSection e.isFrame hy)))
  {X X' : Lp SpinorPair 2 (frameVolume e.toFun) →L[ℝ] Lp SpinorPair 2 (frameVolume e.toFun)}
  (hX : IsZeroPart MonopoleKnot.sliceSymbol X (sliceOperator hn isSmoothMap_zero hx))
  (hX' : IsZeroPart MonopoleKnot.sliceSymbol X' (sliceOperator hn isSmoothMap_zero hy))
include h hE hxi hyi hX hX'

/-- The decaying solutions of the linearised equations are fixed by their products with the given
fields, and their number is the flow. -/
private theorem IsRigidWith.exists_injective :
    ∃ n : ℕ, (n : ℤ) = boundedFlow (SeibergWitten.jetValue e.isFrame SpinorPair)
        (diracL e.isFrame MonopoleKnot.sliceSymbol _ isFrameChange_one) X X' ∧
      ∃ r > 0, ∃ (B : (Fin n → ℝ) →ₗ[ℝ] weightedPaths hT (-r) r)
        (Φ : weightedPaths hT (-r) r →ₗ[ℝ] Fin m → ℝ), Injective (Φ ∘ₗ B) ∧
        (∀ v i, Φ v i =
          ∫ p : ℝ × Y, ⟪W i p.1 p.2, v.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun))) ∧
        ∀ a, SolvesPath (freeOperator hn) (fun t => pairTerm hn isSmoothMap_zero
          (pairSection e.isFrame (isSmoothField_slice hz t))) 0 (B a) := by
  have hq := isTame_zero_of_frame (he := e.isFrame) hu hu0
  have hs {x : MonopoleFloer.Field Y} {hx : IsSmoothField x} (hi : Injective (freeOperator hn -
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame hx))) :
      Surjective (sliceOperator (he := e.isFrame) hn isSmoothMap_zero hx) := fun w => by
    rw [freeOperator_sub_pairTerm] at hi
    obtain ⟨v, hv, -⟩ := (solvableOperator_sliceOperator isSmoothMap_zero hx hq hu hu0
      hn).exists_apply_sub_eq 0 (f := w) fun z hz => by
        rw [hi (a₁ := z) (a₂ := 0) (by simpa using hz), inner_zero_right]
    exact ⟨v, by simpa using hv⟩
  obtain ⟨n, b, ⟨r, hr, hb⟩, hb', D, L, hDc, hDs, hDi, hDT, hL, hnL⟩ :=
    hE.exists_basis (isSmoothTerm_pairTerm hu hu0 hn hq hT)
      (hasSmoothCore_freeOperator hu hu0 hn hT) hxi hyi fun r hr g hg hgs =>
        h.eq_zero_of_solvesPath_neg hu hu0 hz hr hg hgs
  obtain ⟨M, hM⟩ := exists_isGradientOf_gradient (he := e.isFrame) hu hu0 hq
  have hsx := hs hxi
  have hsy := hs hyi
  simp only [freeOperator_sub_pairTerm] at hDT hL
  rw [hX.boundedFlow_completion isCliffordSystem_sliceSymbol hX'
    (isSymmetric_sliceOperator _ _ _ hM) (isSymmetric_sliceOperator _ _ _ hM) hsx hsy hDc hDs hDi
    hDT hL, neg_neg] at hnL
  obtain ⟨Φ, hΦ⟩ := exists_products hu hu0 (hT := hT) hW r
  let B : (Fin n → ℝ) →ₗ[ℝ] weightedPaths hT (-r) r :=
    (Fintype.linearCombination ℝ b).codRestrict _ fun a =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb j).1
  have hB (a : Fin n → ℝ) := solvesPath_sum_smul (fun j => (hb j).2) a
  refine ⟨n, hnL, r, hr, B, Φ, (injective_iff_map_eq_zero _).2 fun a ha => ?_, hΦ, hB⟩
  have h2 := h.eq_zero_of_solvesPath hu hu0 hz (fun i => (hW i).2.1) hr (B a).2 (hB a)
    fun i => (hΦ _ i).symm.trans (congrFun ha i)
  exact (hb' r hr _ (B a).2 (hB a)).unique rfl (h2.trans (by simp))

/-- **The linearised equations have a decaying solution** with given products along a rigid line, if
the flow from one end to the other is the number of the given fields. -/
theorem IsRigidWith.exists_solvesPath
    (h1 : boundedFlow (SeibergWitten.jetValue e.isFrame SpinorPair)
      (diracL e.isFrame MonopoleKnot.sliceSymbol _ isFrameChange_one) X X' = m)
    (c : Fin m → ℝ) :
    ∃ r > 0, ∃ v ∈ weightedPaths hT (-r) r, SolvesPath (freeOperator hn) (fun t =>
      pairTerm hn isSmoothMap_zero (pairSection e.isFrame (isSmoothField_slice hz t))) 0 v ∧
        ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, v p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun)) = c i := by
  obtain ⟨n, hn1, r, hr, B, Φ, hinj, hΦ, hB⟩ :=
    h.exists_injective hu hu0 hW hz hE hxi hyi hX hX'
  obtain rfl : n = m := by exact_mod_cast hn1.trans h1
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hinj c
  exact ⟨r, hr, _, (B a).2, hB a, fun i => (hΦ _ i).symm.trans (congrFun ha i)⟩

end SeibergWitten.VortexSurface
