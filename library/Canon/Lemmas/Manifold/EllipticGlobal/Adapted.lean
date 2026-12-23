/-
Existence of atlases adapted to elliptic operators.
-/
import Canon.Lemmas.Manifold.EllipticGlobal.NormCompare
import Canon.Lemmas.Manifold.EllipticGlobal.PatchFreeze
import Canon.Lemmas.Manifold.EllipticGlobal.SobolevBridge

/-!
# Adapted atlases

An elliptic operator of positive order on a closed manifold and one in the opposite direction,
such as its formal adjoint, have a common atlas of patches in each of which both are nearly
elliptic systems; the norm comparison gives the other bounds, and the atlases measure the Sobolev
spaces.

## Main results

* `EllipticPatch.exists_atlas_isAdapted`: the common adapted atlas.
* `EllipticPatch.Atlas.measuresSobolev`: its sizes are equivalent to the Sobolev norms.
-/

open Bundle Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}

include g in
/-- Elliptic operators of positive order in opposite directions have a common adapted atlas. -/
theorem exists_atlas_isAdapted (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hD' : IsEllipticOperator m D') :
    ∃ A : Atlas n M, A.IsAdapted m D ∧ A.IsAdapted m D' := by
  have key : ∀ p : M, ∃ P : Patch n M, p ∈ P.chart.source ∧
      P.chart.source ⊆ (trivializationAt F V p).baseSet ∩ (trivializationAt F' W p).baseSet ∧
      (∃ Q : EllipticTorus.NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F'), Q.order = m ∧
        P.IsFrozen (trivializationAt F V p) (trivializationAt F' W p) D Q) ∧
      ∃ Q : EllipticTorus.NearlyElliptic (Fin n) (CoordSpace 𝕜 F') (CoordSpace 𝕜 F), Q.order = m ∧
        P.IsFrozen (trivializationAt F' W p) (trivializationAt F V p) D' Q := by
    intro p
    obtain ⟨P, hp, hPO⟩ := exists_patch (n := n) p (Filter.inter_mem
      ((trivializationAt F V p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p))
      ((trivializationAt F' W p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' W p)))
    have hV := hPO.trans inter_subset_left
    have hW := hPO.trans inter_subset_right
    obtain ⟨N, hN, hpN, Q, hQ, hfr⟩ := P.exists_isFrozen hm hD hV hW hp
    obtain ⟨N', hN', hpN', Q', hQ', hfr'⟩ := P.exists_isFrozen hm hD' hW hV hp
    refine ⟨P.restrImage (hN.inter hN'), ?_, ?_,
      ⟨Q, hQ, hfr.restrImage (hN.inter hN') inter_subset_left hV hW hD.1⟩,
      Q', hQ', hfr'.restrImage (hN.inter hN') inter_subset_right hW hV hD'.1⟩
    · rw [P.restrImage_source]
      exact ⟨hp, hpN, hpN'⟩
    · rw [P.restrImage_source]
      exact inter_subset_left.trans hPO
  choose P hp hsub hfr hfr' using key
  obtain ⟨A, hA⟩ := exists_atlas_of_patches P hp
  have fV : A.Fits F V := fun i => hA i ▸ (hsub (A.center i)).trans inter_subset_left
  have fW : A.Fits F' W := fun i => hA i ▸ (hsub (A.center i)).trans inter_subset_right
  exact ⟨A,
    ⟨hD.1, fV, fW, fun i => hA i ▸ hfr (A.center i), Atlas.cutoffBounded g fV,
      Atlas.cutoffBounded g fW, Atlas.operatorBounded g fV fW⟩,
    ⟨hD'.1, fW, fV, fun i => hA i ▸ hfr' (A.center i), Atlas.cutoffBounded g fW,
      Atlas.cutoffBounded g fV, Atlas.operatorBounded g fW fV⟩⟩

section Sobolev

variable {V₀ : M → Type*} [TopologicalSpace (TotalSpace F V₀)] [∀ x, NormedAddCommGroup (V₀ x)]
  [∀ x, InnerProductSpace 𝕜 (V₀ x)] [∀ x, Module ℝ (V₀ x)] [FiberBundle F V₀]
  [VectorBundle 𝕜 F V₀] [VectorBundle ℝ F V₀] [ContMDiffVectorBundle ∞ F V₀ (𝓡 n)]

/-- The sizes of an atlas measure the Sobolev spaces. -/
theorem Atlas.measuresSobolev {A : Atlas n M} (hA : A.Fits F V₀) (k : ℕ) :
    A.MeasuresSobolev 𝕜 F V₀ g k := by
  obtain ⟨N, Q, hQ, C, hC, hle⟩ :=
    Atlas.exists_testOperators_size_le (𝕜 := 𝕜) (F := F) (V := V₀) g hA k
  exact ⟨fun P => Atlas.exists_eLpNorm_apply_le g hA P.2, N, fun a => ⟨Q a, hQ a⟩, C, hC, hle⟩

end Sobolev

end EllipticPatch
