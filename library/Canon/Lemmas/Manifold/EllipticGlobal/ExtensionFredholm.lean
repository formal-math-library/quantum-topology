/-
The Fredholm property of the extensions of an elliptic operator.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionRange
import Canon.Lemmas.Manifold.SobolevSection.Fredholm

/-!
# Fredholm extensions of elliptic operators

The kernel of every extension of an elliptic operator consists of smooth sections; with the range
this makes every extension Fredholm, of an index that does not depend on the order.

## Main results

* `EllipticPatch.Atlas.IsAdapted.ker_sobolevExtension`: the kernel.
* `Manifold.IsEllipticOperator.sobolevExtension_properties`: kernel, range, index and the
  Fredholm property.
-/

open Bundle MeasureTheory Set Function Filter Manifold EllipticTorus
open scoped Manifold ContDiff Topology ENNReal
open ContinuousLinearMap (IsFredholm)

noncomputable section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]

namespace EllipticPatch

variable {A : Atlas n M} {m : ℕ}
  {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] in
/-- The kernel of an extension consists of the smooth sections killed by the operator. -/
theorem Atlas.IsAdapted.ker_sobolevExtension (h : A.IsAdapted (m + 1) D) (k : ℕ) :
    LinearMap.ker (sobolevExtension g k h.isDifferentialOperator).toLinearMap =
      (LinearMap.ker D).map (toSobolevSections g (k + (m + 1))) := by
  refine le_antisymm (fun u hu => ?_) ?_
  · obtain ⟨s, hs, hsu⟩ := (Atlas.measuresSobolev g h.fits (k + (m + 1))).exists_cauchy_tendsto u
    have hDs : Tendsto (fun j => A.size k (D (s j))) atTop (𝓝 0) := by
      refine (Atlas.measuresSobolev g h.fits' k).tendsto_toSobolevSections_zero_iff.1 ?_
      have h1 := ((sobolevExtension g k h.isDifferentialOperator).continuous.tendsto u).comp hsu
      rw [show sobolevExtension g k h.isDifferentialOperator u = 0 from hu] at h1
      exact h1.congr fun j => sobolevExtension_toSobolevSections g k h.isDifferentialOperator _
    have h0 : ∀ l : ℤ, A.size l (0 : contMDiffSections (𝓡 n) 𝕜 F' W) = 0 := fun l =>
      nonpos_iff_eq_zero.1 (by simpa using Atlas.size_sum_le h.fits' (∅ : Finset ℕ) l fun _ => 0)
    have hD0 : Tendsto (fun j => A.size 0 (D (s j) - 0)) atTop (𝓝 0) := by
      simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDs (fun _ => bot_le)
        fun j => Atlas.size_mono (Int.natCast_nonneg k) _
    obtain ⟨s₀, hs₀⟩ := Atlas.exists_tendsto_size_zero h.fits fun l => by
      obtain ⟨w, hw, hws⟩ := h.exists_seq_of_tendsto
        (Atlas.exists_size_le_sobNorm_coeffs g h.fits) l
        (fun ε hε => (hs ε hε).imp fun N hN a ha b hb =>
          (Atlas.size_mono (Int.natCast_nonneg _) _).trans (hN a ha b hb))
        (g := fun _ => 0) (fun ε _ => ⟨0, fun a _ b _ => by simp [h0]⟩) hD0
      exact ⟨w, fun ε hε => (hw ε hε).imp fun N hN a ha b hb =>
        (Atlas.size_mono (by push_cast; omega) _).trans (hN a ha b hb), hws⟩
    have hlim : Tendsto (fun j => toSobolevSections g (k + (m + 1)) (s j)) atTop
        (𝓝 (toSobolevSections g (k + (m + 1)) s₀)) := by
      refine (Atlas.measuresSobolev g h.fits (k + (m + 1))).tendsto_toSobolevSections_iff.2 ?_
      refine Atlas.tendsto_size_zero_of_cauchy h.fits (fun ε hε => (hs ε hε).imp fun N hN a ha b hb =>
        ?_) hs₀
      rw [sub_sub_sub_cancel_right]
      exact hN a ha b hb
    have hu₀ := tendsto_nhds_unique hsu hlim
    refine ⟨s₀, toSobolevSections_injective g k ?_, hu₀.symm⟩
    rw [map_zero, ← sobolevExtension_toSobolevSections g k h.isDifferentialOperator, ← hu₀]
    exact hu
  · rintro _ ⟨s, hs, rfl⟩
    show sobolevExtension g k h.isDifferentialOperator (toSobolevSections g _ s) = 0
    rw [sobolevExtension_toSobolevSections, LinearMap.mem_ker.1 hs, map_zero]

end EllipticPatch

namespace Manifold

open EllipticPatch

variable {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}

omit [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)] in
/-- An extension of an elliptic operator of positive order is Fredholm, with the smooth kernel,
the range annihilated by the kernel of a formal adjoint, and an index independent of the order. -/
theorem IsEllipticOperator.sobolevExtension_properties (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D') (k : ℕ) :
    IsFredholm (sobolevExtension g k hD.1) ∧
      LinearMap.ker (sobolevExtension g k hD.1).toLinearMap =
        (LinearMap.ker D).map (toSobolevSections g (k + m)) ∧
      LinearMap.range (sobolevExtension g k hD.1).toLinearMap =
        sobolevAnnihilator g k (LinearMap.ker D') ∧
      (sobolevExtension g k hD.1).toLinearMap.index =
        (Module.finrank 𝕜 (LinearMap.ker D) : ℤ) - Module.finrank 𝕜 (LinearMap.ker D') := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have : ∀ x, FiniteDimensional 𝕜 (V x) := finiteDimensional_fibre (F := F)
  have : ∀ x, FiniteDimensional 𝕜 (W x) := finiteDimensional_fibre (F := F')
  obtain ⟨A, h, h'⟩ := exists_atlas_isAdapted g hm hD (hadj.isEllipticOperator hD)
  have := h.finiteDimensional_ker
  have := h'.finiteDimensional_ker
  obtain ⟨N, Q, hQ⟩ := (Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := V) g h.fits (k + (l + 1))).exists_dominatingFamily
  obtain ⟨N', Q', hQ'⟩ := (Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := W) g h.fits' k).exists_dominatingFamily
  have hker := h.ker_sobolevExtension (g := g) k
  have hrange := h.range_sobolevExtension h' hadj k
  obtain ⟨hF, hI⟩ := isFredholm_sobolevExtension g Q hQ Q' hQ'
    (sobolevExtension g k hD.1) hker hrange
  exact ⟨hF, hker, hrange, hI⟩

end Manifold
