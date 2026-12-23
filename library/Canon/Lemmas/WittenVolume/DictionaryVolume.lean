/-
The volume of an orthonormal left invariant frame through exponential coordinates of matrices.
-/
import Canon.Lemmas.WittenVolume.LieDictionary
import Canon.Lemmas.WittenVolume.LieFrameVolume
import Canon.Lemmas.WittenVolume.TupleChart

/-!
# Exponential coordinates of a compact Lie group in its matrix image

For a basis `bs` of the Lie algebra of the image that corresponds to a basis `b` of the Lie
algebra of the group, the exponential coordinates of the image are smooth on the group with
differential `b` at `0`; so the volume of the left invariant frame of `b` is the inverse of the
constant of the Haar probability measure in these coordinates.

## Main results

* `WittenVolume.contMDiff_expCoord`, `WittenVolume.mfderiv_expCoord_zero`: the coordinates.
* `WittenVolume.frameVolume_eq_coordChart_inv_smul`,
  `WittenVolume.exists_coordChart_frameVolume`: the volume.
-/

open Filter Topology MeasureTheory Manifold LieGroup LieGroup.ChartCalculus NormedSpace
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace WittenVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {φ : G →* A} (hφ : Continuous φ) (hinj : Function.Injective φ)
  {𝔤 : Submodule ℝ A} {ν : Type*} [Fintype ν] {bs : Module.Basis ν ℝ 𝔤}
  {ec : (ν → ℝ) → G} (hec : ∀ w, φ (ec w) = exp (ofCoordCLM bs w))

include hφ hinj hec in
/-- The exponential coordinates are smooth. -/
theorem contMDiff_expCoord : ContMDiff 𝓘(ℝ, ν → ℝ) 𝓘(ℝ, E) ∞ ec := fun w => by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  refine contMDiffAt_of_contDiffAt_repComp hφ hinj ?_
  exact ((exp_analytic (𝕂 := ℝ) (ofCoordCLM bs w)).contDiffAt.comp w
    (ofCoordCLM bs).contDiff.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall hec)

include hinj hec in
omit [CompactSpace G] [T2Space G] [FiniteDimensional ℝ A] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The exponential coordinates start at the identity. -/
theorem expCoord_zero : ec 0 = 1 :=
  hinj (by rw [hec, map_zero, exp_zero, map_one])

include hφ hinj hec in
/-- The differential of the exponential coordinates at `0` is the basis. -/
theorem mfderiv_expCoord_zero {b : Module.Basis ν ℝ E}
    (hbs : ∀ w, ofCoordCLM bs w = repDeriv φ (b.equivFun.symm w)) (w : ν → ℝ) :
    mfderiv 𝓘(ℝ, ν → ℝ) 𝓘(ℝ, E) ec 0 w = b.equivFun.symm w := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hs := (contMDiff_expCoord (E := E) hφ hinj hec).contMDiffAt (x := 0)
  have h0 := expCoord_zero hinj hec
  have h1 : HasFDerivAt (fun r => φ (ec r)) (ofCoordCLM bs) 0 := by
    have h := (show HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (ofCoordCLM bs 0) by
      rw [map_zero]; exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt).comp
      (0 : ν → ℝ) (ofCoordCLM bs).hasFDerivAt
    exact (h.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)).congr_of_eventuallyEq
      (Eventually.of_forall hec)
  have h2 := DFunLike.congr_fun ((hasFDerivAt_rep_comp hφ hs).unique h1) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', h0, map_one,
    one_mul, hbs] at h2
  have h3 := repDeriv_injective hφ hinj h2
  rw [← h3, logDeriv_of_eq_one _ h0]
  exact DFunLike.congr_fun
    ((mfderiv_eq_fderiv_chart 𝓘(ℝ, E) (hs.mdifferentiableAt (by simp)) h0)) w

include hφ hinj hec in
/-- **The volume of the frame** of `b` is the inverse of the constant of the Haar probability
measure in the exponential coordinates. -/
theorem frameVolume_eq_coordChart_inv_smul [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {b : Module.Basis ν ℝ E} (hbs : ∀ w, ofCoordCLM bs w = repDeriv φ (b.equivFun.symm w))
    {e : ν → GroupLieAlgebra 𝓘(ℝ, E) G} (hbe : ∀ i, b i = @id E (e i))
    {U₀ : Set (ν → ℝ)} (hU₀ : IsOpen U₀) (h0 : (0 : ν → ℝ) ∈ U₀) (hinjU : Set.InjOn ec U₀)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w))) :
    frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i)) = c⁻¹ • μ := by
  have hb : (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i)) =
      fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (b i : E) :=
    funext fun i => congrArg (mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)) (hbe i).symm
  rw [hb]
  exact frameVolume_mulInvariant_eq_inv_smul b μ hU₀ h0
    (contMDiff_expCoord (E := E) hφ hinj hec).continuous (expCoord_zero hinj hec)
    (contMDiff_expCoord (E := E) hφ hinj hec).contMDiffOn hinjU
    (mfderiv_expCoord_zero hφ hinj hec hbs) (continuous_coordDensity bs) (coordDensity_nonneg bs)
    (coordDensity_zero bs) hc hμ

include hφ hinj in
/-- **Coordinates for the assembly.** Exponential coordinates with a chart of the Haar probability
measure of constant `c`, in which the frame of `b` has volume `c⁻¹`. -/
theorem exists_coordChart_frameVolume [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange φ))
    {b : Module.Basis ν ℝ E} (hbs : ∀ w, ofCoordCLM bs w = repDeriv φ (b.equivFun.symm w))
    {e : ν → GroupLieAlgebra 𝓘(ℝ, E) G} (hbe : ∀ i, b i = @id E (e i)) :
    ∃ ec : (ν → ℝ) → G, (∀ w, φ (ec w) = exp (ofCoordCLM bs w)) ∧
      ContMDiff 𝓘(ℝ, ν → ℝ) 𝓘(ℝ, E) ∞ ec ∧
      ∃ U₀ : Set (ν → ℝ), IsOpen U₀ ∧ (0 : ν → ℝ) ∈ U₀ ∧ IsOpen (ec '' U₀) ∧ Set.InjOn ec U₀ ∧
        ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.restrict (ec '' U₀) =
          c • Measure.map ec ((volume.restrict U₀).withDensity
            fun w => ENNReal.ofReal (coordDensity bs w)) ∧
          frameVolume (fun i => mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (e i)) Set.univ =
            c⁻¹ := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  have hmem : ∀ w, exp (ofCoordCLM bs w) ∈ MonoidHom.mrange φ := fun w =>
    JonesRep.exp_mem_of_mem_lieSet (H := (MonoidHom.mrange φ : Set A))
      ((h𝔤 _).1 (bs.equivFun.symm w).2)
  choose ec hec using hmem
  obtain ⟨U₀, hU₀, h0, himg, hinjU, c, hc0, hc, hμ⟩ := exists_coordChart μ bs hφ hinj h𝔤 hec
  refine ⟨ec, hec, contMDiff_expCoord hφ hinj hec, U₀, hU₀, h0, himg, hinjU, c, hc0, hc, hμ, ?_⟩
  rw [frameVolume_eq_coordChart_inv_smul hφ hinj hec μ hbs hbe hU₀ h0 hinjU hc hμ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

end WittenVolume
