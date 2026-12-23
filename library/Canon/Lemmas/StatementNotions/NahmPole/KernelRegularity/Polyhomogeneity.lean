/-
The weighted norm of a pair of one-forms on blocks.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.Gauge.NahmPole.LocalModel.BlockSystem
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.InteriorSolution
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.Pole
import Canon.Lemmas.StatementNotions.NahmPole.KernelRegularity.ZeroOrder
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Residue
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The weighted norm on blocks

The blocks of an element of `y^λ L²` have finite weighted norm on compact sets up to the boundary,
and a symmetric operator is annihilated by a polynomial with simple real roots.

## Main results

* `KapustinWitten.integrableOn_weight_of_memLp`: the finite norm.
-/

open Set MeasureTheory Filter Topology NahmPole Polynomial
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A symmetric operator is annihilated by a polynomial with simple real roots. -/
theorem exists_nodal_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {A : H →L[ℝ] H} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) :
    ∃ S : Finset ℝ, S.Nonempty ∧ aeval A (Lagrange.nodal S id) = 0 := by
  classical
  have hs : (A : H →ₗ[ℝ] H).IsSymmetric := fun x y => hA x y
  set b := hs.eigenvectorBasis rfl
  set r := hs.eigenvalues rfl
  refine ⟨insert 0 (Finset.univ.image r), Finset.insert_nonempty _ _, ?_⟩
  have he : ∀ i (q : ℝ[X]), aeval A q (b i) = q.eval (r i) • b i := fun i q => by
    have hA' : A (b i) = r i • b i := hs.apply_eigenvectorBasis rfl i
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial k x =>
      have hpow : ∀ k : ℕ, (A ^ k) (b i) = r i ^ k • b i := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hA', smul_smul, ← pow_succ]
      simp [Algebra.algebraMap_eq_smul_one, hpow, smul_smul]
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.toLinearMap_zero,
    LinearMap.zero_apply, he]
  rw [show r i = id (r i) from rfl,
    Lagrange.eval_nodal_at_node (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r
      (Finset.mem_univ i))), zero_smul]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {t : Fin 3 → 𝔸} {F : Fields P} {𝒰 : Atlas P o} {lam : ℝ}
  {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : Fin 𝒰.size} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {u v : Coord → 𝔸}
  (h : IsGaugedCoframe g (𝒰.chart c) G e u v) {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

omit [CompactSpace W] [T2Space W] in
/-- The blocks of an element of `y^λ L²` have finite weighted norm on compact sets up to the
boundary. -/
theorem integrableOn_weight_of_memLp {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : MemLp (fun z => z 3 ^ (-lam) • ψ z) 2 (volume.restrict (𝒰.region c)))
    (hproj : ∀ X, proj (inc X) = X) (h : IsGaugedCoframe g (𝒰.chart c) G e u v)
    {U : Coord → Blocks V} (hU : ContDiffOn ℝ ∞ U (𝒰.region c))
    (hUψ : ∀ᵐ z ∂volume.restrict (𝒰.region c), frameField e u v inc z (U z) = ψ z)
    {K : Set Coord} (hK : IsCompact K) (hKc : K ⊆ 𝒰.coreDomain c) :
    IntegrableOn (fun z => z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2) (K ∩ upperPart) := by
  have hsub : K ∩ upperPart ⊆ 𝒰.region c := fun z hz => ⟨hKc hz.1, hz.2⟩
  obtain ⟨-, hN, -, -⟩ := h.contDiffOn_frame inc proj
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono fun z hz => (hKc hz).1)
  have hms : MeasurableSet (K ∩ upperPart) :=
    hK.measurableSet.inter isOpen_upperPart.measurableSet
  have hm := hψ.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm hm.1).1 hm).const_mul (B ^ 2)) ?_ ?_
  · exact (((continuous_apply (3 : Fin 4)).continuousOn.rpow_const fun z hz =>
      Or.inl hz.2.ne').mul ((hU.continuousOn.mono hsub).norm.pow 2)).aestronglyMeasurable hms
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hUψ, ae_restrict_mem hms] with z hz hzK
  have hy : 0 < z 3 := hzK.2
  have hU' : ‖U z‖ ≤ B * ‖ψ z‖ := by
    rw [← h.frameReading_frameField hproj (hKc hzK.1).1 (U z), hz]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hB z hzK.1) (norm_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hy _), mul_pow,
    show (z 3 ^ (-lam)) ^ 2 = z 3 ^ (-(2 * lam)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring]
  calc z 3 ^ (-(2 * lam)) * ‖U z‖ ^ 2 ≤ z 3 ^ (-(2 * lam)) * (B * ‖ψ z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hU' 2) (by positivity)
    _ = _ := by ring

end KapustinWitten

end
