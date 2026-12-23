/-
The coefficients of the Weitzenböck formula along a smooth family of frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth families of frames

Let `e' t` be frames whose matrix in a fixed frame `e` depends smoothly on the parameter `t` of
a normed space and the point.  Then the structure functions and the spin coefficients depend smoothly on
`(t, x)`.  If also the directions of fields `u t` in the frames do, then so does the connection
on spinors, and the remainder field of the Weitzenböck formula depends continuously on it.  So it is bounded
uniformly for `t` in a compact set.

## Main results

* `SeibergWitten.contMDiff_frameDeriv_family`: derivatives of families of functions.
* `SeibergWitten.contMDiff_structureFunction_family`: the structure functions.
* `SeibergWitten.exists_bound_spinorRemainder_family`: the uniform bound.
* `SeibergWitten.exists_bound_frameVolume_family`: the volumes are uniformly bounded.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e' : W → Fin 3 → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- The derivatives along a frame field of a smooth family of functions form a smooth family. -/
theorem contMDiff_frameDeriv_family (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3)
    {F : W → M → V}
    (hF : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, V) ∞ fun p : W × M => F p.1 p.2) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, V) ∞ fun p : W × M => frameDeriv e i (F p.1) p.2 := by
  set X : Fin 1 → (p : W × M) → TangentSpace (𝓘(ℝ, W).prod I) p :=
    fun _ p => ((0 : W), e i p.2) with hX
  have hXs : ContMDiff (𝓘(ℝ, W).prod I) (𝓘(ℝ, W).prod I).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ, W).prod I) (W × M)) := by
    have h1 : ContMDiff 𝓘(ℝ, W) (𝓘(ℝ, W)).tangent ∞
        fun t : W => (⟨t, 0⟩ : TangentBundle 𝓘(ℝ, W) W) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, W) : W → Type _)
    have h2 := contMDiff_totalSpace_of_isLocalFrameOn he i
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd))
  refine (contMDiff_frameDeriv hXs hF).congr fun p => ?_
  simp only [frameDeriv]
  rw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp))]
  simp only [hX]
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

variable (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A function of the point is a smooth family. -/
theorem contMDiff_family_of_point {F : M → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, V) ∞ fun p : W × M => F p.2 :=
  hF.comp contMDiff_snd

omit [FiniteDimensional ℝ E] in
include he' in
/-- The entries of the inverse matrices of a smooth family of frames depend smoothly on it. -/
theorem contMDiff_inv_frameMatrix_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) (i j : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞ fun p : W × M => (frameMatrix he (e' p.1) p.2)⁻¹ i j := by
  have hdet : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => (frameMatrix he (e' p.1) p.2).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub
      (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add
      (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add (((hA 0 2).mul (hA 1 0)).mul (hA 2 1))
      |>.sub (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))
  have hne : ∀ p : W × M, (frameMatrix he (e' p.1) p.2).det ≠ 0 := fun p =>
    (isUnit_det_frameMatrix he (he' p.1) p.2).ne_zero
  have hinv := hdet.inv₀ hne
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> first
    | exact hinv.mul (((hA _ _).mul (hA _ _)).sub ((hA _ _).mul (hA _ _)))
    | exact hinv.mul ((((hA _ _).mul (hA _ _)).neg).add ((hA _ _).mul (hA _ _)))

omit [FiniteDimensional ℝ E] in
/-- The derivatives along the frames of a family form a smooth family. -/
theorem contMDiff_frameDeriv_family'
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) (i : Fin 3) {F : W → M → V}
    (hF : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, V) ∞ fun p : W × M => F p.1 p.2) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, V) ∞
      fun p : W × M => frameDeriv (e' p.1) i (F p.1) p.2 := by
  refine ContMDiff.congr ?_ fun p => frameDeriv_eq_sum_frameMatrix_smul he (e' p.1) i (F p.1) p.2
  exact ContMDiff.sum fun j _ => (hA i j).smul (contMDiff_frameDeriv_family he j hF)

/-- The structure functions of a smooth family of frames form smooth families. -/
theorem contMDiff_structureFunction_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) (i j k : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => structureFunction (he' p.1) i j k p.2 := by
  have key : ∀ p : W × M, structureFunction (he' p.1) i j k p.2 =
      ∑ n, (∑ a, ∑ l, frameMatrix he (e' p.1) p.2 i a * frameMatrix he (e' p.1) p.2 j l
          * structureFunction he a l n p.2
        + frameDeriv (e' p.1) i (fun y => frameMatrix he (e' p.1) y j n) p.2
        - frameDeriv (e' p.1) j (fun y => frameMatrix he (e' p.1) y i n) p.2)
        * (frameMatrix he (e' p.1) p.2)⁻¹ n k := by
    intro p
    have hu := isUnit_det_frameMatrix he (he' p.1) p.2
    simp only [← sum_structureFunction_mul_frameMatrix he (he' p.1) i j]
    set A := frameMatrix he (e' p.1) p.2
    set c' : Fin 3 → ℝ := fun m => structureFunction (he' p.1) i j m p.2
    show c' k = ((c' ᵥ* A) ᵥ* A⁻¹) k
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  refine ContMDiff.congr ?_ key
  refine ContMDiff.sum fun n _ => ?_
  refine ((ContMDiff.add ?_ ?_).sub ?_).mul (contMDiff_inv_frameMatrix_family he he' hA n k)
  · exact ContMDiff.sum fun a _ => ContMDiff.sum fun l _ => ((hA i a).mul (hA j l)).mul
      (contMDiff_family_of_point (contMDiff_structureFunction he a l n))
  · exact contMDiff_frameDeriv_family' he hA i (F := fun t y => frameMatrix he (e' t) y j n)
      (hA j n)
  · exact contMDiff_frameDeriv_family' he hA j (F := fun t y => frameMatrix he (e' t) y i n)
      (hA i n)

/-- The spin coefficients of a smooth family of frames form smooth families. -/
theorem contMDiff_spinCoeff_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) (i : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => spinCoeff (he' p.1) i p.2 := by
  have hc := contMDiff_structureFunction_family he he' hA
  refine imQCLM.contMDiff.comp (f := fun p : W × M => ![frameLeviCivitaCoeff (he' p.1) i 1 2 p.2,
    frameLeviCivitaCoeff (he' p.1) i 2 0 p.2, frameLeviCivitaCoeff (he' p.1) i 0 1 p.2])
    (contMDiff_pi_space.2 fun j => ?_)
  fin_cases j <;> exact (((hc _ _ _).sub (hc _ _ _)).add (hc _ _ _)).div_const 2

variable [BoundarylessManifold I M]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The connection on spinors of a smooth family of frames forms smooth families. -/
theorem contMDiff_baseConnection_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j)
    {u : W → (x : M) → TangentSpace I x}
    (hn : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : W × M => direction (he' p.1) (u p.1) p.2) (i : Fin 3) :
    ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × M => baseConnection (he' p.1) (u p.1) i p.2 := by
  have hN : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : W × M => imQ (direction (he' p.1) (u p.1) p.2) :=
    imQCLM.contMDiff.comp hn
  exact ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_frameDeriv_family' he hA i
        (F := fun t y => imQ (direction (he' t) (u t) y)) hN) hN)

omit [BoundarylessManifold I M] in
/-- The remainder field of the Weitzenböck formula depends continuously on the parameter and
the point. -/
theorem continuous_spinorRemainder_family
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j)
    {u : W → (x : M) → TangentSpace I x}
    (hn : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : W × M => direction (he' p.1) (u p.1) p.2) (k : Fin 3) :
    Continuous fun p : W × M => spinorRemainder (he' p.1) (u p.1) k p.2 := by
  have hc : ∀ i j m, Continuous fun p : W × M => structureFunction (he' p.1) i j m p.2 :=
    fun i j m => (contMDiff_structureFunction_family he he' hA i j m).continuous
  have hS := fun i => (contMDiff_spinCoeff_family he he' hA i).continuous
  have hdS : ∀ i j, Continuous fun p : W × M =>
      frameDeriv (e' p.1) i (spinCoeff (he' p.1) j) p.2 := fun i j =>
    (contMDiff_frameDeriv_family' he hA i (F := fun t => spinCoeff (he' t) j)
      (contMDiff_spinCoeff_family he he' hA j)).continuous
  have hQ := fun i => (contMDiff_baseConnection_family he he' hA hn i).continuous
  have hdQ : ∀ i j, Continuous fun p : W × M =>
      frameDeriv (e' p.1) i (baseConnection (he' p.1) (u p.1) j) p.2 := fun i j =>
    (contMDiff_frameDeriv_family' he hA i (F := fun t => baseConnection (he' t) (u t) j)
      (contMDiff_baseConnection_family he he' hA hn j)).continuous
  have hnc := hn.continuous
  have hN : Continuous fun p : W × M => imQ (direction (he' p.1) (u p.1) p.2) :=
    continuous_imQ.comp hnc
  have hd : ∀ i, Continuous fun p : W × M =>
      frameDeriv (e' p.1) i (direction (he' p.1) (u p.1)) p.2 := fun i =>
    (contMDiff_frameDeriv_family' he hA i (F := fun t => direction (he' t) (u t))
      hn).continuous
  unfold spinorRemainder squareRemainder baseRemainder rightCurvature leftCurvature curvature
    frameDivergence
  simp only [dotProduct, cross_apply, Fin.sum_univ_three]
  fun_prop

omit [BoundarylessManifold I M] in
/-- The remainder field is bounded uniformly on compact sets of parameters. -/
theorem exists_bound_spinorRemainder_family [CompactSpace M]
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j)
    {u : W → (x : M) → TangentSpace I x}
    (hn : ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : W × M => direction (he' p.1) (u p.1) p.2) {S : Set W} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ∀ k x, ‖spinorRemainder (he' t) (u t) k x‖ ≤ K := by
  have hb : ∀ k, ∃ K : ℝ, ∀ p ∈ S ×ˢ (univ : Set M),
      ‖spinorRemainder (he' p.1) (u p.1) k p.2‖ ≤ K := fun k => by
    have hc : Continuous fun p : W × M => ‖spinorRemainder (he' p.1) (u p.1) k p.2‖ :=
      (continuous_norm (E := (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ])).comp
        (f := fun p : W × M => spinorRemainder (he' p.1) (u p.1) k p.2)
        (continuous_spinorRemainder_family he he' hA hn k :)
    obtain ⟨K, hK⟩ := ((hS.prod isCompact_univ).image hc).bddAbove
    exact ⟨K, fun p hp => hK ⟨p, hp, rfl⟩⟩
  choose K hK using hb
  exact ⟨∑ k, |K k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun t ht k x =>
    (hK k (t, x) ⟨ht, mem_univ x⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (K k)) (Finset.mem_univ k)))⟩

include he' in
/-- The volumes of a smooth family of frames are comparable to that of the fixed frame,
uniformly on compact sets of parameters. -/
theorem exists_bound_frameVolume_family [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M]
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, W).prod I) 𝓘(ℝ) ∞
      fun p : W × M => frameMatrix he (e' p.1) p.2 i j) {S : Set W} (hS : IsCompact S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ S, (∀ x, frameRatio he (e' t) x ≤ C ∧
      (frameRatio he (e' t) x)⁻¹ ≤ C) ∧ (frameVolume (e' t)).real univ ≤
        C * (frameVolume e).real univ := by
  have hdet : Continuous fun p : W × M => |(frameMatrix he (e' p.1) p.2).det| := by
    have := fun i j => (hA i j).continuous
    simp only [Matrix.det_fin_three]
    fun_prop
  have hne : ∀ p : W × M, |(frameMatrix he (e' p.1) p.2).det| ≠ 0 := fun p =>
    abs_ne_zero.2 (isUnit_det_frameMatrix he (he' p.1) p.2).ne_zero
  obtain ⟨C₁, hC₁⟩ := ((hS.prod (isCompact_univ (X := M))).image hdet).bddAbove
  obtain ⟨C₂, hC₂⟩ := ((hS.prod (isCompact_univ (X := M))).image (hdet.inv₀ hne)).bddAbove
  have hr : ∀ t ∈ S, ∀ x, frameRatio he (e' t) x ≤ max 1 (max C₁ C₂) ∧
      (frameRatio he (e' t) x)⁻¹ ≤ max 1 (max C₁ C₂) := fun t ht x => by
    refine ⟨?_, ?_⟩
    · exact (hC₂ ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans
        ((le_max_right C₁ C₂).trans (le_max_right _ _))
    · simp only [frameRatio, inv_inv]
      exact (hC₁ ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans
        ((le_max_left C₁ C₂).trans (le_max_right _ _))
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun t ht => ⟨hr t ht, ?_⟩⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume (he' t)
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have : IsFiniteMeasure (frameVolume (e' t)) := CompactSpace.isFiniteMeasure
  have h1 : (frameVolume (e' t)).real univ = ∫ x, frameRatio he (e' t) x ∂frameVolume e := by
    have h := integral_frameVolume_eq_integral_frameRatio_smul he (he' t) (fun _ : M => (1 : ℝ))
    simpa using h
  rw [h1]
  have hi := (contMDiff_frameRatio he (he' t)).continuous.integrable_of_hasCompactSupport
    (μ := frameVolume e) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi (integrable_const _) fun x => (hr t ht x).1).trans ?_
  simp [mul_comm]

end SeibergWitten
