/-
Gårding's inequality and compactness for systems of Dirac type in a frame.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Mathlib.Algebra.Order.Chebyshev

/-!
# Gårding's inequality for systems of Dirac type in a frame

Let `σ i` be skew operators on an inner product space `F` with `σ i σ j + σ j σ i = -2 δ i j`
and `e` a frame of a manifold without boundary.  The square of `∑ i, σ i (e i u)` is
`∑ i, ‖e i u‖²` up to a term which, by parts and by the commutation rule of the fields, has one
derivative only.  So the derivatives of a compactly supported `u` along the frame are bounded in
square mean by `∑ i, σ i (e i u)` and `u`, with a constant which only depends on a bound of the
structure functions on the support.

## Main results

* `Manifold.FrameDiracType.integral_sq_frameDeriv_le_of_bound`: Gårding's inequality, with the
  constant `gardingConstant`.
* `Manifold.FrameDiracType.exists_integral_sq_frameDeriv_le`: the case of a closed manifold.
* `Manifold.FrameDiracType.not_orthonormal_of_bounded`: there is no infinite orthonormal sequence
  of smooth functions with bounded images.
-/

open Set Module MeasureTheory Filter Topology Function
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Manifold.FrameDiracType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [DecidableEq ι] [FiniteDimensional ℝ F] in
/-- The integral of the product with a derivative along the frame, by parts. -/
theorem integral_inner_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) (i : ι) {u v : M → F}
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) (huc : HasCompactSupport u) :
    ∫ x, ⟪frameDeriv e i u x, v x⟫ ∂frameVolume e =
      -∫ x, ⟪u x, frameDeriv e i v x + frameDivergence he i x • v x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
  set B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ with hB
  have hg : ContMDiff I 𝓘(ℝ, ℝ) 1 fun x => B (u x) (v x) :=
    (contMDiff_bilin B hu hv).of_le (by simp)
  have h := integral_frameDeriv_add_frameDivergence_smul he i hg
    (HasCompactSupport.intro huc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hpt : ∀ x, frameDeriv e i (fun x => B (u x) (v x)) x +
      frameDivergence he i x • B (u x) (v x) =
      ⟪frameDeriv e i u x, v x⟫ + ⟪u x, frameDeriv e i v x + frameDivergence he i x • v x⟫ :=
    fun x => by
    rw [frameDeriv_fun_bilin e i B (hu.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp)), inner_add_right, real_inner_smul_right]
    simp only [hB, smul_eq_mul]
    rw [innerSL_apply_apply ℝ, innerSL_apply_apply ℝ, innerSL_apply_apply ℝ]
    ring
  simp_rw [hpt] at h
  have c1 : Continuous fun x => ⟪frameDeriv e i u x, v x⟫ :=
    (contMDiff_frameDeriv hei hu).continuous.inner hv.continuous
  have c2 : Continuous fun x => ⟪u x, frameDeriv e i v x + frameDivergence he i x • v x⟫ :=
    hu.continuous.inner ((contMDiff_frameDeriv hei hv).continuous.add
      ((continuous_frameDivergence he i).smul hv.continuous))
  rw [integral_add (c1.integrable_of_hasCompactSupport (HasCompactSupport.intro huc fun x hx => by
      simp [frameDeriv_eq_zero_of_notMem_tsupport e i hx]))
    (c2.integrable_of_hasCompactSupport (HasCompactSupport.intro huc fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]))] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The constant of Gårding's inequality for the system `σ` and the bound `N` of the structure
functions; it does not depend on the manifold or the frame. -/
def gardingConstant {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : ι → F →L[ℝ] F) (N : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) *
    ((1 + (Fintype.card ι : ℝ)) * max N 0 *
      ∑ i, ∑ j, ‖(2⁻¹ : ℝ) • ((σ i).comp (σ j) - (σ j).comp (σ i))‖) * 2) ^ 2

omit [FiniteDimensional ℝ F] [DecidableEq ι] in
/-- The constant of Gårding's inequality is not negative. -/
theorem gardingConstant_nonneg (σ : ι → F →L[ℝ] F) (N : ℝ) : 0 ≤ gardingConstant σ N := by
  unfold gardingConstant
  positivity

omit [FiniteDimensional ℝ F] in
/-- **Gårding's inequality.**  The derivatives along the frame of a compactly supported function
are bounded in square mean by its image under a system of Dirac type and the function, with a
constant which only depends on a bound of the structure functions on the support. -/
theorem integral_sq_frameDeriv_le_of_bound (he : IsLocalFrameOn I E ∞ e univ)
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) {N : ℝ}
    {u : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) (huc : HasCompactSupport u)
    (hN : ∀ x ∈ tsupport u, ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ∫ x, ∑ i, ‖frameDeriv e i u x‖ ^ 2 ∂frameVolume e ≤
      2 * ∫ x, ‖∑ i, σ i (frameDeriv e i u x)‖ ^ 2 ∂frameVolume e +
        gardingConstant σ N * ∫ x, ‖u x‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  set ν := frameVolume e
  -- the antisymmetric parts of the products
  set A : ι → ι → F →L[ℝ] F := fun i j =>
    (2⁻¹ : ℝ) • ((σ i).comp (σ j) - (σ j).comp (σ i)) with hA
  have hAneg : ∀ i j, A j i = -A i j := fun i j => by simp only [hA]; rw [← smul_neg, neg_sub]
  -- a bound on the coefficients
  set K : ℝ := (1 + (Fintype.card ι : ℝ)) * max N 0 * ∑ i, ∑ j, ‖A i j‖ with hKdef
  have hK0 : 0 ≤ K := by positivity
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  -- the lower order term is bounded by `a ‖∇u‖ ‖u‖`
  set a : ℝ := n * n * K * 2 with ha
  show _ ≤ _ + n * a ^ 2 * _
  have hu0 : ∀ x ∉ tsupport u, u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hK : ∀ x, u x ≠ 0 → ∀ i j k, |structureFunction he i j k x| * ‖A i j‖ ≤ K ∧
      |frameDivergence he i x| * ‖A i j‖ ≤ K := fun x hx i j k => by
    have hx' : x ∈ tsupport u := subset_tsupport u hx
    have hN' : ∀ i j k, |structureFunction he i j k x| ≤ max N 0 := fun i j k =>
      (hN x hx' i j k).trans (le_max_left _ _)
    have hA' : ‖A i j‖ ≤ ∑ i, ∑ j, ‖A i j‖ :=
      (Finset.single_le_sum (fun j _ => norm_nonneg (A i j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun i _ => by positivity)
          (Finset.mem_univ i))
    have hd : |frameDivergence he i x| ≤ (Fintype.card ι : ℝ) * max N 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hN' j i j).trans_eq ?_)
      simp
    constructor
    · refine mul_le_mul ((hN' i j k).trans (le_mul_of_one_le_left (le_max_right _ _) ?_)) hA'
        (norm_nonneg _) (by positivity)
      simp
    · refine mul_le_mul (hd.trans (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))) hA'
        (norm_nonneg _) (by positivity)
      simp
  set p : ι → M → F := fun i => frameDeriv e i u with hp
  have hps : ∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (p i) := fun i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
  have hp0 : ∀ i, ∀ x ∉ tsupport u, p i x = 0 := fun i x hx =>
    frameDeriv_eq_zero_of_notMem_tsupport e i hx
  have hint : ∀ {f : M → ℝ}, Continuous f → (∀ x ∉ tsupport u, f x = 0) → Integrable f ν :=
    fun hf hf0 => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro huc hf0)
  set X : M → ℝ := fun x => ∑ i, ∑ j, ⟪p i x, A i j (p j x)⟫ with hX
  -- the pointwise identity
  have hid : ∀ x, ∑ i, ‖p i x‖ ^ 2 = ‖∑ i, σ i (p i x)‖ ^ 2 + X x := by
    intro x
    have hij : ∀ i j, ⟪σ i (p i x), σ j (p j x)⟫ =
        (if i = j then ‖p i x‖ ^ 2 else 0) - ⟪p i x, A i j (p j x)⟫ := by
      intro i j
      have h1 : σ i (σ j (p j x)) = (if i = j then (-1 : ℝ) else 0) • p j x + A i j (p j x) := by
        have h2 := hcl i j (p j x)
        simp only [hA, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]
        rw [eq_sub_of_add_eq' h2]
        split_ifs <;> module
      rw [hskew, h1, inner_add_right, real_inner_smul_right]
      split_ifs with h
      · subst h; rw [real_inner_self_eq_norm_sq]; ring
      · ring
    rw [← real_inner_self_eq_norm_sq (∑ i, σ i (p i x)), sum_inner]
    simp_rw [inner_sum, hij]
    simp [hX, Finset.sum_sub_distrib]
  -- the term with one derivative
  set Y : M → ℝ := fun x => ∑ i, ∑ j,
    ((2⁻¹ : ℝ) * ∑ k, structureFunction he i j k x * ⟪u x, A i j (p k x)⟫ +
      frameDivergence he i x * ⟪u x, A i j (p j x)⟫) with hY
  have hXY : ∫ x, X x ∂ν = -∫ x, Y x ∂ν := by
    have hAc : ∀ i j, ContMDiff I 𝓘(ℝ, F) ∞ fun x => A i j (p j x) := fun i j =>
      (A i j).contMDiff.comp (hps j)
    set W : ι → ι → M → ℝ := fun i j x => ⟪u x, A i j (frameDeriv e i (p j) x)⟫ with hW
    set V : ι → ι → M → ℝ := fun i j x => frameDivergence he i x * ⟪u x, A i j (p j x)⟫ with hV
    have hWc : ∀ i j, Continuous (W i j) := fun i j => hu.continuous.inner
      ((A i j).continuous.comp
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hps j)).continuous)
    have hVc : ∀ i j, Continuous (V i j) := fun i j =>
      (continuous_frameDivergence he i).mul (hu.continuous.inner (hAc i j).continuous)
    have hterm : ∀ i j, ∫ x, ⟪p i x, A i j (p j x)⟫ ∂ν =
        -∫ x, (W i j x + V i j x) ∂ν := fun i j => by
      rw [integral_inner_frameDeriv he i hu (hAc i j) huc]
      refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
      show ⟪u x, frameDeriv e i (fun y => A i j (p j y)) x +
        frameDivergence he i x • A i j (p j x)⟫ = W i j x + V i j x
      rw [frameDeriv_clm_apply e i (A i j) ((hps j).mdifferentiableAt (by simp)),
        inner_add_right, real_inner_smul_right]
    have h1 : ∫ x, X x ∂ν = -∫ x, ∑ i, ∑ j, (W i j x + V i j x) ∂ν := by
      simp only [hX]
      rw [integral_finsetSum _ fun i _ => hint (continuous_finsetSum _ fun j _ =>
          (hps i).continuous.inner (hAc i j).continuous) fun x hx => by simp [hp0 i x hx],
        integral_finsetSum _ fun i _ => hint (continuous_finsetSum _ fun j _ =>
          (hWc i j).fun_add (hVc i j)) fun x hx => by simp [hW, hV, hu0 x hx],
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint ((hps i).continuous.inner (hAc i j).continuous)
          fun x hx => by simp [hp0 i x hx],
        integral_finsetSum _ fun j _ => hint ((hWc i j).fun_add (hVc i j))
          fun x hx => by simp [hW, hV, hu0 x hx],
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm i j
    rw [h1]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_))
    show ∑ i, ∑ j, (W i j x + V i j x) = Y x
    have hanti : ∑ i, ∑ j, W i j x =
        ∑ i, ∑ j, (2⁻¹ : ℝ) * ∑ k, structureFunction he i j k x * ⟪u x, A i j (p k x)⟫ := by
      have hsw : ∑ i, ∑ j, W i j x = ∑ i, ∑ j, W j i x := Finset.sum_comm
      have h2 : ∀ i j, W i j x + W j i x =
          ∑ k, structureFunction he i j k x * ⟪u x, A i j (p k x)⟫ := fun i j => by
        simp only [hW]
        rw [hAneg i j, _root_.neg_apply, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_right,
          ← map_sub, frameDeriv_frameDeriv_sub he i j hu x, map_sum, inner_sum]
        simp only [map_smul, real_inner_smul_right]
        rfl
      simp_rw [← Finset.mul_sum, ← h2, Finset.sum_add_distrib, ← hsw]
      ring
    simp only [hY, hV, Finset.sum_add_distrib, hanti]
  have hYc : Continuous Y := by
    simp only [hY]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    refine (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (contMDiff_structureFunction he i j k).continuous.mul
        (hu.continuous.inner ((A i j).continuous.comp (hps k).continuous)))).add
      ((continuous_frameDivergence he i).mul
        (hu.continuous.inner ((A i j).continuous.comp (hps j).continuous)))
  set G : M → ℝ := fun x => ∑ i, ‖p i x‖ ^ 2 with hG
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => (hps i).continuous.norm.pow 2
  have hDc : Continuous fun x => ‖∑ i, σ i (p i x)‖ ^ 2 :=
    (continuous_finsetSum _ fun i _ => (σ i).continuous.comp (hps i).continuous).norm.pow 2
  have hYle : ∀ x, |Y x| ≤ 2⁻¹ * G x + 2⁻¹ * (n * a ^ 2) * ‖u x‖ ^ 2 := by
    intro x
    set S : ℝ := ∑ k, ‖p k x‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
    have hb : ∀ i j k (c : ℝ), |c| * ‖A i j‖ ≤ K →
        |c * ⟪u x, A i j (p k x)⟫| ≤ K * ‖u x‖ * ‖p k x‖ := fun i j k c hc => by
      rw [abs_mul]
      calc |c| * |⟪u x, A i j (p k x)⟫| ≤ |c| * (‖u x‖ * (‖A i j‖ * ‖p k x‖)) := by
            gcongr
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((A i j).le_opNorm _) (norm_nonneg _))
        _ = |c| * ‖A i j‖ * ‖u x‖ * ‖p k x‖ := by ring
        _ ≤ K * ‖u x‖ * ‖p k x‖ := by gcongr
    have hY1 : |Y x| ≤ a * ‖u x‖ * S := by
      by_cases hux : u x = 0
      · simp [hY, hux]
      calc |Y x| ≤ ∑ i : ι, ∑ j : ι, (K * ‖u x‖ * S + K * ‖u x‖ * S) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
              refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ?_
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              rw [hS, Finset.mul_sum]
              exact Finset.sum_le_sum fun k _ => hb i j k _ (hK x hux i j k).1
            · refine (hb i j j _ (hK x hux i j j).2).trans ?_
              gcongr
              exact Finset.single_le_sum (fun k _ => norm_nonneg (p k x)) (Finset.mem_univ j)
        _ = a * ‖u x‖ * S := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha, hn]
            ring
    have hS2 : S ^ 2 ≤ n * G x := by
      simpa [hS, hG, hn] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖p k x‖)
    rcases (eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ n)) with hn0 | hn0
    · have : a = 0 := by rw [ha, ← hn0]; ring
      rw [this] at hY1
      have h1 : 0 ≤ G x := Finset.sum_nonneg fun k _ => sq_nonneg _
      have h2 : 0 ≤ 2⁻¹ * (n * a ^ 2) * ‖u x‖ ^ 2 := by positivity
      linarith
    · have h3 := two_mul_le_add_sq (S / Real.sqrt n) (a * ‖u x‖ * Real.sqrt n)
      have h4 : (S / Real.sqrt n) * (a * ‖u x‖ * Real.sqrt n) = a * ‖u x‖ * S := by
        field_simp
      have h5 : (S / Real.sqrt n) ^ 2 ≤ G x := by
        rw [div_pow, Real.sq_sqrt hn0.le, div_le_iff₀ hn0]
        linarith
      have h6 : (a * ‖u x‖ * Real.sqrt n) ^ 2 = n * a ^ 2 * ‖u x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn0.le]; ring
      nlinarith [h3, h4, h5, h6, hY1]
  have hXc : Continuous X := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hps i).continuous.inner ((A i j).continuous.comp (hps j).continuous)
  have h2 : Continuous fun x => 2⁻¹ * (n * a ^ 2) * ‖u x‖ ^ 2 :=
    continuous_const.mul (hu.continuous.norm.pow 2)
  have hX1 : ∫ x, X x ∂ν ≤ 2⁻¹ * ∫ x, G x ∂ν + 2⁻¹ * (n * a ^ 2) * ∫ x, ‖u x‖ ^ 2 ∂ν := by
    have hG0 : ∀ x ∉ tsupport u, G x = 0 := fun x hx => by simp [hG, hp0 _ x hx]
    rw [hXY, ← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint (continuous_const.fun_mul hGc) fun x hx => by simp [hG0 x hx])
        (hint h2 fun x hx => by simp [hu0 x hx])]
    exact integral_mono (hint hYc.neg fun x hx => by simp [hY, hu0 x hx])
      (hint ((continuous_const.fun_mul hGc).fun_add h2)
        fun x hx => by simp [hG0 x hx, hu0 x hx])
      fun x => (neg_le_abs _).trans (hYle x)
  have hmain : ∫ x, G x ∂ν = ∫ x, ‖∑ i, σ i (p i x)‖ ^ 2 ∂ν + ∫ x, X x ∂ν := by
    rw [← integral_add (hint hDc fun x hx => by simp [hp0 _ x hx])
      (hint hXc fun x hx => by simp [hX, hp0 _ x hx])]
    exact integral_congr_ae (ae_of_all _ hid)
  show ∫ x, G x ∂ν ≤ 2 * ∫ x, ‖∑ i, σ i (p i x)‖ ^ 2 ∂ν + _
  linarith

omit [FiniteDimensional ℝ F] in
/-- Gårding's inequality with some constant. -/
theorem exists_integral_sq_frameDeriv_le_of_bound (he : IsLocalFrameOn I E ∞ e univ)
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u → HasCompactSupport u →
      (∀ x ∈ tsupport u, ∀ i j k, |structureFunction he i j k x| ≤ N) →
      ∫ x, ∑ i, ‖frameDeriv e i u x‖ ^ 2 ∂frameVolume e ≤
        2 * ∫ x, ‖∑ i, σ i (frameDeriv e i u x)‖ ^ 2 ∂frameVolume e +
          C * ∫ x, ‖u x‖ ^ 2 ∂frameVolume e :=
  ⟨gardingConstant σ N, gardingConstant_nonneg σ N,
    fun _ hu huc hN => integral_sq_frameDeriv_le_of_bound he hskew hcl hu huc hN⟩

omit [SigmaCompactSpace M] [FiniteDimensional ℝ F] in
/-- **Gårding's inequality on a closed manifold.** -/
theorem exists_integral_sq_frameDeriv_le [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      ∫ x, ∑ i, ‖frameDeriv e i u x‖ ^ 2 ∂frameVolume e ≤
        2 * ∫ x, ‖∑ i, σ i (frameDeriv e i u x)‖ ^ 2 ∂frameVolume e +
          C * ∫ x, ‖u x‖ ^ 2 ∂frameVolume e := by
  have hc : Continuous fun x => ∑ i, ∑ j, ∑ k, |structureFunction he i j k x| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => (contMDiff_structureFunction he i j k).continuous.abs
  obtain ⟨N, hN⟩ := (isCompact_range hc).bddAbove
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_frameDeriv_le_of_bound he hskew hcl N
  refine ⟨C, hC0, fun u hu => hC u hu (HasCompactSupport.of_compactSpace u) fun x _ i j k => ?_⟩
  refine le_trans ?_ (hN ⟨x, rfl⟩)
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun k => |structureFunction he i j k x|)
    (fun k _ => by positivity) (Finset.mem_univ k)

omit [SigmaCompactSpace M] in
/-- A sequence of smooth functions, bounded in square mean together with the images under a
system of Dirac type, is not orthonormal. -/
theorem not_orthonormal_of_bounded [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ) {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {u : ℕ → M → F} (hu : ∀ n, ContMDiff I 𝓘(ℝ, F) ∞ (u n)) (R : ℝ)
    (hR : ∀ n, ∫ x, ‖∑ i, σ i (frameDeriv e i (u n) x)‖ ^ 2 ∂frameVolume e ≤ R) :
    ¬ ∀ m n, ∫ x, ⟪u m x, u n x⟫ ∂frameVolume e = if m = n then 1 else 0 := by
  intro horth
  have := isLocallyFiniteMeasure_frameVolume he
  set ν := frameVolume e
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_frameDeriv_le he hskew hcl
  set g : ℕ → ι → M → F := fun n i => frameDeriv e i (u n)
  have hgs : ∀ n i, ContMDiff I 𝓘(ℝ, F) ∞ (g n i) := fun n i =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hu n)
  have hmem : ∀ {f : M → F}, Continuous f → MemLp f 2 ν := fun hf =>
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm : ∀ {f : M → F}, Continuous f →
      eLpNorm f 2 ν = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν)) := fun hf => by
    rw [(hmem hf).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    congr 1
    simp
  have hself : ∀ n, ∫ x, ‖u n x‖ ^ 2 ∂ν = 1 := fun n => by
    simpa [real_inner_self_eq_norm_sq] using horth n n
  set B : ℝ := max (2 * R + C) 0 with hB
  have hgi : ∀ n i, ∫ x, ‖g n i x‖ ^ 2 ∂ν ≤ B := fun n i => by
    have h1 := hC (u n) (hu n)
    rw [hself n] at h1
    have h2 : ∫ x, ‖g n i x‖ ^ 2 ∂ν ≤ ∫ x, ∑ k, ‖g n k x‖ ^ 2 ∂ν := by
      refine integral_mono ?_ ?_ fun x =>
        Finset.single_le_sum (f := fun k => ‖g n k x‖ ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ i)
      · exact ((hgs n i).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (continuous_finsetSum _ fun k _ =>
          (hgs n k).continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have h3 := hR n
    exact (h2.trans (h1.trans (by linarith))).trans (le_max_left _ _)
  set A : ℝ≥0 := 1 + Fintype.card ι * (Real.sqrt B).toNNReal with hA
  obtain ⟨φ, L, hφ, hL, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm he (f := u) (g := g)
    (fun n => hmem (hu n).continuous) (fun n i => hmem (hgs n i).continuous)
    (fun n i => isWeakFrameDeriv_frameDeriv he i ((hu n).of_le (by simp))) (A := A) fun n => by
      rw [hA, ENNReal.coe_add, ENNReal.coe_one]
      refine add_le_add ?_ ?_
      · rw [hnorm (hu n).continuous, hself n, Real.sqrt_one, ENNReal.ofReal_one]
      · refine (Finset.sum_le_sum (g := fun _ => ((Real.sqrt B).toNNReal : ℝ≥0∞))
          fun i _ => ?_).trans (le_of_eq ?_)
        · rw [hnorm (hgs n i).continuous]
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hgi n i))
        · simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal 2⁻¹ by norm_num)))
  have hlt : eLpNorm (u (φ N) - u (φ (N + 1))) 2 ν < ENNReal.ofReal 1 := by
    calc eLpNorm (u (φ N) - u (φ (N + 1))) 2 ν
        = eLpNorm ((u (φ N) - L) - (u (φ (N + 1)) - L)) 2 ν := by rw [sub_sub_sub_cancel_right]
      _ ≤ eLpNorm (u (φ N) - L) 2 ν + eLpNorm (u (φ (N + 1)) - L) 2 ν :=
          eLpNorm_sub_le ((hmem (hu _).continuous).sub hL).1 ((hmem (hu _).continuous).sub hL).1
            one_le_two
      _ < ENNReal.ofReal 2⁻¹ + ENNReal.ofReal 2⁻¹ :=
          ENNReal.add_lt_add (hN N le_rfl) (hN (N + 1) (by omega))
      _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [hnorm ((hu _).continuous.sub (hu _).continuous),
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
  have hne : φ N ≠ φ (N + 1) := (hφ (by omega)).ne
  have hi : ∀ k l, Integrable (fun x => ⟪u k x, u l x⟫) ν := fun k l =>
    ((hu k).continuous.inner (hu l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ x, ‖(u (φ N) - u (φ (N + 1))) x‖ ^ 2 ∂ν = 2 := by
    have hpt : ∀ x, ‖(u (φ N) - u (φ (N + 1))) x‖ ^ 2 = ⟪u (φ N) x, u (φ N) x⟫ -
        2 * ⟪u (φ N) x, u (φ (N + 1)) x⟫ + ⟪u (φ (N + 1)) x, u (φ (N + 1)) x⟫ := fun x => by
      rw [Pi.sub_apply, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp_rw [hpt]
    rw [integral_add ((hi _ _).sub' ((hi _ _).const_mul 2)) (hi _ _),
      integral_sub (hi _ _) ((hi _ _).const_mul 2), integral_const_mul, horth, horth, horth,
      if_pos rfl, if_pos rfl, if_neg hne]
    norm_num
  rw [h2] at hlt
  have h3 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  linarith

end Manifold.FrameDiracType

end
