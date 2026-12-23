/-
The path of functions in which a 1-handle and a 2-handle are born.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.LinearCut
import Canon.Published5.Cerf.HandleMove

/-!
# The path of functions of a birth

The function `birthFlat` of the proof is turned into `birthHeight` along a path.  On the way all
critical points stay near the centre, and there the functions are those of the birth of a 1-handle
and a 2-handle.

## Main definitions

* `Links5.Cerf.bornHeight`: the functions of the path in coordinates.

## Main results

* `Links5.Cerf.norm_le_one_of_bornHeight`: the critical points.
* `Links5.Cerf.exists_born_path`: the path on a four-manifold.
-/

open Set Filter Function Metric Canon HandleCalculus.Cerf
open Published5.Cerf (birthModel)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- The functions between `birthFlat`, at `σ = 1 / 3`, and `birthHeight`, at `σ = -1 / 3`. The
parameter `σ` is that of `birthModel`, where the two critical points are born as it falls below
`0`. -/
def bornHeight (σ : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  birthFlat q - (1 - 3 * σ) * (birthCutoff q * q 0)

/-- The path begins with `birthFlat`. -/
theorem bornHeight_third (q : EuclideanSpace ℝ (Fin 4)) : bornHeight (1 / 3) q = birthFlat q := by
  simp [bornHeight]

/-- The path ends with `birthHeight`. -/
theorem bornHeight_neg (q : EuclideanSpace ℝ (Fin 4)) :
    bornHeight (-(1 / 3)) q = birthHeight q := by
  simp [bornHeight, birthHeight]
  ring

theorem birthCutoff_eq : birthCutoff = ballCutoff 32 := funext fun q => by
  norm_num [birthCutoff, ballCutoff]

theorem birthCutoff_eq_one {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ ≤ 32) : birthCutoff q = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg q])

theorem birthCutoff_eq_zero {q : EuclideanSpace ℝ (Fin 4)} (hq : 46 ≤ ‖q‖) : birthCutoff q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- In a ball the functions are those of the birth of two handles, on another scale. -/
theorem bornHeight_smul (σ : ℝ) {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ ≤ 10) :
    bornHeight σ ((3 : ℝ) • y) / 9 = birthModel σ y := by
  rw [bornHeight, birthCutoff_eq_one (by rw [norm_smul]; norm_num; linarith)]
  simp only [birthFlat, birthModel, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The functions are smooth. -/
theorem contDiff_bornHeight (σ : ℝ) : ContDiff ℝ ∞ (bornHeight σ) := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) => q i :=
    fun i => contDiff_piLp_apply 2
  have hc : ContDiff ℝ ∞ birthCutoff := birthCutoff_eq ▸ contDiff_ballCutoff 32
  unfold bornHeight birthFlat
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  fun_prop

/-- **All critical points are near the centre.** -/
theorem norm_le_one_of_bornHeight {σ : ℝ} (hσ : σ ∈ Icc (-(1 / 3) : ℝ) (1 / 3))
    {q : EuclideanSpace ℝ (Fin 4)} (hd : fderiv ℝ (bornHeight σ) q = 0) : ‖q‖ ≤ 1 := by
  obtain ⟨c, hc, hcq, hθ⟩ := fderiv_ballCutoff (by norm_num : (0 : ℝ) < 32) q
  have hp : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) q :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  have hθd : HasFDerivAt birthCutoff (fderiv ℝ (ballCutoff 32) q) q := birthCutoff_eq ▸
    ((contDiff_ballCutoff 32).differentiable (by simp) q).hasFDerivAt
  have h1 := ((((hp 0).pow 3).mul_const (1 / 3)).add (hp 0)).add
    ((((hp 1).pow 2).neg.add ((hp 2).pow 2)).add ((hp 3).pow 2))
  set s := 1 - 3 * σ
  have hs0 : 0 ≤ s := by linarith [hσ.2]
  have hs2 : s ≤ 2 := by linarith [hσ.1]
  have h2 := h1.sub ((hθd.mul (hp 0)).const_mul s)
  have h3 := h2.congr_of_eventuallyEq (f₁ := bornHeight σ) (.of_forall fun y => by
    simp [bornHeight, birthFlat, s]
    ring)
  rw [h3.fderiv] at hd
  have h4 := fun i => DFunLike.congr_fun hd (EuclideanSpace.single i 1)
  have e0 := h4 0
  have e1 := h4 1
  have e2 := h4 2
  have e3 := h4 3
  simp [hθ] at e0 e1 e2 e3
  have hb : |c * q 0| ≤ 6 / 32 := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le q 0) hc).trans hcq
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hsc1 : s * (c * q 0) ≤ 12 / 32 := by nlinarith
  have hsc2 : -(12 / 32) ≤ s * (c * q 0) := by nlinarith
  have q1 : q 1 = 0 := by
    have : q 1 * (-2 + s * (c * q 0)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have q2 : q 2 = 0 := by
    have : q 2 * (2 + s * (c * q 0)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have q3 : q 3 = 0 := by
    have : q 3 * (2 + s * (c * q 0)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have q0 : q 0 ^ 2 ≤ 1 := by
    have h5 : birthCutoff q ≤ 1 := Real.smoothTransition.le_one _
    have h6 : 0 ≤ s * c * q 0 ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 hs0]
  rw [← sq_le_one_iff₀ (norm_nonneg q), EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simpa [q1, q2, q3] using q0

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G : M → ℝ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}

/-- **The path of a birth** on a four-manifold, for a function which is `birthFlat` in a chart, up
to the factor `1 / 9`. -/
theorem exists_born_path (hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 128 ⊆ φ.target)
    (hflat : ∀ x ∈ φ.source, G x = birthFlat (φ x) / 9) :
    ∃ (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (f : ℝ → M → ℝ),
      c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 16 ⊆ c.target ∧
      (∀ y, c.symm y = φ.symm ((3 : ℝ) • y)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) ∧ f (1 / 3) = G ∧
      (∀ σ, ∀ x ∉ c.symm '' closedBall 0 16, f σ x = G x) ∧
      (∀ σ, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 10, f σ (c.symm y) = birthModel σ y) ∧
      (∀ σ ∈ Icc (-(1 / 3) : ℝ) (1 / 3), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 16,
        Manifold.IsCriticalPoint (𝓡 4) (f σ) (c.symm y) → ‖y‖ ≤ 10) ∧
      (∀ x ∈ φ.source, f (-(1 / 3)) x = birthHeight (φ x) / 9) ∧
      ∀ x ∉ φ.source, f (-(1 / 3)) x = G x := by
  have h3 : (3⁻¹ : ℝ) ≠ 0 := by norm_num
  set c := φ.transHomeomorph (Homeomorph.smulOfNeZero (3⁻¹ : ℝ) h3)
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := transHomeomorph_mem_maximalAtlas_of_contDiff hφ
    _ (contDiff_const_smul (3⁻¹ : ℝ)) (contDiff_const_smul (3⁻¹ : ℝ)⁻¹)
  have hcs : ∀ y, c.symm y = φ.symm ((3 : ℝ) • y) := fun y => by
    show φ.symm ((3⁻¹ : ℝ)⁻¹ • y) = _
    rw [inv_inv]
  have hy3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 16, (3 : ℝ) • y ∈ φ.target := by
    intro y hy
    refine ht (mem_closedBall_zero_iff.2 ?_)
    have := mem_closedBall_zero_iff.1 hy
    rw [norm_smul]
    norm_num
    linarith
  set X : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ := fun p =>
    -((1 - 3 * p.1) * (birthCutoff p.2 * p.2 0)) / 9
  have hX : ContDiff ℝ ∞ X := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => birthCutoff p.2 :=
      (birthCutoff_eq ▸ contDiff_ballCutoff 32).comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => p.2 0 :=
      (contDiff_piLp_apply 2).comp contDiff_snd
    fun_prop
  have hX0 : ∀ (σ : ℝ) (q), q ∉ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 46 → X (σ, q) = 0 := by
    intro σ q hq
    rw [mem_closedBall_zero_iff, not_le] at hq
    simp [X, birthCutoff_eq_zero hq.le]
  have hKt : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 46 ⊆ φ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans ht
  set f : ℝ → M → ℝ := fun σ x => G x + φ.source.indicator (fun x => X (σ, φ x)) x with hf
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => f p.1 p.2 :=
    (hG.comp contMDiff_snd).add (HandleCalculus.contMDiff_indicator_chart (n := 3) hφ
      hX.contDiffOn (isCompact_closedBall _ _) hKt fun σ q _ hq => hX0 σ q hq)
  have hin : ∀ σ, ∀ x ∈ φ.source, f σ x = bornHeight σ (φ x) / 9 := fun σ x hx => by
    simp only [hf, indicator_of_mem hx, hflat x hx, X, bornHeight]
    ring
  refine ⟨c, f, hc, fun y hy => ?_, hcs, hfs, funext fun x => by simp [hf, X, indicator],
    fun σ x hx => ?_, fun σ y hy => ?_, fun σ hσ y hy hyc => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show (3⁻¹ : ℝ)⁻¹ • y ∈ φ.target
    exact (inv_inv (3 : ℝ)).symm ▸ hy3 y hy
  · simp only [hf, add_eq_left, indicator_apply_eq_zero]
    refine fun hxs => hX0 σ _ fun h => hx ⟨(3⁻¹ : ℝ) • φ x, mem_closedBall_zero_iff.2 ?_, by
      rw [hcs, smul_inv_smul₀ (by norm_num), φ.left_inv hxs]⟩
    have := mem_closedBall_zero_iff.1 h
    rw [norm_smul]
    norm_num
    linarith
  · have hy' := mem_closedBall_zero_iff.1 hy
    have h1 := hy3 y (closedBall_subset_closedBall (by norm_num) hy)
    rw [hcs, hin σ _ (φ.map_target h1), φ.right_inv h1, bornHeight_smul σ hy']
  · have h1 := hy3 y hy
    have h2 := (isCriticalPoint_symm_iff (hfs.comp (contMDiff_const.prodMk contMDiff_id)) hφ
      h1).1 (hcs y ▸ hyc)
    have h4 : f σ ∘ φ.symm =ᶠ[𝓝 ((3 : ℝ) • y)] fun q => bornHeight σ q * 9⁻¹ := by
      filter_upwards [φ.open_target.mem_nhds h1] with z hz
      rw [comp_apply, hin σ _ (φ.map_target hz), φ.right_inv hz, div_eq_mul_inv]
    change fderiv ℝ (f σ ∘ φ.symm) ((3 : ℝ) • y) = 0 at h2
    rw [h4.fderiv_eq, fderiv_mul_const ((contDiff_bornHeight σ).differentiable (by simp) _)] at h2
    have h5 := norm_le_one_of_bornHeight hσ ((smul_eq_zero.1 h2).resolve_left (by norm_num))
    rw [norm_smul] at h5
    norm_num at h5
    linarith
  · rw [hin _ x hx, bornHeight_neg]
  · simp [hf, hx]

end Links5.Cerf
