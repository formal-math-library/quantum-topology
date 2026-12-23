/-
Embeddings of `ℝ × ℂ` into itself which stretch the half lines from the axis.
-/
import Canon.Lemmas.Published5.SpecialYGraph.StarMap

/-!
# Stretching the half lines from the axis

A smooth positive function of `ζ` which does not decrease along the half lines from the origin
stretches the plane by an embedding.  For a suitable function the points at distance `r` near `2`
from the origin go to the distance `ρ(e) exp (2r - 4)`, where `e` is their direction.

## Main definitions and results

* `Links5.TwistedStar.rayMap`: the embedding of `ℝ × ℂ`.
* `Links5.TwistedStar.rayFactor`, `Links5.TwistedStar.rayMap_rayFactor`: the function.
-/

noncomputable section

open Set Filter Topology Function
open Clasper Published5.SpecialLeaf
open scoped Manifold ContDiff

namespace Links5.TwistedStar

/-! ### Stretching -/

/-- The plane stretched by the factor `m`, at each height. -/
def rayMap (m : ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, (m p.2 : ℂ) * p.2)

variable {m : ℂ → ℝ}

theorem contDiff_rayMap (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ (rayMap m) :=
  contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp (hm.comp contDiff_snd)).mul contDiff_snd)

/-- The stretched plane is embedded. -/
theorem injective_rayMap (h0 : ∀ ζ, 0 < m ζ)
    (hm : ∀ ζ ≠ 0, MonotoneOn (fun s : ℝ => m ((s : ℂ) * ζ)) (Ioi 0)) : Injective (rayMap m) := by
  have key : ∀ ζ ζ' : ℂ, (m ζ : ℂ) * ζ = (m ζ' : ℂ) * ζ' → ‖ζ‖ ≤ ‖ζ'‖ → ζ = ζ' := by
    intro ζ ζ' h hle
    have h1 : (m ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 ζ).ne'
    have h1' : (m ζ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 ζ').ne'
    rcases eq_or_ne ζ 0 with rfl | hζ
    · rw [mul_zero, eq_comm, mul_eq_zero, or_iff_right h1'] at h
      exact h.symm
    set s : ℝ := m ζ / m ζ' with hs
    have hs0 : 0 < s := div_pos (h0 ζ) (h0 ζ')
    have h2 : ζ' = (s : ℂ) * ζ := by
      rw [hs]
      push_cast
      field_simp
      linear_combination -h
    have h3 : 1 ≤ s := by
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at hle
      exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hζ)
    have h4 := hm ζ hζ (mem_Ioi.2 one_pos) (mem_Ioi.2 hs0) h3
    simp only [Complex.ofReal_one, one_mul, ← h2] at h4
    have h5 : s ≤ 1 := (div_le_one (h0 ζ')).2 h4
    rw [h2, le_antisymm h5 h3, Complex.ofReal_one, one_mul]
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext h1 ?_
  rcases le_total ‖p.2‖ ‖q.2‖ with hle | hle
  exacts [key _ _ h2 hle, (key _ _ h2.symm hle).symm]

/-- The stretching is an immersion. -/
theorem injective_fderiv_rayMap (hs : ContDiff ℝ ∞ m) (h0 : ∀ ζ, 0 < m ζ)
    (hm : ∀ ζ ≠ 0, MonotoneOn (fun s : ℝ => m ((s : ℂ) * ζ)) (Ioi 0)) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (rayMap m) p) := by
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hG : HasFDerivAt m (fderiv ℝ m p.2) p.2 := (hs.differentiable (by simp) p.2).hasFDerivAt
  have hst : HasFDerivAt (rayMap m) _ p :=
    hasFDerivAt_fst.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp p (hG.comp p h2)).mul h2)
  rw [hst.fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, u⟩ hau
  obtain ⟨ha, hu⟩ := Prod.ext_iff.1 hau
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at ha hu
  have hg0 : (m p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 p.2).ne'
  set r : ℝ := -(fderiv ℝ m p.2 u / m p.2) with hr
  have hur : u = r • p.2 := by
    rw [hr, Complex.real_smul]
    push_cast
    field_simp
    linear_combination hu
  suffices hu0 : u = 0 by rw [ha, hu0]; rfl
  rcases eq_or_ne p.2 0 with hp | hp
  · rw [hur, hp, smul_zero]
  -- the derivative along the half line
  have h3 : 0 ≤ fderiv ℝ m p.2 p.2 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * p.2) p.2 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const p.2
    have h3 : HasDerivAt (m ∘ fun s : ℝ => (s : ℂ) * p.2) (fderiv ℝ m p.2 p.2) 1 :=
      HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by rwa [Complex.ofReal_one, one_mul]) h1
    have h4 : 0 ≤ derivWithin (m ∘ fun s : ℝ => (s : ℂ) * p.2) (Ioi 0) 1 :=
      (hm _ hp).derivWithin_nonneg (x := 1)
    rwa [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 one_pos), h3.deriv] at h4
  have h5 : r * (m p.2 + fderiv ℝ m p.2 p.2) = 0 := by
    have h4 : fderiv ℝ m p.2 u = r * fderiv ℝ m p.2 p.2 := by
      rw [← smul_eq_mul, ← map_smul, ← hur]
    rw [mul_add, ← h4, hr]
    field_simp [(h0 p.2).ne']
    ring
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [hur, h6, zero_smul]
  · linarith [h0 p.2]

/-- The stretching preserves orientation. -/
theorem preserves_rayMap (hs : ContDiff ℝ ∞ m) (h0 : ∀ ζ, 0 < m ζ)
    (hm : ∀ ζ ≠ 0, MonotoneOn (fun s : ℝ => m ((s : ℂ) * ζ)) (Ioi 0)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (rayMap m) := by
  intro p
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => ((contDiff_rayMap hs).contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv]
    have h := injective_fderiv_rayMap hs h0 hm x
    exact ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (rayMap m) x).toLinearMap)).1 h⟩
  · set A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (m 0 • ContinuousLinearMap.snd ℝ ℝ ℂ) with hA
    have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) 0 :=
      hasFDerivAt_snd
    have hG : HasFDerivAt m (fderiv ℝ m (0 : ℝ × ℂ).2) (0 : ℝ × ℂ).2 :=
      (hs.differentiable (by simp) _).hasFDerivAt
    have hst : HasFDerivAt (rayMap m) A 0 := by
      refine (hasFDerivAt_fst.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ × ℂ)
        (hG.comp (0 : ℝ × ℂ) h2)).mul h2)).congr_fderiv ?_
      ext x <;> simp [hA]
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hst.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [hA, Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, h0 0]

/-! ### The factor -/

/-- The factor that carries the distance `r` near `2`, in the direction `e`, to
`ρ(e) exp (2r - 4)`. -/
def rayFactor (ρ : ℂ → ℝ) (ζ : ℂ) : ℝ :=
  1 / 20 + cutOff ‖ζ‖ * (ρ (planeDirection ζ) * (Real.exp (2 * ‖ζ‖ - 4) / ‖ζ‖) - 1 / 20)

variable {ρ : ℂ → ℝ}

theorem rayMap_rayFactor (ρ : ℂ → ℝ) (h : ℝ) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    rayMap (rayFactor ρ) (h, (r : ℂ) * e) = (h, ((ρ e * Real.exp (2 * r - 4) : ℝ) : ℂ) * e) := by
  have hr0 : 0 < r := by linarith
  have h1 : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  rw [rayMap, rayFactor]
  simp only [h1, planeDirection_mul he hr0, cutOff_of_ge hr, one_mul]
  refine Prod.ext rfl ?_
  have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  push_cast
  field_simp
  ring

theorem contDiff_rayFactor (hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ ρ e) :
    ContDiff ℝ ∞ (rayFactor ρ) := by
  refine contDiff_iff_contDiffAt.2 fun ζ => contDiffAt_const.add ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : ℂ)‖ < 1 / 2 by simp)] with z hz
    rw [cutOff_of_le (le_of_lt hz), zero_mul]
  · have hn := contDiffAt_norm ℝ (n := ∞) hζ
    exact (Real.smoothTransition.contDiff.contDiffAt.comp ζ
      ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul
        ((((hρ _ (norm_planeDirection hζ)).comp ζ (contDiffAt_planeDirection hζ)).mul
          (((contDiffAt_const.mul hn).sub contDiffAt_const).exp.div hn
            (norm_ne_zero_iff.2 hζ))).sub contDiffAt_const)

/-- The exponential part of the factor grows from the distance `1/2` on. -/
theorem exp_div_mono {r r' : ℝ} (h : 1 / 2 ≤ r) (h' : r ≤ r') :
    Real.exp (2 * r - 4) / r ≤ Real.exp (2 * r' - 4) / r' := by
  have h0 : 0 < r := by linarith
  rw [div_le_div_iff₀ h0 (h0.trans_le h'),
    show 2 * r' - 4 = (2 * r - 4) + 2 * (r' - r) by ring, Real.exp_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (2 * (r' - r))]

theorem rayFactor_aux (hρ : ∀ e : ℂ, ‖e‖ = 1 → 9 / 10 ≤ ρ e) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ}
    (h : 1 / 2 ≤ r) : 1 / 20 ≤ ρ e * (Real.exp (2 * r - 4) / r) := by
  have h1 := exp_div_mono le_rfl h
  have h2 : 1 / 18 ≤ Real.exp (2 * (1 / 2) - 4) / (1 / 2) := by
    have h3 : Real.exp 3 ≤ 27 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le) 3).trans (by norm_num)
    have h4 : 1 / 27 ≤ (Real.exp 3)⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) h3
    rw [show (2 * (1 / 2) - 4 : ℝ) = -3 by norm_num, Real.exp_neg]
    linarith
  nlinarith [hρ e he]

/-- The factor is positive and does not decrease along the half lines. -/
theorem rayFactor_pos (hρ : ∀ e : ℂ, ‖e‖ = 1 → 9 / 10 ≤ ρ e) (ζ : ℂ) : 0 < rayFactor ρ ζ := by
  have h1 := cutOff_mem ‖ζ‖
  rcases le_or_gt ‖ζ‖ (1 / 2) with h | h
  · rw [rayFactor, cutOff_of_le h]
    norm_num
  · have hζ : ζ ≠ 0 := fun h0 => by norm_num [h0] at h
    have := rayFactor_aux hρ (norm_planeDirection hζ) h.le
    rw [rayFactor]
    nlinarith

theorem monotoneOn_rayFactor (hρ : ∀ e : ℂ, ‖e‖ = 1 → 9 / 10 ≤ ρ e) {ζ : ℂ} (hζ : ζ ≠ 0) :
    MonotoneOn (fun s : ℝ => rayFactor ρ ((s : ℂ) * ζ)) (Ioi 0) := by
  intro s (hs : 0 < s) s' (hs' : 0 < s') hss
  have hd : ∀ r : ℝ, 0 < r → planeDirection ((r : ℂ) * ζ) = planeDirection ζ := fun r hr => by
    have h1 := planeDirection_mul (norm_planeDirection hζ) (mul_pos hr (norm_pos_iff.2 hζ))
    rwa [Complex.ofReal_mul, mul_assoc, norm_mul_planeDirection hζ] at h1
  have hn : ∀ r : ℝ, 0 < r → ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := fun r hr => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hle : s * ‖ζ‖ ≤ s' * ‖ζ‖ := mul_le_mul_of_nonneg_right hss (norm_nonneg ζ)
  have hc := monotone_cutOff hle
  have he := norm_planeDirection hζ
  have hρ0 := hρ _ he
  simp only [rayFactor, hd s hs, hd s' hs', hn s hs, hn s' hs']
  have h1 := cutOff_mem (s * ‖ζ‖)
  have h1' := cutOff_mem (s' * ‖ζ‖)
  rcases le_or_gt (s * ‖ζ‖) (1 / 2) with h | h
  · rw [cutOff_of_le h, zero_mul]
    rcases le_or_gt (s' * ‖ζ‖) (1 / 2) with h' | h'
    · rw [cutOff_of_le h', zero_mul]
    · have := rayFactor_aux hρ he h'.le
      nlinarith
  · have h2 := rayFactor_aux hρ he h.le
    have h3 := mul_le_mul_of_nonneg_left (exp_div_mono h.le hle)
      (by linarith : 0 ≤ ρ (planeDirection ζ))
    exact add_le_add_right (mul_le_mul hc (by linarith) (by linarith) h1'.1) _

end Links5.TwistedStar
