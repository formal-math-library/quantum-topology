import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A copy of space about a point of a curve

About a point where a curve of space is regular, and which lies on it once and off a closed set,
there is a positively oriented copy of space that meets the curve and the closed set in the
vertical axis alone.

## Main results

* `Canon.exists_spaceAxisChart`, `Canon.exists_spaceAxisChart_of_plane`
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology Real Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space squeezed into a small cube, coordinate by coordinate. -/
private def squeeze (k : ℝ) (x : E3) : E3 :=
  !₂[k * Real.arctan (x 0), k * Real.arctan (x 1), k * Real.arctan (x 2)]

private lemma squeeze_apply (k : ℝ) (x : E3) (i : Fin 3) :
    squeeze k x i = k * Real.arctan (x i) := by
  fin_cases i <;> simp [squeeze]

private lemma contDiff_squeeze (k : ℝ) : ContDiff ℝ ∞ (squeeze k) := by
  refine contDiff_euclidean.2 fun i => ?_
  simp only [squeeze_apply]
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_euclidean.1 contDiff_id i))

private lemma fderiv_squeeze_apply (k : ℝ) (x v : E3) (i : Fin 3) :
    fderiv ℝ (squeeze k) x v i = k / (1 + x i ^ 2) * v i := by
  have h1 : HasFDerivAt (fun y => squeeze k y i)
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (fderiv ℝ (squeeze k) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      ((contDiff_squeeze k).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y => squeeze k y i)
      (k • ((1 / (1 + x i ^ 2)) • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ))) x := by
    simp only [squeeze_apply]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).arctan.const_mul k
  refine (DFunLike.congr_fun (h1.unique h2) v).trans ?_
  simp [div_eq_mul_inv, mul_assoc]

private lemma norm_squeeze_lt {r : ℝ} (hr : 0 < r) (x : E3) : ‖squeeze (r / 8) x‖ < r := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, EuclideanSpace.real_norm_sq_eq]
  have h : ∀ i, squeeze (r / 8) x i ^ 2 ≤ (r / 8 * (π / 2)) ^ 2 := fun i => by
    rw [squeeze_apply]
    refine sq_le_sq.2 ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < r / 8 by linarith),
      abs_of_pos (show 0 < π / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩) (by linarith)
  have hπ : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  rw [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, mul_pos hr hr, mul_le_mul_of_nonneg_left hπ (mul_pos hr hr).le]

/-- About a regular point of a curve of space that lies on it once and off a closed set there is
a positively oriented copy of space, inside any neighbourhood, that meets the curve and the set
in the vertical axis, run upwards by the curve, and whose horizontal plane is a given surface
through the point, if that crosses the curve positively there. -/
theorem exists_spaceAxisChart_of_plane {c : ℝ → E3} {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b)
    (hc : ContinuousOn c (Icc a b)) (hd : ContDiffOn ℝ ∞ c (Ioo a b))
    (hinj : ∀ t ∈ Icc a b, c t = c t₀ → t = t₀) {C : Set E3} (hC : IsClosed C)
    (hp : c t₀ ∉ C) {N : Set E3} (hN : N ∈ 𝓝 (c t₀))
    {H : ℝ × ℝ → E3} (hH : ContDiff ℝ ∞ H) (hH0 : H 0 = c t₀)
    (hdet : 0 < LinearMap.det ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv c t₀) +
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (0, 1)))).toLinearMap) :
    ∃ φ : E3 → E3, (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      range φ ⊆ N ∧ φ 0 = c t₀ ∧ (∀ x, φ x ∈ C ∪ c '' Icc a b ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∃ k : ℝ, 0 < k ∧ ∀ u v, φ !₂[u, v, 0] = H (k * Real.arctan u, k * Real.arctan v)) ∧
      ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
        ∀ z, s z ∈ Icc a b ∧ φ !₂[0, 0, z] = c (s z) := by
  let F : E3 → E3 := fun x => c (t₀ + x 2) + (H (x 0, x 1) - c t₀)
  let S : Set E3 := {x | t₀ + x 2 ∈ Ioo a b}
  have hS : IsOpen S := isOpen_Ioo.preimage (by fun_prop)
  have hp2 : ∀ i, ContDiff ℝ ∞ fun x : E3 => x i := contDiff_euclidean.1 contDiff_id
  have hF : ContDiffOn ℝ ∞ F S :=
    (hd.comp (contDiff_const.add (hp2 2)).contDiffOn fun x hx => hx).add
      (((hH.comp ((hp2 0).prodMk (hp2 1))).sub contDiff_const).contDiffOn)
  set L := (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv c t₀) +
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (1, 0)) +
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (fderiv ℝ H 0 (0, 1))) with hLdef
  have hL : HasFDerivAt F L 0 := by
    have h : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => y i)
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) 0 :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hcd : HasDerivAt c (deriv c t₀) (t₀ + (0 : E3) 2) := by
      simpa using ((hd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hHd : HasFDerivAt H (fderiv ℝ H 0) ((0 : E3) 0, (0 : E3) 1) := by
      simpa [Prod.mk_zero_zero] using (hH.differentiable (by simp) 0).hasFDerivAt
    refine ((hcd.hasFDerivAt.comp (0 : E3) ((h 2).const_add t₀)).fun_add
      ((hHd.comp (0 : E3) ((h 0).prodMk (h 1))).sub_const (c t₀))).congr_fderiv ?_
    ext1 x
    simp only [hLdef, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply]
    rw [← map_smul (fderiv ℝ H 0), ← map_smul (fderiv ℝ H 0), ← map_add (fderiv ℝ H 0)]
    simp
  let Le : E3 ≃L[ℝ] E3 := (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv
  have hLe : HasFDerivAt F (Le : E3 →L[ℝ] E3) 0 := hL.congr_fderiv (by ext1 x; rfl)
  have h0 : (0 : E3) ∈ S := by simpa [S] using ht
  have hF0 : ContDiffAt ℝ ∞ F 0 := hF.contDiffAt (hS.mem_nhds h0)
  -- a ball on which the map is an oriented copy
  set G := hF0.toOpenPartialHomeomorph F hLe (by simp)
  have hG : (G : E3 → E3) = F := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have hG0 : (0 : E3) ∈ G.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hcont : ContinuousAt (fun x => (fderiv ℝ F x).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hF0.fderiv_right (m := 0) (by simp)).continuousAt
  have hpos : ∀ᶠ x in 𝓝 (0 : E3), 0 < (fderiv ℝ F x).det :=
    hcont.eventually_mem (Ioi_mem_nhds (by rw [hL.fderiv]; exact hdet))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1
    ((inter_mem (inter_mem (G.open_source.mem_nhds hG0) (hS.mem_nhds h0))) hpos)
  have hC' : IsClosed (C ∪ c '' (Icc a b \ Ioo (t₀ - r₁) (t₀ + r₁))) :=
    hC.union (((isCompact_Icc (a := a) (b := b)).diff isOpen_Ioo).image_of_continuousOn
      (hc.mono sdiff_subset)).isClosed
  have hp' : c t₀ ∉ C ∪ c '' (Icc a b \ Ioo (t₀ - r₁) (t₀ + r₁)) := by
    rintro (h | ⟨t, ⟨htI, htn⟩, e⟩)
    · exact hp h
    · exact htn (hinj t htI e ▸ ⟨by linarith, by linarith⟩)
  have hF00 : F 0 = c t₀ := by simp [F, hH0, Prod.mk_zero_zero]
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : E3) hr₁)
    (hF0.continuousAt.preimage_mem_nhds
      (by rw [hF00]; exact inter_mem hN (hC'.isOpen_compl.mem_nhds hp'))))
  set q := squeeze (r / 8)
  have hq : ∀ x, q x ∈ ball (0 : E3) r₁ ∧ F (q x) ∈ N ∧
      F (q x) ∉ C ∪ c '' (Icc a b \ Ioo (t₀ - r₁) (t₀ + r₁)) := fun x => by
    have h := hsmall (mem_ball_zero_iff.2 (norm_squeeze_lt hr x))
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hqS : ∀ x, q x ∈ G.source ∧ q x ∈ S ∧ 0 < (fderiv ℝ F (q x)).det := fun x =>
    ⟨(hball (hq x).1).1.1, (hball (hq x).1).1.2, (hball (hq x).1).2⟩
  have hFinj : ∀ x, ∀ y ∈ ball (0 : E3) r₁, F (q x) = F y → q x = y := fun x y hy e =>
    G.injOn (hqS x).1 (hball hy).1.1 (by rw [hG]; exact e)
  have hk : r / 8 ≠ 0 := by positivity
  have hqinj : Injective q := fun x y e => PiLp.ext fun i => by
    have := congrArg (fun z : E3 => z i) e
    simp only [q, squeeze_apply, mul_right_inj' hk] at this
    exact Real.arctan_injective this
  set φ := F ∘ q
  have hsmooth : ContDiff ℝ ∞ φ := by
    rw [← contDiffOn_univ]
    exact hF.comp (contDiff_squeeze _).contDiffOn fun x _ => (hqS x).2.1
  have hφd : ∀ x, fderiv ℝ φ x = (fderiv ℝ F (q x)).comp (fderiv ℝ q x) := fun x =>
    fderiv_comp x ((hF.contDiffAt (hS.mem_nhds (hqS x).2.1)).differentiableAt (by simp))
      ((contDiff_squeeze _).differentiable (by simp) x)
  have hbij : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) φ x) := fun x => by
    rw [differential, mfderiv_eq_fderiv, hφd]
    have hq' : Injective (fderiv ℝ q x) := (injective_iff_map_eq_zero _).2 fun v hv =>
      PiLp.ext fun i => by
        have := congrArg (fun z : E3 => z i) hv
        simp only [q, fderiv_squeeze_apply] at this
        simpa [hk, (by positivity : (1 + x i ^ 2 : ℝ) ≠ 0)] using this
    have hF' : Injective (fderiv ℝ F (q x)) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ F (q x)).toLinearMap (hqS x).2.2.ne').injective
    exact ⟨hF'.comp hq', LinearMap.injective_iff_surjective.1 (hF'.comp hq')⟩
  have hφinj : Injective φ := fun x y e => hqinj (hFinj x (q y) (hq y).1 e)
  refine ⟨φ, fun x => isLocalDiffeomorphAt_of_injOn isOpen_univ hsmooth.contMDiff.contMDiffOn
    hφinj.injOn (fun y _ => hbij y) (mem_univ x), hφinj, fun x => ?_, ?_, ?_, fun x => ?_,
    ⟨r / 8, by positivity, fun u v => by simp [φ, F, q, squeeze_apply]⟩, ?_⟩
  · refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
      (fun y _ => hsmooth.contMDiff.contMDiffAt.of_le (by simp)) (fun y _ => hbij y) (mem_univ 0)
      ?_ (mem_univ x)
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv, hφd,
      show fderiv ℝ q 0 = (r / 8) • ContinuousLinearMap.id ℝ E3 from
        ContinuousLinearMap.ext fun v => PiLp.ext fun i => by simp [q, fderiv_squeeze_apply]]
    show 0 < LinearMap.det ((fderiv ℝ F (q 0)).toLinearMap ∘ₗ
      ((r / 8) • (LinearMap.id : E3 →ₗ[ℝ] E3)))
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact mul_pos (hqS 0).2.2 (pow_pos (by positivity) _)
  · rintro _ ⟨x, rfl⟩
    exact (hq x).2.1
  · simp [φ, q, show squeeze (r / 8) 0 = 0 from PiLp.ext fun i => by simp [squeeze_apply], hF00]
  · constructor
    · rintro (h | ⟨t, htI, e⟩)
      · exact absurd (Or.inl h) (hq x).2.2
      · have htn : t ∈ Ioo (t₀ - r₁) (t₀ + r₁) := by_contra fun h =>
          (hq x).2.2 (Or.inr ⟨t, ⟨htI, h⟩, e⟩)
        have hy : (!₂[0, 0, t - t₀] : E3) ∈ ball (0 : E3) r₁ := by
          have : ‖(!₂[0, 0, t - t₀] : E3)‖ = |t - t₀| := by
            simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
          rw [mem_ball_zero_iff, this, abs_lt]
          constructor <;> linarith [htn.1, htn.2]
        have := hFinj x _ hy (e.symm.trans (by simp [F, hH0, Prod.mk_zero_zero]))
        exact ⟨by simpa [q, squeeze_apply, hk] using congrArg (fun z : E3 => z 0) this,
          by simpa [q, squeeze_apply, hk] using congrArg (fun z : E3 => z 1) this⟩
    · rintro ⟨e0, e1⟩
      exact Or.inr ⟨t₀ + q x 2, Ioo_subset_Icc_self (hqS x).2.1,
        by simp [φ, F, q, squeeze_apply, e0, e1, hH0, Prod.mk_zero_zero]⟩
  · refine ⟨fun z => t₀ + r / 8 * Real.arctan z,
      (Real.arctan_strictMono.const_mul (by positivity)).const_add _, by fun_prop,
      fun z => ⟨Ioo_subset_Icc_self ?_, by simp [φ, F, q, squeeze_apply, hH0, Prod.mk_zero_zero]⟩⟩
    simpa [S, q, squeeze_apply] using (hqS !₂[0, 0, z]).2.1

/-- About a regular point of a curve of space that lies on it once and off a closed set there is
a positively oriented copy of space, inside any neighbourhood, that meets the curve and the set
in the vertical axis, run upwards by the curve. -/
theorem exists_spaceAxisChart {c : ℝ → E3} {a b t₀ : ℝ} (ht : t₀ ∈ Ioo a b)
    (hc : ContinuousOn c (Icc a b)) (hd : ContDiffOn ℝ ∞ c (Ioo a b)) (hv : deriv c t₀ ≠ 0)
    (hinj : ∀ t ∈ Icc a b, c t = c t₀ → t = t₀) {C : Set E3} (hC : IsClosed C)
    (hp : c t₀ ∉ C) {N : Set E3} (hN : N ∈ 𝓝 (c t₀)) :
    ∃ φ : E3 → E3, (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      range φ ⊆ N ∧ φ 0 = c t₀ ∧ (∀ x, φ x ∈ C ∪ c '' Icc a b ↔ x 0 = 0 ∧ x 1 = 0) ∧
      ∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧
        ∀ z, s z ∈ Icc a b ∧ φ !₂[0, 0, z] = c (s z) := by
  obtain ⟨j, hj⟩ : ∃ j, deriv c t₀ j ≠ 0 := by
    by_contra! h
    exact hv (PiLp.ext fun i => by simpa using h i)
  set va : E3 := deriv c t₀ j • EuclideanSpace.single (j + 1) (1 : ℝ)
  set vb : E3 := EuclideanSpace.single (j + 2) (1 : ℝ)
  let H : ℝ × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight va +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight vb
  have hH : ∀ u, fderiv ℝ (fun p => c t₀ + H p) 0 u = H u := fun u => by
    rw [fderiv_const_add, H.fderiv]
  have hdet : 0 < LinearMap.det ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv c t₀) +
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight va +
        (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight vb)).toLinearMap := by
    have e : LinearMap.det ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight (deriv c t₀) +
        ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).smulRight va +
          (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight vb)).toLinearMap = deriv c t₀ j ^ 2 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp only [Matrix.det_fin_three, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
      simp only [va, vb]
      fin_cases j <;> simp <;> ring
    rw [e]
    positivity
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, -, h7⟩ := exists_spaceAxisChart_of_plane ht hc hd hinj hC hp
    hN (H := fun p => c t₀ + H p) (contDiff_const.add H.contDiff) (by simp)
    (by rw [hH, hH]; simpa [H] using hdet)
  exact ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩

end Canon

end
