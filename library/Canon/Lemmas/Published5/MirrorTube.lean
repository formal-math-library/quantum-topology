/-
Isotopies do not reflect the solid tori in the three-sphere.
-/
import Canon.Lemmas.Manifold.HandleOrderModels
import Canon.Lemmas.Published5.BallRestriction
import Canon.Published5.Cerf.AttachingLink

/-!
# Isotopies do not reflect solid tori

A parametrised solid torus in the three-sphere determines an orientation of four-space: that of the
outer normal and the three partial derivatives at a point.  It is constant along an isotopy of solid
tori in the sphere, and an isotopy of four-space that keeps the ball preserves it.  A reflection of
the disc reverses it.

## Main results

* `Published5.MirrorTube.false_of_isotopy`: no isotopy of solid tori in the sphere reflects the
  disc.
* `Published5.MirrorTube.false_of_ambientIsotopy`: no isotopy of four-space that keeps the ball
  does.
-/

open Set Manifold Manifold.HandleModels Published5.Cerf
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Published5.MirrorTube

/-- The linear map of four-space that carries the first basis vector to `v` and the others to the
partial derivatives of the map `T`. -/
def frame (v : E4) (A : ℝ × ℂ →L[ℝ] E4) : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj 0).smulRight v + A.comp ((EuclideanSpace.proj 1).prod
    ((EuclideanSpace.proj 2).smulRight 1 + (EuclideanSpace.proj 3).smulRight Complex.I))

theorem frame_apply (v : E4) (A : ℝ × ℂ →L[ℝ] E4) (x : E4) :
    frame v A x = x 0 • v + A (x 1, x 2 + x 3 * Complex.I) := by
  simp [frame]

/-- The map is invertible if `v` is not in the image of the derivative. -/
theorem det_frame_ne_zero {u v : E4} {A : ℝ × ℂ →L[ℝ] E4} (hA : Function.Injective A)
    (hu : ∀ p, ⟪u, A p⟫ = 0) (hv : ⟪u, v⟫ ≠ 0) : (frame v A).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  have h1 : x 0 • v + A (x 1, x 2 + x 3 * Complex.I) = 0 := (frame_apply v A x).symm.trans hx
  have h2 := congrArg (fun y => ⟪u, y⟫) h1
  simp only [inner_add_right, inner_smul_right, hu, add_zero, inner_zero_right] at h2
  have h3 : x 0 = 0 := (mul_eq_zero.1 h2).resolve_right hv
  rw [h3, zero_smul, zero_add, ← map_zero A] at h1
  have h4 := hA h1
  have h5 : x 1 = 0 := congrArg Prod.fst h4
  have h6 : (x 2 : ℂ) + x 3 * Complex.I = 0 := congrArg Prod.snd h4
  have h7 : x 2 = 0 := by simpa using congrArg Complex.re h6
  have h8 : x 3 = 0 := by simpa using congrArg Complex.im h6
  refine hx0 ?_
  ext i
  fin_cases i <;> assumption

/-- The reflection of the disc of a solid torus. -/
def conjDisc : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

/-- The reflection of the disc reverses the orientation. -/
theorem det_frame_conjDisc (v : E4) (A : ℝ × ℂ →L[ℝ] E4) :
    (frame v (A.comp conjDisc)).det = -(frame v A).det := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set R : E4 →ₗ[ℝ] E4 := Matrix.toLin b b (Matrix.diagonal ![1, 1, 1, -1])
  have hR : R.det = -1 := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  have h : (frame v (A.comp conjDisc) : E4 →ₗ[ℝ] E4) = (frame v A : E4 →ₗ[ℝ] E4) ∘ₗ R := by
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, Matrix.toLin_self]
    fin_cases i <;> simp [frame_apply, conjDisc, b, Matrix.diagonal]
  rw [ContinuousLinearMap.det, h, LinearMap.det_comp, hR, mul_neg_one]

theorem conjDisc_injective : Function.Injective conjDisc := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (Complex.conjCLE.injective (congrArg Prod.snd h))

/-- Disjoint solid tori stay disjoint solid tori when their discs are reflected. -/
theorem isTubeFamily_conjDisc {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] {h : M → ℝ}
    {n : ℕ} {T : Fin n → ℝ × ℂ → M} (hT : IsTubeFamily h T) :
    IsTubeFamily h fun i => T i ∘ conjDisc := by
  have hn {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(starRingEnd ℂ) w‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have hm (p : ℝ × ℂ) : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
      conjDisc p conjDisc := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact conjDisc.hasFDerivAt.hasMFDerivAt
  refine ⟨fun i => (hT.contMDiff i).comp ?_, fun i t w => hT.periodic i t _,
    fun i p => hT.apply_eq_zero i _, fun i t w hw => ?_, fun i j s t w w' hw hw' h => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact conjDisc.contDiff.contMDiff
  · have h1 := ((hT.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, w) (hm (t, w))
    exact h1.mfderiv ▸ (hT.mfderiv_injective i t _ (hn hw)).comp conjDisc_injective
  · obtain ⟨h1, h2, h3⟩ := hT.injective i j s t _ _ (hn hw) (hn hw') h
    exact ⟨h1, Complex.conjCLE.injective h2, h3⟩

theorem inner_fderiv_eq_zero {T : ℝ × ℂ → E4} (hT : DifferentiableAt ℝ T 0)
    (h : ∀ p, ‖T p‖ = 1) (p : ℝ × ℂ) : ⟪T 0, fderiv ℝ T 0 p⟫ = 0 := by
  have h1 := hT.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun p => ‖T p‖ ^ 2) (0 : ℝ × ℂ →L[ℝ] ℝ) 0 := by
    simp only [h]
    exact hasFDerivAt_const _ _
  have h3 := DFunLike.congr_fun (h1.unique h2) p
  simpa using h3

/-- An isotopy of solid tori in the sphere does not reflect the discs. -/
theorem false_of_isotopy {T : ℝ → ℝ × ℂ → E4} (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => T p.1 p.2)
    (hn : ∀ s p, ‖T s p‖ = 1) (hT : ∀ s, Function.Injective (fderiv ℝ (T s) 0))
    (h : T 1 =ᶠ[𝓝 0] T 0 ∘ conjDisc) : False := by
  have hfd (s : ℝ) : fderiv ℝ (T s) 0 =
      (fderiv ℝ (fun p : ℝ × ℝ × ℂ => T p.1 p.2) (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
    ((hs.differentiable (by simp) (s, 0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right s 0)).fderiv
  have hd (s : ℝ) : DifferentiableAt ℝ (T s) 0 :=
    ((hs.differentiable (by simp) (s, 0)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right s 0)).differentiableAt
  set D : ℝ → ℝ := fun s => (frame (T s 0) (fderiv ℝ (T s) 0)).det
  have hD : Continuous D := by
    have h1 : Continuous fun s => T s 0 := hs.continuous.comp (Continuous.prodMk_left 0)
    have h2 : Continuous fun s => fderiv ℝ (T s) 0 := by
      simp only [hfd]
      exact ((hs.continuous_fderiv (by simp)).comp (Continuous.prodMk_left 0)).clm_comp
        continuous_const
    exact ContinuousLinearMap.continuous_det.comp
      (((ContinuousLinearMap.smulRightL ℝ E4 E4 (EuclideanSpace.proj 0)).continuous.comp h1).add
        (h2.clm_comp continuous_const))
  have hD0 (s : ℝ) : D s ≠ 0 := det_frame_ne_zero (hT s)
    (inner_fderiv_eq_zero (hd s) (hn s)) (by simp [hn])
  have hD1 : D 1 = -D 0 := by
    have h1 : T 1 0 = T 0 0 := by simpa using h.self_of_nhds
    have h2 : fderiv ℝ (T 1) 0 = (fderiv ℝ (T 0) 0).comp conjDisc := by
      rw [h.fderiv_eq]
      have h3 : DifferentiableAt ℝ (T 0) (conjDisc 0) := by simpa using hd 0
      rw [fderiv_comp _ h3 conjDisc.differentiableAt, map_zero, conjDisc.fderiv]
    show (frame (T 1 0) (fderiv ℝ (T 1) 0)).det = _
    rw [h1, h2]
    exact det_frame_conjDisc _ _
  have h4 := pos_of_continuous_of_ne_zero (hD.mul_const (D 0))
    (fun s => mul_ne_zero (hD0 s) (hD0 0)) (mul_self_pos.2 (hD0 0)) 1
  rw [hD1] at h4
  nlinarith [mul_self_pos.2 (hD0 0)]

/-- An isotopy of four-space that keeps the unit ball does not reflect the discs of a solid torus in
the sphere. -/
theorem false_of_ambientIsotopy {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
    (hψ : IsCompactlySupportedIsotopy (𝓡 4) ψ) (hb : ∀ x, ‖x‖ ≤ 1 → ‖ψ 1 x‖ ≤ 1)
    {T : ℝ × ℂ → E4} (hd : DifferentiableAt ℝ T 0) (hn : ∀ p, ‖T p‖ = 1)
    (hT : Function.Injective (fderiv ℝ T 0)) (h : ψ 1 ∘ T =ᶠ[𝓝 0] T ∘ conjDisc) : False := by
  have hψd (s : ℝ) (x : E4) : DifferentiableAt ℝ (ψ s) x :=
    (ψ s).contMDiff.contDiff.differentiable (by simp) x
  set x := T 0
  have hdet := det_fderiv_pos hψ 1 x
  set A := fderiv ℝ (ψ 1) x
  set B := fderiv ℝ T 0
  have hx0 : ψ 1 x = x := by simpa using h.self_of_nhds
  have hAB : A.comp B = B.comp conjDisc := by
    have h1 := h.fderiv_eq (𝕜 := ℝ)
    have h2 : DifferentiableAt ℝ T (conjDisc 0) := by simpa using hd
    rwa [fderiv_comp _ (hψd 1 _) hd, fderiv_comp _ h2 conjDisc.differentiableAt, map_zero,
      conjDisc.fderiv] at h1
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hin (p : ℝ × ℂ) : ⟪x, A.comp B p⟫ = 0 := by
    rw [hAB]
    exact inner_fderiv_eq_zero hd hn _
  have hABi : Function.Injective (A.comp B) := hAB ▸ hT.comp conjDisc_injective
  have hd0 : (frame x B).det ≠ 0 :=
    det_frame_ne_zero hT (inner_fderiv_eq_zero hd hn) (hxx.trans_ne one_ne_zero)
  have h1 : (frame (A x) (A.comp B)).det = A.det * (frame x B).det := by
    have h2 : frame (A x) (A.comp B) = A.comp (frame x B) := by
      ext1 y
      simp [frame_apply]
    rw [h2]
    exact LinearMap.det_comp _ _
  have h2 : (frame x (A.comp B)).det = -(frame x B).det := hAB ▸ det_frame_conjDisc x B
  have h3 : (frame (A x) (A.comp B)).det ≠ 0 := h1 ▸ mul_ne_zero hdet.ne' hd0
  have ha : 0 < ⟪x, A x⟫ := by
    have h4 := inner_fderiv_nonneg (hψd 1 x) (hn 0) ((congrArg norm hx0).trans (hn 0)) hb
    rw [hx0, real_inner_comm] at h4
    refine h4.lt_of_ne' fun h0 => ?_
    obtain ⟨y, hy⟩ := (LinearMap.equivOfDetNeZero _ h3).surjective x
    have h4 := congrArg (fun y => ⟪x, y⟫) ((frame_apply _ _ y).symm.trans hy)
    simp only [inner_add_right, inner_smul_right, hin, hxx, add_zero] at h4
    rw [show ⟪x, A x⟫ = 0 from h0, mul_zero] at h4
    exact zero_ne_one h4
  -- the image of the normal can be turned back into the normal
  have h4 := pos_of_continuous_of_ne_zero
    (D := fun r => (frame (A x + Real.smoothTransition r • (x - A x)) (A.comp B)).det *
      (frame (A x) (A.comp B)).det)
    ((ContinuousLinearMap.continuous_det.comp
      (((ContinuousLinearMap.smulRightL ℝ E4 E4 (EuclideanSpace.proj 0)).continuous.comp
        (continuous_const.add (Real.smoothTransition.continuous.smul continuous_const))).add
          continuous_const)).mul continuous_const)
    (fun r => mul_ne_zero (det_frame_ne_zero hABi hin ?_) h3) (by simpa using mul_self_pos.2 h3) 1
  · simp only [Real.smoothTransition.one, one_smul, add_sub_cancel, h1, h2] at h4
    nlinarith [mul_pos hdet (mul_self_pos.2 hd0)]
  · rw [inner_add_right, inner_smul_right, inner_sub_right, hxx]
    have h5 := Real.smoothTransition.nonneg r
    have h6 := Real.smoothTransition.le_one r
    rcases h5.eq_or_lt with h5 | h5
    · rw [← h5]
      simpa using ha.ne'
    · nlinarith

end Published5.MirrorTube
