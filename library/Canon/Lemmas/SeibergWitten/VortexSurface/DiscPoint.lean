/-
Coordinates of the normal discs near a point of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume
import Canon.Lemmas.Manifold.RetractionChart
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ImmersedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitSection

/-!
# Normal discs at a point of a curve

Let `σ` be a normal section whose zeros are a holomorphic curve. Near a point of the curve the place
of the centre in a parametrisation of the curve, and the value of `σ` in a local unit section, are
coordinates of the normal discs. At the curve their volume is the area of the curve.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.pathDeriv_normalVector`: the derivative of `σ` along
  normal vectors.
* `SeibergWitten.VortexSurface.exists_discCoordinates`: the coordinates.
* `SeibergWitten.VortexSurface.abs_det_boxMatrix_eq`: the volume.
-/

open Complex EmbeddedContact Filter Manifold Module FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The determinant of two vectors and an orthonormal pair that is orthogonal to them. -/
private theorem abs_det_eq_sqrt {q : Fin 4 → ℍ[ℝ]} (h02 : ⟪q 0, q 2⟫ = 0) (h03 : ⟪q 0, q 3⟫ = 0)
    (h12 : ⟪q 1, q 2⟫ = 0) (h13 : ⟪q 1, q 3⟫ = 0) (h23 : ⟪q 2, q 3⟫ = 0) (h2 : ‖q 2‖ = 1)
    (h3 : ‖q 3‖ = 1) : |(Matrix.of fun i j => ⟪unit i, q j⟫).det| =
      √(‖q 0‖ ^ 2 * ‖q 1‖ ^ 2 - ⟪q 0, q 1⟫ ^ 2) := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => ⟪unit i, q j⟫ with hM
  have h4 : Mᵀ * M = !![‖q 0‖ ^ 2, ⟪q 0, q 1⟫, 0, 0; ⟪q 0, q 1⟫, ‖q 1‖ ^ 2, 0, 0; 0, 0, 1, 0;
      0, 0, 0, 1] := by
    have h5 (i j : Fin 4) : (Mᵀ * M) i j = ⟪q i, q j⟫ := by
      rw [← unitBasis.sum_inner_mul_inner, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [unitBasis_apply, real_inner_comm]
      rfl
    have h6 {i j : Fin 4} (h : ⟪q i, q j⟫ = 0) : ⟪q j, q i⟫ = 0 := (real_inner_comm _ _).trans h
    ext i j
    rw [h5]
    fin_cases i <;> fin_cases j <;>
      simp [h02, h03, h12, h13, h23, h2, h3, h6 h02, h6 h03, h6 h12, h6 h13, h6 h23,
        real_inner_comm (q 0) (q 1)]
  have h5 := congrArg Matrix.det h4
  rw [Matrix.det_mul, Matrix.det_transpose] at h5
  rw [← Real.sqrt_mul_self_eq_abs, h5]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
include hn hv hσ

/-- **The derivative of a normal section** along the normal vector of `w` is `w`. -/
theorem IsNormalSection.pathDeriv_normalVector {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0)
    {w : ℍ[ℝ]} (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
    pathDeriv e σ p.1 p.2 (normalVector e σ p.1 p.2 w) = w := by
  rw [← derivMap_apply]
  exact hσ.derivMap_normalVector hn hv h0 hp hw

omit hσ in
include hn1 hv1 in
/-- **Coordinates at a point of the curve**: the place of the centre in a parametrisation `F`, and a
complex number with the norm of `σ`. -/
theorem exists_discCoordinates [T2Space Y] [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hd : IsRetraction e σ d foot R)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hF0 : ∀ z ∈ U, σ (F z).1 (F z).2 = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hr : F z₀ ∈ regularSet e σ) {h h' : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z₀ (1 : ℂ) = tangentVector e (F z₀) h)
    (hh' : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z₀ I = tangentVector e (F z₀) h')
    (hl : LinearIndependent ℝ ![h, h']) :
    ∃ T : OpenPartialHomeomorph (ℝ × Y) (ℂ × ℂ), F z₀ ∈ T.source ∧ T (F z₀) = (z₀, 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ T T.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ T.symm T.target ∧
      ∀ p ∈ T.source, ‖σ p.1 p.2‖ < d ∧ (T p).1 ∈ U ∧ foot p = F (T p).1 ∧
        ‖(T p).2‖ = ‖σ p.1 p.2‖ := by
  -- a section of length one near the point
  obtain ⟨c, hc⟩ : ∃ c, ‖alphaPart (v (F z₀).1 (F z₀).2) (direction he u (F z₀).2) c‖ = 1 := by
    obtain ⟨c, hc⟩ := exists_alphaPart_ne_zero (v (F z₀).1 (F z₀).2) (direction he u (F z₀).2)
    refine ⟨‖alphaPart (v (F z₀).1 (F z₀).2) (direction he u (F z₀).2) c‖⁻¹ • c, ?_⟩
    rw [← alphaMap_apply, map_smul, alphaMap_apply]
    exact norm_smul_inv_norm (𝕜 := ℝ) hc
  set s : ℝ × Y → ℍ[ℝ] := fun p => cutSection he u v c p.1 p.2
  have hs1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ s := contMDiff_cutSection hn hv
  have hsm (p : ℝ × Y) : imQ (v p.1 p.2) * s p = s p * imQ (direction he u p.2) :=
    imQ_mul_cutSection hn1 hv1
  set N : Set (ℝ × Y) := {p | 1 / 2 < ‖alphaPart (v p.1 p.2) (direction he u p.2) c‖}
  have hNo : IsOpen N := isOpen_lt continuous_const (contMDiff_alphaPart hn hv c).continuous.norm
  have hN0 : F z₀ ∈ N := one_half_lt_one.trans_eq hc.symm
  have hN (p : ℝ × Y) (hp : p ∈ N) : ‖s p‖ = 1 := norm_cutUnit (le_of_lt hp)
  set q : ℝ × Y → ℂ := fun p => sectionCoordinate he u v c σ p.1 p.2
  have hqs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ q := contMDiff_sectionCoordinate hn hv hσ
  have hV : IsOpen ({p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∩ N) :=
    (isOpen_lt hσ.continuous.norm continuous_const).inter hNo
  have hqn (p : ℝ × Y) (hp : p ∈ N) : ‖q p‖ = ‖σ p.1 p.2‖ :=
    norm_sectionCoordinate hn1 hv1 hσm (hN p hp)
  have hFs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z₀ :=
    (hF.contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (by simp)
  have hσs := hσ.mdifferentiable (by simp) (F z₀)
  -- the tangent space of the curve
  let A : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z₀
  have hA (a b : ℝ) : A (a • 1 + b • I) = tangentVector e (F z₀) (a • h + b • h') := by
    rw [map_add, map_smul, map_smul]
    exact (congrArg₂ (fun x y : ℝ × EuclideanSpace ℝ (Fin 3) => a • x + b • y) hh hh').trans
      (tangentVector_smul_add_smul _ _ _ _ _).symm
  have hAi : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx => ?_
    have h1 : x = x.re • 1 + x.im • I := by simp
    rw [h1, hA] at hx
    have h2 : x.re • h + x.im • h' = 0 := by
      by_contra h0
      exact tangentVector_ne_zero he h0 hx
    have h3 := LinearIndependent.pair_iff.1 hl _ _ h2
    exact Complex.ext h3.1 h3.2
  have hker (a b : ℝ) : a • h + b • h' ∈
      LinearMap.ker (derivMap e σ (F z₀) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    have h1 : (fun p : ℝ × Y => σ p.1 p.2) ∘ F =ᶠ[𝓝 z₀] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hz₀) hF0
    have h2 := mfderiv_comp z₀ (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) hσs hFs
    rw [h1.mfderiv_eq, mfderiv_const] at h2
    show derivMap e σ (F z₀) (a • h + b • h') = 0
    rw [derivMap_apply, pathDeriv_eq_mfderiv_apply hσs]
    refine Eq.trans ?_ (DFunLike.congr_fun h2 (a • 1 + b • I : ℂ)).symm
    exact congrArg _ (hA a b).symm
  have hspan : Submodule.span ℝ {h, h'} =
      LinearMap.ker (derivMap e σ (F z₀) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro x (rfl | rfl)
      · simpa using hker 1 0
      · simpa using hker 0 1
    · have h1 := finrank_add_finrank_le (hv1 (F z₀).1 (F z₀).2) (hn1 (F z₀).2) hr
      rw [finrank_lineSpace (hv1 _ _) (hn1 _), Quaternion.finrank_eq_four] at h1
      have h2 := finrank_span_eq_card hl
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, Fintype.card_fin,
        singleton_union] at h2
      omega
  -- the coordinates
  have hU' : IsOpen (U ∩ F ⁻¹' ({p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∩ N)) :=
    hF.continuousOn.isOpen_inter_preimage hU hV
  have hqc (p : ℝ × Y) : q p = quotientCLM (direction he u p.2) (s p) (σ p.1 p.2) :=
    (quotientCLM_apply ..).symm
  have hq0 (p : ℝ × Y) (hp : σ p.1 p.2 = 0) : q p = 0 := by
    rw [hqc, hp, map_zero]
  have hk (x : ℝ × EuclideanSpace ℝ (Fin 3))
      (hx : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) q (F z₀) x = (0 : ℂ)) : x ∈ range A := by
    obtain ⟨a, rfl⟩ := surjective_tangentVector (he := he) (p := F z₀) x
    have h1 := hasMFDerivAt_clm_apply_of_eq_zero hσs.hasMFDerivAt (hF0 z₀ hz₀)
      (L := fun p : ℝ × Y => quotientCLM (direction he u p.2) (s p))
      (ContinuousAt.comp (f := fun q : ℝ × Y => (direction he u q.2, s q))
        contDiff_quotientCLM.continuous.continuousAt
        ((hn.continuous.comp continuous_snd).prodMk hs1.continuous).continuousAt)
    have h2 : quotientCLM (direction he u (F z₀).2) (s (F z₀))
        (pathDeriv e σ (F z₀).1 (F z₀).2 a) = 0 := by
      rw [pathDeriv_eq_mfderiv_apply hσs]
      rw [funext hqc] at hx
      exact (DFunLike.congr_fun h1.mfderiv (tangentVector e (F z₀) a)).symm.trans hx
    have h3 := pathDeriv_line (e := e) hn hv hσ hσm (F z₀) a
    rw [hF0 z₀ hz₀, mul_zero, zero_mul, zero_add, add_zero] at h3
    rw [quotientCLM_apply, ← norm_eq_zero, norm_spinorQuotient (hn1 _) (hsm _) h3 (hN _ hN0),
      norm_eq_zero, ← derivMap_apply] at h2
    have h4 : a ∈ Submodule.span ℝ {h, h'} := hspan ▸ h2
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 h4
    exact ⟨_, hA x y⟩
  obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := exists_retractionChart (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) hV
    (hd.contMDiffOn.mono inter_subset_left) (q := q) hqs.contMDiffOn
    (fun p hp => hq0 _ (hd.eq_zero p hp.1))
    (fun p hp h0 => hd.eq_self p (by rwa [← norm_eq_zero, ← hqn p hp.2, norm_eq_zero]))
    hU' (hF.mono inter_subset_left) (fun z hz => ⟨hz.2, hq0 _ (hF0 z hz.1)⟩)
    (z₀ := z₀) ⟨hz₀, by simpa [hF0 z₀ hz₀] using hd.pos, hN0⟩ hAi (by simp) hk
  refine ⟨T, t1, t3, t4, t5, fun p hp => ⟨(t2 hp).1, (t6 p hp).1.1, (t6 p hp).2.1, ?_⟩⟩
  rw [(t6 p hp).2.2, hqn p (t2 hp).2]

omit hn hv hσ [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of a map to the product, as a map of tangent spaces. -/
theorem boxDeriv_eq_mfderiv {Φ : ℂ × ℂ → ℝ × Y} {x : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x) (w : ℂ × ℂ) :
    boxDeriv Φ x w = mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x w := by
  rw [boxDeriv, ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun (mfderiv_prodMk hΦ.fst hΦ.snd) w).symm

omit hn hv hσ in
/-- The entries of the matrix of a differential are the components of tangent vectors. -/
theorem boxForms_eq_inner {Φ : ℂ × ℂ → ℝ × Y} {x w : ℂ × ℂ} {q : ℍ[ℝ]}
    (h : boxDeriv Φ x w = tangentVector e (Φ x) q) (i : Fin 4) :
    boxForms he Φ x i w = ⟪unit i, q⟫ := by
  have hf := isLocalFrameOn_product he
  rw [boxDeriv_eq_sum he, tangentVector_eq_sum] at h
  refine (hf.coeff_sum_smul (mem_univ (Φ x)) (fun i => boxForms he Φ x i w) i).symm.trans
    (Eq.trans ?_ (hf.coeff_sum_smul (mem_univ (Φ x)) (fun j => ⟪unit j, q⟫) i))
  exact congrArg _ h

/-- **The volume at the curve** in coordinates of the normal discs is the area of the curve. -/
theorem abs_det_boxMatrix_eq (hd : IsRetraction e σ d foot R) {F : ℂ → ℝ × Y}
    {Φ : ℂ × ℂ → ℝ × Y} {z : ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (z, 0))
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z)
    (hΦF : ∀ᶠ x in 𝓝 (z, (0 : ℂ)), ‖σ (Φ x).1 (Φ x).2‖ = ‖x.2‖ ∧ foot (Φ x) = F x.1)
    (hp : F z ∈ Ω) {h h' : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h)
    (hh' : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h') :
    |(boxMatrix he Φ (z, 0)).det| = √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) := by
  have hΦs := hΦ.mdifferentiableAt (by simp)
  -- the curve
  have h1 : ∀ᶠ a in 𝓝 z, σ (F a).1 (F a).2 = 0 ∧ Φ (a, 0) = F a := by
    have h2 : Tendsto (fun a : ℂ => (a, (0 : ℂ))) (𝓝 z) (𝓝 (z, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto z
    filter_upwards [h2.eventually hΦF] with a ha
    have h3 : σ (Φ (a, 0)).1 (Φ (a, 0)).2 = 0 := by
      rw [← norm_eq_zero, ha.1, norm_zero]
    have h4 : Φ (a, 0) = F a := (hd.eq_self _ h3).symm.trans ha.2
    exact ⟨h4 ▸ h3, h4⟩
  obtain ⟨h0, hz⟩ := h1.self_of_nhds
  have hσs := hσ.contMDiff.mdifferentiable (by simp) (F z)
  have h0d : ‖σ (F z).1 (F z).2‖ < d := by
    rw [h0, norm_zero]
    exact hd.pos
  have hb := boxDeriv_eq_mfderiv hΦs
  have hb1 (a : ℂ) : boxDeriv Φ (z, 0) (a, 0) = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a := by
    have h2 : Φ ∘ ContinuousLinearMap.inl ℝ ℂ ℂ =ᶠ[𝓝 z] F := h1.mono fun a ha => ha.2
    have h3 := mfderiv_comp z (I' := 𝓘(ℝ, ℂ × ℂ)) (I'' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (g := Φ) hΦs
      (ContinuousLinearMap.inl ℝ ℂ ℂ).differentiableAt.mdifferentiableAt
    rw [h2.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h3
    exact (hb _).trans (DFunLike.congr_fun h3 a).symm
  -- the derivatives of the section and of the retraction
  let S : ℂ × ℂ →L[ℝ] ℍ[ℝ] := fderiv ℝ (fun x => σ (Φ x).1 (Φ x).2) (z, 0)
  have hσΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
    (Φ (z, 0)) := hσ.contMDiff.mdifferentiable (by simp) _
  have hSs : HasFDerivAt (fun x => σ (Φ x).1 (Φ x).2) S (z, 0) :=
    (hσΦ.comp (z, (0 : ℂ)) hΦs).differentiableAt.hasFDerivAt
  have hS (x : ℂ × ℂ) (k : ℍ[ℝ]) (hk : boxDeriv Φ (z, 0) x = tangentVector e (F z) k) :
      S x = pathDeriv e σ (F z).1 (F z).2 k := by
    rw [pathDeriv_eq_mfderiv_apply hσs]
    have h2 := mfderiv_comp (z, (0 : ℂ)) hσΦ hΦs
    rw [mfderiv_eq_fderiv] at h2
    have h3 (p : ℝ × Y) (hp : p = F z) (a : ℝ × EuclideanSpace ℝ (Fin 3)) :
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) p a =
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2) (F z) a := by
      subst hp
      rfl
    exact ((DFunLike.congr_fun h2 x).trans (h3 _ hz _)).trans (congrArg _ ((hb x).symm.trans hk))
  have hS1 (a : ℂ) : S (a, 0) = 0 := by
    have h2 := hSs.comp z (f := ContinuousLinearMap.inl ℝ ℂ ℂ)
      (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
    have h3 : (fun x => σ (Φ x).1 (Φ x).2) ∘ ContinuousLinearMap.inl ℝ ℂ ℂ =ᶠ[𝓝 z] fun _ => 0 :=
      h1.mono fun a ha => by
        show σ (Φ (a, 0)).1 (Φ (a, 0)).2 = 0
        rw [ha.2, ha.1]
    exact DFunLike.congr_fun
      (h2.unique ((hasFDerivAt_const (0 : ℍ[ℝ]) z).congr_of_eventuallyEq h3)) a
  have hS2 (w : ℂ) : ‖S (0, w)‖ = ‖w‖ := by
    have h2 : HasDerivAt (fun t : ℝ => σ (Φ (z, t • w)).1 (Φ (z, t • w)).2) (S (0, w)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => (z, t • w)) ((0 : ℂ), w) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hSs) h3
    have h3 : Tendsto (fun t : ℝ => (z, t • w)) (𝓝[≠] 0) (𝓝 (z, 0)) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (h2.tendsto_slope_zero.norm) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h3.eventually hΦF, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    rw [zero_add, zero_smul, hz, h0, sub_zero, norm_smul, ht.1, norm_smul, norm_inv,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 ht0)]
  have hline (k : ℍ[ℝ]) : imQ (v (F z).1 (F z).2) * pathDeriv e σ (F z).1 (F z).2 k =
      pathDeriv e σ (F z).1 (F z).2 k * imQ (direction he u (F z).2) := by
    rw [← derivMap_apply]
    exact hσ.imQ_mul_derivMap hn hv h0 k
  have hR (w : ℂ) (k : ℍ[ℝ]) (hk : boxDeriv Φ (z, 0) (0, w) = tangentVector e (F z) k) :
      k = normalVector e σ (F z).1 (F z).2 (S (0, w)) := by
    have h2 : foot ∘ Φ =ᶠ[𝓝 (z, 0)] F ∘ ContinuousLinearMap.fst ℝ ℂ ℂ := hΦF.mono fun x hx => hx.2
    have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} :=
      isOpen_lt hσ.contMDiff.continuous.norm continuous_const
    have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (Φ (z, 0)) :=
      (hd.contMDiffOn.contMDiffAt (hU.mem_nhds (hz ▸ h0d))).mdifferentiableAt (by simp)
    have h4 := mfderiv_comp (z, (0 : ℂ)) h3 hΦs
    have h5 := mfderiv_comp (z, (0 : ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (g := F) hF
      (ContinuousLinearMap.fst ℝ ℂ ℂ).differentiableAt.mdifferentiableAt
    have h6 (p : ℝ × Y) (hp : p = F z) (a : ℝ × EuclideanSpace ℝ (Fin 3)) :
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot p a :
            ℝ × EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (F z) a := by
      subst hp
      rfl
    have h7 : (tangentVector e (foot (F z)) (R (F z).1 (F z).2 k) :
        ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [← hd.mfderiv_apply (F z) h0d]
      refine ((h6 _ hz _).symm.trans (congrArg _ (hk.symm.trans (hb _)))).trans ?_
      refine (DFunLike.congr_fun h4 ((0, w) : ℂ × ℂ)).symm.trans ?_
      rw [h2.mfderiv_eq]
      refine (DFunLike.congr_fun h5 ((0, w) : ℂ × ℂ)).trans ?_
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      exact map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z)
    have h8 : R (F z).1 (F z).2 k = 0 := by
      by_contra h9
      exact tangentVector_ne_zero he h9 h7
    obtain ⟨C, hC⟩ := hd.exists_norm_le
    have h9 := hC (F z).1 (F z).2 h0d (k - normalVector e σ (F z).1 (F z).2 (S (0, w)))
    rw [← derivMap_apply, map_sub, map_sub, h8, hd.apply_normalVector _ _ _ h0, derivMap_apply,
      derivMap_apply, hS _ _ hk, hσ.pathDeriv_normalVector hn hv hp h0 (hline k), sub_self,
      sub_self, norm_zero, add_zero, mul_zero, norm_le_zero_iff, sub_eq_zero, ← hS _ _ hk] at h9
    exact h9
  -- the matrix
  have hL (w : ℂ) (k : ℍ[ℝ]) (hk : boxDeriv Φ (z, 0) (0, w) = tangentVector e (F z) k) :
      (∀ (a : ℂ) (b : ℍ[ℝ]), mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a = tangentVector e (F z) b →
        ⟪b, k⟫ = 0) ∧ ‖k‖ = ‖w‖ := by
    refine ⟨fun a b hb' => ?_, ?_⟩
    · rw [hR w k hk, real_inner_comm, inner_normalVector, derivMap_apply,
        ← hS _ _ ((hb1 a).trans hb'), hS1, inner_zero_right]
    · have h2 := hline k
      rw [← hS _ _ hk] at h2
      rw [hR w k hk, hσ.norm_normalVector h0 hp h2, hS2]
  obtain ⟨k₁, hk₁⟩ := surjective_tangentVector (he := he) (p := F z) (boxDeriv Φ (z, 0) (0, 1))
  obtain ⟨k₂, hk₂⟩ := surjective_tangentVector (he := he) (p := F z) (boxDeriv Φ (z, 0) (0, I))
  have h2 : ⟪k₁, k₂⟫ = 0 := by
    let Λ : ℂ →ₗᵢ[ℝ] ℍ[ℝ] := ⟨S.toLinearMap ∘ₗ LinearMap.inr ℝ ℂ ℂ, hS2⟩
    have h3 : ⟪S (0, 1), S (0, I)⟫ = 0 := (Λ.inner_map_map 1 I).trans (by simp)
    rw [hR 1 k₁ hk₁.symm, inner_normalVector, derivMap_apply, ← hS _ _ hk₂.symm, h3]
  have h3 (j : Fin 4) : boxDeriv Φ (z, 0) (boxBasis j) =
      tangentVector e (Φ (z, 0)) (![h, h', k₁, k₂] j) := by
    rw [coe_boxBasis, hz]
    fin_cases j
    exacts [(hb1 1).trans hh, (hb1 I).trans hh', hk₁.symm, hk₂.symm]
  have h4 : boxMatrix he Φ (z, 0) = Matrix.of fun i j => ⟪unit i, ![h, h', k₁, k₂] j⟫ := by
    ext i j
    exact boxForms_eq_inner (h3 j) i
  obtain ⟨h5, h6⟩ := hL 1 k₁ hk₁.symm
  obtain ⟨h7, h8⟩ := hL I k₂ hk₂.symm
  rw [h4, abs_det_eq_sqrt (q := ![h, h', k₁, k₂]) (h5 1 h hh) (h7 1 h hh) (h5 I h' hh')
    (h7 I h' hh') h2 (h6.trans (by simp)) (h8.trans (by simp))]
  rfl

end SeibergWitten.VortexSurface
