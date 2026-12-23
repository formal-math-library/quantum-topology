/-
A slice knot is concordant to the unknot.
-/
import Canon.Knot.Concordance
import Canon.Lemmas.CassonGordon.SliceExterior.CutFunction
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Port.Manifold.BallEmbedding
import Canon.Lemmas.Surgery.UnknotSurgery
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Slice knots are concordant to the unknot

A slice knot bounds a plane of `ℝ⁴` which is a cone outside a smaller ball. A diffeomorphism with
support in the ball makes it the coordinate plane near the centre; in polar coordinates, with the
logarithm of the radius as height, the plane without its centre is a concordance to the unknot.

## Main results

* `FarTopology.Rank.exists_straighten`: an embedded germ is straightened inside a ball.
* `FarTopology.Rank.concordant_unknot_of_isSlice`: slice knots are concordant to the unknot.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FarTopology.Rank

open Knot Lasagna.SphereSquare

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Set E₄ := sphere 0 1

/-- The reflection in the hyperplane `x₃ = 0`. -/
def lastReflection : E₄ ≃ₗᵢ[ℝ] E₄ :=
  (ℝ ∙ EuclideanSpace.single (3 : Fin 4) (1 : ℝ))ᗮ.reflection

/-- The reflection fixes its hyperplane. -/
theorem lastReflection_of_apply_eq_zero {x : E₄} (hx : x 3 = 0) : lastReflection x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
      simp [EuclideanSpace.inner_single_left, hx]))

/-- The reflection reverses orientation. -/
theorem det_lastReflection :
    LinearMap.det (lastReflection.toLinearEquiv : E₄ →ₗ[ℝ] E₄) = -1 := by
  show LinearMap.det ((ℝ ∙ EuclideanSpace.single (3 : Fin 4) (1 : ℝ))ᗮ.reflection.toLinearMap) = -1
  rw [Submodule.det_reflection]
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one]

/-- The contraction of space onto a ball commutes with linear isometries. -/
theorem univBall_apply_isometry {R : ℝ} (hR : 0 < R) (A : E₄ ≃ₗᵢ[ℝ] E₄) (v : E₄) :
    OpenPartialHomeomorph.univBall (0 : E₄) R (A v) =
      A (OpenPartialHomeomorph.univBall (0 : E₄) R v) := by
  simp [OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hR, A.norm_map]

/-- **An embedded germ is straightened inside a ball.** If `h` embeds a ball about the origin with
`h 0` in the ball of radius `R`, a diffeomorphism fixed off that ball carries `h` to the identity
near the origin, up to a linear isometry that fixes the hyperplane `x₃ = 0`. -/
theorem exists_straighten {h : E₄ → E₄} {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hh : ContDiffOn ℝ ∞ h (ball 0 s)) (hi : InjOn h (ball 0 s))
    (hd : ∀ x ∈ ball (0 : E₄) s, Bijective (fderiv ℝ h x)) (h0 : h 0 ∈ ball (0 : E₄) R) :
    ∃ (Φ : E₄ ≃ₘ[ℝ] E₄) (A : E₄ ≃ₗᵢ[ℝ] E₄) (r : ℝ), 0 < r ∧
      (∀ x, x 3 = 0 → A x = x) ∧ (∀ x, R < ‖x‖ → Φ x = x) ∧
      ∀ x, ‖x‖ < r → Φ (h (A x)) = x := by
  set b := OpenPartialHomeomorph.univBall (0 : E₄) R with hbdef
  have hbs : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  have hbsymm : ContDiffOn ℝ ∞ b.symm (ball 0 R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hbmem : ∀ v, b v ∈ ball (0 : E₄) R := fun v => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : E₄) hR]
    exact b.map_source (by simp [b])
  have hbsource : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbr : ∀ y ∈ ball (0 : E₄) R, b (b.symm y) = y := fun y hy =>
    b.right_inv (by rwa [hbdef, OpenPartialHomeomorph.univBall_target _ hR])
  have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hbinj : Injective b := fun v w e => b.injOn (by simp [hbsource]) (by simp [hbsource]) e
  have hbloc : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ b := fun v =>
    ⟨Manifold.partialDiffeomorphUnivBall (0 : E₄) hR, by simp [Manifold.partialDiffeomorphUnivBall],
      fun _ _ => rfl⟩
  have hbd : ∀ v, Bijective (fderiv ℝ b v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact ((hbloc v).mfderivToContinuousLinearEquiv (by simp)).bijective
  -- a small copy of the ball is carried into the ball
  obtain ⟨t, ht, hts⟩ : ∃ t, 0 < t ∧ ∀ x, ‖x‖ < t →
    x ∈ ball (0 : E₄) s ∧ h x ∈ ball (0 : E₄) R := by
    have h0s : (0 : E₄) ∈ ball (0 : E₄) s := mem_ball_self hs
    obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem (isOpen_ball.mem_nhds h0s)
        ((hh.continuousOn.continuousAt (isOpen_ball.mem_nhds h0s)).preimage_mem_nhds
          (isOpen_ball.mem_nhds h0)))
    exact ⟨t, ht, fun x hx => hsub (mem_ball_zero_iff.2 hx)⟩
  set σ : ℝ := min 1 (t / R) with hσdef
  have hσ : 0 < σ := lt_min one_pos (div_pos ht hR)
  have hσv : ∀ (A : E₄ ≃ₗᵢ[ℝ] E₄) (v : E₄), ‖σ • b (A v)‖ < t := fun A v => by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    have h1 := mem_ball_zero_iff.1 (hbmem (A v))
    calc σ * ‖b (A v)‖ < σ * R := mul_lt_mul_of_pos_left h1 hσ
      _ ≤ t / R * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
      _ = t := div_mul_cancel₀ t hR.ne'
  set f : E₄ → E₄ := fun v => b.symm (h (σ • b v)) with hfdef
  have hmem : ∀ v, σ • b v ∈ ball (0 : E₄) s ∧ h (σ • b v) ∈ ball (0 : E₄) R := fun v =>
    hts _ (hσv (LinearIsometryEquiv.refl ℝ _) v)
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.1
    (hbsymm.comp (hh.comp (f := fun v => σ • b v) (hbs.const_smul σ).contDiffOn
      fun v _ => (hmem v).1)
      fun v _ => (hmem v).2)
  have hfi : Injective f := fun v w e => hbinj (smul_right_injective E₄ hσ.ne'
    (hi (hmem v).1 (hmem w).1 ((hbr _ (hmem v).2).symm.trans
      ((congrArg b e).trans (hbr _ (hmem w).2)))))
  have hbf : ∀ v, b (f v) = h (σ • b v) := fun v => hbr _ (hmem v).2
  have hfd : ∀ v, Bijective (fderiv ℝ f v) := fun v => by
    have h1 : HasFDerivAt (fun v => b (f v))
        ((fderiv ℝ b (f v)).comp (fderiv ℝ f v)) v :=
      ((hbs.differentiable (by simp) _).hasFDerivAt).comp
        v (hf.differentiable (by simp) v).hasFDerivAt
    have h2 : HasFDerivAt (fun v => h (σ • b v))
        ((fderiv ℝ h (σ • b v)).comp (σ • fderiv ℝ b v)) v :=
      ((hh.contDiffAt (isOpen_ball.mem_nhds (hmem v).1)).differentiableAt
        (by simp)).hasFDerivAt.comp
        v ((hbs.differentiable (by simp) v).hasFDerivAt.const_smul σ)
    rw [show (fun v => b (f v)) = fun v => h (σ • b v) from funext hbf] at h1
    have h3 := congrArg (fun L : E₄ →L[ℝ] E₄ => ⇑L) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp] at h3
    refine ((hbd (f v)).of_comp_iff' _).1 ?_
    rw [h3]
    exact (hd _ (hmem v).1).comp ((Homeomorph.smulOfNeZero σ hσ.ne').bijective.comp (hbd v))
  -- one of the two orientations is positive
  obtain ⟨A, hA, hdet⟩ : ∃ A : E₄ ≃ₗᵢ[ℝ] E₄, (∀ x, x 3 = 0 → A x = x) ∧
      0 < (fderiv ℝ (fun v => f (A v)) 0).det := by
    have hne : (fderiv ℝ f 0).det ≠ 0 :=
      (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap (hfd 0)).isUnit_det'.ne_zero
    rcases hne.lt_or_gt with hneg | hpos
    · refine ⟨lastReflection, fun x hx => lastReflection_of_apply_eq_zero hx, ?_⟩
      have h1 : fderiv ℝ (fun v => f (lastReflection v)) 0 =
          (fderiv ℝ f 0).comp (lastReflection.toContinuousLinearEquiv : E₄ →L[ℝ] E₄) := by
        refine HasFDerivAt.fderiv ?_
        have := (hf.differentiable (by simp) (lastReflection 0)).hasFDerivAt.comp (0 : E₄)
          lastReflection.toContinuousLinearEquiv.hasFDerivAt
        rw [map_zero] at this
        exact this
      rw [h1]
      show 0 < LinearMap.det ((fderiv ℝ f 0).toLinearMap.comp
        (lastReflection.toLinearEquiv : E₄ →ₗ[ℝ] E₄))
      rw [LinearMap.det_comp, det_lastReflection]
      change (fderiv ℝ f 0).toLinearMap.det < 0 at hneg
      linarith
    · exact ⟨LinearIsometryEquiv.refl ℝ _, fun x _ => rfl, hpos⟩
  have hfA : ContDiff ℝ ∞ fun v => f (A v) := hf.comp A.toContinuousLinearEquiv.contDiff
  obtain ⟨g, C, hC, hgC, hg⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    isOpen_univ (subset_univ _) hfA.contDiffOn (hfi.comp A.injective).injOn
    (fun v _ => by
      rw [show (fun v => f (A v)) = f ∘ A.toContinuousLinearEquiv from rfl,
        fderiv_comp v (hf.differentiable (by simp) _) A.toContinuousLinearEquiv.differentiableAt,
        ContinuousLinearEquiv.fderiv, ContinuousLinearMap.coe_comp]
      exact (hfd _).comp A.bijective) hdet
  obtain ⟨G, -, hG, hGout⟩ :=
    Manifold.exists_diffeomorph_extend_ball hbloc hbinj g hC hgC
  have hcl : ∀ v ∈ closedBall (0 : E₄) 1, G (b v) = h (A (σ • b v)) := fun v hv => by
    rw [hG, hg v hv, hbf, univBall_apply_isometry hR, map_smul]
  obtain ⟨r', hr', hr'b⟩ : ∃ r', 0 < r' ∧ ∀ y, ‖y‖ ≤ r' → ∃ v ∈ closedBall (0 : E₄) 1, b v = y := by
    have hopen : IsOpen (b '' ball 0 1) :=
      b.isOpen_image_of_subset_source isOpen_ball (by simp [hbsource])
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 hopen 0 ⟨0, mem_ball_self one_pos, hb0⟩
    refine ⟨e / 2, half_pos he, fun y hy => ?_⟩
    obtain ⟨v, hv, hvy⟩ := hsub (mem_ball_zero_iff.2 (by linarith) : y ∈ ball (0 : E₄) e)
    exact ⟨v, ball_subset_closedBall hv, hvy⟩
  set a := min r' (R / 2) with hadef
  have ha : 0 < a := lt_min hr' (half_pos hR)
  obtain ⟨c, hc, hcout⟩ := Port.exists_radialContraction (n := 4) ha.le
    ((min_le_right r' (R / 2)).trans_lt (half_lt_self hR)) hσ (min_le_left _ _)
  refine ⟨G.symm.trans c, A, σ * a, mul_pos hσ ha, hA, fun x hx => ?_, fun x hx => ?_⟩
  · have hxG : G x = x := hGout x fun ⟨v, _, hv⟩ => by
      have := mem_ball_zero_iff.1 (hv ▸ hbmem v)
      linarith
    show c (G.symm x) = x
    rw [show G.symm x = x by conv_lhs => rw [← hxG, Diffeomorph.symm_apply_apply]]
    exact hcout x fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hx)
  · have hy : ‖σ⁻¹ • x‖ ≤ a := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, inv_mul_le_iff₀ hσ]
      exact hx.le
    obtain ⟨v, hv, hvy⟩ := hr'b _ (hy.trans (min_le_left _ _))
    have h1 := hcl v hv
    rw [hvy, smul_inv_smul₀ hσ.ne'] at h1
    show c (G.symm (h (A x))) = x
    rw [← h1, Diffeomorph.symm_apply_apply, hc _ (mem_closedBall_zero_iff.2 hy),
      smul_inv_smul₀ hσ.ne']

/-- A point of the coordinate plane. -/
theorem complexCoords_symm_plane (z : ℂ) :
    complexCoords.symm (z, 0) = !₂[z.re, z.im, 0, 0] := by
  show !₂[z.re, z.im, (0 : ℂ).re, (0 : ℂ).im] = _
  simp

/-- The coordinate plane is embedded isometrically. -/
theorem norm_complexCoords_symm_plane (z : ℂ) : ‖complexCoords.symm (z, 0)‖ = ‖z‖ := by
  rw [complexCoords_symm_plane, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp [Fin.sum_univ_four]

/-- **A slice knot bounds a plane with a straight centre.** -/
theorem exists_centred_plane {K : Link (𝓡 3) S₃ 1} (hK : IsSlice K) :
    ∃ (D : ℂ → E₄) (R r : ℝ), 0 < R ∧ R < 1 ∧ 0 < r ∧ r ≤ R ∧ ContDiff ℝ ∞ D ∧ Injective D ∧
      (∀ z, Injective (fderiv ℝ D z)) ∧ (∀ z, ‖z‖ ≤ R → ‖D z‖ ≤ R) ∧
      (∀ (ρ θ : ℝ), R < ρ → D (ρ • (Circle.exp θ : ℂ)) = ρ • (K 0 θ : E₄)) ∧
      ∀ z, ‖z‖ < r → D z = complexCoords.symm (z, 0) := by
  obtain ⟨E⟩ := hK.nonempty_conicalTube
  set R := 1 - E.δ / 2 with hRdef
  have hδ := E.δ_pos
  have hδ1 := E.δ_lt_one
  have hdom : ∀ x ∈ ball (0 : E₄) (1 / 2),
      complexCoords x ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1 := fun x hx => by
    refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
    have h2 : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa using PiLp.norm_apply_le x i
    have hx' := mem_ball_zero_iff.1 hx
    have : ‖(complexCoords x).2‖ ≤ |x 2| + |x 3| := Complex.norm_le_abs_re_add_abs_im _
    linarith [h2 2, h2 3]
  have ho : IsOpen ((univ : Set ℂ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hE0 : ‖E.toFun (complexCoords (0 : E₄))‖ ≤ 1 - E.δ := by
    rw [map_zero]
    exact E.norm_le 0 0 (by simp [hδ1.le]) (by simp)
  obtain ⟨Φ, A, r, hr, hA, hΦout, hΦ⟩ := exists_straighten (h := fun x => E.toFun (complexCoords x))
    (R := R) (s := 1 / 2) (by linarith) (by norm_num)
    (E.contDiffOn.comp complexCoords.contDiff.contDiffOn hdom)
    (fun x hx y hy e => complexCoords.injective (E.injOn (hdom x hx) (hdom y hy) e))
    (fun x hx => by
      rw [show (fun x => E.toFun (complexCoords x)) = E.toFun ∘ complexCoords from rfl,
        fderiv_comp x ((E.contDiffOn.contDiffAt (ho.mem_nhds (hdom x hx))).differentiableAt
          (by simp))
          complexCoords.differentiableAt, ContinuousLinearEquiv.fderiv,
        ContinuousLinearMap.coe_comp]
      exact (E.bijective_fderiv _ (hdom x hx)).comp complexCoords.bijective)
    (mem_ball_zero_iff.2 (by linarith))
  have hmem : ∀ z : ℂ, (z, (0 : ℂ)) ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) 1 := fun z =>
    ⟨mem_univ _, mem_ball_self one_pos⟩
  have hΦs : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 Φ.contMDiff
  have hEplane : ContDiff ℝ ∞ fun z : ℂ => E.toFun (z, 0) := contDiffOn_univ.1
    (E.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z _ => hmem z)
  have hcone : ∀ z : ℂ, R < ‖z‖ → ‖E.toFun (z, 0)‖ = ‖z‖ := fun z hz =>
    E.norm_apply (by linarith) (by simp)
  refine ⟨fun z => Φ (E.toFun (z, 0)), R, min r R, by linarith, by linarith,
    lt_min hr (by linarith), min_le_right _ _, hΦs.comp hEplane,
    fun z w e => (Prod.ext_iff.1 (E.injOn (hmem z) (hmem w) (Φ.injective e))).1, fun z => ?_,
    fun z hz => ?_, fun ρ θ hρ => ?_, fun z hz => ?_⟩
  · rw [show (fun z : ℂ => Φ (E.toFun (z, 0))) = ⇑Φ ∘ fun z : ℂ => E.toFun (z, 0) from rfl,
      fderiv_comp z (hΦs.differentiable (by simp) _) (hEplane.differentiable (by simp) z),
      ContinuousLinearMap.coe_comp]
    refine Injective.comp ?_ ?_
    · rw [← mfderiv_eq_fderiv]
      exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
    · have h1 : HasFDerivAt (fun z : ℂ => E.toFun (z, 0))
          ((fderiv ℝ E.toFun (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) z :=
        ((E.contDiffOn.contDiffAt (ho.mem_nhds (hmem z))).differentiableAt
          (by simp)).hasFDerivAt.comp
          z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z))
      rw [h1.fderiv, ContinuousLinearMap.coe_comp]
      exact (E.bijective_fderiv _ (hmem z)).injective.comp LinearMap.inl_injective
  · have h1 : ‖E.toFun (z, 0)‖ ≤ R := by
      rcases le_or_gt ‖z‖ (1 - E.δ) with h | h
      · linarith [E.norm_le z 0 h (by simp)]
      · rw [E.norm_apply h.le (by simp)]
        exact hz
    by_contra hlt
    have h2 := Φ.injective (hΦout _ (not_le.1 hlt))
    exact hlt ((congrArg norm h2).trans_le h1)
  · have hρ0 : 0 < ρ := by linarith
    have hn : ‖ρ • (Circle.exp θ : ℂ)‖ = ρ := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ0.le]
    have h := E.radial (ρ • (Circle.exp θ : ℂ)) 0 (by linarith) (by simp)
    rw [hn, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul, E.rim θ 0 (by simp), mul_zero,
      E.tube.core] at h
    show Φ _ = _
    rw [h, hΦout]
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
    exact hρ
  · show Φ (E.toFun (z, 0)) = _
    have hx3 : (complexCoords.symm (z, (0 : ℂ))) 3 = 0 := by rw [complexCoords_symm_plane]; rfl
    have h := hΦ (complexCoords.symm (z, 0)) (by
      rw [norm_complexCoords_symm_plane]; exact hz.trans_le (min_le_left _ _))
    rwa [hA _ hx3, ContinuousLinearEquiv.apply_symm_apply] at h

/-- **A slice knot is concordant to the unknot.** -/
theorem concordant_unknot_of_isSlice {K : Link (𝓡 3) S₃ 1} (hK : IsSlice K) :
    Concordant K unknot.toSphere := by
  obtain ⟨D, R, r, hR, hR1, hr, hrR, hD, hDi, hDd, hDle, hDout, hD0⟩ := exists_centred_plane hK
  have hD00 : D 0 = 0 := by
    rw [hD0 0 (by simpa using hr)]
    exact map_zero _
  have hne : ∀ z : ℂ, z ≠ 0 → D z ≠ 0 := fun z hz h => hz (hDi (h.trans hD00.symm))
  -- the radius of the small circle
  obtain ⟨m, hm, hmle⟩ : ∃ m, 0 < m ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → m ≤ ‖D z‖ := by
    have hc : IsCompact ({z : ℂ | r ≤ ‖z‖} ∩ closedBall 0 1) :=
      (isCompact_closedBall 0 1).inter_left (isClosed_le continuous_const continuous_norm)
    obtain ⟨z₀, hz₀, hmin⟩ := hc.exists_isMinOn
      ⟨1, by simpa using hrR.trans hR1.le, by simp⟩ hD.continuous.norm.continuousOn
    exact ⟨‖D z₀‖, norm_pos_iff.2 (hne z₀ (norm_pos_iff.1 (hr.trans_le hz₀.1))),
      fun z h1 h2 => hmin ⟨h1, mem_closedBall_zero_iff.2 h2⟩⟩
  set ρ₀ := min r m / 2 with hρdef
  have hρ : 0 < ρ₀ := half_pos (lt_min hr hm)
  have hρr : ρ₀ < r := (half_lt_self (lt_min hr hm)).trans_le (min_le_left _ _)
  have hρm : ρ₀ < m := (half_lt_self (lt_min hr hm)).trans_le (min_le_right _ _)
  set a := Real.log ρ₀ with hadef
  have ha : a < 0 := Real.log_neg hρ (by linarith)
  set q : ℝ × ℝ → ℂ := fun p => Real.exp (a * p.2) • (Circle.exp p.1 : ℂ) with hqdef
  have hqexp : q = fun p => Complex.exp (((a * p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) := by
    funext p
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← Circle.coe_exp]
    exact Complex.real_smul
  have hqs : ContDiff ℝ ∞ q := by
    rw [hqexp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  have hqn : ∀ p, ‖q p‖ = Real.exp (a * p.2) := fun p => by
    rw [hqdef, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hqne : ∀ p, q p ≠ 0 := fun p => norm_pos_iff.1 (by rw [hqn]; exact Real.exp_pos _)
  set V : ℝ × ℝ → E₄ := fun p => D (q p) with hVdef
  have hV : ContDiff ℝ ∞ V := hD.comp hqs
  have hVne : ∀ p, V p ≠ 0 := fun p => hne _ (hqne p)
  have hVn : ∀ p, ‖(‖V p‖⁻¹ • V p)‖ = 1 := fun p => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hVne p))]
  set F : ℝ × ℝ → S₃ × ℝ := fun p =>
    (⟨‖V p‖⁻¹ • V p, mem_sphere_zero_iff_norm.2 (hVn p)⟩, Real.log ‖V p‖ / a) with hFdef
  set P : S₃ × ℝ → E₄ := fun y => Real.exp (a * y.2) • (y.1 : E₄) with hPdef
  have hPF : P ∘ F = V := by
    funext p
    show Real.exp (a * (Real.log ‖V p‖ / a)) • (‖V p‖⁻¹ • V p) = V p
    rw [mul_div_cancel₀ _ ha.ne, Real.exp_log (norm_pos_iff.2 (hVne p)), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hVne p)), one_smul]
  have : Fact (Module.finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ F := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (ContMDiff.codRestrict_sphere (n := 3)
      (((hV.norm ℝ hVne).inv fun p => norm_ne_zero_iff.2 (hVne p)).smul hV).contMDiff _).prodMk
      (((hV.norm ℝ hVne).log fun p => norm_ne_zero_iff.2 (hVne p)).div_const a).contMDiff
  -- the values near the ends
  have hlogexp : ∀ x : ℝ, Real.log (Real.exp (a * x)) / a = x := fun x => by
    rw [Real.log_exp, mul_div_cancel_left₀ x ha.ne]
  have hmk : ∀ (p : ℝ × ℝ) (X : S₃) (u : ℝ), V p = Real.exp (a * u) • (X : E₄) → F p = (X, u) := by
    intro p X u h
    have hn : ‖V p‖ = Real.exp (a * u) := by
      rw [h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ‖V p‖⁻¹ • V p = X
      rw [hn, h, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
    · show Real.log ‖V p‖ / a = u
      rw [hn, hlogexp]
  have hlow : Real.log R / a > 0 := div_pos_of_neg_of_neg (Real.log_neg hR hR1) ha
  have hhigh : Real.log r / a < 1 := by
    rw [div_lt_one_of_neg ha]
    exact Real.log_lt_log hρ hρr
  have hexp_lt : ∀ {x y : ℝ}, 0 < y → x < Real.log y / a → y < Real.exp (a * x) :=
    fun {x y} hy h => by
    rw [lt_div_iff_of_neg ha] at h
    rw [← Real.exp_log hy]
    exact Real.exp_lt_exp.2 (by linarith)
  have hbefore : ∀ t u, u < Real.log R / a → F (t, u) = (K 0 t, u) := fun t u hu =>
    hmk _ _ _ (hDout _ t (hexp_lt hR hu))
  have hafter : ∀ t u, Real.log r / a < u → F (t, u) = (unknot.toSphere 0 t, u) := fun t u hu => by
    refine hmk _ _ _ ?_
    have h1 : ‖q (t, u)‖ < r := by
      rw [hqn, ← Real.exp_log hr]
      rw [div_lt_iff_of_neg ha] at hu
      exact Real.exp_lt_exp.2 (by linarith)
    rw [hVdef, ← Surgery.Unknot.greatCircle_eq_unknot_toSphere, Knot.SphereTube.coe_greatCircle]
    show D (q (t, u)) = _
    rw [hD0 _ h1, complexCoords_symm_plane, hqdef]
    ext i
    fin_cases i <;> simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  refine ⟨F, hFs, fun t u => ?_, ⟨_, hlow, hbefore⟩,
    ⟨1 - Real.log r / a, by linarith, fun t u hu => hafter t u (by linarith)⟩,
    fun t u h0 h1 => ?_, fun s t u v h => ?_, fun p => ?_⟩
  · have hq2 : q (t + 2 * Real.pi, u) = q (t, u) := by
      simp only [hqdef, Circle.exp_add_two_pi]
    simp only [hFdef, hVdef, hq2]
  · have hlt1 : ‖q (t, u)‖ < 1 := by
      rw [hqn, Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos ha h0
    have hgt : ρ₀ < ‖q (t, u)‖ := by
      rw [hqn, ← Real.exp_log hρ]
      exact Real.exp_lt_exp.2 (by nlinarith)
    have hV1 : ρ₀ < ‖V (t, u)‖ ∧ ‖V (t, u)‖ < 1 := by
      refine ⟨?_, ?_⟩
      · rcases lt_or_ge ‖q (t, u)‖ r with h | h
        · rw [hVdef]
          show ρ₀ < ‖D (q (t, u))‖
          rwa [hD0 _ h, norm_complexCoords_symm_plane]
        · exact hρm.trans_le (hmle _ h hlt1.le)
      · rcases le_or_gt ‖q (t, u)‖ R with h | h
        · exact (hDle _ h).trans_lt hR1
        · show ‖D (q (t, u))‖ < 1
          rw [hqn] at h hlt1
          rw [hqdef, hDout _ t h, norm_smul, norm_eq_of_mem_sphere, mul_one,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact hlt1
    show 0 < Real.log ‖V (t, u)‖ / a ∧ Real.log ‖V (t, u)‖ / a < 1
    refine ⟨div_pos_of_neg_of_neg (Real.log_neg (hρ.trans hV1.1) hV1.2) ha, ?_⟩
    rw [div_lt_one_of_neg ha]
    exact Real.log_lt_log hρ hV1.1
  · have hq2 : q (s, u) = q (t, v) := hDi (by
      have := congrArg P h
      rwa [← Function.comp_apply (f := P), ← Function.comp_apply (f := P), hPF] at this)
    have huv : u = v := by
      have := congrArg norm hq2
      rw [hqn, hqn, Real.exp_eq_exp] at this
      exact mul_left_cancel₀ ha.ne this
    subst huv
    have hc : Circle.exp s = Circle.exp t :=
      Circle.ext (smul_right_injective ℂ (Real.exp_pos (a * u)).ne' hq2)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hc
    exact ⟨rfl, k, by rw [hk]; ring⟩
  · have hP : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ P :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)
    have hVd : Injective (fderiv ℝ V p) := by
      rw [show V = D ∘ q from rfl, fderiv_comp p (hD.differentiable (by simp) _)
        (hqs.differentiable (by simp) p), ContinuousLinearMap.coe_comp]
      refine (hDd _).comp ?_
      rw [hqexp]
      have hq' : HasFDerivAt (fun p : ℝ × ℝ => ((a * p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
          (Complex.ofRealCLM.comp (a • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd.const_mul a)).add
          ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const Complex.I)
      refine ((congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => ⇑L)
        ((Complex.hasDerivAt_exp _).comp_hasFDerivAt p hq').fderiv).symm ▸ ?_ :
        Injective ⇑(fderiv ℝ (Complex.exp ∘ fun p : ℝ × ℝ =>
          ((a * p.2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) p))
      intro v w e
      have e' := smul_right_injective ℂ (Complex.exp_ne_zero _) e
      simp [Complex.ext_iff] at e'
      exact Prod.ext e'.2 (e'.1.resolve_right ha.ne)
    have hd := mfderiv_comp p ((hP (F p)).mdifferentiableAt (by simp))
      ((hFs p).mdifferentiableAt (by simp))
    rw [hPF] at hd
    refine Injective.of_comp (f := mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) P (F p)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hd]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact hVd

end FarTopology.Rank

end
