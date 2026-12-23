import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.BallFilling
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SphereCollar
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.TorusCube
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Capping the torus without a cube

The torus without a cube, smoothed by a local homeomorphism to space, has a smooth sphere about
the cube which bounds a ball in the torus; a radial chart of that ball makes the torus a smooth
oriented manifold in which the map to space is unchanged near the coordinate planes.

## Main results

* `Canon.Smoothing.exists_torusStructure`
-/

noncomputable section

open Set Filter Metric Function Topology TopologicalSpace Module
open scoped Manifold ContDiff
open Canon.Manifold.RadialCollar (direction coe_direction contMDiffOn_direction)

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space without the origin is the product of the sphere with the line, by direction and
logarithm of the norm. -/
theorem isLocalDiffeomorphAt_polar {x : E3} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun y : E3 => (direction y, Real.log ‖y‖)) x := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨
    { toFun := fun y => (direction y, Real.log ‖y‖)
      invFun := fun q => Real.exp q.2 • (q.1 : E3)
      source := {0}ᶜ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun q _ =>
        smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)
      left_inv' := fun y (hy : y ≠ 0) => by
        rw [Real.exp_log (norm_pos_iff.2 hy), coe_direction hy,
          smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
      right_inv' := fun q _ => by
        have hn : ‖Real.exp q.2 • (q.1 : E3)‖ = Real.exp q.2 := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Prod.ext (Subtype.ext ?_) (by simp only [hn, Real.log_exp])
        rw [coe_direction (smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)), hn,
          inv_smul_smul₀ (Real.exp_pos _).ne']
      open_source := isOpen_compl_singleton
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiffOn_direction.prodMk fun y (hy : y ≠ 0) =>
        ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn }, hx, fun _ _ => rfl⟩

/-- The shell outside the ball of radius `r` is the product of the sphere with the line. -/
theorem exists_shell_homeomorph {r : ℝ} (hr : 0 ≤ r) :
    ∃ sh : UnitSphere 2 × ℝ ≃ₜ {x : E3 | r < ‖x‖},
      ∀ q, (sh q : E3) = (r + Real.exp q.2) • (q.1 : E3) := by
  have hne : ∀ x : {x : E3 | r < ‖x‖}, (x : E3) ≠ 0 := fun x h => by
    have h' : r < ‖(x : E3)‖ := x.2
    rw [h, norm_zero] at h'
    exact h'.not_ge hr
  have hn : ∀ q : UnitSphere 2 × ℝ, ‖(r + Real.exp q.2) • (q.1 : E3)‖ = r + Real.exp q.2 :=
    fun q => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (add_nonneg hr (Real.exp_pos _).le)]
  exact ⟨
    { toFun := fun q => ⟨(r + Real.exp q.2) • (q.1 : E3),
        show r < ‖_‖ by rw [hn]; linarith [Real.exp_pos q.2]⟩
      invFun := fun x => (direction x, Real.log (‖(x : E3)‖ - r))
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) (by simp only [hn, add_sub_cancel_left, Real.log_exp])
        have h : (0 : ℝ) < r + Real.exp q.2 := add_pos_of_nonneg_of_pos hr (Real.exp_pos _)
        rw [coe_direction (smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere q.1)), hn,
          inv_smul_smul₀ h.ne']
      right_inv := fun x => Subtype.ext (by
        show (r + Real.exp (Real.log (‖(x : E3)‖ - r))) • (direction x : E3) = x
        rw [Real.exp_log (sub_pos.2 x.2), add_sub_cancel, coe_direction (hne x),
          smul_inv_smul₀ (norm_ne_zero_iff.2 (hne x))])
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun :=
        (contMDiffOn_direction.continuousOn.comp_continuous continuous_subtype_val hne).prodMk
          ((continuous_norm.comp continuous_subtype_val).sub continuous_const |>.log
            fun x => (sub_pos.2 x.2).ne') }, fun _ => rfl⟩

/-- A local diffeomorphism of a connected open set of space is made orientation preserving by a
linear isometry. -/
theorem exists_isometry_det_pos {g : E3 → E3} {D : Set E3} (hD : IsOpen D)
    (hDc : IsPreconnected D) (hDL : ∀ (L : E3 ≃ₗᵢ[ℝ] E3) x, x ∈ D → L x ∈ D)
    (hg : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) :
    ∃ L : E3 ≃ₗᵢ[ℝ] E3, ∀ x ∈ D, 0 < (fderiv ℝ (g ∘ L) x).det := by
  have hs : ContDiffOn ℝ ∞ g D := fun x hx =>
    (hg x hx).contMDiffAt.contDiffAt.contDiffWithinAt
  have hne : ∀ x ∈ D, (fderiv ℝ g x).det ≠ 0 := fun x hx => by
    have hb : Bijective (fderiv ℝ g x) := by
      have := bijective_differential (hg x hx) (by simp)
      rwa [differential, mfderiv_eq_fderiv] at this
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ hb)).ne_zero
  have hc : ContinuousOn (fun x => (fderiv ℝ g x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hs.continuousOn_fderiv_of_isOpen hD (by simp))
  have hsign : ∀ x ∈ D, ∀ y ∈ D, 0 < (fderiv ℝ g x).det → 0 < (fderiv ℝ g y).det := by
    intro x hx y hy hpx
    by_contra hn
    obtain ⟨z, hz, hz0⟩ := hDc.intermediate_value hy hx hc ⟨not_lt.1 hn, hpx.le⟩
    exact hne z hz hz0
  by_cases hpos : ∀ x ∈ D, 0 < (fderiv ℝ g x).det
  · exact ⟨.refl ℝ E3, fun x hx => hpos x hx⟩
  push Not at hpos
  obtain ⟨x₀, hx₀, hx₀n⟩ := hpos
  let v : E3 := EuclideanSpace.single 0 1
  refine ⟨(ℝ ∙ v)ᗮ.reflection, fun x hx => ?_⟩
  set L := (ℝ ∙ v)ᗮ.reflection
  have hL : LinearMap.det L.toLinearEquiv.toLinearMap < 0 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp [v])]
    norm_num
  have hLx : (fderiv ℝ g (L x)).det < 0 :=
    lt_of_le_of_ne (le_of_not_gt fun h => hx₀n.not_gt (hsign _ (hDL L x hx) _ hx₀ h))
      (hne _ (hDL L x hx))
  rw [show fderiv ℝ (g ∘ L) x =
      (fderiv ℝ g (L x)).comp (L.toContinuousLinearEquiv : E3 →L[ℝ] E3) from
    ((((hs.contDiffAt (hD.mem_nhds (hDL L x hx))).differentiableAt (by simp)).hasFDerivAt).comp x
      (L.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt).fderiv,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos_of_neg_of_neg hLx hL

/-- The outside of a ball about the origin of space is preconnected. -/
private theorem isPreconnected_norm_gt : IsPreconnected {x : E3 | 1 < ‖x‖} := by
  obtain ⟨sh, -⟩ := exists_shell_homeomorph (zero_le_one (α := ℝ))
  have hS : IsPreconnected (univ : Set (UnitSphere 2)) := by
    have : PreconnectedSpace (UnitSphere 2) := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    exact isPreconnected_univ
  have := (hS.prod (isPreconnected_univ (α := ℝ))).image _
    (continuous_subtype_val.comp sh.continuous).continuousOn
  rwa [univ_prod_univ, image_univ, sh.surjective.range_comp, Subtype.range_coe] at this

/-- A map whose composite with a positive chart has positive Jacobian preserves orientation. -/
private theorem preserves_of_comp {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    {f : E3 → X} {φ : X → E3} {k : E3 → E3} {y : E3}
    {q : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y)
    (hφ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ (f y)) (hk : φ ∘ f =ᶠ[𝓝 y] k)
    (hdet : 0 < (fderiv ℝ k y).det)
    (hq : PreservesOrientation (differential (𝓡 3) (𝓡 3) φ (f y)).toLinearMap q
      (euclideanOrientation 3)) :
    PreservesOrientation (differential (𝓡 3) (𝓡 3) f y).toLinearMap (euclideanOrientation 3) q := by
  have h : differential (𝓡 3) (𝓡 3) (φ ∘ f) y = fderiv ℝ k y := by
    rw [differential, hk.mfderiv_eq, mfderiv_eq_fderiv]
  rw [differential_comp (hφ.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))] at h
  refine hq.of_comp_left ?_
  rw [← ContinuousLinearMap.toLinearMap_comp, h, preservesOrientation_self_iff_det_pos]
  exact hdet

/-- The torus has an oriented smooth structure which, near the base point, is pulled back by an
open embedding following a periodic local diffeomorphism. -/
theorem exists_torusStructure {h : E3 → E3} (hh : IsOpenEmbedding h) {ε : ℝ} (hε : 0 < ε)
    {F : E3 → E3} (hper : ∀ x k, F (x + latticeVec k) = F x)
    (hF : ∀ x ∈ planesNhd 3 ε, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∃ (_ : ChartedSpace E3 (⊤ : Opens (FlatTorus.Space 3)))
      (_ : IsManifold (𝓡 3) ∞ (⊤ : Opens (FlatTorus.Space 3)))
      (_ : ManifoldOrientation (𝓡 3) (⊤ : Opens (FlatTorus.Space 3)))
      (χ : FlatTorus.Space 3 → E3), (∀ x, χ (FlatTorus.quot x) = h (F x)) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : (⊤ : Opens (FlatTorus.Space 3)) => χ y)
        ⟨FlatTorus.quot 0, trivial⟩ := by
  classical
  obtain ⟨ι, hι, h0ι, R, hR0, hRK⟩ := exists_cubeEmbedding hε
  obtain ⟨χ, hχ, hcharts⟩ := exists_chart_eqOn hh hper hF
  set U := FlatTorus.quot '' planesNhd 3 ε
  let A₀ : Set (OpenPartialHomeomorph (FlatTorus.Space 3) E3) :=
    {d | d.source ⊆ U ∧ EqOn d χ d.source}
  have hA₀ : ∀ d ∈ A₀, ∀ d' ∈ A₀, ∀ w ∈ d.target, d.symm w ∈ d'.source →
      (d' ∘ d.symm) =ᶠ[𝓝 w] id := fun d hd d' hd' w hw hw' => by
    filter_upwards [d.open_target.mem_nhds hw,
      (d.continuousAt_symm hw).preimage_mem_nhds (d'.open_source.mem_nhds hw')] with v hv hv'
    show d' (d.symm v) = v
    rw [hd'.2 hv', ← hd.2 (d.map_target hv), d.right_inv hv]
  -- the shell about the cube, smoothed by `χ`
  set r := R + 1
  have hr : 0 ≤ r := by linarith
  obtain ⟨sh, hsh⟩ := exists_shell_homeomorph hr
  let V : Opens (FlatTorus.Space 3) :=
    ⟨ι '' {x | r < ‖x‖}, hι.isOpenMap _ (isOpen_lt continuous_const continuous_norm)⟩
  have hVU : (V : Set (FlatTorus.Space 3)) ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hU
    obtain ⟨z, hz, hzx⟩ := hRK hU
    have := mem_closedBall_zero_iff.1 hz
    rw [hι.injective hzx] at this
    linarith [show r < ‖x‖ from hx]
  have hAU : ∀ y ∈ U, ∃ d ∈ A₀, y ∈ d.source := fun y hy =>
    let ⟨d, hyd, hdU, hd⟩ := hcharts y hy
    ⟨d, ⟨hdU, hd⟩, hyd⟩
  obtain ⟨cs, hm, hLD⟩ := exists_isManifold_of_charts (W := V) A₀ (fun y hy => hAU y (hVU hy))
    fun d hd d' hd' w hw hw' => contMDiffAt_id.congr_of_eventuallyEq (hA₀ d hd d' hd' w hw hw')
  have hχV : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : V => χ y := fun y => by
    obtain ⟨d, hd, hyd⟩ := hAU y (hVU y.2)
    refine (hLD y d hd hyd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hyd)] with z hz
    exact (hd.2 hz).symm
  let e : UnitSphere 2 × ℝ ≃ₜ V := sh.trans (hι.isEmbedding.homeomorphImage _)
  have he : ∀ q, (e q : FlatTorus.Space 3) = ι ((r + Real.exp q.2) • (q.1 : E3)) := fun q => by
    rw [← hsh]
    rfl
  have : SigmaCompactSpace V := by
    have : SecondCountableTopology (FlatTorus.Space 3) :=
      FlatTorus.isOpenQuotientMap_quot.isQuotientMap.secondCountableTopology
        FlatTorus.isOpenQuotientMap_quot.isOpenMap
    have : LocallyCompactSpace V := V.2.locallyCompactSpace
    infer_instance
  let o : ManifoldOrientation (𝓡 3) V := (standardOrientation 3).comap (fun y : V => χ y)
    (hχV.contMDiff.of_le (by simp)) fun y => bijective_differential (hχV y) (by simp)
  obtain ⟨H, c, R', hH, hend, hc, hci, hczero, hcpos, -⟩ := exists_sphereCollar o e
  -- the sphere read in space
  let p : V → E3 := fun y => sh (e.symm y)
  have hp : ∀ y : V, ι (p y) = y := fun y => by
    conv_rhs => rw [← e.apply_symm_apply y]
    rw [he, ← hsh]
  have hpemb : IsOpenEmbedding p :=
    ((isOpen_lt continuous_const continuous_norm).isOpenEmbedding_subtypeVal.comp
      sh.isOpenEmbedding).comp e.symm.isOpenEmbedding
  have hcemb : IsOpenEmbedding c := .of_continuous_injective_isOpenMap hc.contMDiff.continuous hci
    hc.isLocalHomeomorph.isOpenMap
  let G : E3 → ℝ := fun x => if hx : r < ‖x‖ then H ⟨ι x, x, hx, rfl⟩ else -1
  have hGp : ∀ y : V, G (p y) = H y := fun y => by
    have hy : r < ‖p y‖ := (sh (e.symm y)).2
    simp only [G, dif_pos hy]
    exact congrArg H (Subtype.ext (hp y))
  have hpV : ∀ x, r < ‖x‖ → ∃ y : V, p y = x := fun x hx =>
    ⟨⟨ι x, x, hx, rfl⟩, hι.injective (hp _)⟩
  have hfar : ∀ x, r + Real.exp R' ≤ ‖x‖ → G x = 1 := fun x hx => by
    obtain ⟨y, rfl⟩ := hpV x (by linarith [Real.exp_pos R'])
    have hn : ‖p y‖ = r + Real.exp (e.symm y).2 := by
      rw [show p y = _ from hsh _, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (add_nonneg hr (Real.exp_pos _).le)]
    rw [hn, add_le_add_iff_left, Real.exp_le_exp] at hx
    rw [hGp, ← e.apply_symm_apply y]
    exact (hend _ _).2 hx
  have hnear : ∀ x, ‖x‖ < r + Real.exp (-R') → G x = -1 := fun x hx => by
    by_cases hxr : r < ‖x‖
    · obtain ⟨y, rfl⟩ := hpV x hxr
      have hn : ‖p y‖ = r + Real.exp (e.symm y).2 := by
        rw [show p y = _ from hsh _, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg (add_nonneg hr (Real.exp_pos _).le)]
      rw [hn, add_lt_add_iff_left, Real.exp_lt_exp] at hx
      rw [hGp, ← e.apply_symm_apply y]
      exact (hend _ _).1 hx.le
    · exact dif_neg hxr
  have hG : Continuous G := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : ‖x‖ < r + Real.exp (-R')
    · exact (continuousAt_const (y := (-1 : ℝ))).congr (EventuallyEq.symm
        (eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx) hnear))
    · obtain ⟨y, rfl⟩ := hpV x (by linarith [Real.exp_pos (-R'), not_lt.1 hx])
      refine (hpemb.continuousAt_iff).1 ?_
      simpa only [comp_def, hGp] using hH.continuousAt
  have hzero : {x | G x = 0} = range fun u => p (c (u, 0)) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun u => ?_)
    · replace hx : G x = 0 := hx
      by_cases hxr : r < ‖x‖
      · obtain ⟨y, rfl⟩ := hpV x hxr
        rw [hGp] at hx
        obtain ⟨u, rfl⟩ := hczero.subset hx
        exact ⟨u, rfl⟩
      · simp [G, dif_neg hxr] at hx
    · exact (hGp _).trans (hczero.symm.subset ⟨u, rfl⟩)
  obtain ⟨ψ₀, hψ₀, hψ₀c, hψ₀B⟩ := exists_ball_filling (hpemb.comp hcemb) hG
    (fun u t => (hGp (c (u, t))).symm ▸ hcpos u t) hzero
    (fun x hx => (hfar x hx).symm ▸ one_pos)
  -- outside the unit ball, the ball chart differs from `χ` by a local diffeomorphism
  set D := {x : E3 | 1 < ‖x‖}
  have hDo : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hg : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z => χ (ι (ψ₀ z))) x := by
    intro x hx
    refine (((isLocalDiffeomorphAt_polar (norm_pos_iff.1 (one_pos.trans hx))).comp
      (K := 𝓡 3) (P := V) (hc _)).comp (K := 𝓡 3) (P := E3) (hχV _)).congr_of_eventuallyEq ?_
    filter_upwards [hDo.mem_nhds hx] with z hz
    show χ (ι (ψ₀ z)) = χ (c (direction z, Real.log ‖z‖))
    rw [hψ₀c z (le_of_lt hz), comp_apply, hp]
  obtain ⟨L, hL⟩ := exists_isometry_det_pos hDo isPreconnected_norm_gt
    (fun L x hx => by simpa [D] using hx) hg
  set ψ := fun x => ι (ψ₀ (L x))
  have hψ : IsOpenEmbedding ψ := (hι.comp hψ₀).comp L.toHomeomorph.isOpenEmbedding
  have hgL : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun z => χ (ψ z)) x := fun x hx =>
    (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3)
      (hg (L x) (by simpa [D] using hx))
  -- the closed ball
  set B := ψ '' closedBall 0 1
  have hBψ : B = ι '' {x | G x ≤ 0} := by
    rw [← hψ₀B, image_image, show B = (fun x => ι (ψ₀ x)) '' (L '' closedBall 0 1) from
      (image_image (fun x => ι (ψ₀ x)) L _).symm, L.image_closedBall, map_zero]
  have hB : IsClosed B := ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  have hKB : Uᶜ ⊆ B := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hRK hy
    rw [hBψ]
    refine ⟨x, ?_, rfl⟩
    show G x ≤ 0
    rw [hnear x (by linarith [mem_closedBall_zero_iff.1 hx, Real.exp_pos (-R')])]
    norm_num
  have hψD : ∀ z, ψ z ∉ B → z ∈ D := fun z hz => not_le.1 fun h =>
    hz ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
  let cap : OpenPartialHomeomorph (FlatTorus.Space 3) E3 := (hψ.toOpenPartialHomeomorph ψ).symm
  have hcap : ∀ z, cap (ψ z) = z := fun z => hψ.toOpenPartialHomeomorph_left_inv ψ
  have hcaps : ∀ {y}, y ∈ cap.source ↔ y ∈ range ψ := by simp [cap]
  let A : Set (OpenPartialHomeomorph (FlatTorus.Space 3) E3) :=
    insert cap {d ∈ A₀ | Disjoint d.source B}
  have hAB : ∀ y ∉ B, ∃ d ∈ A₀, Disjoint d.source B ∧ y ∈ d.source := fun y hy => by
    obtain ⟨d, ⟨hdU, hd⟩, hyd⟩ := hAU y (not_not.1 fun hU => hy (hKB hU))
    exact ⟨d.restrOpen Bᶜ hB.isOpen_compl, ⟨inter_subset_left.trans hdU, fun z hz => hd hz.1⟩,
      disjoint_compl_left.mono_left inter_subset_right, hyd, hy⟩
  -- transition maps
  have hcd : ∀ d ∈ A₀, Disjoint d.source B → ∀ z, ψ z ∈ d.source →
      z ∈ D ∧ (fun v => d (ψ v)) =ᶠ[𝓝 z] fun v => χ (ψ v) := fun d hd hdB z hz =>
    ⟨hψD z fun hzB => hdB.ne_of_mem hz hzB rfl,
      eventually_of_mem (hψ.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hz))
        fun v hv => hd.2 hv⟩
  obtain ⟨cs', hm', hLD'⟩ := exists_isManifold_of_charts (W := ⊤) A
    (fun y _ => by
      by_cases hy : y ∈ B
      · exact ⟨cap, mem_insert _ _, hcaps.2 (image_subset_range _ _ hy)⟩
      · obtain ⟨d, hd, hdB, hyd⟩ := hAB y hy
        exact ⟨d, mem_insert_of_mem _ ⟨hd, hdB⟩, hyd⟩)
    (by
      rintro d (rfl | ⟨hd, hdB⟩) d' (rfl | ⟨hd', hd'B⟩) w hw hw'
      · exact contMDiffAt_id.congr_of_eventuallyEq
          (eventually_of_mem (cap.open_target.mem_nhds hw) fun v hv => cap.right_inv hv)
      · obtain ⟨hwD, hev⟩ := hcd d' hd' hd'B w hw'
        exact ((hgL w hwD).contMDiffAt).congr_of_eventuallyEq hev
      · obtain ⟨z, hz⟩ := hcaps.1 hw'
        obtain ⟨hzD, hev⟩ := hcd d hd hdB z (hz ▸ d.map_target hw)
        obtain ⟨Φ, hzΦ, hΦ⟩ := hgL z hzD
        have hwz : Φ z = w := by
          rw [← hΦ hzΦ]
          show χ (ψ z) = w
          rw [← show d (ψ z) = χ (ψ z) from hev.self_of_nhds, hz, d.right_inv hw]
        have ht : Φ.target ∈ 𝓝 w :=
          Φ.open_target.mem_nhds (hwz ▸ Φ.map_source hzΦ)
        refine (Φ.contMDiffOn_invFun.contMDiffAt ht).congr_of_eventuallyEq ?_
        have hev' : ∀ᶠ v in 𝓝 (Φ.symm w), ψ v ∈ d.source := by
          rw [← hwz, show Φ.symm (Φ z) = z from Φ.left_inv hzΦ]
          exact hψ.continuous.continuousAt.preimage_mem_nhds
            (d.open_source.mem_nhds (hz ▸ d.map_target hw))
        filter_upwards [ht, ((Φ.contMDiffOn_invFun.continuousOn.continuousAt ht).eventually hev')]
          with v hv hv'
        have hdv : d (ψ (Φ.symm v)) = v :=
          (hd.2 hv').trans ((hΦ (Φ.map_target hv)).trans (Φ.right_inv hv))
        show cap (d.symm v) = Φ.symm v
        have hds : d.symm v = ψ (Φ.symm v) :=
          (congrArg d.symm hdv).symm.trans (d.left_inv hv')
        exact (congrArg cap hds).trans (hcap _)
      · exact contMDiffAt_id.congr_of_eventuallyEq (hA₀ d hd d' hd' w hw hw'))
  let X := (⊤ : Opens (FlatTorus.Space 3))
  let χX : X → E3 := fun y => χ y
  let capX : X → E3 := fun y => cap y
  have hχX : ∀ y : X, (y : FlatTorus.Space 3) ∉ B →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χX y := fun y hy => by
    obtain ⟨d, hd, hdB, hyd⟩ := hAB y hy
    refine (hLD' y d (mem_insert_of_mem _ ⟨hd, hdB⟩) hyd).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hyd)] with z hz
    exact (hd.2 hz).symm
  have hcapX : ∀ y : X, (y : FlatTorus.Space 3) ∈ range ψ →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ capX y := fun y hy =>
    hLD' y cap (mem_insert _ _) (hcaps.2 hy)
  -- the orientation
  let orient : X → Orientation ℝ E3 (Fin (finrank ℝ E3)) := fun y =>
    if hy : (y : FlatTorus.Space 3) ∈ B then
      pushOrientation (LinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) capX y).toLinearMap
        (bijective_differential (hcapX y (image_subset_range _ _ hy)) (by simp))).symm
        (euclideanOrientation 3)
    else pushOrientation (LinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) χX y).toLinearMap
        (bijective_differential (hχX y hy) (by simp))).symm (euclideanOrientation 3)
  have hoB : ∀ y : X, (y : FlatTorus.Space 3) ∈ B → PreservesOrientation
      (differential (𝓡 3) (𝓡 3) capX y).toLinearMap (orient y) (euclideanOrientation 3) :=
    fun y hy => by
      simp only [orient, dif_pos hy]
      exact (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v
  have hoχ : ∀ y : X, (y : FlatTorus.Space 3) ∉ B → PreservesOrientation
      (differential (𝓡 3) (𝓡 3) χX y).toLinearMap (orient y) (euclideanOrientation 3) :=
    fun y hy => by
      simp only [orient, dif_neg hy]
      exact (preservesOrientation_push _ _).symm fun v => LinearEquiv.symm_apply_apply _ v
  have o' : ManifoldOrientation (𝓡 3) X := by
    refine .ofMap (I := 𝓡 3) (M := E3) orient fun z => ?_
    by_cases hz : (z : FlatTorus.Space 3) ∈ B
    · obtain ⟨x₀, -, hx₀⟩ := id hz
      let f : E3 → X := fun x => ⟨ψ x, trivial⟩
      have hf : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x =>
        (hcapX (f x) (mem_range_self x)).of_comp (g := f)
          (hψ.continuous.subtype_mk _).continuousAt
          (((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
            (.of_forall hcap))
      refine ⟨standardOrientation 3, f, x₀, Subtype.ext hx₀, (hf x₀).contMDiffAt.of_le (by simp),
        ((IsOpenEmbedding.of_comp f X.isOpenEmbedding' hψ).isOpenMap.nhds_le x₀),
        .of_forall fun y => ?_⟩
      by_cases hy : ψ y ∈ B
      · refine preserves_of_comp (k := id) (hf y) (hcapX _ (mem_range_self y))
          (.of_forall hcap) ?_ (hoB (f y) hy)
        simp [ContinuousLinearMap.det]
      · exact preserves_of_comp (k := fun v => χ (ψ v)) (hf y) (hχX _ hy) (.of_forall fun _ => rfl)
          (hL y (hψD y hy)) (hoχ (f y) hy)
    · obtain ⟨Φ, hzΦ, hΦ⟩ := hχX z hz
      refine ⟨standardOrientation 3, Φ.symm, Φ z, Φ.left_inv hzΦ, ?_, ?_, ?_⟩
      · exact ((Φ.contMDiffOn_invFun.contMDiffAt
          (Φ.open_target.mem_nhds (Φ.map_source hzΦ))).of_le (by simp))
      · exact (Φ.symm.toOpenPartialHomeomorph.map_nhds_eq (Φ.map_source hzΦ)).ge
      · have hc : ContinuousAt Φ.symm (Φ z) := Φ.contMDiffOn_invFun.continuousOn.continuousAt
          (Φ.open_target.mem_nhds (Φ.map_source hzΦ))
        have hzs : ∀ᶠ y in 𝓝 (Φ z), (Φ.symm y : FlatTorus.Space 3) ∉ B := by
          refine (continuous_subtype_val.continuousAt.comp hc).eventually
            (hB.isOpen_compl.mem_nhds ?_)
          show ((Φ.symm (Φ z) : X) : FlatTorus.Space 3) ∉ B
          rwa [show Φ.symm (Φ z) = z from Φ.left_inv hzΦ]
        filter_upwards [hzs, Φ.open_target.mem_nhds (Φ.map_source hzΦ)] with y hy hyt
        refine preserves_of_comp (k := id) ⟨Φ.symm, hyt, fun _ _ => rfl⟩ (hχX _ hy) ?_ ?_
          (hoχ _ hy)
        · filter_upwards [Φ.open_target.mem_nhds hyt] with v hv
          exact (hΦ (Φ.map_target hv)).trans (Φ.right_inv hv)
        · simp [ContinuousLinearMap.det]
  refine ⟨cs', hm', o', χ, hχ, hχX ⟨FlatTorus.quot 0, trivial⟩ fun h0 => h0ι ?_⟩
  rw [hBψ] at h0
  exact image_subset_range _ _ h0

end Canon.Smoothing

end
