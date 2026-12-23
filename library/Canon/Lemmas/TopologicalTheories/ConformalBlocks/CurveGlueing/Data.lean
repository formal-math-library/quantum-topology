/-
Glueing data from a circle with a shell on a marked surface.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Cut
import Canon.Lemmas.LinearAlgebra.PlaneMatrixEquiv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Glueing data from a circle on a marked surface

An embedded shell in a marked surface whose middle circle misses the marked points exhibits the
surface as a glueing: the surface cut along the circle carries two new marked points, the marked
points and rays of the old one, and everything of glueing data but the Lagrangian subgroup, which
enters as a parameter.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.isLocalDiffeomorph_polar_exp`: the coordinates
  logarithm of the radius and angle.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.continuous_pinch`: the collapse followed
  by the pinch is continuous.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.exists_glueing_of`: the glueing data for a
  given cut marked surface.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong.exists_glueing`: the glueing data.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology
open BordismB (MarkedSurface ClosedOrientedManifold Pinch pinchMap)
open BordismB.MarkedSurface (polar planeRay polar_one_ne_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- Two directions with the same ray give the same points. -/
theorem polar_eq_of_planeRay_eq {θ θ' : ℝ} (h : planeRay θ = planeRay θ') (r : ℝ) :
    polar r θ = polar r θ' := by
  obtain ⟨n, hn⟩ := (BordismB.MarkedSurface.planeRay_eq_iff θ θ').1 h
  rw [show θ' = θ + n * (2 * Real.pi) by linarith, polar, polar, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- Every point of the plane has polar coordinates. -/
theorem exists_polar_eq (x : E₂) : ∃ θ, x = polar ‖x‖ θ := by
  have h := BordismB.SphereTorus.eq_norm_smul_polar_arg x
  set z : ℂ := ⟨x 0, x 1⟩
  have hn : ‖x‖ = ‖z‖ := by
    rw [h, norm_smul, norm_polar zero_le_one, Real.norm_of_nonneg (norm_nonneg _), mul_one]
  exact ⟨Complex.arg z, by rw [BordismB.MarkedSurface.polar_eq_smul, hn]; exact h⟩

/-- **The logarithm of the radius and the angle are smooth coordinates** of the punctured
plane. -/
theorem isLocalDiffeomorph_polar_exp :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun x : ℝ × ℝ => polar (Real.exp x.1) x.2 := by
  intro x
  let L₁ : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  let L₂ : ℂ ≃L[ℝ] E₂ := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have he : (fun x : ℝ × ℝ => polar (Real.exp x.1) x.2) = L₂ ∘ Complex.exp ∘ L₁ := by
    funext y
    ext i
    fin_cases i <;> simp [L₁, L₂, polar, Complex.exp_re, Complex.exp_im]
  rw [he]
  have hf : ContDiff ℝ ∞ (L₂ ∘ Complex.exp ∘ L₁) :=
    L₂.contDiff.comp ((Complex.contDiff_exp (𝕜 := ℝ)).comp L₁.contDiff)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => hf.contDiffAt.contMDiffAt) ?_
  have hd := (L₂.hasFDerivAt (x := Complex.exp (L₁ x))).comp x
    (((Complex.hasDerivAt_exp (L₁ x)).hasFDerivAt.restrictScalars ℝ).comp x L₁.hasFDerivAt)
  rw [mfderiv_eq_fderiv, hd.fderiv]
  have hb : Bijective fun u : ℂ => u • Complex.exp (L₁ x) :=
    ⟨fun u v h => mul_right_cancel₀ (Complex.exp_ne_zero _) h,
      fun u => ⟨u / Complex.exp (L₁ x), div_mul_cancel₀ u (Complex.exp_ne_zero _)⟩⟩
  exact L₂.bijective.comp (hb.comp L₁.bijective)

/-- The reflection of the plane in its first axis. -/
theorem exists_flip :
    ∃ F : E₂ ≃L[ℝ] E₂, ∀ r θ, F (polar r θ) = polar r (-θ) := by
  refine ⟨(LinearEquiv.ofPlaneMatrix 1 0 0 (-1) (by norm_num)).toContinuousLinearEquiv,
    fun r θ => ?_⟩
  show LinearEquiv.ofPlaneMatrix 1 0 0 (-1) (by norm_num) (polar r θ) = _
  rw [LinearEquiv.ofPlaneMatrix_apply]
  ext i
  fin_cases i <;> simp [polar]

/-- A smooth map of the plane into a ball which is the identity near the centre. -/
theorem exists_squeeze {R : ℝ} (hR : 0 < R) :
    ∃ χ : E₂ → E₂, ContDiff ℝ ∞ χ ∧ (∀ x, ‖χ x‖ < R) ∧ ∀ x, ‖x‖ ≤ R / 4 → χ x = x := by
  let f : ContDiffBump (0 : E₂) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  refine ⟨fun x => f x • x, f.contDiff.smul contDiff_id, fun x => ?_, fun x hx => ?_⟩
  · show ‖f x • x‖ < R
    rcases lt_or_ge ‖x‖ (R / 2) with h | h
    · rw [norm_smul, Real.norm_of_nonneg f.nonneg]
      exact ((mul_le_of_le_one_left (norm_nonneg x) f.le_one).trans_lt h).trans (by linarith)
    · rw [f.zero_of_le_dist (by simpa using h), zero_smul, norm_zero]
      exact hR
  · show f x • x = x
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), one_smul]

section Cut

variable {P : Type} [TopologicalSpace P] [ChartedSpace E₂ P] [IsManifold (𝓡 2) ∞ P]
  {o : Orientation (𝓡 2) P} {φ : E₂ → P} {A : Type} [TopologicalSpace A] [ChartedSpace E₂ A]
  [IsManifold (𝓡 2) ∞ A] {oA : Orientation (𝓡 2) A} {i : Bool → E₂ → A} {R ε : ℝ} {c : P → A}

/-- The two centres are different. -/
theorem IsCutAlong.centre_ne (hc : IsCutAlong o φ oA i R ε c) : i true 0 ≠ i false 0 := fun h =>
  Bool.noConfusion (Prod.ext_iff.1 (hc.injOn_disc (x₁ := (true, 0))
    ⟨trivial, mem_ball_self hc.radius_pos⟩ (x₂ := (false, 0))
    ⟨trivial, mem_ball_self hc.radius_pos⟩ h)).1

/-- **The collapse followed by the pinch of the two centres is continuous.** -/
theorem IsCutAlong.continuous_pinch (hc : IsCutAlong o φ oA i R ε c) [T2Space P]
    (hφ : ∀ x ∈ sphere (0 : E₂) 1, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x) :
    Continuous fun y => pinchMap (i true 0) (i false 0) (c y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ φ '' sphere 0 1
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨Φ, hxΦ, hΦ⟩ := hφ x hx
    have hmap : 𝓝 (φ x) = Filter.map Φ (𝓝 x) := by
      rw [hΦ hxΦ]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ).symm
    rw [ContinuousAt, hmap, hc.collapse_circle _ ⟨x, hx, rfl⟩, tendsto_map'_iff]
    refine fun U hU => ?_
    have hk : ∀ k, ∀ᶠ z in 𝓝 (0 : E₂), pinchMap (i true 0) (i false 0) (i k z) ∈ U := fun k =>
      ((map_continuous (pinchMap (i true 0) (i false 0))).continuousAt.comp
        (hc.isLocalDiffeomorphAt_disc k 0 (mem_ball_self hc.radius_pos)).contMDiffAt.continuousAt)
        (by cases k
            · show U ∈ 𝓝 (pinchMap (i true 0) (i false 0) (i false 0))
              rwa [← BordismB.pinchMap_left_eq_right]
            · exact hU)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hk true).and (hk false))
    have hlog : ContinuousAt (fun z : E₂ => Real.log ‖z‖) x :=
      (Real.continuousAt_log (by simp [mem_sphere_zero_iff_norm.1 hx])).comp
        continuous_norm.continuousAt
    have h0 : Real.log ‖x‖ = 0 := by simp [mem_sphere_zero_iff_norm.1 hx]
    rw [ContinuousAt, h0] at hlog
    rw [Filter.mem_map]
    filter_upwards [hlog (Ioo_mem_nhds (neg_lt_zero.2 (lt_min hδ hc.width_pos))
      (lt_min hδ hc.width_pos)), Φ.open_source.mem_nhds hxΦ,
      eventually_ne_nhds (show x ≠ 0 from norm_pos_iff.1 (by simp [mem_sphere_zero_iff_norm.1 hx]))]
      with z hz hzΦ hz0
    obtain ⟨hlo, hhi⟩ := hz
    obtain ⟨θ, hθ⟩ := exists_polar_eq z
    have hpol : φ z = φ (polar (Real.exp (Real.log ‖z‖)) θ) := by
      rw [Real.exp_log (norm_pos_iff.2 hz0), ← hθ]
    show pinchMap (i true 0) (i false 0) (c (Φ z)) ∈ U
    rw [show Φ z = φ z from (hΦ hzΦ).symm]
    have hδε : ∀ {r : ℝ}, r < min δ ε → r < δ ∧ r < ε := fun h => lt_min_iff.1 h
    rcases lt_trichotomy (Real.log ‖z‖) 0 with h | h | h
    · rw [hpol, hc.collapse_inner _ θ (by linarith [min_le_right δ ε]) h]
      refine (hball _ (mem_ball_zero_iff.2 ?_)).2
      rw [norm_polar (neg_nonneg.2 h.le)]
      linarith [min_le_left δ ε]
    · rw [hc.collapse_circle _ ⟨z, mem_sphere_zero_iff_norm.2 (by
        rw [← Real.exp_log (norm_pos_iff.2 hz0), h, Real.exp_zero]), rfl⟩]
      exact mem_of_mem_nhds hU
    · rw [hpol, hc.collapse_outer _ θ h (hδε hhi).2]
      refine (hball _ (mem_ball_zero_iff.2 ?_)).1
      rw [norm_polar h.le]
      exact (hδε hhi).1
  · exact (map_continuous (pinchMap (i true 0) (i false 0))).continuousAt.comp
      (hc.isLocalDiffeomorphAt_collapse y hy).contMDiffAt.continuousAt

end Cut

/-- **A cut exhibits a marked surface as the glueing of a given one**, when the two centres are
marked points, the discs carry the first direction to their rays, and the other points and the
Lagrangian subgroup correspond. -/
theorem IsCutAlong.exists_glueing_of {S S' : MarkedSurface} {φ : E₂ → S'.surface.carrier}
    {i : Bool → E₂ → S.surface.carrier} {R ε : ℝ} {c : S'.surface.carrier → S.surface.carrier}
    (hc : IsCutAlong S'.surface.orientation φ S.surface.orientation i R ε c)
    (hR : 1 < R) (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) {p q : S.points} (hp : i true 0 = p)
    (hq : i false 0 = q) {Dp : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier)}
    (hDp : ∀ v, Dp v = mfderiv (𝓡 2) (𝓡 2) (i true) 0 v)
    (hrp : Module.Ray.map Dp (planeRay 0) = S.ray p)
    {Dq : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : S.surface.carrier)}
    (hDq : ∀ v, Dq v = mfderiv (𝓡 2) (𝓡 2) (i false) 0 v)
    (hrq : Module.Ray.map Dq (planeRay 0) = S.ray q)
    (hpts : ∀ y, y ∈ S'.points ↔ y ∉ φ '' sphere 0 1 ∧ c y ∈ S.points)
    (hray : ∀ (y : S'.points) (x : S.points), c y = x →
      ∃ D : TangentSpace (𝓡 2) (y : S'.surface.carrier) ≃ₗ[ℝ]
          TangentSpace (𝓡 2) (x : S.surface.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) c y v) ∧ Module.Ray.map D (S'.ray y) = S.ray x)
    (hk : Continuous fun y => pinchMap (p : S.surface.carrier) q (c y))
    (hL : S'.lagrangian = (S.lagrangian.comap (singularCohomologyB.map ℤ ℤ 1
        (pinchMap (p : S.surface.carrier) q))).map
      (singularCohomologyB.map ℤ ℤ 1 (⟨fun y => pinchMap (p : S.surface.carrier) q (c y), hk⟩ :
        C(S'.surface.carrier, Pinch (p : S.surface.carrier) q)))) :
    ∃ G : MarkedSurface.Glueing S p q (Module.Ray.map (Dp.symm.trans Dq)) S',
      G.collapse = c ∧ range G.seam = φ '' sphere 0 1 := by
  classical
  have hmem : ∀ {x : E₂}, ‖x‖ = 1 → x ∈ {x : E₂ | R⁻¹ < ‖x‖ ∧ ‖x‖ < R} := fun {x} hx => by
    rw [mem_ofPred_eq, hx]
    exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩
  have h0 : (0 : E₂) ∈ ball (0 : E₂) R := mem_ball_self hc.radius_pos
  -- the glueing map
  have hgray : Module.Ray.map (Dp.symm.trans Dq) (S.ray p) = S.ray q := by
    rw [← hrp, ← hrq]
    induction planeRay 0 using Module.Ray.ind with
    | h v hv =>
      rw [Module.Ray.map_apply, Module.Ray.map_apply, Module.Ray.map_apply]
      exact (ray_eq_iff _ _).2 (by simp [SameRay.refl])
  have hE : _root_.Orientation.map _ (Dp.symm.trans Dq) (S.surface.orientation.toFun p) =
      -S.surface.orientation.toFun q := by
    obtain ⟨w, hw⟩ := hc.preservesAt_disc
    obtain ⟨A, hA, hop⟩ := (hw 0 h0).1
    obtain ⟨B, hB, hoq⟩ := (hw 0 h0).2
    obtain rfl : Dp = A := LinearEquiv.ext fun v => (hDp v).trans (hA v).symm
    obtain rfl : Dq = B := LinearEquiv.ext fun v => (hDq v).trans (hB v).symm
    have h := Orientation.PreservesAt.reindex_map_trans Dp (Dp.symm.trans Dq) rfl rfl rfl
      ((Orientation.ofModel (𝓡 2) w).toFun (0 : E₂))
    rw [show Dp.trans (Dp.symm.trans Dq) = Dq from LinearEquiv.ext fun v => by simp] at h
    have h' := (h.trans ((congrArg (fun t => _root_.Orientation.reindex ℝ _ _
      (_root_.Orientation.map _ (Dp.symm.trans Dq) t)) hop).trans
        (Orientation.reindex_finCongr_self _ _))).symm.trans hoq
    have key : ∀ (x y : S.surface.carrier), x = i true 0 → y = i false 0 →
        _root_.Orientation.map _ (Dp.symm.trans Dq) (S.surface.orientation.toFun x) =
          (-S.surface.orientation).toFun y := by
      rintro _ _ rfl rfl
      exact h'
    exact key _ _ hp.symm hq.symm
  -- the seam
  let angle : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) → ℝ := fun u =>
    (BordismB.MarkedSurface.exists_planeRay_eq (Module.Ray.map Dp.symm u)).choose
  have hangle : ∀ u, Module.Ray.map Dp (planeRay (angle u)) = u := fun u => by
    rw [(BordismB.MarkedSurface.exists_planeRay_eq (Module.Ray.map Dp.symm u)).choose_spec,
      ← Module.Ray.map_symm]
    exact (Module.Ray.map Dp).apply_symm_apply u
  let seam := fun u => φ (polar 1 (angle u))
  have hseam : ∀ θ, seam (Module.Ray.map Dp (planeRay θ)) = φ (polar 1 θ) := fun θ =>
    congrArg φ (polar_eq_of_planeRay_eq ((Module.Ray.map Dp).injective (hangle _)) 1)
  have hrange : range seam = φ '' sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_polar zero_le_one _), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_polar_eq x
      exact ⟨_, (hseam θ).trans (by rw [mem_sphere_zero_iff_norm.1 hx] at hθ; rw [← hθ])⟩
  have hseaminj : Injective seam := fun u v h => by
    have h' := hinj (hmem (norm_polar zero_le_one _)) (hmem (norm_polar zero_le_one _)) h
    rw [← hangle u, ← hangle v, BordismB.SphereTorus.planeRay_eq_of_polar_eq h']
  refine ⟨{
    isGlueingMap := ⟨fun h => hc.centre_ne ((hp.trans (congrArg Subtype.val h)).trans hq.symm),
      Dp.symm.trans Dq, fun _ => rfl, hE, hgray⟩
    seam := seam
    collapse := c
    injective_seam := hseaminj
    collapse_seam := fun u => (hc.collapse_circle _ (hrange ▸ mem_range_self u)).trans hp
    bijOn_collapse := by rw [hrange, ← hp, ← hq]; exact hc.bijOn_collapse
    contMDiffOn_collapse := fun y hy => ((hc.isLocalDiffeomorphAt_collapse y
      (hrange ▸ hy)).contMDiffAt).contMDiffWithinAt
    preservesAt_collapse := fun y hy => hc.preservesAt_collapse y (hrange ▸ hy)
    exists_polar := ?_
    continuous_pinch := hk
    mem_points_iff := by rw [hrange]; exact hpts
    ray_eq := hray
    lagrangian_eq := hL }, rfl, hrange⟩
  · -- the coordinates at the centres and across the seam
    obtain ⟨F, hF⟩ := exists_flip
    obtain ⟨χ, hχ, hχR, hχid⟩ := exists_squeeze hc.radius_pos
    have hsm : ∀ k (f : E₂ → E₂), ContDiff ℝ ∞ f →
        ContMDiff (𝓡 2) (𝓡 2) ∞ fun x => i k (χ (f x)) := fun k f hf x =>
      ContMDiffAt.comp (g := i k) (f := fun x => χ (f x)) x
        (hc.isLocalDiffeomorphAt_disc k _ (mem_ball_zero_iff.2 (hχR (f x)))).contMDiffAt
        ((hχ.comp hf).contMDiff x)
    have hev : ∀ k, (fun x => i k (χ x)) =ᶠ[𝓝 (0 : E₂)] i k := fun k => by
      filter_upwards [closedBall_mem_nhds (0 : E₂) (by linarith [hc.radius_pos] : 0 < R / 4)]
        with x hx using by rw [hχid x (mem_closedBall_zero_iff.1 hx)]
    have hF0 : F 0 = 0 := map_zero F
    have hQd : ∀ v, mfderiv (𝓡 2) (𝓡 2) (fun x => i false (χ (F x))) 0 v = Dq (F v) := by
      intro v
      have hi := (hc.isLocalDiffeomorphAt_disc false 0 h0).mdifferentiableAt (by simp)
      rw [show mfderiv (𝓡 2) (𝓡 2) (fun x => i false (χ (F x))) 0 =
        mfderiv (𝓡 2) (𝓡 2) (i false ∘ F) 0 from Filter.EventuallyEq.mfderiv_eq
          ((F.continuous.tendsto' 0 0 hF0).eventually (hev false)),
        mfderiv_comp (I' := 𝓡 2) (0 : E₂) (by rwa [hF0]) F.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, F.fderiv, hF0]
      exact (hDq (F v)).symm
    refine ⟨fun x => i true (χ x), fun x => i false (χ (F x)), Dp,
      F.toLinearEquiv.trans Dq, fun x => φ (polar (Real.exp x.1) x.2), min ε (R / 4),
      lt_min hc.width_pos (by linarith [hc.radius_pos]), hsm true id contDiff_id,
      (congrArg (i true) (hχid 0 (by simp; linarith [hc.radius_pos]))).trans hp, fun v => ?_,
      hsm false F F.contDiff,
      (by
        show i false (χ (F 0)) = q
        rw [hF0, hχid 0 (by simp; linarith [hc.radius_pos]), hq]),
      fun v => (hQd v).symm,
      fun θ => ?_, fun θ => ?_, fun θ => ?_, fun r θ hr hr' => ?_, fun r θ hr' hr => ?_⟩
    · rw [(hev true).mfderiv_eq]
      exact hDp v
    · apply (ray_eq_iff _ _).2
      show SameRay ℝ (Dq (Dp.symm (Dp (polar 1 θ)))) (Dq (F (polar 1 (-θ))))
      rw [hF, neg_neg, show Dq (Dp.symm (Dp (polar 1 θ))) = Dq (polar 1 θ) from
        congrArg Dq (Dp.symm_apply_apply _)]
    · exact (isLocalDiffeomorph_polar_exp (0, θ)).comp (𝓡 2) S'.surface.carrier
        (hφ ⟨polar (Real.exp 0) θ, hmem (by rw [Real.exp_zero]; exact norm_polar zero_le_one θ)⟩)
    · show φ (polar (Real.exp 0) θ) = seam (Module.Ray.map Dp (planeRay θ))
      rw [hseam, Real.exp_zero]
    · obtain ⟨h1, h2⟩ := lt_min_iff.1 hr'
      rw [hc.collapse_outer r θ hr h1]
      exact congrArg (i true) (hχid _ (by rw [norm_polar hr.le]; exact h2.le)).symm
    · obtain ⟨h1, h2⟩ := lt_min_iff.1 (neg_lt.1 hr')
      show _ = i false (χ (F _))
      rw [hc.collapse_inner r θ (by linarith) hr, hF, neg_neg]
      exact congrArg (i false) (hχid _ (by
        rw [norm_polar (neg_nonneg.2 hr.le)]; exact h2.le)).symm

/-- **A cut exhibits a marked surface as a glueing.**  When the circle misses the marked points
the cut surface gets the two centres and the images of the marked points for marked points, and
the discs carry the first direction to the rays of the centres; for every integral Lagrangian `L`
on it the collapse carries glueing data onto the marked surface with the induced subgroup. -/
theorem IsCutAlong.exists_glueing (S' : MarkedSurface) {φ : E₂ → S'.surface.carrier}
    {A : ClosedOrientedManifold 2} {i : Bool → E₂ → A.carrier} {R ε : ℝ}
    {c : S'.surface.carrier → A.carrier}
    (hc : IsCutAlong S'.surface.orientation φ A.orientation i R ε c)
    (hR : 1 < R) (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hpts : ∀ x ∈ sphere (0 : E₂) 1, φ x ∉ S'.points)
    (hk : Continuous fun y => pinchMap (i true 0) (i false 0) (c y)) :
    ∃ (pts : Finset A.carrier)
      (ray : ∀ x : pts, Module.RaySpace (TangentSpace (𝓡 2) (x : A.carrier))) (p q : pts)
      (g : Module.RaySpace (TangentSpace (𝓡 2) (p : A.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : A.carrier))),
      (p : A.carrier) = i true 0 ∧ (q : A.carrier) = i false 0 ∧
      (∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : A.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i true) 0 v) ∧
          Module.Ray.map D (planeRay 0) = ray p) ∧
      (∃ D : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (q : A.carrier),
        (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (i false) 0 v) ∧
          Module.Ray.map D (planeRay 0) = ray q) ∧
      ∀ (L : Submodule ℤ (singularCohomologyB ℤ A.carrier ℤ 1)) (hL : A.IsCupLagrangian L)
        (L' : Submodule ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1))
        (hL' : S'.surface.IsCupLagrangian L'),
        L' = (L.comap (singularCohomologyB.map ℤ ℤ 1 (pinchMap (i true 0) (i false 0)))).map
          (singularCohomologyB.map ℤ ℤ 1 (⟨fun y => pinchMap (i true 0) (i false 0) (c y), hk⟩ :
            C(S'.surface.carrier, Pinch (i true 0) (i false 0)))) →
        ∃ G : MarkedSurface.Glueing ⟨A, pts, ray, L, hL⟩ p q g
            { S' with lagrangian := L', isIntegralLagrangian := hL' },
          G.collapse = c ∧ range G.seam = φ '' sphere 0 1 := by
  classical
  have h0 : (0 : E₂) ∈ ball (0 : E₂) R := mem_ball_self hc.radius_pos
  have hoff : ∀ y ∈ S'.points, y ∉ φ '' sphere 0 1 := fun y hy ⟨x, hx, he⟩ =>
    hpts x hx (he ▸ hy)
  have hne : ∀ y ∈ S'.points, c y ≠ i true 0 ∧ c y ≠ i false 0 := fun y hy => by
    simpa using hc.bijOn_collapse.mapsTo (hoff y hy)
  let Dp := ((hc.isLocalDiffeomorphAt_disc true 0 h0).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  let Dq := ((hc.isLocalDiffeomorphAt_disc false 0 h0).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  -- the marked points and their rays
  let pts : Finset A.carrier := insert (i true 0) (insert (i false 0) (S'.points.image c))
  let Dc : ∀ y : S'.points, TangentSpace (𝓡 2) (y : S'.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (c y) := fun y =>
    ((hc.isLocalDiffeomorphAt_collapse y (hoff y y.2)).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv
  let ray : ∀ x : pts, Module.RaySpace (TangentSpace (𝓡 2) (x : A.carrier)) := fun x =>
    if h : ∃ y : S'.points, c y = x then Module.Ray.map (Dc h.choose) (S'.ray h.choose)
    else if (x : A.carrier) = i true 0 then Module.Ray.map Dp (planeRay 0)
    else Module.Ray.map Dq (planeRay 0)
  let p : pts := ⟨i true 0, by simp [pts]⟩
  let q : pts := ⟨i false 0, by simp [pts]⟩
  have hrp : ray p = Module.Ray.map Dp (planeRay 0) := by
    show dite _ _ _ = _
    exact (dif_neg fun ⟨y, hy⟩ => (hne y y.2).1 hy).trans (if_pos rfl)
  have hrq : ray q = Module.Ray.map Dq (planeRay 0) := by
    show dite _ _ _ = _
    exact (dif_neg fun ⟨y, hy⟩ => (hne y y.2).2 hy).trans (if_neg hc.centre_ne.symm)
  refine ⟨pts, ray, p, q, Module.Ray.map (Dp.symm.trans Dq), rfl, rfl,
    ⟨Dp, fun v => rfl, hrp.symm⟩, ⟨Dq, fun v => rfl, hrq.symm⟩, fun L hL L' hL' hLL' => ?_⟩
  refine IsCutAlong.exists_glueing_of (S := ⟨A, pts, ray, L, hL⟩)
    (S' := { S' with lagrangian := L', isIntegralLagrangian := hL' }) hc hR hφ hinj
    (p := p) (q := q) rfl rfl (fun v => rfl) hrp.symm (fun v => rfl) hrq.symm ?_ ?_
    hk hLL'
  · -- the marked points
    intro y
    refine ⟨fun hy => ⟨hoff y hy, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem c hy))⟩, fun ⟨hy, hcy⟩ => ?_⟩
    have h' : c y ≠ i true 0 ∧ c y ≠ i false 0 := by simpa using hc.bijOn_collapse.mapsTo hy
    simp only [pts, Finset.mem_insert, h'.1, h'.2, false_or, Finset.mem_image] at hcy
    obtain ⟨z, hz, he⟩ := hcy
    exact hc.bijOn_collapse.injOn (hoff z hz) hy he ▸ hz
  · -- the rays
    intro y x hyx
    have h : ∃ z : S'.points, c z = x := ⟨y, hyx⟩
    have he : h.choose = y := Subtype.ext (hc.bijOn_collapse.injOn (hoff _ h.choose.2)
      (hoff _ y.2) (h.choose_spec.trans hyx.symm))
    refine ⟨Dc y, fun v => rfl, ?_⟩
    refine Eq.trans ?_ (dif_pos h).symm
    rw [he]
    rfl

end FarTopology.ConformalBlocks.CurveGlueing

end
