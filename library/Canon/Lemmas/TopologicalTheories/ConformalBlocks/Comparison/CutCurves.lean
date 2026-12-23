/-
The curves of cuts of marked surfaces as simple closed curves off the marked points.
-/
import Canon.Lemmas.Bordism.GlueingComparison
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Cuts
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Cutting
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.LevelShell
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Lemmas.Port.Manifold.Surface.Twists.Parallels

/-!
# Cuts and simple closed curves

The curve of a cut is a smooth simple closed curve which misses the marked points, and every such
curve is the curve of a cut.  The cut surface is connected exactly when the complement of the
curve and the marked points is.

## Main results

* `FarTopology.ConformalBlocks.SurfaceCut.exists_simpleClosedCurve`: the curve of a cut.
* `FarTopology.ConformalBlocks.SurfaceCut.exists_collapse`: off the curve a cut collapses the
  surface onto the cut surface without the new points.
* `FarTopology.ConformalBlocks.SurfaceCut.connectedSpace_source_iff`: the cut surface is
  connected exactly when the curve does not separate.
* `FarTopology.ConformalBlocks.exists_surfaceCut_curve_eq`: every curve is the curve of a cut.
-/

open Set Function Filter Topology Metric Manifold
open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {Y : MarkedSurface}

/-- **The curve of a cut is a simple closed curve** which misses the marked points. -/
theorem SurfaceCut.exists_simpleClosedCurve (D : SurfaceCut Y) :
    ∃ γ : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier,
      γ.range = D.curve ∧ γ.range ⊆ (Y.points : Set Y.surface.carrier)ᶜ := by
  obtain ⟨P, Q, A, B, Ψ, ε, -, -, -, -, -, -, -, -, hΨd, hΨs, -, -⟩ := D.glueing.exists_polar
  set f := D.diffeo.1.symm
  have hrange : (Set.range fun t : ℝ => Ψ (0, 2 * Real.pi * t)) = Set.range D.glueing.seam := by
    refine Subset.antisymm (range_subset_iff.2 fun t => hΨs (2 * Real.pi * t) ▸ ⟨_, rfl⟩) ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
    refine ⟨θ / (2 * Real.pi), ?_⟩
    show Ψ (0, 2 * Real.pi * (θ / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ θ (by positivity), hΨs θ, hθ]
    induction u using Module.Ray.ind with
    | h v hv => simp [Module.Ray.map_apply]
  let c : ℝ → D.target.surface.carrier := fun t => Ψ (0, 2 * Real.pi * t)
  have hj : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((0 : ℝ), 2 * Real.pi * t)) (0, 2 * Real.pi) t :=
    fun t => (hasDerivAt_const t 0).prodMk (by simpa using (hasDerivAt_id t).const_mul _)
  have hc : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) c t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t (1 : ℝ) ≠ 0 := fun t => by
    have hj' := (hj t).hasFDerivAt.hasMFDerivAt
    have hΨt := ((hΨd (2 * Real.pi * t)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hΨt.comp t hj'
    refine ⟨hcomp.mdifferentiableAt, ?_⟩
    intro h0
    replace h0 := (DFunLike.congr_fun hcomp.mfderiv (1 : ℝ)).symm.trans h0
    have hinj := ((hΨd (2 * Real.pi * t)).bijective_mfderiv (by simp)).1
    have h1 := hinj (h0.trans (map_zero _).symm)
    have h2 : (1 : ℝ) • ((0 : ℝ), 2 * Real.pi) = 0 := h1
    simp [Real.pi_ne_zero] at h2
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := fun t =>
    ((hΨd (2 * Real.pi * t)).contMDiffAt).comp t
      ((contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff t)
  refine ⟨⟨fun t => f (c t), f.contMDiff.comp hsmooth, fun t => ?_, fun s t h => ?_, fun t => ?_⟩,
    ?_, ?_⟩
  · show f (Ψ (0, 2 * Real.pi * (t + 1))) = f (Ψ (0, 2 * Real.pi * t))
    rw [hΨs, hΨs, (planeRay_eq_iff (2 * Real.pi * t) (2 * Real.pi * (t + 1))).2
      ⟨1, by push_cast; ring⟩]
  · have h1 := f.injective h
    simp only [c, hΨs] at h1
    have h2 := congrArg (Module.Ray.map A.symm) (D.glueing.injective_seam h1)
    have h3 : ∀ r : Module.Ray ℝ E₂, Module.Ray.map A.symm (Module.Ray.map A r) = r := fun r => by
      induction r using Module.Ray.ind with
      | h v hv => simp [Module.Ray.map_apply]
    rw [h3, h3] at h2
    obtain ⟨n, hn⟩ := (planeRay_eq_iff _ _).1 h2
    refine ⟨n, ?_⟩
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    refine mul_left_cancel₀ hπ ?_
    linarith
  · intro h0
    rw [show (fun s => f (c s)) = ⇑f ∘ c from rfl,
      mfderiv_comp t (f.mdifferentiable (by simp) _) (hc t).1] at h0
    refine (hc t).2 ((f.mfderivToContinuousLinearEquiv (by simp) (c t)).injective ?_)
    rw [map_zero]
    exact h0
  · show (Set.range fun t => f (c t)) = f '' Set.range D.glueing.seam
    rw [← hrange, ← range_comp]
    rfl
  · rintro _ ⟨t, rfl⟩ hy
    have h1 : D.diffeo.1 (f (c t)) ∈ D.target.points :=
      (D.diffeo.2.apply_mem_points_iff _).2 hy
    rw [D.diffeo.1.apply_symm_apply] at h1
    exact ((D.glueing.mem_points_iff _).1 h1).1 (hrange ▸ ⟨t, rfl⟩)

/-- The points near a point of a surface are infinitely many. -/
theorem exists_mem_notMem_of_finite {S : MarkedSurface} {V : Set S.surface.carrier}
    (hV : IsOpen V) {x : S.surface.carrier} (hx : x ∈ V) {F : Set S.surface.carrier}
    (hF : F.Finite) : ∃ y ∈ V, y ∉ F := by
  set e := chartAt E₂ x
  have hopen : IsOpen (e '' (e.source ∩ V)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hV) inter_subset_left
  have hinf : (e '' (e.source ∩ V)).Infinite :=
    infinite_of_mem_nhds _ (hopen.mem_nhds ⟨x, ⟨mem_chart_source E₂ x, hx⟩, rfl⟩)
  obtain ⟨y, hy, hyF⟩ := ((hinf.of_image _).sdiff hF).nonempty
  exact ⟨y, hy.2, hyF⟩

/-- The surface is connected exactly when the complement of the marked points is preconnected. -/
theorem connectedSpace_iff_isPreconnected_compl {S : MarkedSurface} [Nonempty S.surface.carrier] :
    ConnectedSpace S.surface.carrier ↔
      IsPreconnected (S.points : Set S.surface.carrier)ᶜ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [compl_eq_univ_sdiff]
    exact Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
      S.points.finite_toSet
  · have hd : closure (S.points : Set S.surface.carrier)ᶜ = univ :=
      eq_univ_of_forall fun x => mem_closure_iff.2 fun V hV hx =>
        let ⟨y, hyV, hyF⟩ := exists_mem_notMem_of_finite hV hx S.points.finite_toSet
        ⟨y, hyV, hyF⟩
    have : PreconnectedSpace S.surface.carrier := ⟨hd ▸ h.closure⟩
    exact ⟨inferInstance⟩

/-- Off the curve a cut collapses the surface onto the cut surface without the two new points: a
local diffeomorphism, injective there, under which the marked points correspond. -/
theorem SurfaceCut.exists_collapse (D : SurfaceCut Y) :
    ∃ f : Y.surface.carrier → D.source.surface.carrier,
      (∀ y ∉ D.curve, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y) ∧ InjOn f D.curveᶜ ∧
      (D.source.points : Set D.source.surface.carrier)ᶜ ⊆ f '' D.curveᶜ ∧
      ∀ y ∉ D.curve, (f y ∈ D.source.points ↔ y ∈ Y.points) := by
  set G := D.glueing
  have hmem : ∀ y, y ∈ D.curve ↔ D.diffeo.1 y ∈ Set.range G.seam := fun y => by
    refine ⟨fun ⟨u, hu, h⟩ => h ▸ (D.diffeo.1.apply_symm_apply u).symm ▸ hu,
      fun h => ⟨_, h, D.diffeo.1.symm_apply_apply y⟩⟩
  have hloc : ∀ y ∉ D.curve,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (G.collapse ∘ D.diffeo.1) y := fun y hy => by
    have hy' : D.diffeo.1 y ∉ Set.range G.seam := fun h => hy ((hmem y).2 h)
    obtain ⟨L, hL, -⟩ := G.preservesAt_collapse _ hy'
    have hG : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ G.collapse (D.diffeo.1 y) :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (G.isClosed_range_seam.isOpen_compl.mem_nhds hy')
          fun z hz => G.contMDiffAt_collapse hz) ((funext hL : ⇑L = _) ▸ L.bijective)
    exact IsLocalDiffeomorphAt.comp (hf := D.diffeo.1.isLocalDiffeomorph y) (hg := hG)
  refine ⟨G.collapse ∘ D.diffeo.1, hloc, fun y hy z hz h => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · exact D.diffeo.1.injective (G.bijOn_collapse.injOn (fun h => hy ((hmem y).2 h))
      (fun h => hz ((hmem z).2 h)) h)
  · obtain ⟨u, hu, hue⟩ := G.bijOn_collapse.surjOn (show z ∈ ({(D.fst :
      D.source.surface.carrier), (D.snd : D.source.surface.carrier)}ᶜ :
        Set D.source.surface.carrier) from fun h => hz (by
          rcases h with rfl | rfl
          exacts [D.fst.2, D.snd.2]))
    refine ⟨D.diffeo.1.symm u, fun h => hu ?_, ?_⟩
    · rwa [hmem, D.diffeo.1.apply_symm_apply] at h
    · rw [comp_apply, D.diffeo.1.apply_symm_apply]
      exact hue
  · have hy' : D.diffeo.1 y ∉ Set.range G.seam := fun h => hy ((hmem y).2 h)
    refine ⟨fun h => (D.diffeo.2.apply_mem_points_iff y).1 ((G.mem_points_iff _).2 ⟨hy', h⟩),
      fun h => ((G.mem_points_iff _).1 ((D.diffeo.2.apply_mem_points_iff y).2 h)).2⟩

/-- A preconnected set of the cut surface off the marked points is the collapse of a preconnected
set off the curve and the marked points, and conversely. -/
theorem SurfaceCut.isPreconnected_preimage_iff (D : SurfaceCut Y)
    {f : Y.surface.carrier → D.source.surface.carrier}
    (hd : ∀ y ∉ D.curve, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f y) (hinj : InjOn f D.curveᶜ)
    (hsub : (D.source.points : Set D.source.surface.carrier)ᶜ ⊆ f '' D.curveᶜ)
    {A : Set D.source.surface.carrier}
    (hA : A ⊆ (D.source.points : Set D.source.surface.carrier)ᶜ) :
    IsPreconnected (f ⁻¹' A \ D.curve) ↔ IsPreconnected A := by
  obtain ⟨γ, hγ, -⟩ := D.exists_simpleClosedCurve
  have hW : IsOpen D.curveᶜ := hγ ▸ γ.isCompact_range.isClosed.isOpen_compl
  set g : ↥D.curveᶜ → D.source.surface.carrier := fun y => f y.1
  have hg : IsOpenMap g := by
    refine isOpenMap_iff_nhds_le.2 fun y => ?_
    obtain ⟨Φ, hyΦ, hΦ⟩ := hd y.1 y.2
    have h1 : map Subtype.val (𝓝 y) = 𝓝 y.1 := hW.isOpenEmbedding_subtypeVal.map_nhds_eq y
    have h2 : map f (𝓝 y.1) = 𝓝 (f y.1) := by
      rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hyΦ)), hΦ hyΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hyΦ
    exact (h2.symm.trans (by rw [← h1, Filter.map_map]; rfl)).le
  have hrange : A ⊆ Set.range g := fun z hz =>
    let ⟨y, hy, h⟩ := hsub (hA hz)
    ⟨⟨y, hy⟩, h⟩
  have heq : f ⁻¹' A \ D.curve = Subtype.val '' (g ⁻¹' A) :=
    Subset.antisymm (fun y hy => ⟨⟨y, hy.2⟩, hy.1, rfl⟩) fun _ ⟨z, hz, h⟩ => h ▸ ⟨hz, z.2⟩
  rw [heq, IsInducing.subtypeVal.isPreconnected_image]
  refine ⟨fun h => ?_, fun h => h.preimage_of_isOpenMap
    (fun y z h => Subtype.ext (hinj y.2 z.2 h)) hg hrange⟩
  rw [← image_preimage_eq_of_subset hrange]
  exact h.image g fun y _ =>
    ((hd y.1 y.2).contMDiffAt.continuousAt.comp continuousAt_subtype_val).continuousWithinAt

/-- **The cut surface is connected exactly when the curve does not separate** the complement of
the marked points. -/
theorem SurfaceCut.connectedSpace_source_iff (D : SurfaceCut Y) :
    ConnectedSpace D.source.surface.carrier ↔
      IsPreconnected ((Y.points : Set Y.surface.carrier)ᶜ \ D.curve) := by
  have : Nonempty D.source.surface.carrier := ⟨(D.fst : D.source.surface.carrier)⟩
  obtain ⟨f, hd, hinj, hsub, hmem⟩ := D.exists_collapse
  rw [connectedSpace_iff_isPreconnected_compl,
    ← D.isPreconnected_preimage_iff hd hinj hsub Subset.rfl]
  refine iff_of_eq (congrArg IsPreconnected (Set.ext fun y => ?_))
  exact ⟨fun h => ⟨fun hy => h.1 ((hmem y h.2).2 hy), h.2⟩,
    fun h => ⟨fun hy => h.1 ((hmem y h.2).1 hy), h.2⟩⟩

/-- **Every curve off the marked points is the curve of a cut.** -/
theorem exists_surfaceCut_curve_eq {γ : Port.SimpleClosedCurve (𝓡 2) Y.surface.carrier}
    (hγ : γ.range ⊆ (Y.points : Set Y.surface.carrier)ᶜ) :
    ∃ D : SurfaceCut Y, D.curve = γ.range := by
  obtain ⟨e, he, h₀, -⟩ := Port.exists_annularBand_subset Y.surface.orientation.toPort
    Y.points.finite_toSet.isClosed.isOpen_compl hγ
  let φ : E₂ → Y.surface.carrier := fun x =>
    e (Complex.arg ⟨x 0, x 1⟩ / (2 * Real.pi), Real.log ‖x‖)
  have hper : ∀ (n : ℤ) (x s : ℝ), e (x + n, s) = e (x, s) := fun n x s =>
    (Periodic.int_mul (f := fun u => e (u, s)) (fun u => he.periodic u s) n x).symm.trans
      (by rw [mul_one]) |>.symm
  have hφ : ∀ r θ, φ (polar (Real.exp r) θ) = e (θ / (2 * Real.pi), r) := fun r θ => by
    have h := CurveGlueing.circleExp_arg_polar_exp r θ
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    simp only [φ, CurveGlueing.norm_polar (Real.exp_pos r).le, Real.log_exp, hm]
    rw [show (θ + m * (2 * Real.pi)) / (2 * Real.pi) = θ / (2 * Real.pi) + m by field_simp]
    exact hper m _ _
  have hpolar : ∀ {x : E₂}, x ≠ 0 → ∃ r θ, x = polar (Real.exp r) θ := fun {x} hx => by
    obtain ⟨θ, hθ⟩ := CurveGlueing.exists_polar_eq x
    exact ⟨Real.log ‖x‖, θ, by rwa [Real.exp_log (norm_pos_iff.2 hx)]⟩
  have hne : ∀ {x : E₂}, x ∈ {x : E₂ | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} → x ≠ 0 := fun {x} hx =>
    norm_pos_iff.1 ((inv_pos.2 two_pos).trans hx.1)
  have hd : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} := fun x => by
    obtain ⟨r, θ, hx⟩ := hpolar (hne x.2)
    rw [hx]
    have hlin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × ℝ => (q.2 / (2 * Real.pi), q.1) :=
      ((contDiff_snd.div_const _).prodMk contDiff_fst).contMDiff
    refine Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := fun q : ℝ × ℝ => polar (Real.exp q.1) q.2) (w := ((r, θ) : ℝ × ℝ))
      (CurveGlueing.isLocalDiffeomorph_polar_exp (r, θ))
      (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (.of_forall fun q => ((he.contMDiff.comp hlin).congr fun q => hφ q.1 q.2) q) ?_)
    rw [show (φ ∘ fun q : ℝ × ℝ => polar (Real.exp q.1) q.2) =
      e ∘ fun q : ℝ × ℝ => (q.2 / (2 * Real.pi), q.1) from funext fun q => hφ q.1 q.2,
      mfderiv_comp _ (he.contMDiff.mdifferentiableAt (by simp)) (hlin.mdifferentiableAt (by simp))]
    let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).prodCongr (.refl ℝ ℝ))
    refine (he.bijective_mfderiv _).comp ?_
    rw [mfderiv_eq_fderiv, show (fun q : ℝ × ℝ => (q.2 / (2 * Real.pi), q.1)) = ⇑L from
      funext fun q => Prod.ext (div_eq_inv_mul _ _) rfl, L.fderiv]
    exact L.bijective
  have hinj : InjOn φ {x | (2 : ℝ)⁻¹ < ‖x‖ ∧ ‖x‖ < 2} := fun x hx y hy h => by
    obtain ⟨r, θ, rfl⟩ := hpolar (hne hx)
    obtain ⟨s, η, rfl⟩ := hpolar (hne hy)
    rw [hφ, hφ] at h
    obtain ⟨hrs, m, hm⟩ := he.injective_mod _ _ h
    obtain rfl : r = s := hrs
    refine CurveGlueing.polar_eq_of_planeRay_eq ((planeRay_eq_iff θ η).2 ⟨m, ?_⟩) _
    have h1 := congrArg (fun u => u * (2 * Real.pi)) hm
    simp only [add_mul, div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h1
    linarith
  have hsphere : φ '' sphere 0 1 = γ.range := by
    rw [← h₀]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, θ, rfl⟩ := hpolar (norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hx]; simp))
      have hr : r = 0 := by
        simpa [CurveGlueing.norm_polar (Real.exp_pos r).le] using mem_sphere_zero_iff_norm.1 hx
      subst hr
      exact ⟨θ / (2 * Real.pi), (hφ 0 θ).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨polar (Real.exp 0) (2 * Real.pi * t), mem_sphere_zero_iff_norm.2
        (by rw [CurveGlueing.norm_polar (Real.exp_pos 0).le, Real.exp_zero]), ?_⟩
      rw [hφ, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
      rfl
  obtain ⟨S, p, q, g, L', hL', G, hG⟩ := CurveGlueing.exists_glueing_of_shell Y one_lt_two hd hinj
    fun x hx hxp => hγ (hsphere ▸ ⟨x, hx, rfl⟩) hxp
  refine ⟨⟨S, _, p, q, g, G,
    ⟨Diffeomorph.refl (𝓡 2) Y.surface.carrier ∞, Morphism.isMarkedDiffeo_refl Y⟩⟩, ?_⟩
  show id '' Set.range G.seam = γ.range
  rw [image_id, hG, hsphere]

end FarTopology.ConformalBlocks

end
