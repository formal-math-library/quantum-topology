/-
Charts of the tube of a closed regular zero set of codimension two.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Nearest
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Parametrisation

/-!
# Charts of a tube

With a parametrisation `σ` of the set and an orthonormal frame `M` of its normal spaces the map
`(q, z) ↦ σ q + M q z` is near the set a chart in which the nearest point is `σ q` and the
distance is `|z|`.

## Main definitions

* `Manifold.ConeTube.TubeChart k S p`: such a chart around `p`.

## Main results

* `Manifold.ConeTube.nonempty_tubeChart`: charts exist.
* `Manifold.ConeTube.TubeChart.normalProj_map`: the normal projection in a chart.
-/

open Metric Filter Set Module Function
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p : E} {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The derivative of `(q, z) ↦ σ q + M q z`. -/
theorem fderiv_base_add_frame {σ : EuclideanSpace ℝ (Fin k) → E}
    {M : EuclideanSpace ℝ (Fin k) → ℂ →L[ℝ] E} {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hσ : DifferentiableAt ℝ σ q.1) (hM : DifferentiableAt ℝ M q.1)
    (v : EuclideanSpace ℝ (Fin k) × ℂ) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin k) × ℂ => σ q.1 + M q.1 q.2) q v =
      fderiv ℝ σ q.1 v.1 + (fderiv ℝ M q.1 v.1 q.2 + M q.1 v.2) := by
  have hb := hσ.hasFDerivAt.comp q hasFDerivAt_fst
  have hf := (hM.hasFDerivAt.comp q hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  rw [show fderiv ℝ (fun q : EuclideanSpace ℝ (Fin k) × ℂ => σ q.1 + M q.1 q.2) q = _ from
    (hb.add hf).fderiv]
  simp [add_comm]

/-- A chart of the tube of `S` around `p`. -/
structure TubeChart (k : ℕ) (S : Set E) (p : E) where
  /-- The radius of the domain, a ball around the origin. -/
  radius : ℝ
  /-- The parametrisation of the set. -/
  base : EuclideanSpace ℝ (Fin k) → E
  /-- The orthonormal frame of the normal spaces. -/
  frame : EuclideanSpace ℝ (Fin k) → ℂ →L[ℝ] E
  radius_pos : 0 < radius
  base_zero : base 0 = p
  contDiffOn_base : ContDiffOn ℝ ∞ base (ball 0 radius)
  contDiffOn_frame : ContDiffOn ℝ ∞ frame (ball 0 radius)
  inner_frame : ∀ q ∈ ball 0 radius, ∀ z z', ⟪frame q z, frame q z'⟫_ℝ = ⟪z, z'⟫_ℝ
  inner_frame_base : ∀ q ∈ ball 0 radius, ∀ z v, ⟪frame q z, fderiv ℝ base q v⟫_ℝ = 0
  base_mem : ∀ q ∈ ball 0 radius, base q ∈ S
  tangentSpan_base : ∀ q ∈ ball 0 radius,
    tangentSpan S (base q) = LinearMap.range (fderiv ℝ base q).toLinearMap
  injOn : InjOn (fun q => base q.1 + frame q.1 q.2)
    (ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) radius)
  bijective : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) radius,
    Bijective (fderiv ℝ (fun q => base q.1 + frame q.1 q.2) q)
  eq_base : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) radius, ∀ y ∈ S,
    dist (base q.1 + frame q.1 q.2) y = infDist (base q.1 + frame q.1 q.2) S → y = base q.1

namespace TubeChart

variable (c : TubeChart k S p)

/-- The chart. -/
def map (q : EuclideanSpace ℝ (Fin k) × ℂ) : E := c.base q.1 + c.frame q.1 q.2

omit [FiniteDimensional ℝ E] in
/-- The first coordinate of a point of the domain lies in the ball. -/
theorem fst_mem {q : EuclideanSpace ℝ (Fin k) × ℂ} (hq : q ∈ ball 0 c.radius) :
    q.1 ∈ ball 0 c.radius := by
  rw [mem_ball_zero_iff] at hq ⊢
  exact (norm_fst_le q).trans_lt hq

omit [FiniteDimensional ℝ E] in
/-- The frame is an isometry. -/
theorem norm_frame {q : EuclideanSpace ℝ (Fin k)} (hq : q ∈ ball 0 c.radius) (z : ℂ) :
    ‖c.frame q z‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, c.inner_frame q hq, ← norm_eq_sqrt_real_inner]

/-- The chart is smooth. -/
theorem contDiffOn_map : ContDiffOn ℝ ∞ c.map (ball 0 c.radius) :=
  (c.contDiffOn_base.comp contDiff_fst.contDiffOn fun _ => c.fst_mem).add
    ((c.contDiffOn_frame.comp contDiff_fst.contDiffOn fun _ => c.fst_mem).clm_apply
      contDiff_snd.contDiffOn)

/-- The derivative of the chart. -/
theorem fderiv_map {q : EuclideanSpace ℝ (Fin k) × ℂ} (hq : q ∈ ball 0 c.radius)
    (v : EuclideanSpace ℝ (Fin k) × ℂ) :
    fderiv ℝ c.map q v = fderiv ℝ c.base q.1 v.1 +
      (fderiv ℝ c.frame q.1 v.1 q.2 + c.frame q.1 v.2) := by
  exact fderiv_base_add_frame
    ((c.contDiffOn_base.contDiffAt (isOpen_ball.mem_nhds (c.fst_mem hq))).differentiableAt
      (by simp))
    ((c.contDiffOn_frame.contDiffAt (isOpen_ball.mem_nhds (c.fst_mem hq))).differentiableAt
      (by simp)) v

/-- The distance and the nearest point of a point of the chart. -/
theorem nearest_map (hc : IsClosed S) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : q ∈ ball 0 c.radius) :
    infDist (c.map q) S = ‖q.2‖ ∧ nearest S (c.map q) = c.base q.1 := by
  have hmem := c.base_mem q.1 (c.fst_mem hq)
  obtain ⟨y, hy, hd⟩ := hc.exists_infDist_eq_dist ⟨_, hmem⟩ (c.map q)
  obtain rfl := c.eq_base q hq y hy hd.symm
  refine ⟨?_, nearest_eq hy hd.symm fun z hz e => c.eq_base q hq z hz e⟩
  rw [hd, dist_eq_norm, map, add_sub_cancel_left, c.norm_frame (c.fst_mem hq)]

/-- The chart meets the set in the points with second coordinate `0`. -/
theorem map_mem_iff (hc : IsClosed S) {q : EuclideanSpace ℝ (Fin k) × ℂ}
    (hq : q ∈ ball 0 c.radius) : c.map q ∈ S ↔ q.2 = 0 := by
  rw [hc.mem_iff_infDist_zero ⟨_, c.base_mem q.1 (c.fst_mem hq)⟩, (c.nearest_map hc hq).1,
    norm_eq_zero]

/-- The image of an open part of the domain is open. -/
theorem isOpen_image {V : Set (EuclideanSpace ℝ (Fin k) × ℂ)} (hV : IsOpen V)
    (hVb : V ⊆ ball 0 c.radius) : IsOpen (c.map '' V) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  have hs := (c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds (hVb hq))).hasStrictFDerivAt
    (by simp)
  rw [← hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (c.bijective q (hVb hq)).2)]
  exact image_mem_map (hV.mem_nhds hq)

/-- The normal projection takes the second coordinate in the frame, and kills the tangents. -/
theorem normalProj_map {q : EuclideanSpace ℝ (Fin k)} (hq : q ∈ ball 0 c.radius)
    (a : EuclideanSpace ℝ (Fin k)) (z : ℂ) :
    normalProj S (c.base q) (fderiv ℝ c.base q a + c.frame q z) = c.frame q z := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := (tangentSpan S (c.base q))ᗮ) ?_ ?_
  · rw [c.tangentSpan_base q hq]
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact c.inner_frame_base q hq z v
  · rw [add_sub_cancel_right, c.tangentSpan_base q hq]
    exact Submodule.le_orthogonal_orthogonal _ ⟨a, rfl⟩

end TubeChart

/-- A closed regular zero set of codimension two has tube charts around its points. -/
theorem nonempty_tubeChart (hS : IsRegularZeroSet S) (hk : finrank ℝ E = k + 2) (hp : p ∈ S) :
    Nonempty (TubeChart k S p) := by
  obtain ⟨W, σ, L, U, hW, hW0, hσ0, hσ, hU, hpU, hWU, hUW⟩ := hS.exists_parametrisation hk hp
  have hA : ∀ q ∈ W, HasFDerivAt σ (fderiv ℝ σ q) q := fun q hq =>
    ((hσ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hLA : ∀ q ∈ W, ∀ a, L (fderiv ℝ σ q a) = a := fun q hq a => by
    have h1 : HasFDerivAt (fun u => L (σ u - p)) (L.comp (fderiv ℝ σ q)) q :=
      L.hasFDerivAt.comp q ((hA q hq).sub_const p)
    have h2 := (h1.congr_of_eventuallyEq (eventually_of_mem (hW.mem_nhds hq)
      fun u hu => (hWU u hu).2.symm)).unique (hasFDerivAt_id q)
    exact congrArg (fun T : _ →L[ℝ] EuclideanSpace ℝ (Fin k) => T a) h2
  obtain ⟨W', M, hW', hW'0, hW'W, hM, hMspec⟩ := exists_normalFrame hW
    (hσ.fderiv_of_isOpen hW (by simp))
    (fun q hq => HasLeftInverse.injective ⟨L, hLA q hq⟩) hk hW0
  let ψ : EuclideanSpace ℝ (Fin k) × ℂ → E := fun q => σ q.1 + M q.1 q.2
  have hD : IsOpen (W' ×ˢ (univ : Set ℂ)) := hW'.prod isOpen_univ
  have hψ : ContDiffOn ℝ ∞ ψ (W' ×ˢ univ) :=
    ((hσ.mono hW'W).comp contDiff_fst.contDiffOn fun q hq => hq.1).add
      ((hM.comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply contDiff_snd.contDiffOn)
  have h0 : ((0 : EuclideanSpace ℝ (Fin k)), (0 : ℂ)) ∈ W' ×ˢ (univ : Set ℂ) :=
    ⟨hW'0, mem_univ _⟩
  have hψat := hψ.contDiffAt (hD.mem_nhds h0)
  have hd0 : ∀ v, fderiv ℝ ψ (0, 0) v = fderiv ℝ σ 0 v.1 + M 0 v.2 := fun v => by
    rw [show ψ = fun q : EuclideanSpace ℝ (Fin k) × ℂ => σ q.1 + M q.1 q.2 from rfl,
      fderiv_base_add_frame (hA 0 hW0).differentiableAt
        ((hM.contDiffAt (hW'.mem_nhds hW'0)).differentiableAt (by simp))]
    simp
  have hinj0 : Injective (fderiv ℝ ψ (0, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hd0] at hv
    have hv2 : v.2 = 0 := by
      have h := congrArg (fun x => ⟪M 0 v.2, x⟫_ℝ) hv
      simp only [inner_add_right, inner_zero_right, (hMspec 0 hW'0).2,
        (hMspec 0 hW'0).1, zero_add] at h
      exact inner_self_eq_zero.1 h
    rw [hv2, map_zero, add_zero] at hv
    exact Prod.ext (by rw [← hLA 0 hW0 v.1, hv, map_zero]; rfl) hv2
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin k) × ℂ) = finrank ℝ E := by
    simp [hk, Complex.finrank_real_complex]
  let e0 : (EuclideanSpace ℝ (Fin k) × ℂ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ (0, 0)).toLinearMap ⟨hinj0,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj0⟩
      ).toContinuousLinearEquiv
  have he0 : HasFDerivAt ψ (e0 : _ →L[ℝ] E) (0, 0) :=
    (hψat.differentiableAt (by simp)).hasFDerivAt
  let h := hψat.toOpenPartialHomeomorph ψ he0 (by simp)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (h.open_source.inter
    ((hψ.continuousOn_fderiv_of_isOpen hD (by simp)).isOpen_inter_preimage hD
      (ContinuousLinearEquiv.isOpen (E := EuclideanSpace ℝ (Fin k) × ℂ) (F := E)))) 0
    ⟨hψat.mem_toOpenPartialHomeomorph_source he0 (by simp), h0, e0, he0.fderiv.symm⟩
  have hbij : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) ρ, Bijective (fderiv ℝ ψ q) :=
    fun q hq => by
      obtain ⟨e, he⟩ := (hρsub hq).2.2
      rw [← he]
      exact e.bijective
  have hinj : InjOn ψ (ball 0 ρ) := h.injOn.mono fun q hq => (hρsub hq).1
  have hρW : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ρ, u ∈ W' := fun u hu =>
    (hρsub (show ((u, (0 : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 ρ by
      simpa [mem_ball_zero_iff, Prod.norm_def] using hu)).2.1.1
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff_ball.1
    ((hU.eventually_mem hpU).and ((show Tendsto (fun x => L (x - p)) (𝓝 p) (𝓝 0) from
      (by fun_prop : Continuous fun x => L (x - p)).tendsto' p 0 (by simp)).eventually
        (ball_mem_nhds 0 hρ)))
  obtain ⟨η, hη, hηψ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (ball_mem_nhds _ hρ)
    (hψat.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (ψ (0, 0)) (lt_min (half_pos hr) hρ))))
  have hψ0 : ψ (0, 0) = p := by simp [ψ, hσ0]
  have hηρ : ball (0 : EuclideanSpace ℝ (Fin k) × ℂ) η ⊆ ball 0 ρ := fun q hq => (hηψ hq).1
  have hηW : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin k)) η, u ∈ W' := fun u hu =>
    hρW u (by
      have := hηρ (show ((u, (0 : ℂ)) : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 η by
        simpa [mem_ball_zero_iff, Prod.norm_def] using hu)
      simpa [mem_ball_zero_iff, Prod.norm_def] using this)
  refine ⟨⟨η, σ, M, hη, hσ0, hσ.mono fun u hu => hW'W (hηW u hu),
    hM.mono fun u hu => hηW u hu, fun u hu => (hMspec u (hηW u hu)).1,
    fun u hu => (hMspec u (hηW u hu)).2, fun u hu => (hWU u (hW'W (hηW u hu))).1.2,
    fun u hu => ?_, hinj.mono hηρ, fun q hq => hbij q (hηρ hq), fun q hq y hy hxy => ?_⟩⟩
  · have huW := hW'W (hηW u hu)
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro v ⟨γ, hγ0, hγ, hγS⟩
      refine ⟨L v, ?_⟩
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), σ (L (γ r - p)) = γ r := by
        filter_upwards [hγS, (show Tendsto γ (𝓝 0) (𝓝 (σ u)) from
          hγ0 ▸ hγ.continuousAt).eventually (hU.eventually_mem (hWU u huW).1.1)] with r hr hrU
        exact (hUW _ ⟨hrU, hr⟩).2
      have h1 : HasDerivAt (fun r => σ (L (γ r - p))) (fderiv ℝ σ u (L v)) 0 :=
        (show HasFDerivAt σ (fderiv ℝ σ u) (L (γ 0 - p)) by
          rw [hγ0, (hWU u huW).2]; exact hA u huW).comp_hasDerivAt (0 : ℝ)
          (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ.sub_const p))
      exact (h1.congr_of_eventuallyEq (hev.mono fun r hr => hr.symm)).unique hγ
    · rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨fun r : ℝ => σ (u + r • a), by simp, ?_, ?_⟩
      · exact (show HasFDerivAt σ (fderiv ℝ σ u) (u + (0 : ℝ) • a) by
          simpa using hA u huW).comp_hasDerivAt 0
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add u)
      · filter_upwards [(show Tendsto (fun r : ℝ => u + r • a) (𝓝 0) (𝓝 u) from
          (by fun_prop : Continuous fun r : ℝ => u + r • a).tendsto' 0 u (by simp)).eventually
            (hW.eventually_mem huW)] with r hr
        exact (hWU _ hr).1.2
  · change dist (ψ q) y = infDist (ψ q) S at hxy
    set x := ψ q
    have hxp : dist x p < min (r / 2) ρ := by
      simpa [hψ0] using (hηψ hq).2
    have hyp : dist x y ≤ dist x p := hxy.trans_le (infDist_le_dist_of_mem hp)
    obtain ⟨hyU, hyρ⟩ := hrU y (mem_ball.2 (by
      linarith [dist_triangle_left y p x, lt_min_iff.1 hxp |>.1]))
    obtain ⟨hyW, hσy⟩ := hUW y ⟨hyU, hy⟩
    set q' := L (y - p)
    have hq'ρ : ∀ b : ℂ, ‖b‖ < ρ → ((q', b) : EuclideanSpace ℝ (Fin k) × ℂ) ∈ ball 0 ρ :=
      fun b hb => by
        simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
        exact ⟨mem_ball_zero_iff.1 hyρ, hb⟩
    have hperp : ∀ a, ⟪x - y, fderiv ℝ σ q' a⟫_ℝ = 0 := by
      have hmin : IsLocalMin (fun u => ‖x - σ u‖ ^ 2) q' := by
        filter_upwards [hW.mem_nhds hyW] with u hu
        rw [hσy]
        have := hxy.trans_le (infDist_le_dist_of_mem (hWU u hu).1.2)
        rw [dist_eq_norm, dist_eq_norm] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have h := hmin.hasFDerivAt_eq_zero (((hA q' hyW).const_sub x).norm_sq)
      intro a
      have h' := congrArg (fun T : _ →L[ℝ] ℝ => T a) h
      rw [hσy] at h'
      simp [inner_sub_left] at h' ⊢
      linarith
    obtain ⟨⟨a, b⟩, hab⟩ := (hbij (q', 0) (hq'ρ 0 (by simpa using hρ))).2 (x - y)
    have hdq : fderiv ℝ ψ (q', 0) (a, b) = fderiv ℝ σ q' a + M q' b := by
      rw [show ψ = fun q : EuclideanSpace ℝ (Fin k) × ℂ => σ q.1 + M q.1 q.2 from rfl,
        fderiv_base_add_frame (hA q' hyW).differentiableAt
          ((hM.contDiffAt (hW'.mem_nhds (hρW q' hyρ))).differentiableAt (by simp))]
      simp
    rw [hdq] at hab
    have ha : fderiv ℝ σ q' a = 0 := by
      have h := hperp a
      rw [← hab, inner_add_left, (hMspec q' (hρW q' hyρ)).2, add_zero] at h
      exact inner_self_eq_zero.1 h
    rw [ha, zero_add] at hab
    have hb : ‖b‖ < ρ := by
      have : ‖M q' b‖ = ‖b‖ := by
        rw [norm_eq_sqrt_real_inner, (hMspec q' (hρW q' hyρ)).1, ← norm_eq_sqrt_real_inner]
      rw [← this, hab, ← dist_eq_norm]
      linarith [lt_min_iff.1 hxp |>.2]
    have he : ((q', b) : EuclideanSpace ℝ (Fin k) × ℂ) = q := hinj (hq'ρ b hb) (hηρ hq) (by
      show σ q' + M q' b = x
      rw [hσy, hab, add_sub_cancel])
    rw [← he]
    exact hσy.symm

end Manifold.ConeTube
