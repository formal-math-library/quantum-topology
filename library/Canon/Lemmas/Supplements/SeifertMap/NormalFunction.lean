/-
Complex functions that are positive exactly on a Seifert surface.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Supplements.SeifertMap.SurfaceFunction
import Canon.Lemmas.Manifold.EdgeFunction
import Canon.Lemmas.Topology.SelfLinkingOrder.LocalInjective

/-!
# Normal functions of Seifert surfaces

A Seifert surface of a knot in an oriented 3-manifold is, near itself, the set where a smooth
complex function is real and nonnegative.  The function vanishes on the knot and has rank two there.
Its imaginary part is a defining function of the surface, its real part an edge function.

## Main results

* `Supplements.SeifertMap.exists_normalFunction`: the function.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Supplements.SeifertMap

/-- The derivative vanishes along a half-line of zeros. -/
theorem fderiv_eq_zero_of_eventually {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {q v : E} (hf : DifferentiableAt ℝ f q)
    (h : ∀ᶠ t : ℝ in 𝓝[≥] 0, f (q + t • v) = 0) : fderiv ℝ f q v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h2 : HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f q v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ h1
    simpa using hf.hasFDerivAt
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h2.hasDerivWithinAt
    ((hasDerivWithinAt_const 0 _ (0 : ℝ)).congr_of_eventuallyEq h
      (h.self_of_nhdsWithin self_mem_Ici))

section Space

variable {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}

/-- The derivative vanishes along a half-plane of zeros. -/
theorem fderiv_single_eq_zero {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsOpen T) (hq : q ∈ T)
    (hq0 : q 0 = 0) (hf : DifferentiableAt ℝ f q)
    (hf0 : ∀ y ∈ T, y 0 = 0 → q 1 ≤ y 1 → f y = 0) {i : Fin 3} (hi : i ≠ 0) :
    fderiv ℝ f q (EuclideanSpace.single i 1) = 0 := by
  refine fderiv_eq_zero_of_eventually hf ?_
  have hc : ContinuousAt (fun t : ℝ => q + t • EuclideanSpace.single i (1 : ℝ)) 0 := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.preimage_mem_nhds (hT.mem_nhds (by simpa using hq))),
    self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 ≤ t := ht0
  refine hf0 _ ht (by simp [hq0, hi.symm]) ?_
  rcases eq_or_ne i 1 with rfl | hi1
  · simpa using ht0'
  · simp [hi1.symm]

/-- Two functions with independent differentials across a line and the coordinate of the line
separate the points near one of the line. -/
theorem exists_nhds_separated (hf : ContDiffAt ℝ 1 f q) (hg : ContDiffAt ℝ 1 g q)
    (h0 : fderiv ℝ f q ≠ 0) (h1 : fderiv ℝ f q (EuclideanSpace.single 1 1) = 0)
    (h2 : fderiv ℝ f q (EuclideanSpace.single 2 1) = 0)
    (hg1 : fderiv ℝ g q (EuclideanSpace.single 1 1) ≠ 0) :
    ∃ U ∈ 𝓝 q, ∀ y ∈ U, ∀ z ∈ U, f y = f z → g y = g z → y 2 = z 2 → y = z := by
  let c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hv : ∀ v : EuclideanSpace ℝ (Fin 3), v = v 0 • EuclideanSpace.single 0 1 +
      v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 := fun v => by
    ext i
    fin_cases i <;> simp
  have hf0 : fderiv ℝ f q (EuclideanSpace.single 0 1) ≠ 0 := fun h => h0 <| by
    ext v
    rw [hv v]
    simp [h, h1, h2]
  obtain ⟨U, hU, hinj⟩ := SelfLinkingOrder.exists_injOn_of_hasStrictFDerivAt
    ((hf.hasStrictFDerivAt one_ne_zero).prodMk
      ((hg.hasStrictFDerivAt one_ne_zero).prodMk c.hasStrictFDerivAt))
    ((injective_iff_map_eq_zero _).2 fun v hv0 => by
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv0
      obtain ⟨e1, e2, e3⟩ := hv0
      have e3' : v 2 = 0 := e3
      have e0 : v 0 = 0 := by
        rw [hv v] at e1
        simpa [h1, h2, hf0] using e1
      have e4 : v 1 = 0 := by
        rw [hv v, e0, e3'] at e2
        simpa [hg1] using e2
      rw [hv v, e0, e4, e3']
      simp)
  exact ⟨U, hU, fun y hy z hz e1 e2 e3 => hinj hy hz (by simp [e1, e2, c, e3])⟩

/-- If `f` vanishes on a half-plane and `g` in it on the edge only, and their differentials are
independent at a point of the edge, then `f = 0` and `0 ≤ g` only on the half-plane near the
point. -/
theorem eventually_mem_halfPlane {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsOpen T) (hq : q ∈ T)
    (hq0 : q 0 = 0) (hq1 : q 1 = 0) (hf : ContDiffOn ℝ 1 f T) (hg : ContDiffOn ℝ 1 g T)
    (hf0 : ∀ y ∈ T, y 0 = 0 → 0 ≤ y 1 → f y = 0) (hg0 : ∀ y ∈ T, y 0 = 0 → y 1 = 0 → g y = 0)
    (hgp : ∀ y ∈ T, y 0 = 0 → 0 < y 1 → 0 < g y) (h0 : fderiv ℝ f q ≠ 0)
    (hg1 : fderiv ℝ g q (EuclideanSpace.single 1 1) ≠ 0) :
    ∀ᶠ y in 𝓝 q, f y = 0 → 0 ≤ g y → y 0 = 0 ∧ 0 ≤ y 1 := by
  have hfq := hf.contDiffAt (hT.mem_nhds hq)
  have hgq := hg.contDiffAt (hT.mem_nhds hq)
  have hz : ∀ i : Fin 3, i ≠ 0 → fderiv ℝ f q (EuclideanSpace.single i 1) = 0 := fun i hi =>
    fderiv_single_eq_zero hT hq hq0 (hfq.differentiableAt one_ne_zero)
      (fun y hy hy0 hy1 => hf0 y hy hy0 (hq1 ▸ hy1)) hi
  obtain ⟨U, hU, hUi⟩ := exists_nhds_separated hfq hgq h0 (hz 1 (by simp)) (hz 2 (by simp)) hg1
  let m : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[0, p.1, p.2]
  have hm : Continuous m := by fun_prop
  have hmq : m (0, q 2) = q := by
    ext i
    fin_cases i <;> simp [m, hq0, hq1]
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hm.continuousAt.preimage_mem_nhds (hmq.symm ▸ inter_mem hU (hT.mem_nhds hq)))
  have hmem : ∀ s ∈ Icc 0 ε, ∀ t, dist t (q 2) ≤ ε → m (s, t) ∈ U ∩ T := fun s hs t ht => by
    refine hεU ?_
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (by simpa [abs_of_nonneg hs.1] using hs.2) ht
  have h2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => y 2) q := by fun_prop
  have hlt : ∀ᶠ y in 𝓝 q, g y < g (m (ε, y 2)) := by
    have hmem' : m (ε, q 2) ∈ T := (hmem ε (right_mem_Icc.2 hε.le) (q 2) (by simp [hε.le])).2
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => g (m (ε, y 2))) q :=
      ContinuousAt.comp (f := fun y : EuclideanSpace ℝ (Fin 3) => m (ε, y 2))
        ((hg.continuousOn).continuousAt (hT.mem_nhds hmem')) (by fun_prop)
    refine hgq.continuousAt.eventually_lt hc ?_
    rw [hg0 q hq hq0 hq1]
    exact hgp _ hmem' (by simp [m]) (by simpa [m] using hε)
  filter_upwards [hlt, hU, h2.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hε)]
    with y hy hyU hy2 hfy hgy
  have hy2' : dist (y 2) (q 2) ≤ ε := hy2
  have hcont : ContinuousOn (fun s => g (m (s, y 2))) (Icc 0 ε) :=
    hg.continuousOn.comp (by fun_prop) fun s hs => (hmem s hs _ hy2').2
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hε.le hcont ⟨by
    beta_reduce
    rw [hg0 _ (hmem 0 (left_mem_Icc.2 hε.le) _ hy2').2 (by simp [m]) (by simp [m])]
    exact hgy, hy.le⟩
  obtain ⟨h3, h4⟩ := hmem s hs _ hy2'
  rw [hUi y hyU _ h3 (by rw [hfy, hf0 _ h4 (by simp [m]) (by simpa [m] using hs.1)]) hsy.symm
    (by simp [m])]
  exact ⟨by simp [m], by simpa [m] using hs.1⟩

/-- If `f` vanishes on a plane with nonzero differential at one of its points, then `f = 0` only on
the plane near the point. -/
theorem eventually_mem_plane {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsOpen T) (hq : q ∈ T)
    (hq0 : q 0 = 0) (hf : ContDiffOn ℝ 1 f T) (hf0 : ∀ y ∈ T, y 0 = 0 → f y = 0)
    (h0 : fderiv ℝ f q ≠ 0) : ∀ᶠ y in 𝓝 q, f y = 0 → y 0 = 0 := by
  have hfq := hf.contDiffAt (hT.mem_nhds hq)
  have hz : ∀ i : Fin 3, i ≠ 0 → fderiv ℝ f q (EuclideanSpace.single i 1) = 0 := fun i hi =>
    fderiv_single_eq_zero hT hq hq0 (hfq.differentiableAt one_ne_zero)
      (fun y hy hy0 _ => hf0 y hy hy0) hi
  let c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  obtain ⟨U, hU, hUi⟩ := exists_nhds_separated (g := c) hfq c.contDiff.contDiffAt h0
    (hz 1 (by simp)) (hz 2 (by simp)) (by rw [c.fderiv]; simp [c])
  let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => !₂[0, y 1, y 2]
  have hm : Continuous m := by fun_prop
  have hmq : m q = q := by
    ext i
    fin_cases i <;> simp [m, hq0]
  filter_upwards [hU, hm.continuousAt.preimage_mem_nhds (hmq.symm ▸ inter_mem hU (hT.mem_nhds hq))]
    with y hy hym hfy
  rw [hUi y hy _ hym.1 (hfy.trans (hf0 _ hym.2 (by simp [m])).symm) (by simp [m, c]) (by simp [m])]
  simp [m]

end Space

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F C : Set M} {u v : M → ℝ} {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- A smooth function is smooth in a chart. -/
theorem contDiffOn_comp_symm (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) : ContDiffOn ℝ 1 (u ∘ e.symm) e.target :=
  (contMDiffOn_iff_contDiffOn.1
    (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))).of_le (by simp)

/-- A function with nonzero differential has nonzero derivative in a chart. -/
theorem fderiv_comp_symm_ne_zero (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp : p ∈ e.source)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p ≠ 0) :
    fderiv ℝ (u ∘ e.symm) (e p) ≠ 0 := by
  intro h
  have h1 : u =ᶠ[𝓝 p] (u ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with y hy
    rw [comp_apply, comp_apply, e.left_inv hy]
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) (u ∘ e.symm) (e p) :=
    (((contDiffOn_comp_symm he hu).contDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).differentiableAt one_ne_zero).mdifferentiableAt
  rw [h1.mfderiv_eq, mfderiv_comp p h2 ((contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt
    (by simp)), mfderiv_eq_fderiv, h] at hd
  exact hd (ContinuousLinearMap.zero_comp _)

/-- Near an inner point of a surface, a function that vanishes on it with nonzero differential
vanishes only there. -/
theorem eventually_mem_of_isSurfaceAt (h : Knot.IsSurfaceAt F p) (hp : p ∈ F)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ y ∈ F, u y = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p ≠ 0) : ∀ᶠ y in 𝓝 p, u y = 0 → y ∈ F := by
  obtain ⟨e, he, hpe, h⟩ := h
  have h1 := eventually_mem_plane e.open_target (e.map_source hpe)
    ((mem_iff_of_image_eq h hpe).1 hp) (contDiffOn_comp_symm he hu)
    (fun y hy hy0 => hu0 _ ((mem_iff_of_image_eq h (e.map_target hy)).2 (by
      rw [e.right_inv hy]; exact hy0)))
    (fderiv_comp_symm_ne_zero he hpe hu hd)
  filter_upwards [(e.continuousAt hpe).eventually h1, e.open_source.mem_nhds hpe] with y hy hye hy0
  exact (mem_iff_of_image_eq h hye).2 (hy (by rwa [comp_apply, e.left_inv hye]))

/-- Near a point of its edge, a surface is the part where an edge function is nonnegative of the
zeros of a function that vanishes on it with nonzero differential. -/
theorem eventually_mem_of_isEdgeChart (he : Manifold.IsEdgeChart F C e) (hpe : p ∈ e.source)
    (hp : p ∈ C) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ y ∈ F, u y = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p ≠ 0) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hvF : ∀ y ∈ F, 0 ≤ v y) (hvC : ∀ y ∈ C, v y = 0) (hvF0 : ∀ y ∈ F, v y = 0 → y ∈ C)
    (hdv : fderiv ℝ (v ∘ e.symm) (e p) (EuclideanSpace.single 1 1) ≠ 0) :
    ∀ᶠ y in 𝓝 p, u y = 0 → 0 ≤ v y → y ∈ F := by
  obtain ⟨h0, h1⟩ := he.apply_of_mem_edge hpe hp
  have h2 := eventually_mem_halfPlane e.open_target (e.map_source hpe) h0 h1
    (contDiffOn_comp_symm he.1 hu) (contDiffOn_comp_symm he.1 hv)
    (fun y hy hy0 hy1 => hu0 _ (he.symm_mem hy hy0 hy1))
    (fun y hy hy0 hy1 => hvC _ (he.symm_mem_edge hy hy0 hy1))
    (fun y hy hy0 hy1 => (hvF _ (he.symm_mem hy hy0 hy1.le)).lt_of_ne fun h => hy1.ne' (by
      have h3 := he.apply_of_mem_edge (e.map_target hy)
        (hvF0 _ (he.symm_mem hy hy0 hy1.le) h.symm)
      rw [e.right_inv hy] at h3
      exact h3.2))
    (fderiv_comp_symm_ne_zero he.1 hpe hu hd) hdv
  filter_upwards [(e.continuousAt hpe).eventually h2, e.open_source.mem_nhds hpe]
    with y hy hye hy0 hy1
  simp only [comp_apply, e.left_inv hye] at hy
  exact he.mem_of_apply hye (hy hy0 hy1).1 (hy hy0 hy1).2

/-- The derivative in a chart is the differential at a tangent vector. -/
theorem exists_mfderiv_eq (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp : p ∈ e.source)
    (w : EuclideanSpace ℝ (Fin 3)) : ∃ a : TangentSpace (𝓡 3) p, ∀ u : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u p a : ℝ) = fderiv ℝ (u ∘ e.symm) (e p) w := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = p := ⟨e p, e.map_source hp, e.left_inv hp⟩
  refine ⟨mfderiv (𝓡 3) (𝓡 3) e.symm y w, fun u hu => ?_⟩
  have h1 := mfderiv_comp y ((hu (e.symm y)).mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  rw [e.right_inv hy, h1]
  rfl

/-- **Normal functions**: near a Seifert surface of a knot in an oriented 3-manifold, the surface is
the set where a smooth complex function is real and nonnegative.  The function vanishes on the knot
and has rank two there, and its imaginary part has nonzero differential along the surface. -/
theorem exists_normalFunction [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (hF : Knot.IsSeifertSurface K F) :
    ∃ u v : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
      (∀ x ∈ F, u x = 0 ∧ 0 ≤ v x ∧ (v x = 0 ↔ x ∈ K.carrier) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x ∈ K.carrier, ∃ a, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x a = 0 ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x a ≠ 0) ∧
      ∀ᶠ x in 𝓝ˢ F, u x = 0 → 0 ≤ v x → x ∈ F := by
  obtain ⟨u, hu, huF⟩ := exists_surfaceFunction o hF
  obtain ⟨-, hFi, hK⟩ := hF
  have hedge : ∀ p ∈ K.carrier, ∃ e, Manifold.IsEdgeChart F K.carrier e ∧ p ∈ e.source :=
    fun p hp => by
      obtain ⟨e, he, hpe, h⟩ := hK p hp
      exact ⟨e, ⟨he, h⟩, hpe⟩
  obtain ⟨v, hv, hvF, hvK, hvF0, hdv⟩ := Manifold.exists_edgeFunction K.isCompact_carrier hedge
  refine ⟨u, v, hu, hv, fun x hx => ⟨(huF x hx).1, hvF x hx, ⟨hvF0 x hx, hvK x⟩, (huF x hx).2⟩,
    fun x hx => ?_, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  · obtain ⟨e, he, hxe⟩ := hedge x hx
    obtain ⟨a, ha⟩ := exists_mfderiv_eq he.1 hxe (EuclideanSpace.single 1 1)
    obtain ⟨h0, h1⟩ := he.apply_of_mem_edge hxe hx
    have h2 := (contDiffOn_comp_symm he.1 hu).contDiffAt (e.open_target.mem_nhds (e.map_source hxe))
    refine ⟨a, (ha u hu).trans ?_, (ha v hv).trans_ne (hdv x hx e he hxe).ne'⟩
    exact fderiv_single_eq_zero e.open_target (e.map_source hxe) h0
      (h2.differentiableAt one_ne_zero)
      (fun y hy hy0 hy1 => (huF _ (he.symm_mem hy hy0 (h1 ▸ hy1))).1) one_ne_zero
  · by_cases hxK : x ∈ K.carrier
    · obtain ⟨e, he, hxe⟩ := hedge x hxK
      exact eventually_mem_of_isEdgeChart he hxe hxK hu (fun y hy => (huF y hy).1) (huF x hx).2 hv
        hvF hvK hvF0 (hdv x hxK e he hxe).ne'
    · filter_upwards [eventually_mem_of_isSurfaceAt (hFi x ⟨hx, hxK⟩) hx hu
        (fun y hy => (huF y hy).1) (huF x hx).2] with y hy hy0 _
      exact hy hy0

end Supplements.SeifertMap
