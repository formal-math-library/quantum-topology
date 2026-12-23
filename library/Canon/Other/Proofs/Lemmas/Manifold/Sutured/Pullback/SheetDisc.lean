import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.RegularCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Topology.Plane.CompactUnions

/-!
# A disc in a level as a meridian disc

An embedded closed disc lies in a regular level `G = 0`, and a second function `H` vanishes on its
rim and is independent of `G` at its zeros on the disc. Then, after a change of sign, `H` has a
meridian chart as near to the disc as prescribed, with the level as middle plane. A function that
is independent of `G` at its zeros, non-negative on the disc and positive on its rim is positive on
the disc.

Route: the disc lies in a smooth plane in the level. There the zeros on the disc are the rim and
finitely many circles; the innermost bounds, by Schoenflies, a round disc without zeros inside,
and the flow of the level thickens it to a chart.

## Main results

* `Canon.Chartwise.image_sphere_mem_nhds`
* `Canon.Chartwise.exists_diffeomorph_disc`
* `Canon.Chartwise.fderiv_comp_plane_ne_zero`
* `Canon.Chartwise.pos_of_levelDisc`
* `Canon.Chartwise.exists_meridianChart_of_levelDisc`
* `Canon.Chartwise.exists_innermost_levelDisc`
-/

noncomputable section

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Real

namespace Canon.Chartwise

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An injective function on a piece of the circle takes a neighbourhood of each of its values. -/
theorem image_sphere_mem_nhds {a : ℂ → ℝ} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) {V : Set ℂ}
    (hV : V ∈ 𝓝[sphere 0 1] z) (ha : ContinuousOn a (sphere 0 1 ∩ V))
    (hi : InjOn a (sphere 0 1 ∩ V)) : a '' (sphere 0 1 ∩ V) ∈ 𝓝 (a z) := by
  set c : ℝ → ℂ := fun t => z * circleMap 0 1 t
  have hcS : ∀ t, c t ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [c, mem_sphere_zero_iff_norm.1 hz]
  have hc : Continuous c := continuous_const.mul (continuous_circleMap 0 1)
  have hc0 : c 0 = z := by simp [c, circleMap]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ V := (tendsto_nhdsWithin_iff.2
    ⟨hc.tendsto' 0 z hc0, Eventually.of_forall hcS⟩).eventually_mem hV
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) one_pos
  have hmem : MapsTo c (Icc (-δ) δ) (sphere 0 1 ∩ V) := fun t ht => ⟨hcS t, hrV (by
    rw [Real.dist_eq, sub_zero]
    linarith [abs_le.2 ht, min_le_left (r / 2) 1])⟩
  have hci : InjOn c (Icc (-δ) δ) := fun s hs t ht h => by
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    refine eq_of_circleMap_eq (R := 1) (c := 0) one_ne_zero ?_ (mul_left_cancel₀ hz0 h)
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, min_le_right (r / 2) 1, Real.two_le_pi]
  have hf : ContinuousOn (a ∘ c) (Icc (-δ) δ) := ha.comp hc.continuousOn hmem
  have hle : -δ ≤ δ := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hsub : (a ∘ c) '' Icc (-δ) δ ⊆ a '' (sphere 0 1 ∩ V) := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem a (hmem ht)
  rw [show a z = (a ∘ c) 0 by simp [hc0]]
  rcases hf.strictMonoOn_of_injOn_Icc' hle (hi.comp hci hmem) with h | h
  · exact mem_of_superset (Icc_mem_nhds (h (left_mem_Icc.2 hle) h0 (by linarith))
      (h h0 (right_mem_Icc.2 hle) hδ)) ((intermediate_value_Icc hle hf).trans hsub)
  · exact mem_of_superset (Icc_mem_nhds (h h0 (right_mem_Icc.2 hle) hδ)
      (h (left_mem_Icc.2 hle) h0 (by linarith))) ((intermediate_value_Icc' hle hf).trans hsub)

/-! ### The plane -/

/-- A bounded non-empty open set off the unit circle of the plane that has no boundary points off
the circle is the open disc. -/
private theorem eq_ball_of_closure_subset {V : Set ℂ} (hV : IsOpen V)
    (hne : V.Nonempty) (hb : Bornology.IsBounded V) (hd : Disjoint V (sphere 0 1))
    (hcl : closure V ⊆ V ∪ sphere 0 1) : V = ball 0 1 := by
  have hfull : ∀ C, IsPreconnected C → Disjoint C (sphere (0 : ℂ) 1) → (C ∩ V).Nonempty → C ⊆ V :=
    fun C hC hCs hCV x hx => by
      by_contra hxV
      obtain ⟨y, hy, h1, h2⟩ := hC V (closure V)ᶜ hV isClosed_closure.isOpen_compl
        (fun y hy => by
          by_contra h
          rw [mem_union, mem_compl_iff, not_or, not_not] at h
          exact h.1 ((hcl h.2).resolve_right fun hs => disjoint_left.1 hCs hy hs))
        hCV ⟨x, hx, fun h => hxV ((hcl h).resolve_right fun hs => disjoint_left.1 hCs hx hs)⟩
      exact h2 (subset_closure h1)
  have hsub : V ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball_zero_iff]
    by_contra hlt
    have h1 : 1 < ‖x‖ := (not_lt.1 hlt).lt_of_ne' fun h =>
      disjoint_left.1 hd hx (mem_sphere_zero_iff_norm.2 h)
    have hray : (fun t : ℝ => t • x) '' Ici 1 ⊆ V := hfull _
      (isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn)
      (disjoint_left.2 fun y ⟨t, ht, hty⟩ hy => by
        rw [← hty, mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (zero_le_one.trans ht)] at hy
        nlinarith [mem_Ici.1 ht])
      ⟨x, ⟨1, self_mem_Ici, one_smul _ x⟩, hx⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have h2 : (max 1 (R + 1)) • x ∈ closedBall (0 : ℂ) R :=
      hR (hray ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    nlinarith [le_max_left 1 (R + 1), le_max_right 1 (R + 1)]
  obtain ⟨x, hx⟩ := hne
  exact hsub.antisymm (hfull _ (convex_ball (0 : ℂ) 1).isPreconnected
    sphere_disjoint_ball.symm ⟨x, hsub hx, hx⟩)

/-- In the plane the rim of a disc on which a function vanishes regularly is isolated among the
zeros of the function. -/
private theorem eventually_mem_rim {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {d : ℂ → ℂ}
    (hd : IsDiscMap d) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, q (d z) = 0)
    (hreg : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ q (d z) ≠ 0) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∀ᶠ x in 𝓝 (d z), q x = 0 → x ∈ d '' sphere 0 1 := by
  obtain ⟨ψ, hxψ, -, -, hψA⟩ := PlaneCurves.IsRegularCurveAt.exists_curveChart
    (A := q ⁻¹' {0}) (x := d z)
    ⟨q, univ, isOpen_univ, mem_univ _, hq.contDiffOn, by simp, hreg z hz⟩
  have hdc := hd.continuousOn.mono (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  set V := d ⁻¹' ψ.source
  have hV : V ∈ 𝓝[sphere 0 1] z := hdc z hz (ψ.open_source.mem_nhds hxψ)
  have hfst : ∀ u ∈ sphere (0 : ℂ) 1 ∩ V, (ψ (d u)).1 = 0 := fun u hu =>
    (hψA _ hu.2).1 (h0 u hu.1)
  have himg := image_sphere_mem_nhds (a := fun u => (ψ (d u)).2) hz hV
    (continuous_snd.comp_continuousOn
      (ψ.continuousOn.comp (hdc.mono inter_subset_left) fun u hu => hu.2))
    fun u hu v hv h => hd.injOn (sphere_subset_closedBall hu.1) (sphere_subset_closedBall hv.1)
      (ψ.injOn hu.2 hv.2 (Prod.ext ((hfst u hu).trans (hfst v hv).symm) h))
  filter_upwards [ψ.open_source.mem_nhds hxψ,
    (continuous_snd.continuousAt.comp (ψ.continuousAt hxψ)).preimage_mem_nhds himg] with x hx hx'
    hx0
  obtain ⟨u, hu, huv⟩ := hx'
  exact ⟨u, hu.1, ψ.injOn hu.2 hx (Prod.ext ((hfst u hu).trans ((hψA x hx).1 hx0).symm) huv)⟩

/-- A disc in the plane on whose rim a function vanishes regularly is the image of the round disc
under a diffeomorphism of the plane. -/
theorem exists_diffeomorph_disc {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) {d : ℂ → ℂ}
    (hd : IsDiscMap d) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, q (d z) = 0)
    (hreg : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ q (d z) ≠ 0) :
    ∃ Ψ : ℂ ≃ₘ[ℝ] ℂ, Ψ '' sphere 0 1 = d '' sphere 0 1 ∧
      Ψ '' closedBall 0 1 = d '' closedBall 0 1 := by
  set K := d '' sphere 0 1
  have hK : IsCompact K := (isCompact_sphere _ _).image_of_continuousOn
    (hd.continuousOn.mono sphere_subset_closedBall)
  set U := {x | ∀ᶠ y in 𝓝 x, q y = 0 → y ∈ K}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact eventually_mem_rim hq hd h0 hreg hz
  obtain ⟨n, ψ, hdis, hun⟩ := Alexander.exists_circles hU hK hKU hq.contDiffOn
    (fun x hx => ⟨fun ⟨z, hz, e⟩ => e ▸ h0 z hz, fun h => mem_of_mem_nhds hx h⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact hreg z hz)
  obtain ⟨i, hi⟩ : ∃ i, d 1 ∈ ψ i '' sphere 0 1 :=
    mem_iUnion.1 (hun.symm.subset (mem_image_of_mem d (by simp)))
  refine ⟨ψ i, ?_⟩
  have hclosed : ∀ j, IsClosed (ψ j '' sphere 0 1) := fun j =>
    ((isCompact_sphere _ _).image (ψ j).continuous).isClosed
  have hcirc : ψ i '' sphere 0 1 = K := by
    refine (subset_iUnion (fun j => ψ j '' sphere 0 1) i |>.trans hun.subset).antisymm ?_
    set B := ⋃ j ∈ ({j | j ≠ i} : Set (Fin n)), ψ j '' sphere 0 1
    have hB : IsClosed B := (toFinite _).isClosed_biUnion fun j _ => hclosed j
    have hAB : Disjoint (ψ i '' sphere 0 1) B :=
      disjoint_iUnion₂_right.2 fun j hj => hdis (Ne.symm hj)
    have hKp : IsPreconnected K :=
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        0 1).image d (hd.continuousOn.mono sphere_subset_closedBall)
    have hcov : K ⊆ ψ i '' sphere 0 1 ∪ B := fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hun.symm.subset hx)
      exact (em (j = i)).imp (fun h : j = i => h ▸ hj) fun h =>
        mem_biUnion (show j ∈ {j | j ≠ i} from h) hj
    intro x hx
    refine (hcov hx).resolve_right fun hxB => ?_
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hKp _ _ (hclosed i) hB hcov
      ⟨d 1, mem_image_of_mem d (by simp), hi⟩ ⟨x, hx, hxB⟩
    exact disjoint_left.1 hAB hy hy'
  refine ⟨hcirc, ?_⟩
  set V := ψ i ⁻¹' (d '' ball 0 1)
  have hV : V = (ψ i).symm '' (d '' ball 0 1) := ((ψ i).toEquiv.image_symm_eq_preimage _).symm
  have hVS : V = ball 0 1 := by
    refine eq_ball_of_closure_subset
      ((hd.isOpen_image_ball hasPlaneCharts_plane).preimage (ψ i).continuous) ?_ ?_ ?_ ?_
    · rw [hV]
      exact ((nonempty_ball.2 one_pos).image d).image _
    · refine (hd.isCompact_image.image (ψ i).symm.continuous).isBounded.subset ?_
      rw [hV]
      exact image_mono (image_mono ball_subset_closedBall)
    · refine disjoint_left.2 fun z hz hzs => ?_
      obtain ⟨w, hw, hwz⟩ := hz
      obtain ⟨u, hu, huz⟩ := hcirc.subset (mem_image_of_mem (ψ i) hzs)
      exact disjoint_left.1 sphere_disjoint_ball hu (hd.injOn (sphere_subset_closedBall hu)
        (ball_subset_closedBall hw) (huz.trans hwz.symm) ▸ hw)
    · refine (closure_minimal ?_ (hd.isCompact_image.isClosed.preimage (ψ i).continuous)).trans ?_
      · exact preimage_mono (image_mono ball_subset_closedBall)
      · rintro z ⟨w, hw, hwz⟩
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
        · exact .inl ⟨w, mem_ball_zero_iff.2 h, hwz⟩
        · obtain ⟨u, hu, huz⟩ := hcirc.superset (mem_image_of_mem d (mem_sphere_zero_iff_norm.2 h))
          exact .inr ((ψ i).injective (huz.trans hwz) ▸ hu)
  rw [← ball_union_sphere, image_union, image_union, hcirc]
  congr 1
  conv_lhs => rw [← hVS]
  exact image_preimage_eq _ (EquivLike.surjective (ψ i))

/-- A diffeomorphism of the plane that carries the unit circle into the open unit disc carries the
closed disc into it. -/
private theorem image_closedBall_subset_ball {T : ℂ ≃ₘ[ℝ] ℂ}
    (hT : T '' sphere 0 1 ⊆ ball 0 1) : T '' closedBall 0 1 ⊆ ball 0 1 := by
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_ball_zero_iff]
  by_contra! hle
  set C : Set ℂ := T.symm '' ((fun s : ℝ => s • T u) '' Ici 1)
  have hC : IsPreconnected C := (isPreconnected_Ici.image _
    (continuous_id.smul continuous_const).continuousOn).image _ T.symm.continuous.continuousOn
  have hCs : ∀ v ∈ C, v ∉ sphere (0 : ℂ) 1 := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ hv
    have h1 := mem_ball_zero_iff.1 (hT (mem_image_of_mem T hv))
    rw [T.apply_symm_apply, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)] at h1
    nlinarith [mem_Ici.1 hs]
  have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne
    fun h => (mem_ball_zero_iff.1 (hT (mem_image_of_mem T (mem_sphere_zero_iff_norm.2 h)))).not_ge
      hle)
  have hsub : C ⊆ ball 0 1 := hC.subset_left_of_subset_union isOpen_ball
    isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall)
    (fun v hv => (em (v ∈ closedBall (0 : ℂ) 1)).imp (fun h => mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 h).lt_of_ne fun h1 => hCs v hv (mem_sphere_zero_iff_norm.2 h1)))
      id) ⟨u, ⟨T u, ⟨1, self_mem_Ici, one_smul _ _⟩, T.symm_apply_apply u⟩, hu1⟩
  obtain ⟨R, hR⟩ :=
    ((isCompact_closedBall (0 : ℂ) 1).image T.continuous).isBounded.subset_closedBall
    (0 : ℂ)
  set s := max 1 (R + 1)
  have h2 := hR ⟨T.symm (s • T u), ball_subset_closedBall (hsub (mem_image_of_mem _
    ⟨s, mem_Ici.2 (le_max_left _ _), rfl⟩)), T.apply_symm_apply _⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
  nlinarith [le_max_left 1 (R + 1), le_max_right 1 (R + 1)]

/-- A diffeomorphism of the plane keeps differentials non-zero. -/
private theorem fderiv_comp_diffeomorph_ne_zero {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    {Ψ : ℂ ≃ₘ[ℝ] ℂ} {x : ℂ} (h : fderiv ℝ q (Ψ x) ≠ 0) : fderiv ℝ (q ∘ Ψ) x ≠ 0 := fun hzero => by
  have hΨd : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hΨi : ContDiff ℝ ∞ Ψ.symm := Ψ.symm.contMDiff.contDiff
  refine h ?_
  rw [show q = (q ∘ Ψ) ∘ Ψ.symm from funext fun u => by simp,
    fderiv_comp _ ((hq.comp hΨd).differentiable (by simp) _) (hΨi.differentiable (by simp) _),
    Ψ.symm_apply_apply, hzero, ContinuousLinearMap.zero_comp]

/-- Among the circles of regular zeros in a round disc one bounds a disc without zeros inside. -/
private theorem exists_innermost {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (Ψ : ℂ ≃ₘ[ℝ] ℂ)
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, q (Ψ z) = 0)
    (hreg : ∀ z ∈ closedBall (0 : ℂ) 1, q (Ψ z) = 0 → fderiv ℝ q (Ψ z) ≠ 0) :
    ∃ Θ : ℂ ≃ₘ[ℝ] ℂ, (∀ z ∈ sphere (0 : ℂ) 1, q (Θ z) = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, q (Θ z) ≠ 0) ∧ Θ '' closedBall 0 1 ⊆ Ψ '' closedBall 0 1 := by
  set p : ℂ → ℝ := q ∘ Ψ
  have hp : ContDiff ℝ ∞ p := hq.comp Ψ.contMDiff.contDiff
  have hpd : ∀ z ∈ closedBall (0 : ℂ) 1, p z = 0 → fderiv ℝ p z ≠ 0 := fun z hz h =>
    fderiv_comp_diffeomorph_ne_zero hq (hreg z hz h)
  set U := {x | ∀ᶠ y in 𝓝 x, p y = 0 → y ∈ sphere (0 : ℂ) 1}
  have hSU : sphere (0 : ℂ) 1 ⊆ U := fun z hz => by
    have := eventually_mem_rim hp (d := id) ⟨continuousOn_id, injOn_id _⟩ h0
      (fun w hw => hpd w (sphere_subset_closedBall hw) (h0 w hw)) hz
    simpa [U] using this
  set K := (closedBall (0 : ℂ) 1 ∩ p ⁻¹' {0}) \ U
  have hKc : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_singleton.preimage hp.continuous)).diff isOpen_setOfPred_eventually_nhds
  have hKb : K ⊆ ball (0 : ℂ) 1 := fun x hx => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hx.1.1).lt_of_ne fun h => hx.2 (hSU (mem_sphere_zero_iff_norm.2 h)))
  have hmem : ∀ x ∈ ball (0 : ℂ) 1, x ∈ K ↔ p x = 0 := fun x hx =>
    ⟨fun h => h.1.2, fun h => ⟨⟨ball_subset_closedBall hx, h⟩, fun hU =>
      disjoint_left.1 sphere_disjoint_ball (mem_of_mem_nhds hU h) hx⟩⟩
  obtain ⟨n, T, hdis, hun⟩ := Alexander.exists_circles isOpen_ball hKc hKb hp.contDiffOn hmem
    fun x hx => hpd x hx.1.1 hx.1.2
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · rw [iUnion_of_empty] at hun
    exact ⟨Ψ, h0, fun z hz h => hun.symm.subset ((hmem z hz).2 h), subset_rfl⟩
  have hTK : ∀ i, T i '' sphere 0 1 ⊆ K := fun i =>
    (subset_iUnion (fun j => T j '' sphere 0 1) i).trans hun.subset
  have hTb : ∀ i, T i '' closedBall 0 1 ⊆ ball 0 1 := fun i =>
    image_closedBall_subset_ball ((hTK i).trans hKb)
  obtain ⟨i, -, hi⟩ := (toFinite (univ : Set (Fin n))).exists_minimalFor
    (fun j => T j '' closedBall 0 1) univ univ_nonempty
  refine ⟨(T i).trans Ψ, fun z hz => (hTK i (mem_image_of_mem _ hz)).1.2, fun z hz h => ?_, ?_⟩
  · have hxb : T i z ∈ ball (0 : ℂ) 1 := hTb i (mem_image_of_mem _ (ball_subset_closedBall hz))
    obtain ⟨j, hxj⟩ := mem_iUnion.1 (hun.symm.subset ((hmem _ hxb).2 h))
    have hij : i ≠ j := fun e => by
      obtain ⟨w, hw, hwz⟩ := (e ▸ hxj : T i z ∈ T i '' sphere 0 1)
      exact disjoint_left.1 sphere_disjoint_ball hw ((T i).injective hwz ▸ hz)
    set B := (T i).symm '' (T j '' sphere 0 1)
    have hB : IsPreconnected B := ((isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 1).image _
        (T j).continuous.continuousOn).image _ (T i).symm.continuous.continuousOn
    have hBs : Disjoint B (sphere 0 1) := disjoint_left.2 fun v ⟨w, hw, hwv⟩ hv =>
      disjoint_left.1 (hdis hij) ⟨v, hv, by rw [← hwv, (T i).apply_symm_apply]⟩ hw
    have hBb : B ⊆ ball 0 1 := hB.subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall)
      (fun v hv => (em (v ∈ closedBall (0 : ℂ) 1)).imp (fun h => mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 h).lt_of_ne fun h1 =>
          disjoint_left.1 hBs hv (mem_sphere_zero_iff_norm.2 h1))) id)
      ⟨z, ⟨T i z, hxj, (T i).symm_apply_apply z⟩, hz⟩
    have hji : T j '' closedBall 0 1 ⊆ T i '' ball 0 1 := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(T i).symm (T j w), image_closedBall_subset_ball (T := (T j).trans (T i).symm) ?_
        (mem_image_of_mem _ hw), (T i).apply_symm_apply _⟩
      rintro _ ⟨v, hv, rfl⟩
      exact hBb (mem_image_of_mem _ (mem_image_of_mem _ hv))
    have h1 : T i 1 ∈ T i '' ball 0 1 := hji (hi (mem_univ j)
      (hji.trans (image_mono ball_subset_closedBall)) (mem_image_of_mem _ (by simp)))
    rw [(EquivLike.injective (T i)).mem_set_image, mem_ball_zero_iff, norm_one] at h1
    exact lt_irrefl _ h1
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem Ψ (ball_subset_closedBall (hTb i (mem_image_of_mem _ hw)))

/-! ### Discs in a level -/

/-- Two functionals with onto pair do not both vanish on an embedded plane. -/
private theorem comp_ne_zero_of_surjective_prod {A B : E3 →L[ℝ] ℝ} (hs : Surjective (A.prod B))
    {T : ℂ →L[ℝ] E3} (hT : Injective T) (hA : A.comp T = 0) : B.comp T ≠ 0 := fun hB => by
  have h1 : LinearMap.range T.toLinearMap ≤ LinearMap.ker (A.prod B).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact Prod.ext (DFunLike.congr_fun hA v) (DFunLike.congr_fun hB v)
  have h2 := Submodule.finrank_mono h1
  have h3 := (A.prod B).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_of_inj hT, Complex.finrank_real_complex] at h2
  rw [LinearMap.range_eq_top.2 hs, finrank_top, finrank_euclideanSpace_fin,
    Module.finrank_prod, Module.finrank_self] at h3
  omega

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SecondCountableTopology N] {O : Set N} {G : N → ℝ} {g : ℂ → N}

/-- A disc in a regular level lies in a smooth plane in it, whose embedding has smooth left
inverses. -/
theorem exists_plane_of_levelDisc (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0) :
    ∃ (k₀ : ℂ → N) (d : ℂ → ℂ), ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀ ∧ Injective k₀ ∧
      (∀ w, k₀ w ∈ O ∧ G (k₀ w) = 0) ∧
      (∀ w, ∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (k₀ w) ∧ ∀ᶠ v in 𝓝 w, P (k₀ v) = v) ∧
      IsDiscMap d ∧ ∀ z ∈ closedBall (0 : ℂ) 1, k₀ (d z) = g z := by
  classical
  let O' : Opens N := ⟨O, hO⟩
  let G' : O' → ℝ := fun x => G x
  have hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G' := hG.comp contMDiff_subtype_val
  have hdval : ∀ x : O', IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : O' → N) x :=
    fun x => O'.isLocalDiffeomorph_val x
  obtain ⟨cs, hι⟩ := Sutured.exists_isSurfaceIn_zeros hG' fun x hx hd => hdG x x.2 hx (by
    refine Eq.trans ?_ hd
    rw [show G' = G ∘ (Subtype.val : O' → N) from rfl,
      mfderiv_comp x (hG.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)), mfderiv_subtypeVal_opens]
    exact (ContinuousLinearMap.comp_id _).symm)
  have := hι.isManifold
  have hg₀ : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w : {x : O' // G' x = 0}, (w.1 : N) = g z := fun z hz =>
    ⟨⟨⟨g z, (hgO z hz).1⟩, (hgO z hz).2⟩, rfl⟩
  have : SecondCountableTopology O' :=
    inferInstanceAs (SecondCountableTopology (O : Set N))
  have : SecondCountableTopology {x : O' // G' x = 0} :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : Nonempty {x : O' // G' x = 0} := (hg₀ 0 (by simp)).nonempty
  choose! g' hg' using hg₀
  have hgd : IsDiscMap g' := by
    refine ⟨?_, fun a ha b hb h => hg.injOn ha hb (by rw [← hg' a ha, ← hg' b hb, h])⟩
    exact IsInducing.subtypeVal.continuousOn_iff.2
      (IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hg'))
  obtain ⟨e₀, he₀, he₀s, he₀i, hge₀, -⟩ := hgd.exists_smooth_plane isOpen_univ (subset_univ _)
  set k₀ : ℂ → N := fun w => ((e₀ w).1 : N)
  have hk₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀ :=
    contMDiff_subtype_val.comp (hι.contMDiff.comp he₀s)
  have hk₀i : Injective k₀ := fun a b h => he₀.injective (Subtype.ext (Subtype.ext h))
  have hk₀O : ∀ w, k₀ w ∈ O ∧ G (k₀ w) = 0 := fun w => ⟨(e₀ w).1.2, (e₀ w).2⟩
  -- smooth left inverses
  have hleft : ∀ w, ∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (k₀ w) ∧
      ∀ᶠ v in 𝓝 w, P (k₀ v) = v := fun w => by
    let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e₀ w
    have hA : Bijective A := ⟨he₀i w, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1
        (he₀i w)⟩
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₀ w :=
      isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint univ_mem he₀s.contMDiffOn hA
    obtain ⟨Φ, hwΦ, hΦ⟩ := h1
    obtain ⟨V, r, hV, hwV, hr, hrι⟩ := hι.exists_retraction (e₀ w)
    obtain ⟨Ξ, hxΞ, hΞ⟩ := hdval (e₀ w).1
    have e1 : Ξ.invFun (k₀ w) = (e₀ w).1 := by
      show Ξ.invFun ((e₀ w).1 : N) = _
      rw [hΞ hxΞ]
      exact Ξ.left_inv hxΞ
    refine ⟨fun y => Φ.invFun (r (Ξ.invFun y)), ?_, ?_⟩
    · have hy : k₀ w ∈ Ξ.target := by
        show ((e₀ w).1 : N) ∈ _
        rw [hΞ hxΞ]
        exact Ξ.map_source hxΞ
      have hz : r (Ξ.invFun (k₀ w)) ∈ Φ.target := by
        rw [e1, hrι _ hwV, hΦ hwΦ]
        exact Φ.map_source hwΦ
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ Ξ.invFun (k₀ w) :=
        Ξ.contMDiffOn_invFun.contMDiffAt (Ξ.open_target.mem_nhds hy)
      have h3 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ r (Ξ.invFun (k₀ w)) :=
        hr.contMDiffAt (hV.mem_nhds (e1.symm ▸ hwV))
      exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)).comp (k₀ w)
        (ContMDiffAt.comp (g := r) (k₀ w) h3 h2)
    · have hc : Continuous fun v => (e₀ v).1 := continuous_subtype_val.comp he₀.continuous
      filter_upwards [Φ.open_source.mem_nhds hwΦ,
        hc.continuousAt.preimage_mem_nhds (Ξ.open_source.mem_nhds hxΞ),
        hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hwV)] with v hv hvΞ hvV
      have h4 : Ξ.invFun ((e₀ v).1 : N) = (e₀ v).1 :=
        (congrArg Ξ.invFun (hΞ hvΞ)).trans (Ξ.left_inv hvΞ)
      show Φ.invFun (r (Ξ.invFun ((e₀ v).1 : N))) = v
      rw [h4, hrι _ hvV, hΦ hv]
      exact Φ.left_inv hv
  set d : ℂ → ℂ := fun z => invFun e₀ (g' z)
  have hde : ∀ z ∈ closedBall (0 : ℂ) 1, e₀ (d z) = g' z := fun z hz =>
    invFun_eq (hge₀ (mem_image_of_mem g' hz))
  have hdk : ∀ z ∈ closedBall (0 : ℂ) 1, k₀ (d z) = g z := fun z hz => by
    show ((e₀ (d z)).1 : N) = g z
    rw [hde z hz, hg' z hz]
  have hdd : IsDiscMap d :=
    ⟨he₀.isEmbedding.isInducing.continuousOn_iff.2 (hgd.continuousOn.congr hde),
      fun a ha b hb h => hgd.injOn ha hb (by rw [← hde a ha, ← hde b hb, h])⟩
  exact ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hdd, hdk⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N] in
/-- A function independent of the level's equation is regular on a plane in the level. -/
theorem fderiv_comp_plane_ne_zero {k₀ : ℂ → N} (hk₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀)
    (hk₀O : ∀ w, k₀ w ∈ O ∧ G (k₀ w) = 0) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {w : ℂ} {P : N → ℂ}
    (hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (k₀ w)) (hPk : ∀ᶠ v in 𝓝 w, P (k₀ v) = v)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (k₀ w))) :
    fderiv ℝ (H ∘ k₀) w ≠ 0 := fun hzero => by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (k₀ w)
  let B : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (k₀ w)
  let T : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k₀ w
  have hGd := (hG.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (k₀ w))
  have hHd := (hH.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H (k₀ w))
  have hkd := (hk₀.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) k₀ w)
  have hpair : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (k₀ w) : E3 →L[ℝ] ℝ × ℝ) =
      A.prod B :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (k₀ w) (A.prod B) from
      ⟨hGd.hasMFDerivAt.1.prodMk hHd.hasMFDerivAt.1,
        hGd.hasMFDerivAt.2.prodMk hHd.hasMFDerivAt.2⟩).mfderiv
  have hT : Injective T := fun u v huv => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v => v) w
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P (k₀ w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k₀ w)) :=
      ((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp w hkd.hasMFDerivAt).congr_of_eventuallyEq
        (hPk.mono fun v hv => hv.symm)
    have h2 := h1.mfderiv.symm.trans mfderiv_id
    exact (DFunLike.congr_fun h2 u).symm.trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P (k₀ w)) huv).trans (DFunLike.congr_fun h2 v))
  refine comp_ne_zero_of_surjective_prod (A := A) (B := B) ?_ hT ?_ ?_
  · rw [← hpair]; exact hs
  · exact (hGd.hasMFDerivAt.comp w hkd.hasMFDerivAt).mfderiv.symm.trans
      (by rw [show G ∘ k₀ = fun _ => (0 : ℝ) from funext fun v => (hk₀O v).2]
          exact mfderiv_const)
  · refine ((hHd.hasMFDerivAt.comp w hkd.hasMFDerivAt).mfderiv.symm.trans ?_)
    rw [mfderiv_eq_fderiv, hzero]

/-- A function non-negative on a disc in a regular level, positive on its rim and independent of
the level's equation at its zeros is positive on the disc. -/
theorem pos_of_levelDisc (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0) {a : N → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hind : ∀ z ∈ closedBall (0 : ℂ) 1, a (g z) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, a y)) (g z)))
    (hnn : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ a (g z))
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, 0 < a (g z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 < a (g z) := by
  refine (hnn z hz).lt_of_ne' fun h0 => ?_
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne
    fun h => (hrim z (mem_sphere_zero_iff_norm.2 h)).ne' h0)
  obtain ⟨k₀, d, hk₀, -, hk₀O, hleft, hd, hdk⟩ := exists_plane_of_levelDisc hO hG hdG hg hgO
  obtain ⟨P, hP, hPk⟩ := hleft (d z)
  refine fderiv_comp_plane_ne_zero hk₀ hk₀O hG ha hP hPk (by rw [hdk z hz]; exact hind z hz h0)
    (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [(hd.isOpen_image_ball hasPlaneCharts_plane).mem_nhds (mem_image_of_mem d hzb)]
  rintro _ ⟨u, hu, rfl⟩
  simpa [hdk z hz, hdk u (ball_subset_closedBall hu), h0] using hnn u (ball_subset_closedBall hu)

omit [SecondCountableTopology N] in
/-- A smooth plane in a regular level, with smooth left inverses, is thickened along the flow of
the level to a chart in which the level's equation is the last coordinate. -/
theorem exists_planeChart (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {j : ℂ → N}
    (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j) (hji : Injective j) (hjO : ∀ z, j z ∈ O ∧ G (j z) = 0)
    (hjP : ∀ z, ∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (j z) ∧ ∀ᶠ v in 𝓝 z, P (j v) = v)
    {C : Set ℂ} (hC : IsCompact C) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) N, C ×ˢ {0} ⊆ e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target ∧ e.target ⊆ O ∧
      (∀ p ∈ e.source, G (e p) = p.2) ∧ ∀ z, e (z, 0) = j z := by
  obtain ⟨Φ, X, δ, Ω', hc, hBΩ, hΩO, hδ⟩ := exists_isFlowCollar hO hG.contMDiffOn
    (hC.image hj.continuous) (fun y ⟨z, _, hz⟩ => hz ▸ (hjO z).1)
    (fun y ⟨z, _, hz⟩ => hz ▸ hdG _ (hjO z).1 (hjO z).2) (fun y ⟨z, _, hz⟩ => hz ▸ (hjO z).2)
  let F : ℂ × ℝ → N := fun p => Φ p.2 (j p.1)
  have hF : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F :=
    hc.contMDiff_flow.comp (contDiff_snd.contMDiff.prodMk (hj.comp contDiff_fst.contMDiff))
  set U' : Set (ℂ × ℝ) := {p | j p.1 ∈ Ω' ∧ |p.2| < δ}
  have hU' : IsOpen U' := (hc.isOpen.preimage (hj.continuous.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hUval : ∀ p ∈ U', F p ∈ Ω' ∧ G (F p) = p.2 ∧ collarProjection G Φ (F p) = j p.1 :=
    fun p hp => hc.flow_mem hp.1 (hjO _).2 hp.2
  have hKU : C ×ˢ {0} ⊆ U' := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    exact ⟨hBΩ ⟨z, hz, rfl⟩, by simpa using hδ⟩
  have hinjK : InjOn F (C ×ˢ {0}) := by
    rintro ⟨a, s⟩ ⟨-, rfl : s = 0⟩ ⟨b, t⟩ ⟨-, rfl : t = 0⟩ hab
    rw [hji (by simpa [F, hc.zero] using hab : j a = j b)]
  obtain ⟨e, hKe, heU, hef, hes, hes'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := F)
    (hC.prod isCompact_singleton) hU' hKU hF.contMDiffOn hinjK
    fun p hp => by
      obtain ⟨P, hP, hPj⟩ := hjP p.1
      refine ⟨fun y => (P (collarProjection G Φ y), G y), ?_, ?_⟩
      · refine ContMDiffAt.prodMk_space (ContMDiffAt.comp (g := P) _ ?_
          (hc.contMDiffOn_projection.contMDiffAt (hc.isOpen.mem_nhds (hUval p (hKU hp)).1)))
          hG.contMDiffAt
        rw [(hUval p (hKU hp)).2.2]
        exact hP
      · filter_upwards [hU'.mem_nhds (hKU hp), (continuous_fst.tendsto p).eventually hPj]
          with r hr hrP
        obtain ⟨-, hrG, hrπ⟩ := hUval r hr
        rw [hrπ, hrG, hrP]
  refine ⟨e, hKe, hes, hes', fun y hy => ?_, fun p hp => ?_, fun z => ?_⟩
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ e.source, e p = y := ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
    rw [hef]
    exact hΩO (hUval p (heU hp)).1
  · rw [hef]
    exact (hUval p (heU hp)).2.1
  · rw [hef]
    exact hc.zero _

/-- **A level disc gives a meridian disc.** A disc in the regular level `G = 0` inside the open
set `O`, on whose rim `H` vanishes, and where `H` is independent of `G` at its zeros, gives a
meridian chart in `O` of `H` or of `-H` with the level as middle plane. -/
theorem exists_meridianChart_of_levelDisc (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, H (g z) = 0)
    (hind : ∀ z ∈ closedBall (0 : ℂ) 1, H (g z) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (g z))) :
    ∃ (σ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N), (σ = 1 ∨ σ = -1) ∧
      IsMeridianChart (fun x => σ * H x) e ∧ e.target ⊆ O ∧
      (∀ p ∈ e.source, G (e p) = 0 ↔ p.2 = 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, e (z, 0) ∈ g '' closedBall 0 1 := by
  classical
  obtain ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hdd, hdk⟩ := exists_plane_of_levelDisc hO hG hdG hg hgO
  set q : ℂ → ℝ := H ∘ k₀
  have hq : ContDiff ℝ ∞ q := contMDiff_iff_contDiff.1 (hH.comp hk₀)
  have hdq : ∀ z ∈ closedBall (0 : ℂ) 1, q (d z) = H (g z) := fun z hz => congrArg H (hdk z hz)
  have hdreg : ∀ z ∈ closedBall (0 : ℂ) 1, q (d z) = 0 → fderiv ℝ q (d z) ≠ 0 := fun z hz h => by
    obtain ⟨P, hP, hPk⟩ := hleft (d z)
    exact fderiv_comp_plane_ne_zero hk₀ hk₀O hG hH hP hPk
      (by rw [hdk z hz]; exact hind z hz (hdq z hz ▸ h))
  have hd0 : ∀ z ∈ sphere (0 : ℂ) 1, q (d z) = 0 := fun z hz =>
    (hdq z (sphere_subset_closedBall hz)).trans (h0 z hz)
  obtain ⟨Γ, hΓs, hΓc⟩ := exists_diffeomorph_disc hq hdd hd0 fun z hz =>
    hdreg z (sphere_subset_closedBall hz) (hd0 z hz)
  have hΓreg : ∀ z ∈ closedBall (0 : ℂ) 1, q (Γ z) = 0 → fderiv ℝ q (Γ z) ≠ 0 := fun z hz => by
    obtain ⟨u, hu, huz⟩ := hΓc.subset (mem_image_of_mem Γ hz)
    exact huz ▸ hdreg u hu
  obtain ⟨Ψ, hΨ0, hΨn, hΨc⟩ := exists_innermost hq Γ (fun z hz => by
    obtain ⟨u, hu, huz⟩ := hΓs.subset (mem_image_of_mem Γ hz)
    exact huz ▸ hd0 u hu) hΓreg
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * q (Ψ 0) := by
    rcases (hΨn 0 (mem_ball_self one_pos)).lt_or_gt with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hΨpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < σ * q (Ψ z) := fun z hz => by
    by_contra hle
    obtain ⟨v, hv, hv0⟩ := (convex_ball (0 : ℂ) 1).isPreconnected.intermediate_value hz
      (mem_ball_self one_pos) (f := fun v => σ * q (Ψ v))
      ((continuous_const.mul (hq.continuous.comp Ψ.continuous)).continuousOn)
      ⟨not_lt.1 hle, hσ0.le⟩
    exact hΨn v hv ((mul_eq_zero.1 hv0).resolve_left hσne)
  set j : ℂ → N := fun z => k₀ (Ψ z)
  have hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j := hk₀.comp Ψ.contMDiff
  -- the thickened plane
  have hjP : ∀ z, ∃ P : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (j z) ∧
      ∀ᶠ v in 𝓝 z, P (j v) = v := fun z => by
    obtain ⟨P, hP, hPk⟩ := hleft (Ψ z)
    refine ⟨Ψ.symm ∘ P, Ψ.symm.contMDiff.contMDiffAt.comp _ hP, ?_⟩
    filter_upwards [(Ψ.continuous.tendsto z).eventually hPk] with v hv
    exact (congrArg Ψ.symm hv).trans (Ψ.symm_apply_apply v)
  obtain ⟨e₁, hKe, hes, hes', he₁O, he₁G, hplane⟩ := exists_planeChart hO hG hdG hj
    (hk₀i.comp Ψ.injective) (fun z => hk₀O _) hjP (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨e, hes₂, hes₂', hsrc, hsides, htgt, hdiscin, -⟩ := exists_straightened_chart
    (h := fun x => σ * H x) (contMDiff_const.mul hH) hes hes' hKe
    (fun z hz => by
      rw [hplane]
      exact hΨpos z (mem_ball_zero_iff.2 hz))
    (fun z hz => by
      rw [hplane]
      exact mul_eq_zero_of_right _ (hΨ0 z (mem_sphere_zero_iff_norm.2 hz)))
    (fun z hz => by
      have hzs := mem_sphere_zero_iff_norm.2 hz
      obtain ⟨u, hu, huz⟩ := hΨc (mem_image_of_mem Ψ (sphere_subset_closedBall hzs))
      have h1 : (fun v => σ * H (e₁ (v, 0))) = fun v => σ * (q ∘ Ψ) v :=
        funext fun v => by rw [hplane]; rfl
      rw [h1, fderiv_const_mul ((hq.comp Ψ.contMDiff.contDiff).differentiable (by simp) z)]
      refine smul_ne_zero hσne (fderiv_comp_diffeomorph_ne_zero hq ?_)
      rw [← huz]
      exact hΓreg u hu (huz ▸ hΨ0 z hzs))
  refine ⟨σ, e, hσ, ⟨hes₂, hes₂', hsrc, fun p hp => (hsides p hp).1, fun p hp => (hsides p hp).2⟩,
    fun y hy => ?_, fun p hp => ?_, fun z hz => ?_⟩
  · have h1 := (htgt _ (e.map_target hy)).1
    rw [e.right_inv hy] at h1
    exact he₁O h1
  · have h1 := he₁G _ (e₁.map_target (htgt p hp).1)
    rw [e₁.right_inv (htgt p hp).1] at h1
    rw [h1]
    exact (htgt p hp).2
  · obtain ⟨w, hw, hwz⟩ := hdiscin z hz
    obtain ⟨u, hu, huw⟩ := hΨc (mem_image_of_mem Ψ hw)
    obtain ⟨v, hv, hvu⟩ := hΓc.subset (mem_image_of_mem Γ hu)
    exact ⟨v, hv, by rw [hwz, hplane, show j w = k₀ (Ψ w) from rfl, ← huw, ← hvu, hdk v hv]⟩

/-- **An innermost circle in a level disc.** If a function independent of the level's equation at
its zeros has none on the rim of a disc in the level but one on the disc, a disc inside has the
zeros on its rim only. -/
theorem exists_innermost_levelDisc (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0) {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hg : IsDiscMap g)
    (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    (hind : ∀ z ∈ closedBall (0 : ℂ) 1, H (g z) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (g z)))
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, H (g z) ≠ 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (h0 : H (g z) = 0) :
    ∃ T : ℂ → N, IsDiscMap T ∧ T '' closedBall 0 1 ⊆ g '' ball 0 1 ∧
      (∀ u ∈ sphere (0 : ℂ) 1, H (T u) = 0) ∧ ∀ u ∈ ball (0 : ℂ) 1, H (T u) ≠ 0 := by
  obtain ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hdd, hdk⟩ := exists_plane_of_levelDisc hO hG hdG hg hgO
  set q : ℂ → ℝ := H ∘ k₀
  have hq : ContDiff ℝ ∞ q := contMDiff_iff_contDiff.1 (hH.comp hk₀)
  have hdq : ∀ u ∈ closedBall (0 : ℂ) 1, q (d u) = H (g u) := fun u hu => congrArg H (hdk u hu)
  have hreg : ∀ u ∈ closedBall (0 : ℂ) 1, q (d u) = 0 → fderiv ℝ q (d u) ≠ 0 := fun u hu h => by
    obtain ⟨P, hP, hPk⟩ := hleft (d u)
    exact fderiv_comp_plane_ne_zero hk₀ hk₀O hG hH hP hPk
      (by rw [hdk u hu]; exact hind u hu (hdq u hu ▸ h))
  set K := d '' closedBall 0 1 ∩ q ⁻¹' {0}
  have hKd : K ⊆ d '' ball 0 1 := by
    rintro _ ⟨⟨u, hu, rfl⟩, hu0⟩
    refine mem_image_of_mem d (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne
      fun h => hrim u (mem_sphere_zero_iff_norm.2 h) ((hdq u hu).symm.trans hu0)))
  obtain ⟨n, ψ, -, hun⟩ := Alexander.exists_circles
    (hdd.isOpen_image_ball hasPlaneCharts_plane)
    (hdd.isCompact_image.inter_right (isClosed_singleton.preimage hq.continuous)) hKd
    hq.contDiffOn (fun x hx => ⟨fun h => h.2, fun h => ⟨image_mono ball_subset_closedBall hx, h⟩⟩)
    (by rintro _ ⟨⟨u, hu, rfl⟩, hu0⟩; exact hreg u hu hu0)
  obtain ⟨i, -⟩ := mem_iUnion.1 (hun.symm.subset
    (⟨mem_image_of_mem d hz, (hdq z hz).trans h0⟩ : d z ∈ K))
  have hsph : ψ i '' sphere 0 1 ⊆ K :=
    (subset_iUnion (fun j => ψ j '' sphere 0 1) i).trans hun.subset
  -- the circle bounds inside the disc
  have hball : ψ i '' ball 0 1 ⊆ d '' closedBall 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra hout
    have hC := isPreconnected_compl_image_convex (convex_closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1)
      ((nonempty_ball.2 one_pos).mono (ball_subset_interior_closedBall))
      hdd.continuousOn hdd.injOn
    have hsub : (d '' closedBall 0 1)ᶜ ⊆ ψ i '' ball 0 1 := by
      refine hC.subset_left_of_subset_union ((ψ i).toHomeomorph.isOpenMap _ isOpen_ball)
        ((isCompact_closedBall (0 : ℂ) 1).image (ψ i).continuous).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun x hx => ?_)
        ⟨ψ i u, hout, mem_image_of_mem _ hu⟩
      by_cases hxc : x ∈ ψ i '' closedBall 0 1
      · obtain ⟨w, hw, rfl⟩ := hxc
        refine .inl (mem_image_of_mem _ (mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h => hx ?_)))
        exact image_mono ball_subset_closedBall
          (hKd (hsph (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))))
      · exact .inr hxc
    refine NormedSpace.unbounded_univ ℝ ℂ ((hdd.isCompact_image.isBounded.union
      ((isCompact_closedBall (0 : ℂ) 1).image (ψ i).continuous).isBounded).subset fun x _ => ?_)
    exact (em (x ∈ d '' closedBall 0 1)).imp id fun h =>
      image_mono ball_subset_closedBall (hsub h)
  have hin : ψ i '' closedBall 0 1 ⊆ d '' ball 0 1 := by
    rw [← ball_union_sphere, image_union]
    exact union_subset
      ((interior_maximal hball ((ψ i).toHomeomorph.isOpenMap _ isOpen_ball)).trans
        (hdd.interior_image_subset hasPlaneCharts_plane)) (hsph.trans hKd)
  obtain ⟨Ψ, hΨ0, hΨn, hΨc⟩ := exists_innermost hq (ψ i)
    (fun u hu => (hsph (mem_image_of_mem _ hu)).2) (fun u hu h => by
      obtain ⟨w, hw, hwu⟩ := hin (mem_image_of_mem _ hu)
      rw [← hwu] at h ⊢
      exact hreg w (ball_subset_closedBall hw) h)
  refine ⟨fun u => k₀ (Ψ u), ⟨(hk₀.continuous.comp Ψ.continuous).continuousOn,
    (hk₀i.comp Ψ.injective).injOn⟩, ?_, hΨ0, hΨn⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwu⟩ := hin (hΨc (mem_image_of_mem _ hu))
  exact ⟨w, hw, by rw [← hdk w (ball_subset_closedBall hw), hwu]⟩

end Canon.Chartwise

end
