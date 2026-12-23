/-
General position of two diagrams at a common marked point of the boundary.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfDiscArms
import Canon.Lemmas.MarkedSurface.GeneralPosition.CentredHalfImplant
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedPlanar
import Canon.Lemmas.MarkedSurface.GeneralPosition.PlanarHalfPlanar

/-!
# General position at a marked point of the boundary

Let `K` and `L` be stars at the marked point `p` in two half-planar charts `e` and `f`.  The
second diagram is moved, inside a given neighbourhood of `p` and keeping `p` fixed, into general
position with the first at `p`: after the move the union is a star in the chart `e`, and `p` is
the only common point near `p`.

The charts are rescaled so that their closed unit half discs lie in their targets, the half disc
of `f` in the given neighbourhood and in the source of `e`, free of other marked points, and the
half disc of `e` in the open half disc of `f`.  The plane topology is
`MarkedSurface.exists_homeomorph_star_of_transition`, applied to the transition maps of the two
charts; the homeomorphism of the half disc of `f` which it gives is carried to the surface by
`MarkedSurface.ambientIsotopic_implant_halfDisc`.

## Main results

* `MarkedSurface.im_pos_of_charts`: two half-planar charts agree on which points are mapped into
  the open upper half-plane.
* `MarkedSurface.exists_chart_unit_halfDisc`: a half-planar chart is rescaled so that its closed
  unit half disc lies over a given neighbourhood.
* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_halfPlanar`: the move.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Half-planar charts -/

/-- **The boundary is seen by every half-planar chart.**  A point which one half-planar chart
maps into the open upper half-plane is mapped into the open upper half-plane by every other
half-planar chart: the change of charts is open near the point, by the invariance of domain. -/
theorem im_pos_of_charts (e f : OpenPartialHomeomorph S halfPlane) {x : S} (hxe : x ∈ e.source)
    (hxf : x ∈ f.source) (h : 0 < (f x : ℂ).im) : 0 < (e x : ℂ).im := by
  set U : Set ℂ := {z | 0 < z.im} ∩ halfPlaneFold ⁻¹' (f.target ∩ f.symm ⁻¹' e.source) with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((f.isOpen_inter_preimage_symm e.open_source).preimage continuous_halfPlaneFold)
  have hcont : ContinuousOn (fun z : ℂ => ((e (f.symm (halfPlaneFold z)) : halfPlane) : ℂ)) U := by
    refine continuous_subtype_val.comp_continuousOn ?_
    refine e.continuousOn.comp
      (f.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn fun z hz => hz.2.1)
      fun z hz => hz.2.2
  have hinj : InjOn (fun z : ℂ => ((e (f.symm (halfPlaneFold z)) : halfPlane) : ℂ)) U := by
    intro z hz z' hz' hzz'
    have h1 : e (f.symm (halfPlaneFold z)) = e (f.symm (halfPlaneFold z')) := Subtype.ext hzz'
    have h2 := e.injOn hz.2.2 hz'.2.2 h1
    have h3 : halfPlaneFold z = halfPlaneFold z' := by
      rw [← f.right_inv hz.2.1, ← f.right_inv hz'.2.1, h2]
    have h4 := congrArg Subtype.val h3
    rwa [coe_halfPlaneFold hz.1.le, coe_halfPlaneFold hz'.1.le] at h4
  have hopen := Brouwer.isOpen_image_of_injOn hUo hcont hinj
  have hfx : halfPlaneFold (f x : ℂ) = f x := Subtype.ext (coe_halfPlaneFold h.le)
  have hmem : (e x : ℂ) ∈
      (fun z : ℂ => ((e (f.symm (halfPlaneFold z)) : halfPlane) : ℂ)) '' U := by
    refine ⟨(f x : ℂ), ⟨h, ?_, ?_⟩, ?_⟩
    · show halfPlaneFold (f x : ℂ) ∈ f.target
      rw [hfx]
      exact f.map_source hxf
    · show f.symm (halfPlaneFold (f x : ℂ)) ∈ e.source
      rw [hfx, f.left_inv hxf]
      exact hxe
    · simp only [hfx, f.left_inv hxf]
  by_contra hnot
  have him0 : (e x : ℂ).im = 0 := le_antisymm (not_lt.1 hnot) (e x).2
  refine not_subset_halfPlane_of_isOpen
    (hopen.preimage (by fun_prop : Continuous fun z : ℂ => z + (e x : ℂ)))
    (by simpa using hmem) ?_
  rintro z ⟨w, -, hwz⟩
  have hwz' : ((e (f.symm (halfPlaneFold w)) : halfPlane) : ℂ) = z + (e x : ℂ) := hwz
  have h1 : 0 ≤ (z + (e x : ℂ)).im := by
    rw [← hwz']
    exact (e (f.symm (halfPlaneFold w))).2
  rw [Complex.add_im, him0, add_zero] at h1
  exact h1

/-- The homothety of the closed upper half-plane with a positive ratio. -/
noncomputable def halfPlaneScale (c : ℝ) (hc : 0 < c) : halfPlane ≃ₜ halfPlane where
  toFun z := ⟨c • (z : ℂ), by
    change 0 ≤ (c • (z : ℂ)).im
    rw [Complex.smul_im, smul_eq_mul]
    exact mul_nonneg hc.le z.2⟩
  invFun z := ⟨c⁻¹ • (z : ℂ), by
    change 0 ≤ (c⁻¹ • (z : ℂ)).im
    rw [Complex.smul_im, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hc.le) z.2⟩
  left_inv z := Subtype.ext (by
    change c⁻¹ • c • (z : ℂ) = z
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])
  right_inv z := Subtype.ext (by
    change c • c⁻¹ • (z : ℂ) = z
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul])
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- The value of the inverse of the homothety of the half-plane. -/
theorem coe_halfPlaneScale_symm (c : ℝ) (hc : 0 < c) (z : halfPlane) :
    ((halfPlaneScale c hc).symm z : ℂ) = c⁻¹ • (z : ℂ) := rfl

/-- **A half-planar chart with a unit half disc.**  A half-planar chart at `p` is rescaled by a
positive ratio so that the closed unit half disc lies in the target of the new chart and over a
given neighbourhood of `p`; the source does not change. -/
theorem exists_chart_unit_halfDisc (e₀ : OpenPartialHomeomorph S halfPlane) {p : S}
    (hp : p ∈ e₀.source) (hp0 : (e₀ p : ℂ) = 0) {W : Set S} (hW : W ∈ 𝓝 p) :
    ∃ (c : ℝ) (e : OpenPartialHomeomorph S halfPlane), 0 < c ∧ e.source = e₀.source ∧
      (∀ x, (e x : ℂ) = c • (e₀ x : ℂ)) ∧
      ∀ z : halfPlane, ‖(z : ℂ)‖ ≤ 1 → z ∈ e.target ∧ e.symm z ∈ W := by
  obtain ⟨ρ, hρ, hball⟩ := exists_pos_forall_symm_mem e₀ hp hp0 hW
  have hc : 0 < 2 / ρ := div_pos two_pos hρ
  refine ⟨2 / ρ, e₀.transHomeomorph (halfPlaneScale (2 / ρ) hc), hc, rfl, fun x => rfl,
    fun z hz => ?_⟩
  have hnorm : ‖(((halfPlaneScale (2 / ρ) hc).symm z : halfPlane) : ℂ)‖ < ρ := by
    rw [coe_halfPlaneScale_symm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_div]
    calc ρ / 2 * ‖(z : ℂ)‖ ≤ ρ / 2 * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ < ρ := by linarith
  exact ⟨(hball _ hnorm).1, (hball _ hnorm).2.1⟩

/-! ### The move -/

/-- A point of two stars with unit directions which have no direction in common is the
origin. -/
theorem eq_zero_of_mem_star_of_mem_star {D₁ D₂ : Finset ℂ} (h₁ : ∀ u ∈ D₁, ‖u‖ = 1)
    (h₂ : ∀ u ∈ D₂, ‖u‖ = 1) (h : ∀ u ∈ D₂, u ∉ D₁) {z : ℂ} (hz₁ : z ∈ star D₁)
    (hz₂ : z ∈ star D₂) : z = 0 := by
  obtain ⟨u, hu, t, ht, rfl⟩ := hz₁
  obtain ⟨v, hv, s, hs, hsv⟩ := hz₂
  have hts : t = s := by
    have h3 := congrArg norm hsv
    rwa [norm_mul, norm_mul, h₁ u hu, h₂ v hv, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs] at h3
  rcases eq_or_lt_of_le ht with h0 | h0
  · rw [← h0, Complex.ofReal_zero, zero_mul]
  · rw [← hts] at hsv
    have h4 : u = v := mul_left_cancel₀ (by exact_mod_cast h0.ne') hsv
    exact absurd (h4 ▸ hu) (h v hv)

/-- **General position at a marked point of the boundary.**  Let `K` and `L` be stars at the
marked point `p` of `K` in half-planar charts, with unit directions in the open upper half-plane,
on a Hausdorff space with finitely many marked points.  Then the set `L` can be moved by an
ambient isotopy, inside any neighbourhood of `p`, into general position with `K` at `p`. -/
theorem exists_ambientIsotopic_isGeneralAt_halfPlanar [T2Space S] (hM : M.Finite)
    {K L : Set S} {p : S} (hp : p ∈ M) (hpK : p ∈ K) {dK dL : Finset ℂ}
    (hdK : ∀ u ∈ dK, ‖u‖ = 1) (hdL : ∀ u ∈ dL, ‖u‖ = 1) (hdK' : ∀ u ∈ dK, 0 < u.im)
    (hdL' : ∀ u ∈ dL, 0 < u.im) (hKp : HalfPlanarAt K p (star dK))
    (hLp : HalfPlanarAt L p (star dL)) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p := by
  classical
  obtain ⟨e₀, hpe₀, he₀0, hKe₀⟩ := hKp
  obtain ⟨f₀, hpf₀, hf₀0, hLf₀⟩ := hLp
  rw [image_inter_source_eq_iff] at hKe₀ hLf₀
  -- if `L` has no ray at `p`, it does not pass through `p`
  rcases dL.eq_empty_or_nonempty with hempty | hne
  · have hpL : p ∉ L := fun hpL => by
      have h1 := (hLf₀ p hpf₀).1 hpL
      simp only [mem_preimage, hempty] at h1
      obtain ⟨u, hu, -⟩ := h1
      simp at hu
    exact ⟨L, ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl, image_id L⟩,
      rfl, isGeneralAt_of_notMem M K hpL⟩
  -- the chart of `L`, with its unit half disc in `U` and in the chart of `K`, off `M \ {p}`
  have hMp : IsClosed (M \ {p}) := (hM.subset sdiff_subset).isClosed
  have hWf : U ∩ e₀.source ∩ (M \ {p})ᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem hU (e₀.open_source.mem_nhds hpe₀))
      (hMp.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨cf, f, hcf, hfs, hfval, hfD⟩ := exists_chart_unit_halfDisc f₀ hpf₀ hf₀0 hWf
  have hpf : p ∈ f.source := hfs ▸ hpf₀
  have hf0 : (f p : ℂ) = 0 := by rw [hfval, hf₀0, smul_zero]
  have hLf : ∀ x ∈ f.source, (x ∈ L ↔ (f x : ℂ) ∈ star dL) := fun x hx => by
    rw [hfval, smul_mem_star_iff hcf]
    exact hLf₀ x (hfs ▸ hx)
  -- the chart of `K`, with its unit half disc in the open unit half disc of the chart of `L`
  have hWe : f.source ∩ f ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < 1} ∈ 𝓝 p := by
    refine (f.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      ⟨hpf, ?_⟩
    show ‖(f p : ℂ)‖ < 1
    rw [hf0, norm_zero]
    exact one_pos
  obtain ⟨ce, e, hce, hes, heval, heD⟩ := exists_chart_unit_halfDisc e₀ hpe₀ he₀0 hWe
  have hpe : p ∈ e.source := hes ▸ hpe₀
  have he0 : (e p : ℂ) = 0 := by rw [heval, he₀0, smul_zero]
  have hKe : ∀ x ∈ e.source, (x ∈ K ↔ (e x : ℂ) ∈ star dK) := fun x hx => by
    rw [heval, smul_mem_star_iff hce]
    exact hKe₀ x (hes ▸ hx)
  -- the points of the closed unit half disc, in the two charts
  have hfold : ∀ w : ℂ, 0 ≤ w.im → (halfPlaneFold w : ℂ) = w := fun w hw => coe_halfPlaneFold hw
  have hfold' : ∀ z : halfPlane, halfPlaneFold (z : ℂ) = z := fun z =>
    Subtype.ext (coe_halfPlaneFold z.2)
  have hfD' : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 ≤ w.im → halfPlaneFold w ∈ f.target ∧
      f.symm (halfPlaneFold w) ∈ e.source ∧ f.symm (halfPlaneFold w) ∈ f.source ∧
      (f (f.symm (halfPlaneFold w)) : ℂ) = w := by
    intro w hw hwim
    have h1 := hfD (halfPlaneFold w) (by rw [hfold w hwim]; exact hw)
    refine ⟨h1.1, hes ▸ h1.2.1.2, f.map_target h1.1, ?_⟩
    rw [f.right_inv h1.1, hfold w hwim]
  have heD' : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → halfPlaneFold z ∈ e.target ∧
      e.symm (halfPlaneFold z) ∈ f.source ∧ e.symm (halfPlaneFold z) ∈ e.source ∧
      ‖(f (e.symm (halfPlaneFold z)) : ℂ)‖ < 1 ∧ (e (e.symm (halfPlaneFold z)) : ℂ) = z := by
    intro z hz hzim
    have h1 := heD (halfPlaneFold z) (by rw [hfold z hzim]; exact hz)
    refine ⟨h1.1, h1.2.1, e.map_target h1.1, h1.2.2, ?_⟩
    rw [e.right_inv h1.1, hfold z hzim]
  -- the transition maps
  set φ : ℂ → ℂ := fun w => (e (f.symm (halfPlaneFold w)) : ℂ) with hφ
  set ψ : ℂ → ℂ := fun z => (f (e.symm (halfPlaneFold z)) : ℂ) with hψ
  have hφc : ContinuousOn φ {w | ‖w‖ ≤ 1 ∧ 0 ≤ w.im} := by
    refine continuous_subtype_val.comp_continuousOn ?_
    exact e.continuousOn.comp
      (f.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn
        fun w hw => (hfD' w hw.1 hw.2).1)
      fun w hw => (hfD' w hw.1 hw.2).2.1
  have hφi : InjOn φ {w | ‖w‖ ≤ 1 ∧ 0 ≤ w.im} := by
    intro w hw w' hw' h
    have h1 := e.injOn (hfD' w hw.1 hw.2).2.1 (hfD' w' hw'.1 hw'.2).2.1 (Subtype.ext h)
    have h2 : (f (f.symm (halfPlaneFold w)) : ℂ) = (f (f.symm (halfPlaneFold w')) : ℂ) := by
      rw [h1]
    rwa [(hfD' w hw.1 hw.2).2.2.2, (hfD' w' hw'.1 hw'.2).2.2.2] at h2
  have hfoldp : f.symm (halfPlaneFold 0) = p := by
    have h1 : halfPlaneFold 0 = f p := Subtype.ext (by rw [hfold 0 (by simp), hf0])
    rw [h1, f.left_inv hpf]
  have hφ0 : φ 0 = 0 := by
    show (e (f.symm (halfPlaneFold 0)) : ℂ) = 0
    rw [hfoldp, he0]
  have hφim : ∀ w, ‖w‖ ≤ 1 → 0 ≤ w.im → (0 < (φ w).im ↔ 0 < w.im) := by
    intro w hw hwim
    obtain ⟨-, h2, h3, h4⟩ := hfD' w hw hwim
    constructor
    · intro h
      have h5 := im_pos_of_charts f e h3 h2 h
      rwa [h4] at h5
    · intro h
      exact im_pos_of_charts e f h2 h3 (by rw [h4]; exact h)
  have hψc : ContinuousOn ψ {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := by
    refine continuous_subtype_val.comp_continuousOn ?_
    exact f.continuousOn.comp
      (e.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn
        fun z hz => (heD' z hz.1 hz.2).1)
      fun z hz => (heD' z hz.1 hz.2).2.1
  have hψ1 : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → ‖ψ z‖ < 1 ∧ 0 ≤ (ψ z).im := fun z hz hzim =>
    ⟨(heD' z hz hzim).2.2.2.1, (f (e.symm (halfPlaneFold z))).2⟩
  have hφψ : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → φ (ψ z) = z := by
    intro z hz hzim
    obtain ⟨-, h2, -, -, h5⟩ := heD' z hz hzim
    show (e (f.symm (halfPlaneFold (f (e.symm (halfPlaneFold z)) : ℂ))) : ℂ) = z
    rw [hfold', f.left_inv h2, h5]
  -- the plane topology, and the move
  obtain ⟨H, d, hH, hd1, hdim, hdK0, hdne, hstar⟩ :=
    exists_homeomorph_star_of_transition (dK := dK) hdL hdL' hφc hφi hφ0 hφim hψc hψ1 hφψ
  obtain ⟨L', hiso, hoff, hon⟩ := ambientIsotopic_implant_halfDisc (M := M) f
    (fun z hz => (hfD z hz).1)
    (fun x hx hx1 => by
      have h1 := (hfD (f x) hx1).2
      rw [f.left_inv hx.1] at h1
      have h2 : x = p := by
        by_contra hxp
        exact h1.2 ⟨hx.2, hxp⟩
      rw [h2, hf0]) H hH L
  refine ⟨L', hiso, ?_, ?_⟩
  · -- the move takes place in `U`
    have hsub : f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hfD z hz).2.1.1
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      have h1 : x ∈ L' \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := ⟨hx, fun h => hxU (hsub h)⟩
      rw [hoff] at h1
      exact ⟨h1.1, hxU⟩
    · rintro ⟨hx, hxU⟩
      have h1 : x ∈ L \ f.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := ⟨hx, fun h => hxU (hsub h)⟩
      rw [← hoff] at h1
      exact ⟨h1.1, hxU⟩
  · -- near `p` the new set is the star with the directions `d` in the chart of `K`
    have hL' : ∀ x ∈ e.source, ‖(e x : ℂ)‖ < 1 / 2 → (x ∈ L' ↔ (e x : ℂ) ∈ star d) := by
      intro x hx hx2
      have hx1 : ‖(e x : ℂ)‖ ≤ 1 := by linarith
      have h1 := heD' (e x : ℂ) hx1 (e x).2
      rw [hfold', e.left_inv hx] at h1
      obtain ⟨-, hxf, -, hfx1, -⟩ := h1
      have hψx : ψ (e x : ℂ) = (f x : ℂ) := by
        show (f (e.symm (halfPlaneFold (e x : ℂ))) : ℂ) = (f x : ℂ)
        rw [hfold', e.left_inv hx]
      rw [← hstar (e x : ℂ) hx2 (e x).2, hψx, hon x hxf]
      constructor
      · rintro ⟨y, ⟨hyL, hyf⟩, hy⟩
        rw [hy, H.symm_apply_apply]
        exact (hLf y hyf).1 hyL
      · intro hw
        have hwim : 0 ≤ (H.symm (f x : ℂ)).im := by
          obtain ⟨u, hu, t, ht, h⟩ := hw
          rw [h, Complex.im_ofReal_mul]
          exact mul_nonneg ht (hdL' u hu).le
        have hw1 : ‖H.symm (f x : ℂ)‖ ≤ 1 := by
          by_contra hgt
          have h2 : H (H.symm (f x : ℂ)) = H.symm (f x : ℂ) := hH _ (Or.inl (not_le.1 hgt).le)
          rw [H.apply_symm_apply] at h2
          rw [← h2] at hgt
          exact hgt hfx1.le
        obtain ⟨-, -, hyf, hy⟩ := hfD' _ hw1 hwim
        refine ⟨f.symm (halfPlaneFold (H.symm (f x : ℂ))), ⟨(hLf _ hyf).2 ?_, hyf⟩, ?_⟩
        · rw [hy]
          exact hw
        · rw [hy, H.apply_symm_apply]
    have hV : IsOpen (e.source ∩ e ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < 1 / 2}) :=
      e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)
    have hpV : p ∈ e.source ∩ e ⁻¹' {z : halfPlane | ‖(z : ℂ)‖ < 1 / 2} := by
      refine ⟨hpe, ?_⟩
      show ‖(e p : ℂ)‖ < 1 / 2
      rw [he0, norm_zero]
      exact one_half_pos
    have hzero : ∀ D : Finset ℂ, D.Nonempty → (0 : ℂ) ∈ star D := fun D hD => by
      obtain ⟨u, hu⟩ := hD
      exact ⟨u, hu, 0, le_rfl, by simp⟩
    have hpL' : p ∈ L' := by
      refine (hL' p hpe ?_).2 ?_
      · rw [he0, norm_zero]
        exact one_half_pos
      · rw [he0]
        exact hzero d (hdne hne)
    refine Or.inr (Or.inr ⟨hp, ⟨_, hV.mem_nhds hpV, ?_⟩, dK ∪ d, (hdne hne).mono
      Finset.subset_union_right, ?_, Or.inr ⟨?_, e.restrOpen _ hV, ⟨hpe, hpV⟩, he0, ?_⟩⟩)
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨⟨hxK, hxL⟩, hxe, hx2⟩
        have h1 := eq_zero_of_mem_star_of_mem_star hdK hd1 hdK0 ((hKe x hxe).1 hxK)
          ((hL' x hxe hx2).1 hxL)
        exact e.injOn hxe hpe (Subtype.ext (h1.trans he0.symm))
      · rintro x rfl
        exact ⟨⟨hpK, hpL'⟩, hpV⟩
    · intro u hu
      rcases Finset.mem_union.1 hu with h | h
      · exact hdK u h
      · exact hd1 u h
    · intro u hu
      rcases Finset.mem_union.1 hu with h | h
      · exact hdK' u h
      · exact hdim u h
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hxe, -, hx2⟩
      show x ∈ K ∪ L' ↔ (e x : ℂ) ∈ star (dK ∪ d)
      rw [star_union, mem_union, mem_union, hKe x hxe, hL' x hxe hx2]

end MarkedSurface
