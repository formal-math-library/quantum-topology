/-
General position of two sets at a common marked point at which both are stars in planar charts.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.GeneralPosition.CentredImplant
import Canon.Lemmas.MarkedSurface.GeneralPosition.Cone
import Canon.Lemmas.MarkedSurface.GeneralPosition.NewArms
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# General position at a marked point with planar charts

Let `p` be a marked point at which the set `K` is a star in one planar chart `e` and the set `L`
is a star in another planar chart `f`.  Then `L` can be moved, inside any neighbourhood of `p`
and by an ambient isotopy which fixes `p`, so that afterwards the union of `K` and the new set is
a star at `p` in a chart, and `p` is an isolated common point.

The move takes place in the unit disc of a rescaled chart `f`, in which `L` consists of radii.
The radii are replaced by the new arms of `MarkedSurface.exists_isArc_of_chart`, which the chart
`e` sees near `p` as straight rays in directions in which `K` has no ray; a homeomorphism of the
disc which does this, fixing the centre and the boundary circle, exists by the cone lemma
(`MarkedSurface.exists_homeomorph_cone`) and is implanted by the Alexander trick
(`MarkedSurface.ambientIsotopic_implant_closedBall`).

* `MarkedSurface.PlanarAt.exists_chart_closedBall`: a star chart whose image contains the closed
  unit disc, over a given neighbourhood.
* `MarkedSurface.exists_ambientIsotopic_isGeneralAt_planar`: the move.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A star is invariant under multiplication by a positive number. -/
theorem smul_mem_star_iff {d : Finset ℂ} {c : ℝ} (hc : 0 < c) {z : ℂ} :
    c • z ∈ star d ↔ z ∈ star d := by
  constructor
  · rintro ⟨u, hu, t, ht, h⟩
    refine ⟨u, hu, c⁻¹ * t, mul_nonneg (inv_nonneg.2 hc.le) ht, ?_⟩
    have h1 : z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [h1, h, Complex.real_smul]
    push_cast
    ring
  · rintro ⟨u, hu, t, ht, rfl⟩
    refine ⟨u, hu, c * t, mul_nonneg hc.le ht, ?_⟩
    rw [Complex.real_smul]
    push_cast
    ring

/-- A set which is a star at `p` in a planar chart is a star, on the same directions, in a planar
chart at `p` whose image contains the closed unit disc and which maps into that disc only points
of a given neighbourhood of `p`. -/
theorem PlanarAt.exists_chart_closedBall {L : Set S} {p : S} {d : Finset ℂ}
    (h : PlanarAt L p (star d)) {N : Set S} (hN : N ∈ 𝓝 p) :
    ∃ f : OpenPartialHomeomorph S ℂ, p ∈ f.source ∧ f p = 0 ∧
      f '' (L ∩ f.source) = star d ∩ f.target ∧ closedBall (0 : ℂ) 1 ⊆ f.target ∧
      f.symm '' closedBall (0 : ℂ) 1 ⊆ N := by
  obtain ⟨f₀, hp, hp0, hL⟩ := h
  rw [image_inter_source_eq_iff] at hL
  -- a closed round disc in the image of the part of the chart over `N`
  have hO : IsOpen (f₀ '' (f₀.source ∩ interior N)) :=
    f₀.isOpen_image_of_subset_source (f₀.open_source.inter isOpen_interior) inter_subset_left
  have h0 : (0 : ℂ) ∈ f₀ '' (f₀.source ∩ interior N) :=
    ⟨p, ⟨hp, mem_interior_iff_mem_nhds.2 hN⟩, hp0⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hO 0 h0
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε := ⟨ε / 2, half_pos hε, half_lt_self hε⟩
  have hc : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
  have hft : ∀ z, z ∈ (f₀.transHomeomorph (Homeomorph.smulOfNeZero ρ⁻¹ hc)).target ↔
      ρ • z ∈ f₀.target := fun z => by
    rw [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      Homeomorph.smulOfNeZero_symm_apply, inv_inv]
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ x ∈ f₀.source ∩ interior N, f₀ x = ρ • z :=
    fun z hz => by
      have h1 : ρ • z ∈ ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
        calc ρ * ‖z‖ ≤ ρ * 1 :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hρ.le
          _ = ρ := mul_one ρ
          _ < ε := hρε
      exact hεs h1
  refine ⟨f₀.transHomeomorph (Homeomorph.smulOfNeZero ρ⁻¹ hc), hp, ?_, ?_, ?_, ?_⟩
  · change ρ⁻¹ • f₀ p = 0
    rw [hp0, smul_zero]
  · rw [image_inter_source_eq_iff]
    intro x hx
    change x ∈ L ↔ ρ⁻¹ • f₀ x ∈ star d
    rw [hL x hx, smul_mem_star_iff (inv_pos.2 hρ)]
  · intro z hz
    obtain ⟨x, hx, hxe⟩ := hball z hz
    rw [hft, ← hxe]
    exact f₀.map_source hx.1
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hball z hz
    change f₀.symm ((Homeomorph.smulOfNeZero ρ⁻¹ hc).symm z) ∈ N
    rw [Homeomorph.smulOfNeZero_symm_apply, inv_inv]
    change f₀.symm (ρ • z) ∈ N
    rw [← hxe, f₀.left_inv hx.1]
    exact interior_subset hx.2

/-- **General position at a marked point with planar charts.**  Let `p` be a marked point of `K`
at which `K` and `L` are stars in planar charts.  Then `L` can be moved, inside any neighbourhood
of `p` and by an ambient isotopy, into general position with `K` at `p`: afterwards `p` is an
isolated common point, and the union is a star at `p` in a planar chart. -/
theorem exists_ambientIsotopic_isGeneralAt_planar [T2Space S] (hM : M.Finite) {K L : Set S}
    {p : S} (hp : p ∈ M) (hpK : p ∈ K) {dK dL : Finset ℂ} (hdK : ∀ u ∈ dK, ‖u‖ = 1)
    (hdL : ∀ u ∈ dL, ‖u‖ = 1) (hKp : PlanarAt K p (star dK)) (hLp : PlanarAt L p (star dL))
    {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ L' : Set S, AmbientIsotopic M L L' ∧ L' \ U = L \ U ∧ IsGeneralAt M K L' p := by
  classical
  by_cases hpL : p ∈ L
  swap
  · exact ⟨L, ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl,
      image_id L⟩, rfl, isGeneralAt_of_notMem M K hpL⟩
  obtain ⟨e, hpe, hp0, hKe⟩ := hKp
  rw [image_inter_source_eq_iff] at hKe
  -- a chart of `L` with the unit disc over the neighbourhood, the source of `e`, and no other
  -- marked point
  have hMc : IsClosed (M \ {p}) := (hM.subset sdiff_subset).isClosed
  have hN : U ∩ e.source ∩ (M \ {p})ᶜ ∈ 𝓝 p :=
    Filter.inter_mem (Filter.inter_mem hU (e.open_source.mem_nhds hpe))
      (hMc.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨f, hpf, hfp0, hLf, hft, hfN⟩ := hLp.exists_chart_closedBall hN
  rw [image_inter_source_eq_iff] at hLf
  have hMf : ∀ x ∈ f.source ∩ M, ‖f x‖ ≤ 1 → f x = 0 := by
    rintro x ⟨hxs, hxM⟩ hx1
    have hxN := hfN ⟨f x, mem_closedBall_zero_iff.2 hx1, f.left_inv hxs⟩
    have hxp : x = p := by
      by_contra hne
      exact hxN.2 ⟨hxM, hne⟩
    rw [hxp, hfp0]
  have h0t : (0 : ℂ) ∈ f.target := hft (mem_closedBall_self zero_le_one)
  have hf0 : f.symm 0 = p := by
    have h1 := f.left_inv hpf
    rwa [hfp0] at h1
  -- the change of charts, inside the open unit disc
  obtain ⟨φ, hφs, hφ0s, hφ0, hφ4⟩ : ∃ φ : OpenPartialHomeomorph ℂ ℂ, φ.source ⊆ ball 0 1 ∧
      (0 : ℂ) ∈ φ.source ∧ φ 0 = 0 ∧
      ∀ z ∈ φ.source, z ∈ f.target ∧ f.symm z ∈ e.source ∧ φ z = e (f.symm z) := by
    refine ⟨(f.symm.trans e).restrOpen (ball 0 1) isOpen_ball, fun z hz => ?_, ?_, ?_,
      fun z hz => ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source] at hz
      exact hz.2
    · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
      exact ⟨⟨h0t, by rw [mem_preimage, hf0]; exact hpe⟩, mem_ball_self zero_lt_one⟩
    · change e (f.symm 0) = 0
      rw [hf0, hp0]
    · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source] at hz
      exact ⟨hz.1.1, hz.1.2, rfl⟩
  -- the new arms, the homeomorphism of the disc and the move
  obtain ⟨r, a, c, hr, hrt, harc, hball, hdisj, hc1, hcK, hloc⟩ :=
    exists_isArc_of_chart φ hφs hφ0s hφ0 dK hdL
  obtain ⟨H, hH, hH0, hHa⟩ := exists_homeomorph_cone (fun j : dL => (j : ℂ))
    (fun j => hdL j j.2) Subtype.val_injective a harc hball hdisj
  obtain ⟨L', hiso, hoff, hpic⟩ := ambientIsotopic_implant_closedBall f hft hMf H hH hH0 L
  have hLU : L' \ U = L \ U := by
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      have h1 : x ∈ L' \ f.symm '' closedBall (0 : ℂ) 1 := ⟨hx, fun h => hxU (hfN h).1.1⟩
      rw [hoff] at h1
      exact ⟨h1.1, hxU⟩
    · rintro ⟨hx, hxU⟩
      have h1 : x ∈ L \ f.symm '' closedBall (0 : ℂ) 1 := ⟨hx, fun h => hxU (hfN h).1.1⟩
      rw [← hoff] at h1
      exact ⟨h1.1, hxU⟩
  -- over the open unit disc of `f` the new set consists of the arms
  have hA : ∀ x ∈ f.source, ‖f x‖ < 1 → (x ∈ L' ↔ ∃ j, f x ∈ a j) := by
    intro x hx hx1
    constructor
    · intro hxL
      have h1 : f x ∈ H '' (f '' (L ∩ f.source)) := hpic ▸ mem_image_of_mem f ⟨hxL, hx⟩
      obtain ⟨_, ⟨y, ⟨hyL, hys⟩, rfl⟩, hy⟩ := h1
      obtain ⟨u, hu, τ, hτ, hfy⟩ := (hLf y hys).1 hyL
      have hn : ‖f y‖ = τ := by
        rw [hfy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ, hdL u hu, mul_one]
      have hτ1 : τ ≤ 1 := by
        by_contra hcon
        have h2 : H (f y) = f y := hH _ (by rw [hn]; exact (not_le.1 hcon).le)
        rw [h2] at hy
        rw [← hy, hn] at hx1
        exact hcon hx1.le
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [← hHa ⟨u, hu⟩, ← hy]
      refine mem_image_of_mem H ?_
      rw [hfy, segment_eq_image_lineMap]
      exact ⟨τ, ⟨hτ, hτ1⟩, by simp [AffineMap.lineMap_apply]⟩
    · rintro ⟨j, hj⟩
      rw [← hHa j, segment_eq_image_lineMap] at hj
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hzx⟩ := hj
      have hz' : AffineMap.lineMap (0 : ℂ) (j : ℂ) τ = (τ : ℂ) * (j : ℂ) := by
        simp [AffineMap.lineMap_apply]
      rw [hz'] at hzx
      have hzt : (τ : ℂ) * (j : ℂ) ∈ f.target := hft (by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1,
          hdL j j.2, mul_one]
        exact hτ.2)
      have hyL : f.symm (τ * (j : ℂ)) ∈ L := (hLf _ (f.map_target hzt)).2 (by
        rw [f.right_inv hzt]
        exact ⟨j, j.2, τ, hτ.1, rfl⟩)
      have h1 : f x ∈ f '' (L' ∩ f.source) := by
        rw [hpic, ← hzx]
        exact ⟨_, ⟨f.symm (τ * (j : ℂ)), ⟨hyL, f.map_target hzt⟩, f.right_inv hzt⟩, rfl⟩
      obtain ⟨x', ⟨hx'L, hx's⟩, hx'⟩ := h1
      rwa [← f.injOn hx's hx hx']
  -- near `p` the chart `e` sees the new set as the star on the new directions
  have hB : ∀ x ∈ e.source, ‖e x‖ < r → (x ∈ L' ↔ e x ∈ star (Finset.univ.image c)) := by
    intro x hx hxr
    have hw : e x ∈ φ.target := hrt (mem_ball_zero_iff.2 hxr)
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ φ.source, φ z = e x :=
      ⟨φ.symm (e x), φ.map_target hw, φ.right_inv hw⟩
    obtain ⟨hzt, hzs, hzφ⟩ := hφ4 z hz
    have hxz : f.symm z = x := e.injOn hzs hx (hzφ.symm.trans hzx)
    subst hxz
    rw [hA (f.symm z) (f.map_target hzt)
      (by rw [f.right_inv hzt]; exact mem_ball_zero_iff.1 (hφs hz)), f.right_inv hzt]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨τ, hτ, hτeq⟩ := (hloc j z hz (by rw [hzx]; exact hxr)).1 hj
      exact ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j), τ, hτ, by rw [← hzx, hτeq]⟩
    · rintro ⟨u, hu, τ, hτ, hτeq⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨j, (hloc j z hz (by rw [hzx]; exact hxr)).2 ⟨τ, hτ, by rw [hzx, hτeq]⟩⟩
  -- the origin lies on both stars
  have h0K : (0 : ℂ) ∈ star dK := hp0 ▸ (hKe p hpe).1 hpK
  have h0L : (0 : ℂ) ∈ star (Finset.univ.image c) := by
    obtain ⟨u, hu, -⟩ := (hLf p hpf).1 hpL
    exact ⟨c ⟨u, hu⟩, Finset.mem_image_of_mem c (Finset.mem_univ _), 0, le_rfl, by simp⟩
  -- the chart `e` over the disc of radius `r`
  have hVo : IsOpen (e.source ∩ e ⁻¹' ball (0 : ℂ) r) := e.isOpen_inter_preimage isOpen_ball
  have hpV : p ∈ e.source ∩ e ⁻¹' ball (0 : ℂ) r :=
    ⟨hpe, by rw [mem_preimage, hp0]; exact mem_ball_self hr⟩
  obtain ⟨e', hpe', hp0', h1', h2'⟩ := exists_chart_of_forall_of_isOpen e hpe hVo hpV
    (Homeomorph.refl ℂ) (K₁ := K ∪ L') (K₂ := K ∩ L')
    (A₁ := star (dK ∪ Finset.univ.image c)) (A₂ := {0})
    (fun x hx hxV => by
      have hxr : ‖e x‖ < r := mem_ball_zero_iff.1 hxV.2
      change x ∈ K ∪ L' ↔ e x ∈ star (dK ∪ Finset.univ.image c)
      rw [star_union, mem_union, mem_union, hKe x hx, hB x hx hxr])
    (fun x hx hxV => by
      have hxr : ‖e x‖ < r := mem_ball_zero_iff.1 hxV.2
      change x ∈ K ∩ L' ↔ e x ∈ ({0} : Set ℂ)
      rw [mem_inter_iff, hKe x hx, hB x hx hxr, mem_singleton_iff]
      constructor
      · rintro ⟨⟨u, hu, τ, hτ, h1⟩, ⟨v, hv, τ', hτ', h2⟩⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        have hn : τ = τ' := by
          have h3 := congrArg norm (h1.symm.trans h2)
          rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hτ, Real.norm_of_nonneg hτ', hdK u hu, hc1 j, mul_one,
            mul_one] at h3
        rcases eq_or_ne τ 0 with h0 | h0
        · rw [h1, h0, Complex.ofReal_zero, zero_mul]
        · exfalso
          have huc : u = c j :=
            mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0) (by rw [← h1, h2, hn])
          exact hcK j (huc ▸ hu)
      · intro h0
        rw [h0]
        exact ⟨h0K, h0L⟩)
  have hp0'' : e' p = 0 := hp0'.trans hp0
  have hpKL : p ∈ K ∩ L' ∩ e'.source := by
    have h3 : (0 : ℂ) ∈ e' '' (K ∩ L' ∩ e'.source) := by
      rw [h2']
      exact ⟨rfl, hp0'' ▸ e'.map_source hpe'⟩
    obtain ⟨x, hx, hx0⟩ := h3
    rwa [← e'.injOn hx.2 hpe' (hx0.trans hp0''.symm)]
  refine ⟨L', hiso, hLU, Or.inr (Or.inr ⟨hp, ⟨e'.source, e'.open_source.mem_nhds hpe', ?_⟩,
    dK ∪ Finset.univ.image c, ?_, ?_, Or.inl ⟨e', hpe', hp0'', h1'⟩⟩)⟩
  · refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hpKL)
    have h3 : e' x ∈ ({0} : Set ℂ) ∩ e'.target := h2' ▸ mem_image_of_mem e' hx
    exact e'.injOn hx.2 hpe' (h3.1.trans hp0''.symm)
  · obtain ⟨u, hu, -⟩ := h0K
    exact ⟨u, Finset.mem_union_left _ hu⟩
  · intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact hdK u hu
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      exact hc1 j

end MarkedSurface
