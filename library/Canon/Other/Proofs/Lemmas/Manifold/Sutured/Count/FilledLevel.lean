import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.PushedSphere

/-!
# Levels on the sphere of the filled edge

The push of the star keeps the height over the middle levels of the window, so a level that is
regular for the piece is regular for the sphere of the filled edge, at the knot and on the blown
up domain.

## Main results

* `Canon.Sutured.IsWindowPush.height_pullMap_iff`
* `Canon.Sutured.IsWindowPush.isRegularLevel_blowup`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsWindowPush

open PropertyR ThinPosition SurgerySphere

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ} (h : IsWindowPush W P U points m ρ e Φ)
  {S : SurgerySphere K} {r : ℝ}
include h

/-- Inside the unit disc the push stays inside it. -/
theorem norm_lt_one {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1) : ‖Φ w‖ < 1 := by
  by_contra hge
  push Not at hge
  have hne : Φ w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hge)
  exact hge.not_gt ((h.bijOn.injOn hne hw (h.eq_self _ hge)).symm ▸ hw1)

/-- The push keeps the middle levels. -/
theorem height_pullMap_iff {x : SphereThree} (hx : x ∉ coreCircle W.tube)
    (hr : r ∈ Icc W.bottom W.top) : (pullMap W Φ x).1 3 = r ↔ x.1 3 = r := by
  by_cases hxu : x ∈ W.tube '' (univ ×ˢ ball 0 1)
  · obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hxu
    rw [mem_ball_zero_iff] at hw
    have hw0 : w ≠ 0 := fun e => hx ⟨θ, e ▸ rfl⟩
    rw [pullMap, tubePush_apply W.seifert.1.isOpenEmbedding.injective]
    have h1 := W.straight.straight θ w hw.le
    have h2 := W.straight.straight θ (Φ w) (h.norm_lt_one hw0 hw).le
    constructor <;> intro he
    · have e2 := h2 (.inl (he ▸ hr))
      rw [h1 (.inr ((e2.symm.trans he) ▸ hr)), ← e2]
      exact he
    · have e1 := h1 (.inl (he ▸ hr))
      rw [h2 (.inr ((e1.symm.trans he) ▸ hr)), ← e1]
      exact he
  · rw [pullMap, tubePush_eq_self W.seifert.1.isOpenEmbedding.injective h.eq_self hxu]

omit h in
/-- The middle levels are regular on the knot. -/
theorem deriv_height_ne_zero (hr : r ∈ Icc W.bottom W.top) {t : ℝ} (ht : height K t = r) :
    deriv (height K) t ≠ 0 := fun h0 => by
  refine W.noCritical r ⟨W.low_lt_bottom.le.trans hr.1, hr.2.trans W.top_lt_high.le⟩
    ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩, ?_⟩
  · have hp : (fun s => height K (s + ⌊t⌋)) = height K :=
      funext fun s => by simpa using (periodic_height K).int_mul ⌊t⌋ s
    have hd : deriv (height K) (Int.fract t) = deriv (height K) (Int.fract t + ⌊t⌋) := by
      conv_lhs => rw [← hp]
      exact deriv_comp_add_const _ _ _
    rw [hd, Int.fract_add_floor]
    exact h0
  · have := (periodic_height K).int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    rw [← this, ht]

omit h in
/-- The core crosses the middle levels. -/
theorem deriv_tubeHeight_core_ne_zero (hr : r ∈ Icc W.bottom W.top) {θ : ℝ}
    (hθ : tubeHeight S.tube (θ, 0) = r) : deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0 :=
  fun h0 => W.noCritical r ⟨W.low_lt_bottom.le.trans hr.1, hr.2.trans W.top_lt_high.le⟩
    (hθ ▸ S.tubeHeight_core_mem_critical h0)

/-- A level regular for the piece has no critical point on the trace of the sphere. -/
theorem not_isCriticalPoint_paramHeight
    (hplanar : S.planar = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge)
    (hr : r ∈ Ioo W.bottom W.top) (hl : P.IsRegularLevel levelHeight r) {x : S.domain}
    (hx : S.paramHeight x = r) : ¬ IsCriticalPoint (𝓡 2) S.paramHeight x := by
  intro hcrit
  set y := S.param x
  obtain ⟨hy, hye⟩ : y ∈ (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge :=
    hplanar.subset (S.range_param.subset (mem_range_self x))
  have hzy : y.1 3 = r := hx
  have hpd := h.isLocalDiffeomorphAt_pullMap hy
  have hr' := Ioo_subset_Icc_self hr
  -- near the point the push keeps the height
  have hev : (fun q : SphereThree => q.1 3) =ᶠ[𝓝 y]
      (fun q : SphereThree => q.1 3) ∘ pullMap W Φ := by
    have ho : IsOpen (coreCircle W.tube)ᶜ :=
      (isCompact_range (W.seifert.1.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
    filter_upwards [contMDiff_sphereHeight.continuous.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (show y.1 3 ∈ Ioo W.bottom W.top from hzy.symm ▸ hr)),
      ho.mem_nhds hy] with q hq hqc
    exact ((h.height_pullMap_iff hqc (Ioo_subset_Icc_self hq)).2 rfl).symm
  set f : SphereThree → ℝ := fun q => P.height (pullMap W Φ q)
  have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y :=
    ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)).comp y
      (hpd.mdifferentiableAt (by simp))
  have hflat : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).comp (mfderiv (𝓡 2) (𝓡 3) S.param x) = 0 := by
    rw [← mfderiv_comp x hfd (S.contMDiff_param.mdifferentiableAt (by simp)),
      show f ∘ S.param = fun _ => (0 : ℝ) from funext fun z =>
        (hplanar.subset (S.range_param.subset (mem_range_self z))).2]
    exact mfderiv_const
  -- height and level pulled back still cross
  have hpull := hl.transverse _ hye ((h.height_pullMap_iff hy hr').2 hzy)
  have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun q => (f q, q.1 3)) y) := by
    have he : (fun q => (f q, q.1 3)) =ᶠ[𝓝 y]
        (fun q => (P.height q, levelHeight q)) ∘ pullMap W Φ :=
      hev.mono fun q hq => Prod.ext rfl hq
    rw [he.mfderiv_eq, mfderiv_comp y (((P.isCompactSide.contMDiff _).prodMk_space
      (contMDiff_sphereHeight _)).mdifferentiableAt (by simp)) (hpd.mdifferentiableAt (by simp))]
    exact hpull.comp (bijective_differential (I := 𝓡 3) (J := 𝓡 3) hpd (by simp)).2
  obtain ⟨v, hv⟩ := hpair ((1, 0) : ℝ × ℝ)
  have hzd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q : SphereThree => q.1 3) y :=
    (contMDiff_sphereHeight y).mdifferentiableAt (by simp)
  have hp : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun q => (f q, q.1 3)) y
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).prod
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q : SphereThree => q.1 3) y)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hfd.hasMFDerivAt.prodMk hzd.hasMFDerivAt
  rw [hp.mfderiv] at hv
  have hpole : y.1 3 ^ 2 ≠ 1 := by
    have := W.straight.subset hr'
    rw [hzy]
    exact fun h' => by nlinarith [this.1, this.2]
  exact mfderiv_apply_ne_zero_of_isCriticalPoint (e := S.param) (y := x) (g := f)
    (v := v) (by simp) (S.contMDiff_param.mdifferentiableAt (by simp)) (S.injective_mfderiv_param x)
    hzd (mfderiv_sphereHeight_ne_zero hpole) hcrit hflat
    (fun h0 => by
      have := congrArg Prod.fst hv
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (this.symm.trans h0))
    (congrArg Prod.snd hv :)

/-- A level regular for the piece is regular for the height inside the blown up domain. -/
theorem fderiv_height_blowup_ne_zero
    (hplanar : S.planar = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge)
    (hr : r ∈ Ioo W.bottom W.top) (hl : P.IsRegularLevel levelHeight r) (B : S.Blowup) {z : ℂ}
    (hz : z ∈ interior B.domain) (hzr : (B.toSphere z).1 3 = r) :
    fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0 := by
  obtain ⟨x, hx⟩ := S.range_param.symm.subset (B.mapsTo_planar hz)
  refine B.fderiv_comp_toSphere_ne_zero (Φ := fun q => q.1 3) hz hx
    ((contMDiff_sphereHeight _).mdifferentiableAt (by simp))
    (h.not_isCriticalPoint_paramHeight hplanar hr hl ?_)
  show (S.param x).1 3 = r
  rw [hx]
  exact hzr

/-- A level regular for the piece is regular on the blown up domain. -/
theorem isRegularLevel_blowup
    (hplanar : S.planar = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge)
    (hr : r ∈ Ioo W.bottom W.top) (hl : P.IsRegularLevel levelHeight r) (B : S.Blowup) :
    Canon.IsRegularLevel B.domain fun z => (B.toSphere z).1 3 - r :=
  B.isRegularLevel (fun _ => deriv_height_ne_zero (Ioo_subset_Icc_self hr))
    fun _ hz hzr => h.fderiv_height_blowup_ne_zero hplanar hr hl B hz hzr

end Canon.Sutured.IsWindowPush

end
