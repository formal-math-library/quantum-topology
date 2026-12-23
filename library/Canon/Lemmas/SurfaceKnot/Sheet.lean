/-
A sheet of the projection near a point where the projection is an immersion.
-/
import Canon.Lemmas.SurfaceKnot.Coordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A sheet near an immersed point

Let the projection be an immersion at the point `d` of the surface at time `t₀`.  At nearby times
the surface near the point of four-space is given by two equations `side = 0` and
`height = sheetLevel` in the time and the point of three-space, where `side` increases along the
normal.  So a small shift towards the negative side of the normal leaves the sheet on one known
side.

## Main definitions

* `SurfaceKnot.Family.SheetData`: the two functions with their properties.

## Main results

* `SurfaceKnot.Family.exists_sheetData`: every immersed point has such data.
* `SurfaceKnot.Family.eventually_eq_of_shadow_eq`: near an immersed point two points of one time
  with one shadow are equal.
* `SurfaceKnot.Family.eventually_mem_of_toFun_eq`: a point of the surfaces near a given one comes
  from a point of the surface near the given one.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The differential of the map `(time, coordinates, shift) ↦ (time, projection + shift • normal)`
at a point where the projection is an immersion is invertible. -/
theorem sheetMap_equiv {t : ℝ} {d : M} (hd : e.IsImmersedAt t d) :
    ∃ Φ : (ℝ × E2 × ℝ) ≃L[ℝ] ℝ × E3, ∀ p : ℝ × E2 × ℝ, Φ p =
      (p.1, fderiv ℝ (e.chartShadow d) (t, A.chart d d) (p.1, p.2.1) + p.2.2 • e.normal t d) := by
  set D := fderiv ℝ (e.chartShadow d) (t, A.chart d d)
  let L : (ℝ × E2 × ℝ) →L[ℝ] ℝ × E3 :=
    (ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)).prod
      (D.comp ((ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ)))) +
        ((ContinuousLinearMap.snd ℝ E2 ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))).smulRight (e.normal t d))
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
    obtain ⟨τ, w, r⟩ := p
    obtain ⟨hτ, hw⟩ := Prod.ext_iff.1 hp
    change τ = 0 at hτ
    subst hτ
    change D (0, w) + r • e.normal t d = 0 at hw
    have hDw : D (0, w) = e.shadowDeriv t d w := by rw [e.shadowDeriv_eq]; rfl
    have h := congrArg (fun v => ⟪e.normal t d, v⟫) hw
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hDw,
      inner_normal_shadowDeriv, zero_add, mul_eq_zero, inner_self_eq_zero] at h
    obtain rfl := h.resolve_right ((e.isImmersedAt_iff t d).1 hd)
    rw [zero_smul, add_zero, hDw] at hw
    obtain rfl : w = 0 := hd (by rw [hw, map_zero])
    rfl
  have hdim : Module.finrank ℝ (ℝ × E2 × ℝ) = Module.finrank ℝ (ℝ × E3) := by simp
  let Φ : (ℝ × E2 × ℝ) ≃L[ℝ] ℝ × E3 :=
    (LinearEquiv.ofBijective (L : (ℝ × E2 × ℝ) →ₗ[ℝ] ℝ × E3)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩).toContinuousLinearEquiv
  exact ⟨Φ, fun p => rfl⟩

/-- The equations of the sheet through an immersed point at nearby times: the side, which
increases along the normal, and the height. -/
structure SheetData (t : ℝ) (d : M) where
  /-- The side of the sheet on which a point of three-space lies. -/
  side : ℝ × E3 → ℝ
  /-- The height of the sheet over a point of three-space. -/
  sheetLevel : ℝ × E3 → ℝ
  /-- The point of the surface on the sheet over a point of three-space. -/
  point : ℝ × E3 → M
  /-- The point itself lies on the sheet. -/
  side_self : side (t, e.shadow t d) = 0
  /-- Its height is that of the sheet. -/
  sheetLevel_self : sheetLevel (t, e.shadow t d) = e.level t d
  /-- The side is strictly differentiable and grows along the normal. -/
  side_deriv : ∃ (D : ℝ × E3 →L[ℝ] ℝ) (c : ℝ), 0 < c ∧
    HasStrictFDerivAt side D (t, e.shadow t d) ∧ ∀ η, D (0, η) = c * ⟪e.normal t d, η⟫
  /-- The height is continuous. -/
  sheetLevel_continuous : ∀ᶠ p in 𝓝 (t, e.shadow t d), ContinuousAt sheetLevel p
  /-- The side is continuous. -/
  side_continuous : ∀ᶠ p in 𝓝 (t, e.shadow t d), ContinuousAt side p
  /-- The point on the sheet is continuous. -/
  point_continuous : ContinuousAt point (t, e.shadow t d)
  /-- It is the given point over the given one. -/
  point_self : point (t, e.shadow t d) = d
  /-- A point of the surfaces near the given one lies on the sheet and is found by the data. -/
  eventually_point : ∀ᶠ p in 𝓝 (t, d), point (p.1, e.shadow p.1 p.2) = p.2 ∧
    side (p.1, e.shadow p.1 p.2) = 0 ∧ sheetLevel (p.1, e.shadow p.1 p.2) = e.level p.1 p.2
  /-- Where the side vanishes there is a point of the sheet. -/
  eventually_shadow : ∀ᶠ p in 𝓝 (t, e.shadow t d), side p = 0 →
    e.shadow p.1 (point p) = p.2 ∧ e.level p.1 (point p) = sheetLevel p

variable [CompactSpace M] [T2Space M]

/-- A point of the surfaces near a given one comes from a point near the given one. -/
theorem eventually_mem_of_toFun_eq {t : ℝ} {d : M} {N : Set M} (hN : N ∈ 𝓝 d) :
    ∀ᶠ q in 𝓝 (t, e.toFun t d), ∀ x, e.toFun q.1 x = q.2 → x ∈ N := by
  have h : ∀ᶠ q in 𝓝 (t, e.toFun t d), ∀ x ∈ (interior N)ᶜ, e.toFun q.1 x ≠ q.2 := by
    refine (isOpen_interior.isClosed_compl.isCompact).eventually_forall_of_forall_eventually
      fun x hx => ?_
    have hne : e.toFun t x ≠ e.toFun t d := fun h => hx (by
      rw [e.injective t h]; exact mem_interior_iff_mem_nhds.2 hN)
    have hc : Continuous fun z : (ℝ × E4) × M => e.toFun z.1.1 z.2 :=
      e.continuous_uncurry.comp ((continuous_fst.fst).prodMk continuous_snd)
    exact (hc.continuousAt.sub continuous_fst.snd.continuousAt).eventually_ne
      (sub_ne_zero.2 hne) |>.mono fun z hz => sub_ne_zero.1 hz
  filter_upwards [h] with q hq x hx
  by_contra hxN
  exact hq x (fun hi => hxN (interior_subset hi)) hx

omit [CompactSpace M] [T2Space M] in
/-- Every point at which the projection is an immersion has equations of its sheet. -/
theorem exists_sheetData {t : ℝ} {d : M} (hd : e.IsImmersedAt t d) :
    Nonempty (e.SheetData t d) := by
  set χ := A.chart d with hχ
  set x₀ := χ d
  have hx₀ : x₀ ∈ χ.target := χ.map_source (A.mem_source d)
  obtain ⟨Φ, hΦ⟩ := e.sheetMap_equiv hd
  let Γ : ℝ × E2 × ℝ → ℝ × E3 := fun p =>
    (p.1, e.chartShadow d (p.1, p.2.1) + p.2.2 • e.normal t d)
  set p₀ : ℝ × E2 × ℝ := (t, x₀, 0)
  have hΓ₀ : Γ p₀ = (t, e.shadow t d) := by
    simp [Γ, p₀, chartShadow, chartMap, shadow, x₀, hχ, (A.chart d).left_inv (A.mem_source d)]
  have hΓ : HasStrictFDerivAt Γ (Φ : (ℝ × E2 × ℝ) →L[ℝ] ℝ × E3) p₀ := by
    have h1 : HasStrictFDerivAt (fun p : ℝ × E2 × ℝ => (p.1, p.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ)))) p₀ :=
      ((ContinuousLinearMap.fst ℝ ℝ (E2 × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ E2 ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ)))).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun p : ℝ × E2 × ℝ => p.2.2 • e.normal t d)
        (((ContinuousLinearMap.snd ℝ E2 ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))).smulRight (e.normal t d)) p₀ :=
      (((ContinuousLinearMap.snd ℝ E2 ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))).smulRight (e.normal t d)).hasStrictFDerivAt
    have h3 := hasStrictFDerivAt_fst.prodMk
      (((e.hasStrictFDerivAt_chartShadow (p := (t, x₀)) hx₀).comp p₀ h1).add h2)
    refine h3.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp [hΦ, p₀, x₀, hχ]
  let ψ : ℝ × E3 → ℝ × E2 × ℝ := hΓ.localInverse Γ Φ p₀
  have hψ : HasStrictFDerivAt ψ (Φ.symm : ℝ × E3 →L[ℝ] ℝ × E2 × ℝ) (t, e.shadow t d) := by
    rw [← hΓ₀]; exact hΓ.to_localInverse
  have hψ₀ : ψ (t, e.shadow t d) = p₀ := by rw [← hΓ₀]; exact hΓ.localInverse_apply_image
  have hr : ∀ᶠ q in 𝓝 (t, e.shadow t d), Γ (ψ q) = q := by
    rw [← hΓ₀]; exact hΓ.eventually_right_inverse
  have hl : ∀ᶠ p in 𝓝 p₀, ψ (Γ p) = p := hΓ.eventually_left_inverse
  have hψc : ∀ᶠ q in 𝓝 (t, e.shadow t d), ContinuousAt ψ q := by
    have hsrc : (t, e.shadow t d) ∈ (hΓ.toOpenPartialHomeomorph Γ).target := by
      rw [← hΓ₀]; exact hΓ.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [(hΓ.toOpenPartialHomeomorph Γ).open_target.mem_nhds hsrc] with q hq
    exact (hΓ.toOpenPartialHomeomorph Γ).continuousAt_symm hq
  have hmem : ∀ᶠ q in 𝓝 (t, e.shadow t d), (ψ q).2.1 ∈ χ.target := by
    have : Tendsto (fun q => (ψ q).2.1) (𝓝 (t, e.shadow t d)) (𝓝 x₀) := by
      have := (continuous_snd.fst.continuousAt (x := ψ (t, e.shadow t d))).comp hψ.continuousAt
      rw [ContinuousAt] at this
      simpa [hψ₀, p₀, Function.comp_def] using this
    exact this (χ.open_target.mem_nhds hx₀)
  have hshadow : ∀ p : ℝ × E2, e.shadow p.1 (χ.symm p.2) = e.chartShadow d p := fun p => rfl
  refine ⟨{
    side := fun q => (ψ q).2.2
    sheetLevel := fun q => e.level q.1 (χ.symm (ψ q).2.1)
    point := fun q => χ.symm (ψ q).2.1
    side_self := by simp [hψ₀, p₀]
    sheetLevel_self := by simp [hψ₀, p₀, x₀, hχ, (A.chart d).left_inv (A.mem_source d)]
    side_deriv := ?_
    sheetLevel_continuous := ?_
    side_continuous := hψc.mono fun q hq => continuous_snd.snd.continuousAt.comp hq
    point_continuous := ?_
    point_self := by simp [hψ₀, p₀, x₀, hχ, (A.chart d).left_inv (A.mem_source d)]
    eventually_point := ?_
    eventually_shadow := ?_ }⟩
  · have hn : ⟪e.normal t d, e.normal t d⟫ ≠ 0 := by
      simpa [inner_self_eq_zero] using (e.isImmersedAt_iff t d).1 hd
    refine ⟨((ContinuousLinearMap.snd ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))).comp
      (Φ.symm : ℝ × E3 →L[ℝ] ℝ × E2 × ℝ), (⟪e.normal t d, e.normal t d⟫)⁻¹,
      inv_pos.2 (lt_of_le_of_ne real_inner_self_nonneg hn.symm),
      ((ContinuousLinearMap.snd ℝ E2 ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (E2 × ℝ))).hasStrictFDerivAt.comp _ hψ, fun η => ?_⟩
    show (Φ.symm (0, η)).2.2 = _
    have h := hΦ (Φ.symm (0, η))
    rw [Φ.apply_symm_apply] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    rw [← h1] at h2
    have h3 := congrArg (fun v => ⟪e.normal t d, v⟫) h2
    have hD : fderiv ℝ (e.chartShadow d) (t, A.chart d d) (0, (Φ.symm (0, η)).2.1) =
        e.shadowDeriv t d (Φ.symm (0, η)).2.1 := by rw [e.shadowDeriv_eq]; rfl
    simp only [inner_add_right, real_inner_smul_right, hD, inner_normal_shadowDeriv, zero_add]
      at h3
    rw [h3]
    field_simp
  · filter_upwards [hψc, hmem] with q hq hq'
    have h1 : ContinuousAt (fun q => (ψ q).2.1) q :=
      ContinuousAt.comp (f := ψ) (g := fun x : ℝ × E2 × ℝ => x.2.1)
        continuous_snd.fst.continuousAt hq
    exact ContinuousAt.comp (f := fun q : ℝ × E3 => (q.1, χ.symm (ψ q).2.1))
      e.continuous_level.continuousAt
      (continuousAt_fst.prodMk (ContinuousAt.comp (f := fun q => (ψ q).2.1)
        (χ.continuousAt_symm hq') h1))
  · refine ContinuousAt.comp ?_ (continuous_snd.fst.continuousAt.comp hψ.continuousAt)
    show ContinuousAt χ.symm (ψ (t, e.shadow t d)).2.1
    rw [hψ₀]
    exact χ.continuousAt_symm hx₀
  · have hc : Tendsto (fun p : ℝ × M => ((p.1, χ p.2, (0 : ℝ)) : ℝ × E2 × ℝ)) (𝓝 (t, d))
        (𝓝 p₀) := by
      refine (continuousAt_fst.prodMk ((ContinuousAt.comp ?_ continuousAt_snd).prodMk
        continuousAt_const)).tendsto
      exact χ.continuousAt (A.mem_source d)
    filter_upwards [hc hl, (continuousAt_snd.tendsto) (χ.open_source.mem_nhds (A.mem_source d))]
      with p hp hp'
    have hG : Γ (p.1, χ p.2, 0) = (p.1, e.shadow p.1 p.2) := by
      simp [Γ, chartShadow, chartMap, shadow, hχ, (A.chart d).left_inv hp']
    change ψ (Γ (p.1, χ p.2, 0)) = _ at hp
    rw [hG] at hp
    simp [hp, χ.left_inv hp']
  · filter_upwards [hr] with q hq hq0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    change (ψ q).1 = q.1 at h1
    change e.chartShadow d ((ψ q).1, (ψ q).2.1) + (ψ q).2.2 • e.normal t d = q.2 at h2
    rw [hq0, zero_smul, add_zero, h1] at h2
    exact ⟨by rw [← h2]; exact hshadow (q.1, (ψ q).2.1), rfl⟩

omit [CompactSpace M] [T2Space M] in
/-- Near an immersed point, two points of one time with one shadow are equal. -/
theorem eventually_eq_of_shadow_eq {t : ℝ} {d : M} (hd : e.IsImmersedAt t d) :
    ∃ N ∈ 𝓝 (t, d), ∀ τ a b, (τ, a) ∈ N → (τ, b) ∈ N → e.shadow τ a = e.shadow τ b → a = b := by
  obtain ⟨S⟩ := e.exists_sheetData hd
  refine ⟨_, S.eventually_point, fun τ a b ha hb h => ?_⟩
  exact (ha.1.symm.trans (congrArg (fun x => S.point (τ, x)) h)).trans hb.1

/-- Near the point of four-space, the surfaces of nearby times are cut out by the equations of
the sheet. -/
theorem SheetData.eventually_mem_surface_iff {e : Family A} {t : ℝ} {d : M}
    (S : e.SheetData t d) :
    ∀ᶠ q in 𝓝 (t, e.toFun t d), (q.2 ∈ e.surface q.1 ↔
      S.side (q.1, proj q.2) = 0 ∧ lastCoord q.2 = S.sheetLevel (q.1, proj q.2)) := by
  have hp := S.eventually_point
  rw [nhds_prod_eq] at hp
  obtain ⟨U, hU, N, hN, hUN⟩ := Filter.eventually_prod_iff.1 hp
  have h1 := e.eventually_mem_of_toFun_eq (t := t) hN
  have h2 : ∀ᶠ q in 𝓝 (t, e.toFun t d), U q.1 := continuousAt_fst.tendsto hU
  have hc : Tendsto (fun q : ℝ × E4 => (q.1, proj q.2)) (𝓝 (t, e.toFun t d))
      (𝓝 (t, e.shadow t d)) :=
    (continuousAt_fst.prodMk (proj.continuous.continuousAt.comp continuousAt_snd)).tendsto
  filter_upwards [h1, h2, hc.eventually S.eventually_shadow] with q hq1 hq2 hq3
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨-, h0, hL⟩ := hUN hq2 (hq1 x hx)
    have hs : e.shadow q.1 x = proj q.2 := congrArg proj hx
    simp only at h0 hL
    rw [hs] at h0 hL
    exact ⟨h0, by rw [hL, Family.level, hx]⟩
  · rintro ⟨h0, hL⟩
    exact ⟨_, eq_of_proj_lastCoord (hq3 h0).1 ((hq3 h0).2.trans hL.symm)⟩

end Family

end SurfaceKnot
