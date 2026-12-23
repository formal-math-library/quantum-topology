/-
The tangencies of the levels of a surgery pair are the singular points of a map to the plane.
-/
import Canon.Lemmas.Links3.Manifold3.PlaneMapCrossing
import Canon.Lemmas.Links3.Manifold3.PlaneMapForm
import Canon.Lemmas.Links3.Proofs.Manifold3.FoldJets
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.SaddleChart
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.LevelTime
import Canon.Published3.Manifold3.PlaneMap.Crossing

/-!
# The two heights of a surgery pair as a map to the plane

## Main results

* `Published3.Links.SurgeryPairFolds.exists_levelCoordinates`: the heights in local coordinates.
* `Published3.Links.SurgeryPairFolds.hasSaddleCharts_iff_isIndefiniteFold`,
  `Published3.Links.SurgeryPairFolds.hasCentreChart_iff_isDefiniteFold`: saddle and centre charts
  are those of the indefinite and definite fold points.
* `Published3.Links.SurgeryPairFolds.isCrossing_iff`: the crossings in terms of fold points.
* `Published3.Links.SurgeryPairFolds.isCrossing`: they are crossings of the graphic.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon Canon.BirthJet Canon.GordonLuecke Canon.GordonLuecke.SurgeryPair Canon.ThinPosition

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Published3.Links.SurgeryPairFolds

variable {S : SurgeryPair} {b : Bool} {q : ℝ × ℂ}

/-- The heights of the levels other than the poles. -/
theorem levelHeight_mem_Ioo (t : ℝ) : levelHeight t ∈ Ioo (-1 : ℝ) 1 :=
  levelHeightHomeomorph.map_source (mem_univ t)

/-- The level charts are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_levelPoint (b : Bool) (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (levelPoint b) q :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun _ => (contMDiff_levelPoint b).contMDiffAt)
    (bijective_mfderiv_levelPoint b q)

/-- **Level coordinates**: near a point of a level chart off the core the heights are, in local
coordinates, `(s, w) ↦ (s, g (s, w))` for a family `g` with the jets of the second height. -/
theorem exists_levelCoordinates (hq : levelPoint b q ∉ coreCircle S.tube) :
    ∃ (P : ℝ × ℝ × ℝ → SphereThree) (g : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ P p ∧ P p = levelPoint b q ∧ ContDiff ℝ ∞ g ∧
      (∀ᶠ r in 𝓝 p, S.heights (P r) = (r.1, g r)) ∧
      (spaceD g p = 0 ↔ spaceD (S.levelFamily b) q = 0) ∧
      (∀ v, IsDegenerateJet g p v ↔
        IsDegenerateJet (S.levelFamily b) q (Complex.equivRealProdCLM.symm v)) ∧
      (IsBadJet g p ↔ IsBadJet (S.levelFamily b) q) := by
  set s₀ := levelHeight q.1
  have hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1 := levelHeight_mem_Ioo q.1
  -- the time as a function of the height
  obtain ⟨h, hh, he⟩ : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h =ᶠ[𝓝 s₀] logRadius := by
    refine MorseLemma.exists_contDiff_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs₀] with r hr
    have h1 : (0 : ℝ) < 1 - r := sub_pos.2 hr.2
    have h2 : (0 : ℝ) < (1 + r) / (1 - r) := div_pos (by linarith [hr.1]) h1
    exact (((contDiffAt_const.add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      h1.ne').log h2.ne').div_const 2
  have hh0 : h s₀ = q.1 := he.self_of_nhds.trans (levelHeightHomeomorph.left_inv (mem_univ q.1))
  have hh1 : (fun s => levelHeight (h s)) =ᶠ[𝓝 s₀] id := by
    filter_upwards [he, isOpen_Ioo.mem_nhds hs₀] with r hr hr'
    rw [hr, levelHeight_logRadius hr', id]
  have hhd : deriv h s₀ ≠ 0 := fun h0 => by
    have h1 := ((contDiff_levelHeight.differentiable (by simp) (h s₀)).hasDerivAt.comp s₀
      (hh.differentiable (by simp) s₀).hasDerivAt).unique
        ((hasDerivAt_id s₀).congr_of_eventuallyEq hh1)
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  set ε : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  set p : ℝ × ℝ × ℝ := (s₀, ε.symm q.2)
  have hp : (h p.1, ε p.2) = q := Prod.ext hh0 (ε.apply_symm_apply q.2)
  have hU := S.isOpen_levelPoint_offCore b
  have hG := S.contDiffOn_levelFamily b
  have hpU : (h p.1, ε p.2) ∈ levelPoint b ⁻¹' (coreCircle S.tube)ᶜ := by rwa [hp]
  have hJ : ContDiff ℝ ∞ fun r : ℝ × ℝ × ℝ => (h r.1, ε r.2) :=
    (hh.comp contDiff_fst).prodMk (ε.contDiff.comp contDiff_snd)
  obtain ⟨g, hg, hge⟩ : ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      g =ᶠ[𝓝 p] fun r => S.levelFamily b (h r.1, ε r.2) := by
    refine MorseLemma.exists_contDiff_eventuallyEq ?_
    filter_upwards [hJ.continuous.continuousAt (hU.mem_nhds hpU)] with r hr
    exact (hG.contDiffAt (hU.mem_nhds hr)).comp r hJ.contDiffAt
  have h1 := FoldJets.spaceD_eq_zero_coord_iff hU hG hpU hh hge
  have h2 := FoldJets.isDegenerateJet_coord_iff hU hG hpU hh hge
  have h3 := FoldJets.isBadJet_coord_iff hU hG hpU hh hge hhd
  rw [hp] at h1 h3
  simp only [hp] at h2
  refine ⟨fun r => levelPoint b (h r.1, ε r.2), g, p, ?_, congrArg _ hp, hg, ?_, h1, h2, h3⟩
  · have h4 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => (h r.1, ε r.2))
        (((fderiv ℝ h s₀).comp (.fst ℝ ℝ (ℝ × ℝ))).prod
          ((ε : ℝ × ℝ →L[ℝ] ℂ).comp (.snd ℝ ℝ (ℝ × ℝ)))) p :=
      ((hh.differentiable (by simp) s₀).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        ((ε : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p hasFDerivAt_snd)
    have h5 : ∀ t : ℝ, fderiv ℝ h s₀ t = t * deriv h s₀ := fun t => by
      rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul t, ← map_smul, smul_eq_mul, mul_one]
    have h6 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun r : ℝ × ℝ × ℝ => (h r.1, ε r.2)) p := by
      refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun r => hJ.contDiffAt) h4 ⟨?_, fun w => ?_⟩
      · refine (injective_iff_map_eq_zero _).2 fun v hv => Prod.ext ?_ ?_
        · exact (mul_eq_zero.1 ((h5 v.1).symm.trans (congrArg Prod.fst hv))).resolve_right hhd
        · exact (map_eq_zero_iff ε ε.injective).1 (congrArg Prod.snd hv)
      · exact ⟨(w.1 / deriv h s₀, ε.symm w.2), Prod.ext ((h5 _).trans (div_mul_cancel₀ _ hhd))
          (ε.apply_symm_apply w.2)⟩
    exact IsLocalDiffeomorphAt.comp (hf := h6) (hg := isLocalDiffeomorphAt_levelPoint b _)
  · have h4 : Tendsto (fun r : ℝ × ℝ × ℝ => r.1) (𝓝 p) (𝓝 s₀) := continuous_fst.tendsto p
    filter_upwards [hge, h4.eventually hh1] with r hr1 hr2
    rw [heights_levelPoint, hr1]
    exact Prod.ext hr2 rfl

/-- A definite fold point is isolated in its fibre. -/
theorem eventually_eq_of_isDefiniteFold {F : SphereThree → ℝ × ℝ} {x : SphereThree}
    (h : PlaneMap.IsDefiniteFold F x) : ∀ᶠ y in 𝓝 x, F y = F x → y = x := by
  refine PlaneMap.HasForm.eventually_eq h (by fun_prop) fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · have h1 : p.2.1 ^ 2 + p.2.2 ^ 2 = 0 := congrArg Prod.snd hp
    have h2 := sq_nonneg p.2.1
    have h3 := sq_nonneg p.2.2
    have h4 : p.1 = 0 := congrArg Prod.fst hp
    exact Prod.ext h4 (Prod.ext ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
      ((pow_eq_zero_iff two_ne_zero).1 (by linarith)))
  · subst hp
    simp

/-- An indefinite fold point is not isolated in its fibre. -/
theorem not_eventually_eq_of_isIndefiniteFold {F : SphereThree → ℝ × ℝ} {x : SphereThree}
    (h : PlaneMap.IsIndefiniteFold F x) : ¬ ∀ᶠ y in 𝓝 x, F y = F x → y = x := by
  obtain ⟨κ, η, hκ, rfl, hη, hη0, he⟩ := h
  intro h1
  obtain ⟨U, hU, hi⟩ := hκ.exists_injOn
  have hc : Tendsto (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto (by fun_prop) 0
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [hc.eventually (hκ.contMDiffAt.continuousAt.eventually h1), hc hU,
      hc.eventually he] with t h3 h4 h5
    have h6 := hi h4 (mem_of_mem_nhds hU) (h3 (by
      rw [h5, ← hη0]
      simp only [mul_zero]
      rfl))
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h6
  obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0)).exists
  exact ht0 ht

/-- A point with saddle charts is not isolated in its fibre. -/
theorem not_eventually_eq_of_hasSaddleCharts {p : ℝ × ℝ} {ψ : ℝ → ℝ} {z : SphereThree}
    (h : S.HasSaddleCharts p ψ z) : ¬ ∀ᶠ y in 𝓝 z, S.heights y = S.heights z → y = z := by
  obtain ⟨e, hz, hz0, -, he⟩ := h 1 one_ne_zero
  intro h1
  have ht : (0 : ℝ × ℝ × ℝ) ∈ e.target := hz0 ▸ e.map_source hz
  have hs : Tendsto e.symm (𝓝 0) (𝓝 z) := by
    have h := e.continuousAt_symm ht
    rwa [ContinuousAt, ← hz0, e.left_inv hz, hz0] at h
  have hc : Tendsto (fun t : ℝ => ((0 : ℝ), t, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto (by fun_prop) 0
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [(hs.comp hc).eventually h1, hc (e.open_target.mem_nhds ht)] with t h3 h4
    have h5 : e.symm (0, t, 0) = z := h3 (by
      rw [comp_apply, he _ (e.map_target h4), he z hz, e.right_inv h4, hz0]
      simp)
    have h6 := congrArg e h5
    rw [e.right_inv h4, hz0] at h6
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h6
  obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0)).exists
  exact ht0 ht

/-- A point with a centre chart is isolated in its fibre. -/
theorem eventually_eq_of_hasCentreChart {p : ℝ × ℝ} {ψ : ℝ → ℝ} {z : SphereThree}
    (h : S.HasCentreChart p ψ z) : ∀ᶠ y in 𝓝 z, S.heights y = S.heights z → y = z := by
  obtain ⟨r, hr, e, hz, hz0, -, he⟩ := h
  filter_upwards [e.open_source.mem_nhds hz] with y hy h
  rw [he y hy, he z hz, hz0] at h
  have h1 : (e y).1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : (e y).2.1 ^ 2 + (e y).2.2 ^ 2 = 0 := by simpa [h1, hr] using congrArg Prod.snd h
  have h3 := sq_nonneg (e y).2.1
  have h4 := sq_nonneg (e y).2.2
  refine e.injOn hy hz (Eq.trans (Prod.ext h1 (Prod.ext ?_ ?_)) hz0.symm)
  · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  · exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)

section Charts

variable (hq : levelPoint b q ∉ coreCircle S.tube) (h0 : spaceD (S.levelFamily b) q = 0)
  (hnd : ∀ v, ¬ IsDegenerateJet (S.levelFamily b) q v) {ψ : ℝ → ℝ}
  (hev : ∀ᶠ z in 𝓝 (levelPoint b q), z ∈ S.tangencies → (S.heights z).2 = ψ (S.heights z).1)
include hq

include h0 hnd in
/-- A nondegenerate tangency is a fold point of the heights. -/
theorem isFold_of_nondegenerate : PlaneMap.IsDefiniteFold S.heights (levelPoint b q) ∨
    PlaneMap.IsIndefiniteFold S.heights (levelPoint b q) := by
  obtain ⟨P, g, p, hP, hPp, hg, hF, h1, h2, -⟩ := exists_levelCoordinates hq
  rw [← hPp]
  exact FoldJets.isFold_of_nondegenerate hP hg hF (h1.2 h0) fun v hv => hnd _ ((h2 v).1 hv)

/-- A fold point of the heights is a nondegenerate tangency. -/
theorem not_isDegenerateJet_of_isFold (h : PlaneMap.IsDefiniteFold S.heights (levelPoint b q) ∨
    PlaneMap.IsIndefiniteFold S.heights (levelPoint b q)) (v : ℂ) :
    ¬ IsDegenerateJet (S.levelFamily b) q v := by
  obtain ⟨P, g, p, hP, hPp, hg, hF, h1, h2, -⟩ := exists_levelCoordinates hq
  rw [← hPp] at h
  exact fun hv => FoldJets.not_isDegenerateJet_of_isFold hP hg hF h (Complex.equivRealProdCLM v)
    ((h2 _).2 (by rwa [ContinuousLinearEquiv.symm_apply_apply]))

include h0 hnd hev

/-- **Saddle charts**: a nondegenerate tangency has saddle charts exactly if it is an indefinite
fold point of the heights. -/
theorem hasSaddleCharts_iff_isIndefiniteFold :
    S.HasSaddleCharts (S.heights (levelPoint b q)) ψ (levelPoint b q) ↔
      PlaneMap.IsIndefiniteFold S.heights (levelPoint b q) :=
  ⟨fun h => (isFold_of_nondegenerate hq h0 hnd).resolve_left fun h1 =>
      not_eventually_eq_of_hasSaddleCharts h (eventually_eq_of_isDefiniteFold h1),
    fun h => (exists_saddle_or_centre_chart hq h0 hnd hev).resolve_right fun h1 =>
      not_eventually_eq_of_isIndefiniteFold h (eventually_eq_of_hasCentreChart h1)⟩

/-- **Centre charts**: a nondegenerate tangency has a centre chart exactly if it is a definite fold
point of the heights. -/
theorem hasCentreChart_iff_isDefiniteFold :
    S.HasCentreChart (S.heights (levelPoint b q)) ψ (levelPoint b q) ↔
      PlaneMap.IsDefiniteFold S.heights (levelPoint b q) :=
  ⟨fun h => (isFold_of_nondegenerate hq h0 hnd).resolve_right fun h1 =>
      not_eventually_eq_of_isIndefiniteFold h1 (eventually_eq_of_hasCentreChart h),
    fun h => (exists_saddle_or_centre_chart hq h0 hnd hev).resolve_left fun h1 =>
      not_eventually_eq_of_hasSaddleCharts h1 (eventually_eq_of_isDefiniteFold h)⟩

end Charts

/-- A point whose first height is not that of a pole lies in a level chart. -/
theorem exists_levelPoint_eq {z : SphereThree} (hz : (S.heights z).1 ^ 2 ≠ 1) :
    ∃ b q, levelPoint b q = z := by
  obtain ⟨b, q, hq⟩ := exists_mem_range_levelPoint (x := z) hz
  exact ⟨b, q, hq⟩

/-- **Crossings**: two tangencies `x` and `y` cross over a pair `p` of heights, the first of which
is not that of a pole, exactly if they are the only two singular points of the heights with the
value `p`, both are fold points, and in a square with centre `p` all values of singular points lie
on the graph of the rising function `ψ`, those near `x`, or on that of the falling function `χ`,
those near `y`. -/
theorem isCrossing_iff {p : ℝ × ℝ} (hp : p.1 ^ 2 ≠ 1) {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ : ℝ} :
    S.IsCrossing p x y ψ χ δ ↔
      (x ≠ y ∧ ∀ z, z ∈ PlaneMap.singularPoints S.heights (coreCircle S.tube)ᶜ ∧
        S.heights z = p ↔ z = x ∨ z = y) ∧
      (PlaneMap.IsDefiniteFold S.heights x ∨ PlaneMap.IsIndefiniteFold S.heights x) ∧
      (PlaneMap.IsDefiniteFold S.heights y ∨ PlaneMap.IsIndefiniteFold S.heights y) ∧
      (0 < δ ∧ StrictMonoOn ψ (Metric.closedBall p.1 δ) ∧
        StrictAntiOn χ (Metric.closedBall p.1 δ)) ∧
      (∀ᶠ z in 𝓝 x, z ∈ S.tangencies → (S.heights z).2 = ψ (S.heights z).1) ∧
      (∀ᶠ z in 𝓝 y, z ∈ S.tangencies → (S.heights z).2 = χ (S.heights z).1) ∧
      ∀ z ∈ S.tangencies, S.heights z ∈ Metric.closedBall p δ →
        (S.heights z).2 = ψ (S.heights z).1 ∨ (S.heights z).2 = χ (S.heights z).1 := by
  constructor
  · intro h
    have hfold : ∀ z ∈ ({x, y} : Set SphereThree), z ∈ S.tangencies →
        PlaneMap.IsDefiniteFold S.heights z ∨ PlaneMap.IsIndefiniteFold S.heights z := by
      intro z hz hzt
      obtain ⟨b, q, rfl, h0, hnd⟩ := h.nondegenerate z hz
      exact isFold_of_nondegenerate hzt.1 h0 hnd
    refine ⟨⟨h.ne, fun z => ⟨fun hz => h.eq_or_eq z hz.1 hz.2, ?_⟩⟩, hfold x (.inl rfl) h.mem_x,
      hfold y (.inr rfl) h.mem_y, ⟨h.pos, h.rising, h.falling⟩, h.eventually_x, h.eventually_y,
      h.mem_graph⟩
    rintro (rfl | rfl)
    exacts [⟨h.mem_x, h.heights_x⟩, ⟨h.mem_y, h.heights_y⟩]
  · rintro ⟨⟨hne, hxy⟩, hx, hy, ⟨hδ, hψ, hχ⟩, hex, hey, hmem⟩
    have hxt := (hxy x).2 (.inl rfl)
    have hyt := (hxy y).2 (.inr rfl)
    have hnd : ∀ z, z ∈ S.tangencies → S.heights z = p →
        PlaneMap.IsDefiniteFold S.heights z ∨ PlaneMap.IsIndefiniteFold S.heights z →
        ∃ b q, levelPoint b q = z ∧ spaceD (S.levelFamily b) q = 0 ∧
          ∀ v, ¬ IsDegenerateJet (S.levelFamily b) q v := by
      intro z hz hzp hzf
      obtain ⟨b, q, rfl⟩ := exists_levelPoint_eq (S := S) (z := z) (by rwa [hzp])
      exact ⟨b, q, rfl, (levelPoint_mem_tangencies_iff hz.1).1 hz,
        not_isDegenerateJet_of_isFold hz.1 hzf⟩
    exact {
      pos := hδ
      ne := hne
      mem_x := hxt.1
      mem_y := hyt.1
      heights_x := hxt.2
      heights_y := hyt.2
      eq_or_eq := fun z hz hzp => (hxy z).1 ⟨hz, hzp⟩
      nondegenerate := by
        rintro z (rfl | rfl)
        exacts [hnd _ hxt.1 hxt.2 hx, hnd _ hyt.1 hyt.2 hy]
      rising := hψ
      falling := hχ
      rising_self := by simpa [hxt.2] using (hex.self_of_nhds hxt.1).symm
      falling_self := by simpa [hyt.2] using (hey.self_of_nhds hyt.1).symm
      eventually_x := hex
      eventually_y := hey
      mem_graph := hmem }

/-- If a curve with the tangent `w` runs in the graph of a rising function, its slope is not
negative, and if it runs in the graph of a falling function, its slope is not positive. -/
theorem mul_nonneg_of_graph {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (hγ : HasDerivAt γ w 0) {ψ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ᶠ t in 𝓝 0, (γ t).2 = ψ (γ t).1) :
    (StrictMonoOn ψ (Metric.closedBall (γ 0).1 δ) → 0 ≤ w.1 * w.2) ∧
      (StrictAntiOn ψ (Metric.closedBall (γ 0).1 δ) → w.1 * w.2 ≤ 0) := by
  have h1 : Tendsto (fun t => slope (fun t => (γ t).1) 0 t * slope (fun t => (γ t).2) 0 t) (𝓝[≠] 0)
      (𝓝 (w.1 * w.2)) :=
    (hasDerivAt_iff_tendsto_slope.1 hγ.fst).mul (hasDerivAt_iff_tendsto_slope.1 hγ.snd)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (γ t).2 = ψ (γ t).1 ∧ (γ t).1 ∈ Metric.closedBall (γ 0).1 δ :=
    (h.and (hγ.continuousAt.fst.eventually (Metric.closedBall_mem_nhds _ hδ))).filter_mono
      nhdsWithin_le_nhds
  have h0 := h.self_of_nhds
  have h3 : (γ 0).1 ∈ Metric.closedBall (γ 0).1 δ := Metric.mem_closedBall_self hδ.le
  have h4 : ∀ t : ℝ, slope (fun t => (γ t).1) 0 t * slope (fun t => (γ t).2) 0 t =
      ((γ t).1 - (γ 0).1) * ((γ t).2 - (γ 0).2) * (t⁻¹ * t⁻¹) := fun t => by
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul]
    ring
  refine ⟨fun hψ => ge_of_tendsto h1 ?_, fun hψ => le_of_tendsto h1 ?_⟩
  · filter_upwards [h2] with t ⟨h5, h6⟩
    rw [h4, h5, h0]
    refine mul_nonneg ?_ (mul_self_nonneg _)
    rcases le_total (γ t).1 (γ 0).1 with h7 | h7
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h7)
        (sub_nonpos.2 (hψ.monotoneOn h6 h3 h7))
    · exact mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 (hψ.monotoneOn h3 h6 h7))
  · filter_upwards [h2] with t ⟨h5, h6⟩
    rw [h4, h5, h0]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (mul_self_nonneg _)
    rcases le_total (γ t).1 (γ 0).1 with h7 | h7
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h7)
        (sub_nonneg.2 (hψ.antitoneOn h6 h3 h7))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h7) (sub_nonpos.2 (hψ.antitoneOn h3 h6 h7))

/-- The complement of the core is open. -/
theorem isOpen_compl_coreCircle (S : SurgeryPair) : IsOpen (coreCircle S.tube)ᶜ :=
  (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl

/-- The differential of the heights is neither horizontal nor vertical away from the poles. -/
theorem exists_mfderiv_heights_ne {z : SphereThree} (hz : z ∉ coreCircle S.tube) :
    ((S.heights z).1 ^ 2 ≠ 1 → ∃ v, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights z v).1 ≠ 0) ∧
      ((S.heights z).2 ^ 2 ≠ 1 → ∃ v, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights z v).2 ≠ 0) := by
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights z :=
    (S.contMDiffOn_heights.contMDiffAt ((isOpen_compl_coreCircle S).mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hmap := S.isReciprocalGluing.isLocalDiffeomorphAt hz
  constructor
  · intro h
    by_contra! h0
    refine PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero h
      (ContinuousLinearMap.ext fun v => ?_)
    have h1 := mfderiv_comp z (g := ContinuousLinearMap.fst ℝ ℝ ℝ) (f := S.heights)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).mdifferentiableAt hF
    rw [ContinuousLinearMap.mfderiv_eq] at h1
    exact (DFunLike.congr_fun h1 v).trans (h0 v)
  · intro h
    by_contra! h0
    refine PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero h
      (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := (hmap.mfderivToContinuousLinearEquiv (by simp)).surjective w
    have h1 := mfderiv_comp z (g := ContinuousLinearMap.snd ℝ ℝ ℝ) (f := S.heights)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).mdifferentiableAt hF
    rw [ContinuousLinearMap.mfderiv_eq] at h1
    have h2 := mfderiv_comp z (g := fun y : SphereThree => y.1 3) (f := S.map)
      (PropertyR.SurgerySphere.contMDiff_sphereHeight.mdifferentiableAt (by simp))
      (hmap.mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun h2 v).symm.trans ((DFunLike.congr_fun h1 v).trans (h0 v))

/-- The slope of the graphic at a fold point is that of the function whose graph contains it. -/
theorem exists_slope {z : SphereThree} (hz : z ∈ S.tangencies)
    (hf : PlaneMap.IsDefiniteFold S.heights z ∨ PlaneMap.IsIndefiniteFold S.heights z)
    (h1 : (S.heights z).1 ^ 2 ≠ 1) (h2 : (S.heights z).2 ^ 2 ≠ 1) {ψ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in 𝓝 z, y ∈ S.tangencies → (S.heights y).2 = ψ (S.heights y).1) :
    ∃ w : ℝ × ℝ, w.1 * w.2 ≠ 0 ∧
      range (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights z) = range (fun t : ℝ => t • w) ∧
      (StrictMonoOn ψ (Metric.closedBall (S.heights z).1 δ) → 0 ≤ w.1 * w.2) ∧
      (StrictAntiOn ψ (Metric.closedBall (S.heights z).1 δ) → w.1 * w.2 ≤ 0) := by
  obtain ⟨c, w, rfl, hc, hcf, -, hw, hwr⟩ := PlaneMap.exists_line_of_isFold hf
  refine ⟨w, mul_ne_zero ?_ ?_, hwr, mul_nonneg_of_graph hw hδ ?_⟩
  · obtain ⟨v, hv⟩ := (exists_mfderiv_heights_ne hz.1).1 h1
    obtain ⟨t, ht⟩ := hwr.subset ⟨v, rfl⟩
    rw [← ht] at hv
    exact right_ne_zero_of_mul hv
  · obtain ⟨v, hv⟩ := (exists_mfderiv_heights_ne hz.1).2 h2
    obtain ⟨t, ht⟩ := hwr.subset ⟨v, rfl⟩
    rw [← ht] at hv
    exact right_ne_zero_of_mul hv
  · filter_upwards [hcf, hc.continuousAt.eventually h,
      hc.continuousAt.eventually ((isOpen_compl_coreCircle S).mem_nhds hz.1)] with t h3 h4 h5
    refine h4 ⟨h5, ?_⟩
    rcases h3 with h3 | h3
    · exact PlaneMap.HasForm.mem_criticalSet h3 (by fun_prop) (by simp)
        ((PlaneMap.not_surjective_definite_iff 0).2 rfl)
    · exact PlaneMap.HasForm.mem_criticalSet h3 (by fun_prop) (by simp)
        ((PlaneMap.not_surjective_indefinite_iff 0).2 rfl)

/-- **Crossings of the graphic**: tangencies that cross over a pair of heights are a crossing of the
graphic of the heights, if no height of the pair is that of a pole. -/
theorem isCrossing {p : ℝ × ℝ} (hp : p.1 ^ 2 ≠ 1) (hp' : p.2 ^ 2 ≠ 1) {x y : SphereThree}
    {ψ χ : ℝ → ℝ} {δ : ℝ} (h : S.IsCrossing p x y ψ χ δ) :
    PlaneMap.IsCrossing S.heights (coreCircle S.tube)ᶜ p := by
  obtain ⟨⟨-, hxy⟩, hx, hy, ⟨hδ, hψ, hχ⟩, hex, hey, -⟩ := (isCrossing_iff hp).1 h
  refine ⟨isOpen_compl_coreCircle S, S.contMDiffOn_heights, x, y, Set.ext hxy, hx, hy, fun he => ?_⟩
  obtain ⟨v, hv0, hvr, hv, -⟩ := exists_slope h.mem_x hx (by rwa [h.heights_x])
    (by rwa [h.heights_x]) hδ hex
  obtain ⟨w, hw0, hwr, -, hw⟩ := exists_slope h.mem_y hy (by rwa [h.heights_y])
    (by rwa [h.heights_y]) hδ hey
  rw [h.heights_x] at hv
  rw [h.heights_y] at hw
  obtain ⟨t, ht⟩ := (hwr.symm.trans (he.symm.trans hvr)).subset ⟨1, one_smul ℝ w⟩
  have h1 : w.1 * w.2 = t ^ 2 * (v.1 * v.2) := by
    rw [← ht]
    show t * v.1 * (t * v.2) = _
    ring
  exact hw0 (le_antisymm (hw hχ) (h1 ▸ mul_nonneg (sq_nonneg t) (hv hψ)))

end Published3.Links.SurgeryPairFolds
