/-
Forms along a holomorphic disc that see the motions of the points in one sheet of its curve.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetVectors
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Motions of the points in a sheet

A disc in a symmetric product of a surface gives a curve over the strip, which runs through the
points of the tuples.  In coordinates of a sheet of this curve, the velocities of its points are
functions on the plane.  So a function on the plane gives linear forms on the motions of the tuples,
which only see the motions of the points in this sheet.

## Main definition

* `SeibergWitten.HeegaardPlug.IsSheetForm`

## Main results

* `SeibergWitten.HeegaardPlug.isSheetForm_of_onePoint`: the only points in a disc.
* `SeibergWitten.HeegaardPlug.IsSheetChart.exists_isSheetForm`: all functions come from forms.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold Metric Set SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ComplexConjugate ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The area of a sheet in the strip, for the derivative `L` of its coordinates. -/
def stripArea (L : ℂ × ℂ →L[ℝ] ℂ × ℂ) : ℝ := |(conj (L (1, 0)).1 * (L (I, 0)).1).im|

theorem stripArea_ne_zero {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ a, (L (a, 0)).1 = 0 → a = 0) :
    stripArea L ≠ 0 := fun h => by
  set x := (L (1, 0)).1 with hx
  set y := (L (I, 0)).1 with hy
  have h1 : (conj x * y).im = 0 := abs_eq_zero.1 h
  have h2 : conj x * y = ((conj x * y).re : ℂ) := Complex.ext rfl (by simpa using h1)
  have h3 : ((‖x‖ ^ 2 : ℝ) • ((I : ℂ), (0 : ℂ)) - (conj x * y).re • ((1 : ℂ), (0 : ℂ))) =
      ((‖x‖ ^ 2 : ℝ) * I - (conj x * y).re, 0) := by
    refine Prod.ext ?_ ?_ <;> simp
  have h4 := hL ((‖x‖ ^ 2 : ℝ) * I - (conj x * y).re) (by
    rw [← h3, map_sub, map_smul, map_smul, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst, ← hx, ← hy,
      real_smul, real_smul, ← h2, ofReal_pow, ← conj_mul']
    exact sub_eq_zero.2 (mul_right_comm _ _ _))
  have h5 := congrArg im h4
  simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
    sub_zero, zero_im] at h5
  have h6 := hL 1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
  exact one_ne_zero h6

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set (SymmetricProductSpace S g)}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {N : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℂ × S} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : Set ℂ} {f : ℂ → ℂ}
  {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

variable (Ψ u N G) in
/-- The form `l` along the disc is given, on the motions of the points in the part `K` of a sheet,
by the function `f`, and it is zero on the motions of other points. -/
def IsSheetForm (K : Set ℂ) (f : ℂ → ℂ) (l : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ) : Prop :=
  ∀ ζ ∈ verticalStrip 0 1, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
    closedBall c r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r g →
    let s := φ.symm (c + coordinate φ c r (stripForm u (ζ.re, ζ.im)))
    ∀ b : ℂ, let y := l (ζ.re, ζ.im) (pointMotion Ψ u φ c r (ζ.re, ζ.im) b)
    ((∀ z ∈ K, G (z, 0) ≠ (ζ, s)) → y = 0) ∧ ∀ z, (z, 0) ∈ N → G (z, 0) = (ζ, s) →
      let L := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
      ∀ a : ℂ × ℂ, L a = (0, b) → stripArea L * y = ⟪f z, a.2⟫

/-- Forms that are given by the velocity of the point in one disc. -/
private theorem IsSheetChart.isSheetForm (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N G J)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    {l : ℝ × ℝ → ℂ →L[ℝ] ℝ} (hf : ∀ z, f z ≠ 0 →
      z ∈ lonePart φ (fun ζ => stripForm u (ζ.re, ζ.im)) N G c r)
    (hl : ∀ ζ : ℂ, l (ζ.re, ζ.im) ≠ 0 → ∃ z ∈ K,
      z ∈ lonePart φ (fun ζ => stripForm u (ζ.re, ζ.im)) N G c r ∧ (G (z, 0)).1 = ζ)
    (hlf : ∀ z ∈ lonePart φ (fun ζ => stripForm u (ζ.re, ζ.im)) N G c r,
      let L := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
      ∀ (a : ℂ × ℂ) (b : ℂ), L a = (0, b) →
        stripArea L * l ((G (z, 0)).1.re, (G (z, 0)).1.im) b = ⟪f z, a.2⟫) :
    IsSheetForm Ψ u N G K f fun q => (l q).comp (pointVelocity Φ φ c r (q, CR.rep ξ q)) := by
  classical
  let q (ζ : ℂ) : SymmetricProductSpace S g := stripForm u (ζ.re, ζ.im)
  intro ζ hζ φ' hφ' c' r' hc' hs s b y
  have hζ' : (ζ.re, ζ.im) ∈ strip := ⟨Ioo_subset_Icc_self hζ, mem_univ _⟩
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hs (p := s) rfl
  let b' := deriv (φ ∘ φ'.symm) (φ' s) * b
  -- the right side in the chart `φ`
  have h5 {z : ℂ} (hzs : G (z, 0) = (ζ, s)) (hz : z ∈ lonePart φ q N G c r) :
      s = φ.symm (c + coordinate φ c r (q ζ)) ∧
        let L := fderiv ℝ (fun x => ((G x).1, φ' (G x).2)) (z, 0)
        ∀ a : ℂ × ℂ, L a = (0, b) → stripArea L * l (ζ.re, ζ.im) b' = ⟪f z, a.2⟫ := by
    have h6 : s ∈ φ'.source ∧ s ∈ φ.source := ⟨h2, by simpa [hzs] using hz.2.2.2.1⟩
    have h7 := hG.eq_coordinate hz
    have h8 := hG.fderiv_chart hφ' hφ hz.1 (by rw [hzs]; exact h6.1) (by rw [hzs]; exact h6.2)
    simp only [hzs] at h7 h8
    refine ⟨by rw [← h7, φ.left_inv h6.2], fun a ha => ?_⟩
    have h9 := hlf z hz a b' (by rw [h8, ha])
    rw [hzs] at h9
    rw [← h9]
    simp only [stripArea, h8]
  by_cases h0 : l (ζ.re, ζ.im) = 0
  · have hy : y = 0 := by
      change l (ζ.re, ζ.im) _ = 0
      rw [h0, zero_apply]
    refine ⟨fun _ => hy, fun z hz hzs => ?_⟩
    intro L a ha
    rw [hy, mul_zero]
    by_cases hfz : f z = 0
    · rw [hfz, inner_zero_left]
    · rw [← (h5 hzs (hf z hfz)).2 a ha, h0, zero_apply, mul_zero]
  obtain ⟨z₀, hz₀K, hz₀, hζ₀⟩ := hl ζ h0
  have h6 : q ζ ∈ onePoint φ c r g := hζ₀ ▸ hz₀.2.2.1
  have h7 : y = l (ζ.re, ζ.im) (if s = φ.symm (c + coordinate φ c r (q ζ)) then b' else 0) :=
    congrArg (l _) (pointVelocity_pointMotion_eq h hξ hφ' hc' hφ hc hζ' hs h6 b)
  split_ifs at h7 with hss
  · have h9 : G (z₀, 0) = (ζ, s) := Prod.ext hζ₀ (by
      rw [hss, ← φ.left_inv hz₀.2.2.2.1, hG.eq_coordinate hz₀, hζ₀])
    refine ⟨fun hK => (hK z₀ hz₀K h9).elim, fun z hz hzs => ?_⟩
    intro L a ha
    obtain rfl : z = z₀ := hG.injOn hz hz₀.1 (hzs.trans h9.symm)
    rw [h7]
    exact (h5 hzs hz₀).2 a ha
  · rw [map_zero] at h7
    refine ⟨fun _ => h7, fun z hz hzs => ?_⟩
    intro L a ha
    rw [h7, mul_zero, by_contra fun hfz => hss (h5 hzs (hf z hfz)).1, inner_zero_left]

/-- Forms that are given by the velocity of the point in one disc, in upright coordinates. -/
theorem isSheetForm_of_onePoint (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hf : ∀ ζ ∈ tsupport f, ζ ∈ verticalStrip 0 1 ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c r g) :
    let s (ζ : ℂ) : ℂ := c + coordinate φ c r (stripForm u (ζ.re, ζ.im))
    IsSheetForm Ψ u {x | x.1 ∈ verticalStrip 0 1 ∧ stripForm u (x.1.re, x.1.im) ∈ onePoint φ c r g ∧
        s x.1 + x.2 ∈ ball c r} (fun x => (x.1, φ.symm (s x.1 + x.2))) (tsupport f) f fun q =>
      (innerSL ℝ (f ⟨q.1, q.2⟩)).comp (pointVelocity Φ φ c r (q, CR.rep ξ q)) := by
  intro s
  let q (ζ : ℂ) : SymmetricProductSpace S g := stripForm u (ζ.re, ζ.im)
  let N : Set (ℂ × ℂ) := {x | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint φ c r g ∧
    s x.1 + x.2 ∈ ball c r}
  let G (x : ℂ × ℂ) : ℂ × S := (x.1, φ.symm (s x.1 + x.2))
  have hf' {z : ℂ} (hz : z ∈ tsupport f) : z ∈ lonePart φ q N G c r := by
    obtain ⟨h1, h2⟩ := hf z hz
    obtain ⟨h3, h4⟩ := add_coordinate_mem h2
    have h5 : s (z, (0 : ℂ)).1 + (z, (0 : ℂ)).2 = s z := add_zero _
    refine ⟨⟨h1, h2, ?_⟩, h1, h2, ?_, ?_⟩
    · rwa [h5]
    · simpa only [G, h5] using φ.map_target h3
    · simpa only [G, h5, s, φ.right_inv h3, mem_ball_iff_norm] using h4
  refine (isSheetChart_of_onePoint hhol hφ hc).isSheetForm h hξ hφ hc (fun z hz =>
    hf' (subset_tsupport f hz)) (fun ζ hζ => ?_) fun z hz => ?_
  · have h1 : ζ ∈ tsupport f := subset_tsupport f fun h0 => hζ (by
      change innerSL ℝ (f ζ) = 0
      rw [h0, map_zero])
    exact ⟨ζ, h1, hf' h1, rfl⟩
  · intro L a b hab
    obtain ⟨h1, h2, -⟩ := onePoint_props (d := g) hφ hc
    have h3 : DifferentiableAt ℂ s z := (contDiffAt_const.add ((h2.contMDiffAt (h1.mem_nhds
      hz.2.2.1)).comp z (contMDiffAt_stripForm hhol hz.2.1)).contDiffAt).differentiableAt (by simp)
    have h4 : HasFDerivAt (fun x : ℂ × ℂ => s x.1 + x.2) ((deriv s z • (1 : ℂ →L[ℝ] ℂ)).comp
        (.fst ℝ ℂ ℂ) + .snd ℝ ℂ ℂ) (z, 0) :=
      (HasFDerivAt.comp (z, (0 : ℂ)) (g := s) h3.hasDerivAt.complexToReal_fderiv
        hasFDerivAt_fst).add hasFDerivAt_snd
    have h5 : HasFDerivAt (fun x => ((G x).1, φ (G x).2)) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((deriv s z • (1 : ℂ →L[ℝ] ℂ)).comp (.fst ℝ ℂ ℂ) + .snd ℝ ℂ ℂ)) (z, 0) := by
      refine (hasFDerivAt_fst.prodMk h4).congr_of_eventuallyEq ?_
      filter_upwards [h4.continuousAt.eventually_mem (φ.open_target.mem_nhds (by
        simpa using (add_coordinate_mem hz.2.2.1).1))] with x hx
      exact Prod.ext rfl (φ.right_inv hx)
    have hL : L = _ := h5.fderiv
    show stripArea L * ⟪f z, b⟫ = _
    rw [hL] at hab ⊢
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 hab
    replace h6 : a.1 = 0 := h6
    replace h7 : deriv s z * a.1 + a.2 = b := by simpa using h7
    rw [← h7, h6, mul_zero, zero_add]
    simp [stripArea]

/-- The form at a point of a sheet that belongs to a vector. -/
private def formAt (L : ℂ × ℂ →L[ℝ] ℂ × ℂ) (x : ℂ) : ℂ →L[ℝ] ℝ :=
  (stripArea L)⁻¹ • (innerSL ℝ x).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (L.inverse.comp (.inr ℝ ℂ ℂ)))

private theorem stripArea_mul_formAt {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : Function.Injective L)
    (hL' : ∀ a, (L (a, 0)).1 = 0 → a = 0) (x : ℂ) {a : ℂ × ℂ} {b : ℂ} (h : L a = (0, b)) :
    stripArea L * formAt L x b = ⟪x, a.2⟫ := by
  have h1 : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hL).toContinuousLinearEquiv, rfl⟩
  have h2 : L.inverse (0, b) = a := h1.inverse_apply_eq.2 h.symm
  simp [formAt, h2, mul_inv_cancel_left₀ (stripArea_ne_zero hL')]

private theorem continuousAt_formAt {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : Function.Injective L)
    (hL' : ∀ a, (L (a, 0)).1 = 0 → a = 0) (x : ℂ) :
    ContinuousAt (fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ => formAt y.1 y.2) (L, x) := by
  have h1 : ContinuousAt (ContinuousLinearMap.inverse : (ℂ × ℂ →L[ℝ] ℂ × ℂ) → _) L :=
    (contDiffAt_map_inverse (n := 0) (LinearEquiv.ofInjectiveEndo (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
      hL).toContinuousLinearEquiv).continuousAt
  have h2 : Continuous stripArea := by
    unfold stripArea
    fun_prop
  refine ((h2.continuousAt.comp continuousAt_fst).inv₀ (stripArea_ne_zero hL')).smul ?_
  have h3 : ContinuousAt (fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ => y.1.inverse) (L, x) :=
    ContinuousAt.comp (f := Prod.fst) (x := (L, x)) h1 continuousAt_fst
  have h4 : ContinuousAt (fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ => innerSL ℝ y.2) (L, x) := by
    fun_prop
  exact h4.clm_comp (continuousAt_const.clm_comp (h3.clm_comp continuousAt_const))

/-- Functions with small supports on a sheet come from forms along the disc. -/
private theorem IsSheetChart.exists_isSheetForm_of_tsupport (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N G J)
    (hK : IsCompact K) {z₀ : ℂ} (hz₀ : (z₀, 0) ∈ N) (hζ₀ : (G (z₀, 0)).1 ∈ verticalStrip 0 1)
    (hp₀ : (points (stripForm u ((G (z₀, 0)).1.re, (G (z₀, 0)).1.im))).Nodup) :
    ∃ U ∈ 𝓝 z₀, ∀ f : ℂ → ℂ, Continuous f → tsupport f ⊆ U ∩ K →
      ∃ l, Continuous l ∧ (∀ ζ : ℂ, l (ζ.re, ζ.im) ≠ 0 → ∃ z ∈ K, (G (z, 0)).1 = ζ) ∧
        IsSheetForm Ψ u N G K f l := by
  classical
  let q (ζ : ℂ) : SymmetricProductSpace S g := stripForm u (ζ.re, ζ.im)
  have hq (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ :=
    contMDiffAt_stripForm hhol hζ
  set φ := chartAt ℂ (G (z₀, 0)).2
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hs₀ : (G (z₀, 0)).2 ∈ φ.source := mem_chart_source _ _
  obtain ⟨r, hr, hc, hr₀⟩ := exists_mem_onePoint hp₀ (hG.mem_points z₀ hz₀) hs₀
  obtain ⟨e, hze, heO, he⟩ := hG.exists_homeomorph hq hφ hc (z := z₀) ⟨hz₀, hζ₀, hr₀, hs₀,
    by simpa using hr⟩
  refine ⟨e.source, e.open_source.mem_nhds hze, fun f hf hfK => ?_⟩
  set c := φ (G (z₀, 0)).2
  let L (z : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := fderiv ℝ (fun x => ((G x).1, φ (G x).2)) (z, 0)
  let l (t : ℝ × ℝ) : ℂ →L[ℝ] ℝ :=
    if ⟨t.1, t.2⟩ ∈ e.target then formAt (L (e.symm ⟨t.1, t.2⟩)) (f (e.symm ⟨t.1, t.2⟩)) else 0
  have hL {z : ℂ} (hz : z ∈ lonePart φ q N G c r) :
      Function.Injective (L z) ∧ ∀ a, (L z (a, 0)).1 = 0 → a = 0 :=
    ⟨(hG.chart_props hφ hz.1 hz.2.2.2.1).2, fun a => hG.eq_zero_of_fst_fderiv hq hφ hc hz⟩
  have hle {ζ : ℂ} (hζ : l (ζ.re, ζ.im) ≠ 0) : ζ ∈ e.target ∧ e.symm ζ ∈ tsupport f := by
    by_cases h1 : ζ ∈ e.target
    · refine ⟨h1, subset_tsupport f fun h0 => hζ ?_⟩
      refine (if_pos h1).trans ?_
      change formAt _ (f (e.symm ζ)) = 0
      simp [formAt, h0]
    · exact (hζ (if_neg h1)).elim
  have hκ {ζ : ℂ} (hζ : ζ ∈ e.target) : (G (e.symm ζ, 0)).1 = ζ :=
    (he _ (e.map_target hζ)).symm.trans (e.right_inv hζ)
  refine ⟨fun q => (l q).comp (pointVelocity Φ φ c r (q, CR.rep ξ q)), ?_, fun ζ hζ => ?_,
    hG.isSheetForm h hξ hφ hc (fun z hz => heO (hfK (subset_tsupport f hz)).1) (fun ζ hζ => ?_)
      fun z hz => ?_⟩
  · have hP : Continuous fun t : ℝ × ℝ => (⟨t.1, t.2⟩ : ℂ) := equivRealProdCLM.symm.continuous
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : (⟨t.1, t.2⟩ : ℂ) ∈ e.target
    · have h1 := heO (e.map_target ht)
      have h2 : ContinuousAt (fun t : ℝ × ℝ => e.symm ⟨t.1, t.2⟩) t :=
        (e.continuousAt_symm ht).comp (f := fun t : ℝ × ℝ => (⟨t.1, t.2⟩ : ℂ)) hP.continuousAt
      have h3 : ContinuousAt L (e.symm ⟨t.1, t.2⟩) := ContinuousAt.comp
        (g := fderiv ℝ fun x => ((G x).1, φ (G x).2)) (f := fun z : ℂ => (z, (0 : ℂ)))
        (((hG.chart_props hφ h1.1 h1.2.2.2.1).1.fderiv_right (m := 0) (by simp)).continuousAt)
        (by fun_prop)
      have h4 : ContinuousAt (fun t : ℝ × ℝ =>
          formAt (L (e.symm ⟨t.1, t.2⟩)) (f (e.symm ⟨t.1, t.2⟩))) t :=
        ContinuousAt.comp (g := fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ => formAt y.1 y.2)
          (f := fun t : ℝ × ℝ => (L (e.symm ⟨t.1, t.2⟩), f (e.symm ⟨t.1, t.2⟩)))
          (continuousAt_formAt (hL h1).1 (hL h1).2 _)
          ((ContinuousAt.comp (g := L) (f := fun t : ℝ × ℝ => e.symm ⟨t.1, t.2⟩) h3 h2).prodMk
            (ContinuousAt.comp (g := f) (f := fun t : ℝ × ℝ => e.symm ⟨t.1, t.2⟩)
              hf.continuousAt h2))
      have h5 : ContinuousAt l t := h4.congr (by
        filter_upwards [hP.continuousAt.eventually_mem (e.open_target.mem_nhds ht)] with t ht
          using (if_pos ht).symm)
      refine h5.clm_comp ?_
      have h6 := h1.2.1
      have h7 := h1.2.2.1
      rw [hκ ht] at h6 h7
      have h8 : t ∈ openStrip := ⟨h6, mem_univ _⟩
      have h9 := (contDiffOn_rep h hξ (StripDisc.contMDiffOn_stripForm hhol.1)).continuousOn
        |>.continuousAt (isOpen_openStrip.mem_nhds h8)
      have h10 : (t, CR.rep ξ t) ∈ V ∧ Φ (t, CR.rep ξ t) ∈ onePoint φ c r g :=
        ⟨h.rep_mem_source hξ (openStrip_subset_strip h8),
          hξ.2 _ (openStrip_subset_strip h8) ▸ h7⟩
      refine ContinuousAt.comp (g := pointVelocity Φ φ c r) (f := fun t => (t, CR.rep ξ t))
        (contDiffOn_pointVelocity h hφ hc |>.contDiffAt ?_).continuousAt (continuousAt_id.prodMk h9)
      exact inter_mem (h.isOpen_source.mem_nhds h10.1) ((h.contMDiffOn.contMDiffAt
        (h.isOpen_source.mem_nhds h10.1)).continuousAt.preimage_mem_nhds
          ((isOpen_onePoint hc).mem_nhds h10.2))
    · have h1 : IsClosed (e '' tsupport f) := (IsCompact.image_of_continuousOn
        (hK.of_isClosed_subset (isClosed_tsupport f) (hfK.trans inter_subset_right))
          (e.continuousOn.mono (hfK.trans inter_subset_left))).isClosed
      refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(h1.preimage hP).isOpen_compl.mem_nhds (x := t) (by
        rintro ⟨z, hz, hzt : e z = ⟨t.1, t.2⟩⟩
        exact ht (hzt ▸ e.map_source (hfK hz).1))] with t' ht'
      have h2 : l t' = 0 := by_contra fun h0 => ht' (by
        obtain ⟨h2, h3⟩ := hle (ζ := ⟨t'.1, t'.2⟩) h0
        exact ⟨_, h3, e.right_inv h2⟩)
      rw [h2, ContinuousLinearMap.zero_comp]
  · obtain ⟨h1, h2⟩ := hle (ζ := ζ) fun h0 => hζ (by simp [h0])
    exact ⟨_, (hfK h2).2, hκ h1⟩
  · obtain ⟨h1, h2⟩ := hle hζ
    exact ⟨_, (hfK h2).2, heO (e.map_target h1), hκ h1⟩
  · intro L' a b hab
    set ζ := (G (z, 0)).1 with hζ
    by_cases h1 : ζ ∈ e.target
    · have h2 : e.symm ζ = z := by
        have h3 := heO (e.map_target h1)
        refine hG.injOn h3.1 hz.1 (Prod.ext (hκ h1) (φ.injOn h3.2.2.2.1 hz.2.2.2.1 ?_))
        rw [hG.eq_coordinate h3, hG.eq_coordinate hz, hκ h1]
      have h3 : l (ζ.re, ζ.im) = formAt (L z) (f z) := (if_pos h1).trans (by
        change formAt (L (e.symm ζ)) (f (e.symm ζ)) = _
        rw [h2])
      rw [h3]
      exact stripArea_mul_formAt (hL hz).1 (hL hz).2 _ hab
    · have h2 : f z = 0 := by_contra fun h2 => h1 (by
        have h3 := (hfK (subset_tsupport f h2)).1
        rw [hζ, ← he z h3]
        exact e.map_source h3)
      rw [h2, inner_zero_left, show l (ζ.re, ζ.im) = 0 from if_neg h1, zero_apply, mul_zero]

/-- Functions on a sheet come from forms along the disc. -/
theorem IsSheetChart.exists_isSheetForm (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hG : IsSheetChart (fun ζ => stripForm u (ζ.re, ζ.im)) N G J)
    (hf : IsPlaneTest {z | (z, 0) ∈ N} f)
    (hfG : ∀ z ∈ tsupport f, (G (z, 0)).1 ∈ verticalStrip 0 1 ∧
      (points (stripForm u ((G (z, 0)).1.re, (G (z, 0)).1.im))).Nodup) :
    ∃ l, Continuous l ∧ (∀ ζ : ℂ, l (ζ.re, ζ.im) ≠ 0 → ∃ z ∈ tsupport f, (G (z, 0)).1 = ζ) ∧
      IsSheetForm Ψ u N G (tsupport f) f l := by
  refine induction_on_tsupport hf.contDiff.contMDiff hf.hasCompactSupport
    (p := fun f' => ∃ l, Continuous l ∧
      (∀ ζ : ℂ, l (ζ.re, ζ.im) ≠ 0 → ∃ z ∈ tsupport f, (G (z, 0)).1 = ζ) ∧
        IsSheetForm Ψ u N G (tsupport f) f' l)
    ⟨0, continuous_const, fun ζ hζ => (hζ rfl).elim, fun ζ hζ φ hφ c r hc hs => ?_⟩ ?_
    fun z hz => ?_
  · intro s b y
    refine ⟨fun _ => rfl, fun z hz hzs => ?_⟩
    intro L a ha
    simp [y]
  · rintro f₁ f₂ ⟨l₁, h1, h2, h3⟩ ⟨l₂, h4, h5, h6⟩
    refine ⟨l₁ + l₂, h1.add h4, fun ζ hζ => ?_, fun ζ hζ φ hφ c r hc hs => ?_⟩
    · by_cases h7 : l₁ (ζ.re, ζ.im) = 0
      · exact h5 ζ fun h8 => hζ (by rw [Pi.add_apply, h7, h8, add_zero])
      · exact h2 ζ h7
    · intro s b y
      obtain ⟨h7, h8⟩ := h3 ζ hζ φ hφ c r hc hs b
      obtain ⟨h9, h10⟩ := h6 ζ hζ φ hφ c r hc hs b
      have hy : y = l₁ (ζ.re, ζ.im) (pointMotion Ψ u φ c r (ζ.re, ζ.im) b) +
        l₂ (ζ.re, ζ.im) (pointMotion Ψ u φ c r (ζ.re, ζ.im) b) := rfl
      refine ⟨fun hK => by rw [hy, h7 hK, h9 hK, add_zero], fun z hz hzs => ?_⟩
      intro L a ha
      rw [hy, mul_add, h8 z hz hzs a ha, h10 z hz hzs a ha, Pi.add_apply, inner_add_left]
  · obtain ⟨hζ, hp⟩ := hfG z hz
    obtain ⟨U, hU, h1⟩ := hG.exists_isSheetForm_of_tsupport h hhol hξ hf.hasCompactSupport
      (hf.tsupport_subset hz) hζ hp
    exact ⟨U, hU, fun f' hf' => h1 f' hf'.continuous⟩

end SeibergWitten.HeegaardPlug
