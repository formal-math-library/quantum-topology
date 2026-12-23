import Canon.Other.Proofs.Lemmas.Analysis.CrossingGraph
import Canon.Other.Proofs.Lemmas.Manifold.Link.WindowPush
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.HalfBandMotion

/-!
# Moving the arc of a band sum in one half of its band

An arc that crosses one half of a band from an end of one side to an end of the other, and goes on
beyond them along the curves of the two sides, is carried onto any such arc of the plane of the
band, for example the tail, by an ambient isotopy that moves points only in that half of the band
and away from a closed set that meets the cube of the band in the two sides.

## Main results

* `Canon.IsBandChart.exists_sideGraph`
* `Canon.IsBandChart.exists_halfArcMotionTo`
* `Canon.IsBandChart.exists_halfArcMotion`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

open UnknotTube (point horiz)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A smooth function on an open set about an interval has the germs there of one smooth on the
line. -/
lemma exists_contDiff_eventuallyEq_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set ℝ} (hW : IsOpen W) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ W) {f : ℝ → F}
    (hf : ContDiffOn ℝ ∞ f W) :
    ∃ q, ContDiff ℝ ∞ q ∧ ∀ t ∈ Icc a b, q =ᶠ[𝓝 t] f := by
  obtain ⟨δ, hδ, hball⟩ := isCompact_Icc.exists_cthickening_subset_open hW hsub
  let κ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 + δ / 2, (b - a) / 2 + δ, by linarith, by linarith⟩
  have hsupp : tsupport κ ⊆ W := fun t ht => by
    rw [κ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    refine hball (Metric.mem_cthickening_of_dist_le t (max a (min b t)) δ _
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    simp only [κ] at ht
    rcases le_total t a with h | h
    · rw [min_eq_right (h.trans hab), max_eq_left h]; constructor <;> linarith
    rcases le_total t b with h' | h'
    · rw [min_eq_right h', max_eq_right h]; constructor <;> linarith
    · rw [min_eq_left h', max_eq_right hab]; constructor <;> linarith
  refine ⟨fun t => κ t • f t, contDiff_bump_smul κ.contDiff hW hf hsupp, fun t ht => ?_⟩
  filter_upwards [Ioo_mem_nhds (show a - δ / 2 < t by linarith [ht.1])
    (show t < b + δ / 2 by linarith [ht.2])] with s hs
  rw [κ.one_of_mem_closedBall (Metric.mem_closedBall.2 (by
    rw [Real.dist_eq, abs_le]
    constructor <;> simp only [κ] <;> linarith [hs.1, hs.2])), one_smul]

namespace IsBandChart

variable {φ : E → E} (hφ : IsBandChart φ)
include hφ

/-- The horizontal coordinates, one half turned over, are smooth on the image of the chart. -/
lemma contDiffAt_flipHalf_invFun (τ : ℝ) {p : E} (hp : p ∈ range φ) :
    ContDiffAt ℝ ∞ (fun p => flipHalf τ (horiz (invFun φ p))) p := by
  obtain ⟨q, rfl⟩ := hp
  exact ((contDiff_flipHalf τ).comp UnknotTube.contDiff_horiz).contDiffAt.comp _
    (hφ.contDiffAt_invFun q)

/-- Near an end of its side a curve is a graph over the height, constant up to the end. -/
theorem exists_sideGraph {γ : ℝ → E} (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) {a : ℝ} (hpre : φ ⁻¹' range γ ∩ bandCube = bandSide a)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ g y) ∧ (∀ y ≤ 2, g y = a) ∧
      ∀ᶠ p in 𝓝 (bandPlane φ (flipHalf τ ⟨a, 2⟩)), p ∈ range γ →
        (flipHalf τ (horiz (invFun φ p))).re = g (flipHalf τ (horiz (invFun φ p))).im := by
  set ζ : E → ℂ := fun p => flipHalf τ (horiz (invFun φ p))
  set P := bandPlane φ (flipHalf τ ⟨a, 2⟩) with hP
  have hinv : ∀ q, invFun φ (φ q) = q := leftInverse_invFun hφ.injective
  have hζP : ζ P = ⟨a, 2⟩ := by
    simp [ζ, hP, bandPlane, hinv, flipHalf_flipHalf hτ]
  have hPside : point (flipHalf τ ⟨a, 2⟩) 0 ∈ bandSide a := by
    rcases hτ with rfl | rfl <;> simp [flipHalf, point, bandSide]
  obtain ⟨⟨t₀, ht₀⟩, hcube⟩ : φ (point (flipHalf τ ⟨a, 2⟩) 0) ∈ range γ ∧
      point (flipHalf τ ⟨a, 2⟩) 0 ∈ bandCube := by
    have h := hPside
    rw [← hpre] at h
    exact h
  change γ t₀ = P at ht₀
  obtain ⟨m, hm, hmd, -, -, -⟩ := hφ.eventually_side hγ (hd.of_le (by simp)) hne hpre
    (t₀ := t₀) ⟨_, ⟨hcube, hPside.2.2⟩, ht₀.symm⟩
  set O := γ ⁻¹' range φ
  have hO : IsOpen O := hφ.isOpen_range.preimage hd.continuous
  have hsm : ContDiffOn ℝ ∞ (fun t => ((ζ (γ t)).re, (ζ (γ t)).im - 2)) O := fun t ht =>
    ((((Complex.reCLM.contDiff.prodMk (Complex.imCLM.contDiff.sub contDiff_const)).contDiffAt).comp
      t ((hφ.contDiffAt_flipHalf_invFun τ ht).comp t hd.contDiffAt))).contDiffWithinAt
  obtain ⟨h, hh, hhe⟩ := exists_contDiff_eventuallyEq_Icc hO le_rfl
    (a := t₀) (b := t₀) (by simpa using (show t₀ ∈ O from ⟨_, ht₀.symm⟩)) hsm
  have hhe₀ := hhe t₀ (by simp)
  have h0 : h t₀ = (a, 0) := by simp [hhe₀.eq_of_nhds, ht₀, hζP]
  have hder : HasDerivAt (fun t => (h t).2) (τ * m) t₀ := by
    refine (((hmd.const_mul τ).sub_const 2)).congr_of_eventuallyEq ?_
    filter_upwards [hhe₀] with t ht
    simp [ht, ζ, horiz, flipHalf]
  have hhd : (deriv h t₀).2 ≠ 0 := by
    rw [show (deriv h t₀).2 = τ * m by
      simpa using
        (hh.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt.snd.hasDerivAt.unique hder]
    exact mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num) hm
  obtain ⟨g₀, W, hW, hW0, hg₀, -, hgr, hlift⟩ := exists_graph_of_transverse hh
    (t₀ := t₀) (by rw [h0]) hhd
  -- the inverse of the curve near `P`
  obtain ⟨L, hL, hLγ⟩ := hγ.exists_inverse (t₀ - 1 / 2)
  have hI : t₀ ∈ Ioo (t₀ - 1 / 2) (t₀ - 1 / 2 + 1) := ⟨by linarith, by linarith⟩
  have hnear : ∀ U ∈ 𝓝 t₀, ∀ᶠ p in 𝓝 P, p ∈ range γ → ∃ t ∈ U, γ t = p := by
    intro U hU
    have hne' : P ≠ γ (t₀ - 1 / 2) := fun e => by
      obtain ⟨k, hk⟩ := hγ.eq_imp _ _ (ht₀.trans e)
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith
      · simp [hk0] at hk
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        linarith
    have hPm : P ∈ range γ \ {γ (t₀ - 1 / 2)} := ⟨⟨t₀, ht₀⟩, hne'⟩
    have hLP : L P = t₀ := by rw [← ht₀]; exact hLγ t₀ hI
    have hmem : ∀ᶠ p in 𝓝[range γ \ {γ (t₀ - 1 / 2)}] P, L p ∈ U :=
      (hL P hPm).eventually_mem (hLP.symm ▸ hU)
    filter_upwards [eventually_nhdsWithin_iff.1 hmem,
      isOpen_compl_singleton.mem_nhds hne'] with p hp hp' hpr
    obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico (t₀ - 1 / 2) hpr
    rcases ht.1.eq_or_lt with e | e
    · exact absurd (by rw [e]; rfl) hp'
    · exact ⟨_, hp ⟨⟨t, rfl⟩, hp'⟩, by rw [hLγ t ⟨e, ht.2⟩]⟩
  classical
  have hflat : ∀ᶠ y in 𝓝 (0 : ℝ), y ≤ 0 → g₀ y = a := by
    have hc : Tendsto (fun y : ℝ => bandPlane φ (flipHalf τ ⟨a, y + 2⟩)) (𝓝 0) (𝓝 P) := by
      have hcont : Continuous fun y : ℝ => bandPlane φ (flipHalf τ ⟨a, y + 2⟩) :=
        hφ.contDiff_bandPlane.continuous.comp ((contDiff_flipHalf τ).continuous.comp
          ((UnknotTube.contDiff_mk contDiff_const (contDiff_id.add contDiff_const)).continuous))
      simpa [hP] using hcont.tendsto (0 : ℝ)
    filter_upwards [hc.eventually (hnear _ (hhe₀.and hgr)),
      lt_mem_nhds (show (-4 : ℝ) < 0 by norm_num)] with y hy hy4 hy0
    have hin : bandPlane φ (flipHalf τ ⟨a, y + 2⟩) ∈ range γ := by
      have hs : point (flipHalf τ ⟨a, y + 2⟩) 0 ∈ bandSide a := by
        rcases hτ with rfl | rfl <;> simp [flipHalf, point, bandSide] <;> rw [abs_le] <;>
          constructor <;> linarith
      rw [← hpre] at hs
      exact hs.1
    obtain ⟨t, ⟨ht, htg⟩, e⟩ := hy hin
    have hζ : h t = (a, y) := by
      rw [ht, e]
      simp [ζ, bandPlane, hinv, flipHalf_flipHalf hτ]
    rw [hζ] at htg
    exact htg.symm
  have hc2 : Tendsto (fun y : ℝ => y - 2) (𝓝 2) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto (2 : ℝ) (f := fun y : ℝ => y - 2)
  have he : (fun y => if y ≤ 2 then a else g₀ (y - 2)) =ᶠ[𝓝 2] fun y => g₀ (y - 2) := by
    filter_upwards [hc2.eventually hflat] with y hy
    by_cases h2 : y ≤ 2
    · rw [if_pos h2, hy (by linarith)]
    · rw [if_neg h2]
  refine ⟨fun y => if y ≤ 2 then a else g₀ (y - 2), ?_, fun y hy => if_pos hy, ?_⟩
  · filter_upwards [he.eventuallyEq_nhds, hc2.eventually (hW.mem_nhds hW0)] with y hy hy'
    exact ((hg₀.contDiffAt (hW.mem_nhds hy')).comp y
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq hy
  · -- near the end the curve is its local parametrisation
    have hcζ : ContinuousAt (fun p => (ζ p).im) P := Complex.continuous_im.continuousAt.comp
      (hφ.contDiffAt_flipHalf_invFun τ (mem_range_self _)).continuousAt
    have hgP : ∀ᶠ p in 𝓝 P, (if (ζ p).im ≤ 2 then a else g₀ ((ζ p).im - 2)) =
        g₀ ((ζ p).im - 2) :=
      hcζ.eventually (p := fun y => (if y ≤ 2 then a else g₀ (y - 2)) = g₀ (y - 2))
        (by show ∀ᶠ y in 𝓝 (ζ P).im, _; rw [hζP]; exact he)
    filter_upwards [hgP, hnear _ (hhe₀.and hgr)] with p hp hp' hpr
    obtain ⟨t, ⟨ht, htg⟩, rfl⟩ := hp' hpr
    rw [hp]
    simpa [ht] using htg

/-- An ambient isotopy supported near one half of the band carries the arc there onto any arc `v`
of the open half with the same ends that follows the sides near them. It fixes the closed set `R`
outside the cube and the other half of the cube. -/
theorem exists_halfArcMotionTo {γ γ₁ γ₂ : ℝ → E} (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hγ₁ : IsSimpleLoop γ₁) (hd₁ : ContDiff ℝ ∞ γ₁)
    (hne₁ : ∀ t, deriv γ₁ t ≠ 0) (h₁ : φ ⁻¹' range γ₁ ∩ bandCube = bandSide (-1))
    (hγ₂ : IsSimpleLoop γ₂) (hd₂ : ContDiff ℝ ∞ γ₂) (hne₂ : ∀ t, deriv γ₂ t ≠ 0)
    (h₂ : φ ⁻¹' range γ₂ ∩ bandCube = bandSide 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {p q : ℝ}
    (hpq : p ≠ q) (hlen : |q - p| < 1) (hp : γ p = bandPlane φ (flipHalf τ ⟨-1, 2⟩))
    (hq : γ q = bandPlane φ (flipHalf τ ⟨1, 2⟩))
    (harc : ∀ t ∈ uIcc p q, ∃ z : ℂ, γ t = bandPlane φ z ∧ |z.re| ≤ 2 ∧ |z.im| ≤ 2 ∧ 0 < τ * z.im)
    (hbefore : ∀ᶠ s in 𝓝[<] (0 : ℝ), γ (p + s * (q - p)) ∈ range γ₁)
    (hafter : ∀ᶠ s in 𝓝[>] (1 : ℝ), γ (p + s * (q - p)) ∈ range γ₂)
    {R : Set E} (hR : IsClosed R) (hRc : φ ⁻¹' R ∩ bandCube ⊆ {w | |w 0| = 1})
    {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (hvd : ∀ s ∈ Icc (0 : ℝ) 1, deriv v s ≠ 0)
    (hvi : InjOn v (Icc 0 1)) (hv0 : v 0 = -1 + 2 * Complex.I) (hv1 : v 1 = 1 + 2 * Complex.I)
    (hvmem : ∀ s ∈ Ioo (0 : ℝ) 1, |(v s).re| ≤ 2 ∧ 0 < (v s).im ∧ (v s).im < 2)
    (hvt0 : (deriv v 0).im ≠ 0) (hvt1 : (deriv v 1).im ≠ 0)
    (hvs0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (v s).re = -1) (hvs1 : ∀ᶠ s in 𝓝[≤] (1 : ℝ), (v s).re = 1) :
    ∃ (θ : AmbientIsotopy) (T : ℂ → ℂ), (∀ z, θ.toFun 1 (bandPlane φ z) = bandPlane φ (T z)) ∧
      (∀ z w, IsRaised φ z w → IsRaised φ (T z) (fderiv ℝ (θ.toFun 1) (bandPlane φ z) w)) ∧
      T '' {z | bandPlane φ z ∈ γ '' uIcc p q} = flipHalf τ '' (v '' Icc 0 1) ∧
      ∀ x, x ∈ R \ φ '' bandCube ∨ x ∈ φ '' {w | w ∈ bandCube ∧ τ * w 1 ≤ 0} →
        θ.toFun 1 x = x ∧ fderiv ℝ (θ.toFun 1) x = ContinuousLinearMap.id ℝ E := by
  set M := flipHalf τ
  have hMM : ∀ z, M (M z) = z := flipHalf_flipHalf hτ
  set ML : ℂ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    (Complex.reCLM.prod (τ • Complex.imCLM))
  have hML : ∀ z, ML z = M z := fun z => by
    apply Complex.ext <;> simp [ML, M, flipHalf]
  have hMd : ∀ {f : ℝ → ℂ} {v : ℂ} {S : Set ℝ} {t : ℝ}, HasDerivWithinAt f v S t →
      HasDerivWithinAt (fun x => M (f x)) (M v) S t := fun {f v S t} h => by
    simpa [Function.comp_def, hML] using ML.hasFDerivAt.comp_hasDerivWithinAt t h
  -- the arc of the band sum in the coordinates of the half
  set ζ : E → ℂ := fun x => M (horiz (invFun φ x))
  have hζP : ∀ z, ζ (bandPlane φ z) = M z := fun z => by
    simp [ζ, bandPlane, leftInverse_invFun hφ.injective _]
  set ℓ : ℝ → ℝ := fun s => p + s * (q - p)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hℓd : ∀ s, HasDerivAt ℓ (q - p) s := fun s =>
    (((hasDerivAt_id' s).mul_const (q - p)).const_add p).congr_deriv (one_mul _)
  have hℓI : ℓ '' Icc 0 1 = uIcc p q := by
    rw [← segment_eq_uIcc, segment_eq_image']
    simp [ℓ]
  have hℓm : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ uIcc p q := fun s hs => hℓI ▸ mem_image_of_mem ℓ hs
  have hO : IsOpen ((fun s => γ (ℓ s)) ⁻¹' range φ) :=
    hφ.isOpen_range.preimage (hd.continuous.comp hℓ.continuous)
  have hIO : Icc (0 : ℝ) 1 ⊆ (fun s => γ (ℓ s)) ⁻¹' range φ := fun s hs => by
    obtain ⟨z, e, -⟩ := harc _ (hℓm s hs)
    exact ⟨point z 0, e.symm⟩
  obtain ⟨u, hu, hue⟩ := exists_contDiff_eventuallyEq_Icc hO zero_le_one hIO
    (f := fun s => ζ (γ (ℓ s))) fun s hs => ContDiffAt.contDiffWithinAt
      (ContDiffAt.comp (g := ζ) (f := fun s => γ (ℓ s)) s
        (hφ.contDiffAt_flipHalf_invFun τ hs) (hd.comp hℓ).contDiffAt)
  have hu_eq : ∀ s ∈ Icc (0 : ℝ) 1, u s = ζ (γ (ℓ s)) := fun s hs => (hue s hs).eq_of_nhds
  have humem : ∀ s ∈ Icc (0 : ℝ) 1,
      (|(u s).re| ≤ 2 ∧ 0 < (u s).im ∧ (u s).im ≤ 2) ∧ γ (ℓ s) = bandPlane φ (M (u s)) := by
    intro s hs
    obtain ⟨z, e, h1, h2, h3⟩ := harc _ (hℓm s hs)
    rw [hu_eq s hs, e, hζP]
    refine ⟨⟨h1, h3, ?_⟩, by rw [hMM]⟩
    show τ * z.im ≤ 2
    obtain ⟨h2', h2''⟩ := abs_le.1 h2
    rcases hτ with rfl | rfl <;> linarith
  have hu0 : u 0 = -1 + 2 * Complex.I := by
    rw [hu_eq 0 (by simp), show ℓ 0 = p by simp [ℓ], hp, hζP, hMM]
    apply Complex.ext <;> simp
  have hu1 : u 1 = 1 + 2 * Complex.I := by
    rw [hu_eq 1 (by simp), show ℓ 1 = q by simp [ℓ], hq, hζP, hMM]
    apply Complex.ext <;> simp
  have hud : ∀ s ∈ Icc (0 : ℝ) 1, deriv u s ≠ 0 := by
    intro s hs e
    have h1 : HasDerivWithinAt (fun s => γ (ℓ s)) ((q - p) • deriv γ (ℓ s)) (Icc 0 1) s :=
      ((hd.differentiable (by simp) _).hasDerivAt.scomp s (hℓd s)).hasDerivWithinAt
    have h2 := hMd (hu.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (S := Icc 0 1)
    rw [e, show M 0 = 0 by simp [M, flipHalf]; rfl] at h2
    have h3 : HasDerivWithinAt (fun s => bandPlane φ (M (u s))) 0 (Icc 0 1) s := by
      have h := (hφ.contDiff_bandPlane.differentiable (by simp) (M (u s))).hasFDerivAt
        |>.comp_hasDerivWithinAt s h2
      rwa [map_zero] at h
    have h4 := (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h1
      (h3.congr_of_mem (fun s hs => (humem s hs).2) hs)
    exact smul_ne_zero (sub_ne_zero.2 hpq.symm) (hne _) h4
  have hui : InjOn u (Icc 0 1) := fun s hs t ht e => by
    obtain ⟨k, hk⟩ := hγ.eq_imp (ℓ s) (ℓ t) (by rw [(humem s hs).2, (humem t ht).2, e])
    have hts : |t - s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
    have hk1 : |(k : ℝ)| < 1 := by
      rw [show (k : ℝ) = (t - s) * (q - p) by simp only [ℓ] at hk; linarith, abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hts) hlen
    have hk0 : k = 0 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hk1
      have : -1 < k := by exact_mod_cast h1
      have : k < 1 := by exact_mod_cast h2
      omega
    simp only [hk0, Int.cast_zero, add_zero, ℓ, add_right_inj] at hk
    exact (mul_right_cancel₀ (sub_ne_zero.2 hpq.symm) hk).symm
  -- beyond the ends it follows the two sides
  obtain ⟨g0, hg0, hg0', hg0e⟩ := hφ.exists_sideGraph hγ₁ hd₁ hne₁ h₁ hτ
  obtain ⟨g1, hg1, hg1', hg1e⟩ := hφ.exists_sideGraph hγ₂ hd₂ hne₂ h₂ hτ
  have hend : ∀ {t₀ a : ℝ} {S : Set ℝ} {g : ℝ → ℝ} {γ' : ℝ → E}, t₀ ∈ Icc (0 : ℝ) 1 →
      γ (ℓ t₀) = bandPlane φ (M ⟨a, 2⟩) →
      (∀ᶠ x in 𝓝 (bandPlane φ (M ⟨a, 2⟩)), x ∈ range γ' → (ζ x).re = g (ζ x).im) →
      (∀ᶠ s in 𝓝[S] t₀, γ (ℓ s) ∈ range γ') → (∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ g y) →
      g 2 = a → UniqueDiffWithinAt ℝ (insert t₀ S) t₀ →
      (deriv u t₀).im ≠ 0 ∧ ∀ᶠ s in 𝓝[S] t₀, u s = g (u s).im + (u s).im * Complex.I := by
    intro t₀ a S g γ' ht e hge hS hg hga hU
    have hc : Tendsto (fun s => γ (ℓ s)) (𝓝[S] t₀) (𝓝 (bandPlane φ (M ⟨a, 2⟩))) := by
      rw [← e]
      exact ((hd.comp hℓ).continuous.tendsto t₀).mono_left nhdsWithin_le_nhds
    have heq : ∀ᶠ s in 𝓝[S] t₀, (u s).re = g (u s).im := by
      filter_upwards [hc.eventually hge, hS, (hue t₀ ht).filter_mono nhdsWithin_le_nhds]
        with s h1 h2 h3
      rw [h3]
      exact h1 h2
    refine ⟨fun h0 => hud t₀ ht (Complex.ext ?_ (by simpa using h0)), heq.mono fun s hs => ?_⟩
    · have hu' := (hu.differentiable (by simp) t₀).hasDerivAt
      have him : HasDerivAt (fun s => (u s).im) 0 t₀ := h0 ▸
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hu'
      have hre : HasDerivAt (fun s => (u s).re) (deriv u t₀).re t₀ :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hu'
      have hut : u t₀ = ⟨a, 2⟩ := by rw [hu_eq t₀ ht, e, hζP, hMM]
      have hgd : HasDerivAt g (deriv g 2) (u t₀).im := by
        rw [hut]
        exact (hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      have hgu : HasDerivWithinAt (fun s => (u s).re) 0 (insert t₀ S) t₀ := by
        suffices HasDerivWithinAt (fun s => (u s).re) 0 S t₀ from
          this.hasFDerivWithinAt.insert.hasDerivWithinAt.congr_deriv (by simp)
        have h := (hgd.comp t₀ him).hasDerivWithinAt (s := S)
        rw [mul_zero] at h
        refine h.congr_of_eventuallyEq heq ?_
        simp [hut, hga]
      simpa using hU.eq_deriv _ hre.hasDerivWithinAt hgu
    · apply Complex.ext <;> simp [hs]
  obtain ⟨hut0, hug0⟩ := hend (t₀ := 0) (a := -1) (S := Iio 0) (by simp)
    (by rw [show ℓ 0 = p by simp [ℓ]]; exact hp) hg0e hbefore hg0 (hg0' 2 le_rfl)
    (by rw [Iio_insert]; exact uniqueDiffOn_Iic 0 0 self_mem_Iic)
  obtain ⟨hut1, hug1⟩ := hend (t₀ := 1) (a := 1) (S := Ioi 1) (by simp)
    (by rw [show ℓ 1 = q by simp [ℓ]]; exact hq) hg1e hafter hg1 (hg1' 2 le_rfl)
    (by rw [Ioi_insert]; exact uniqueDiffOn_Ici 1 1 self_mem_Ici)
  -- the motion of the plane, turned over
  set F : Set ℂ := (fun z => bandPlane φ (M z)) ⁻¹' R
  have hF : IsClosed F :=
    hR.preimage (hφ.contDiff_bandPlane.continuous.comp (contDiff_flipHalf τ).continuous)
  have hFc : ∀ z ∈ F, |z.re| ≤ 2 → |z.im| ≤ 2 → |z.re| = 1 := fun z hz h1 h2 => by
    have hc : point (M z) 0 ∈ bandCube := (((point_mem_bandSquare (z := M z)).2) ⟨h1, by
      rcases hτ with rfl | rfl <;> simpa [M, flipHalf] using h2⟩).1
    simpa [M, flipHalf, point] using hRc ⟨hz, hc⟩
  obtain ⟨T₀, K, C', hK, hT₀, hKim, hC', hdis, hKsub, himg⟩ :=
    PlaneCurves.exists_motion_halfBandArc hu hv hud
      hvd
      hui hvi hu0 hu1 hv0 hv1 (fun s hs => (humem s hs).1) hvmem hut0 hut1 hvt0 hvt1 hvs0 hvs1
      hg0 hg1 hg0' hg1' hug0 hug1 hF
      (fun z hz him hre => (abs_eq zero_le_one).1
        (hFc z hz hre (by rw [him]; norm_num)) |>.symm)
      fun z hz h0 h2 e => by
        linarith [hFc z hz e.le (abs_le.2 ⟨by linarith, h2⟩)]
  obtain ⟨T, hT, hTc⟩ := PlaneCurves.exists_motion_conj isOpen_univ isOpen_univ (e := M) (e' := M)
    (contDiff_flipHalf τ).contDiffOn (contDiff_flipHalf τ).contDiffOn (mapsTo_univ _ _)
    (mapsTo_univ _ _) (fun x _ => hMM x) (fun x _ => hMM x) T₀ hK (subset_univ _) hT₀
  -- how thin the slab must be
  obtain ⟨δ, hδ, hslab⟩ := Metric.eventually_nhds_iff.1
    (hC'.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r z => φ (point (M z) r) ∉ R) fun z hz =>
        (show Continuous fun q : ℝ × ℂ => φ (point (M q.2) q.1) from
          hφ.smooth.continuous.comp (UnknotTube.contDiff_point.continuous.comp
            (((contDiff_flipHalf τ).continuous.comp continuous_snd).prodMk
              continuous_fst))).continuousAt.eventually
                (hR.isOpen_compl.mem_nhds
                  (show φ (point (M z) 0) ∈ Rᶜ from disjoint_left.1 hdis hz)))
  set h := min 1 (δ / 2)
  obtain ⟨θ, hθ, hθr, hθfix⟩ := hφ.exists_bandMotion T (hK.image (contDiff_flipHalf τ).continuous)
    hT (show 0 < h from lt_min one_pos (half_pos hδ))
  refine ⟨θ, T.toFun 1, hθ, hθr, ?_, fun x hx => hθfix x ?_⟩
  · have hset : {z | bandPlane φ z ∈ γ '' uIcc p q} = M '' (u '' Icc 0 1) := by
      ext z
      rw [← hℓI, image_image, image_image]
      constructor
      · rintro ⟨s, hs, e⟩
        exact ⟨s, hs, hφ.injective_bandPlane ((humem s hs).2.symm.trans e)⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, (humem s hs).2⟩
    rw [hset, ← himg, image_image (T.toFun 1) M,
      image_image M (T₀.toFun 1)]
    exact image_congr fun z _ => hTc 1 z (mem_univ z)
  rintro ⟨w, ⟨⟨k, hk, hkw⟩, hw2⟩, rfl⟩
  have hkim : 0 < τ * w 1 := by
    have e : w 1 = τ * k.im := (congrArg Complex.im hkw).symm
    rw [e]
    rcases hτ with rfl | rfl <;> simpa using hKim k hk
  rcases hx with ⟨hxR, hxc⟩ | ⟨w', ⟨-, hw'⟩, e⟩
  · rcases hKsub hk with ⟨h1, h2, h3⟩ | h
    · refine hxc ⟨w, ?_, rfl⟩
      have e0 : w 0 = k.re := (congrArg Complex.re hkw).symm
      have e1 : w 1 = τ * k.im := (congrArg Complex.im hkw).symm
      intro i
      fin_cases i
      · simpa [e0] using h1
      · rcases hτ with rfl | rfl <;> simp [e1, abs_le] <;> constructor <;> linarith
      · exact hw2.trans ((min_le_left _ _).trans one_le_two)
    · refine hslab (y := w 2) ?_ k h ?_
      · rw [dist_zero_right, Real.norm_eq_abs]
        exact lt_of_le_of_lt hw2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      · rwa [show M k = horiz w from hkw, UnknotTube.point_horiz]
  · rw [hφ.injective e] at hw'
    linarith

/-- An ambient isotopy supported near one half of the band carries the arc there onto the tail. It
fixes the closed set `R` outside the cube and the other half of the cube. -/
theorem exists_halfArcMotion {γ γ₁ γ₂ : ℝ → E} (hγ : IsSimpleLoop γ) (hd : ContDiff ℝ ∞ γ)
    (hne : ∀ t, deriv γ t ≠ 0) (hγ₁ : IsSimpleLoop γ₁) (hd₁ : ContDiff ℝ ∞ γ₁)
    (hne₁ : ∀ t, deriv γ₁ t ≠ 0) (h₁ : φ ⁻¹' range γ₁ ∩ bandCube = bandSide (-1))
    (hγ₂ : IsSimpleLoop γ₂) (hd₂ : ContDiff ℝ ∞ γ₂) (hne₂ : ∀ t, deriv γ₂ t ≠ 0)
    (h₂ : φ ⁻¹' range γ₂ ∩ bandCube = bandSide 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {p q : ℝ}
    (hpq : p ≠ q) (hlen : |q - p| < 1) (hp : γ p = bandPlane φ (flipHalf τ ⟨-1, 2⟩))
    (hq : γ q = bandPlane φ (flipHalf τ ⟨1, 2⟩))
    (harc : ∀ t ∈ uIcc p q, ∃ z : ℂ, γ t = bandPlane φ z ∧ |z.re| ≤ 2 ∧ |z.im| ≤ 2 ∧ 0 < τ * z.im)
    (hbefore : ∀ᶠ s in 𝓝[<] (0 : ℝ), γ (p + s * (q - p)) ∈ range γ₁)
    (hafter : ∀ᶠ s in 𝓝[>] (1 : ℝ), γ (p + s * (q - p)) ∈ range γ₂)
    {R : Set E} (hR : IsClosed R) (hRc : φ ⁻¹' R ∩ bandCube ⊆ {w | |w 0| = 1}) {d : ℝ}
    (hd0 : 0 < d) (hd0' : d ≤ 1 / 4) :
    ∃ (θ : AmbientIsotopy) (T : ℂ → ℂ), (∀ z, θ.toFun 1 (bandPlane φ z) = bandPlane φ (T z)) ∧
      (∀ z w, IsRaised φ z w → IsRaised φ (T z) (fderiv ℝ (θ.toFun 1) (bandPlane φ z) w)) ∧
      T '' {z | bandPlane φ z ∈ γ '' uIcc p q} =
        flipHalf τ '' (tailArc d '' Icc tailFoot (13 / 2)) ∧
      ∀ x, x ∈ R \ φ '' bandCube ∨ x ∈ φ '' {w | w ∈ bandCube ∧ τ * w 1 ≤ 0} →
        θ.toFun 1 x = x ∧ fderiv ℝ (θ.toFun 1) x = ContinuousLinearMap.id ℝ E := by
  -- the tail
  set m : ℝ → ℝ := fun s => 13 / 2 + s * (tailFoot - 13 / 2)
  have hfoot : tailFoot < 13 / 2 := by nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos]
  have hmd : ∀ s, HasDerivAt m (tailFoot - 13 / 2) s := fun s =>
    (((hasDerivAt_id' s).mul_const (tailFoot - 13 / 2)).const_add (13 / 2)).congr_deriv (one_mul _)
  have hmI : m '' Icc 0 1 = Icc tailFoot (13 / 2) := by
    rw [← uIcc_of_ge hfoot.le, ← segment_eq_uIcc, segment_eq_image']
    simp [m]
  set v : ℝ → ℂ := fun s => tailArc d (m s)
  have hv : ContDiff ℝ ∞ v := (contDiff_tailArc d).comp
    (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hvd : ∀ s, deriv v s = (tailFoot - 13 / 2) • deriv (tailArc d) (m s) := fun s =>
    (((contDiff_tailArc d).differentiable (by simp) _).hasDerivAt.scomp s (hmd s)).deriv
  have hm0 : m 0 = 13 / 2 := by simp [m]
  have hm1 : m 1 = tailFoot := by simp [m]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, m s ∈ Icc tailFoot (13 / 2) := fun s hs =>
    hmI ▸ mem_image_of_mem m hs
  have hvmem : ∀ s ∈ Ioo (0 : ℝ) 1, |(v s).re| ≤ 2 ∧ 0 < (v s).im ∧ (v s).im < 2 := fun s hs => by
    have hms : m s ∈ Ioo tailFoot (13 / 2) := by
      constructor <;> simp only [m] <;> nlinarith [hs.1, hs.2]
    obtain ⟨h1, h2⟩ := tailArc_re_mem hd0 hd0' (m s)
    exact ⟨abs_le.2 ⟨by linarith, h2⟩, tailArc_im_mem hms⟩
  have hvi : InjOn v (Icc 0 1) := fun s hs t ht e => by
    have := injOn_tailArc hd0 hd0' (tailFoot_pos.le.trans (hmem s hs).1)
      (tailFoot_pos.le.trans (hmem t ht).1) e
    simp only [m, add_right_inj] at this
    exact mul_right_cancel₀ (by linarith : tailFoot - 13 / 2 ≠ 0) this
  have htop : tailArc d =ᶠ[𝓝 (13 / 2)] fun y => ⟨-1, (5 + 2 * y) / 9⟩ := by
    filter_upwards [lt_mem_nhds (show (7 / 2 : ℝ) < 13 / 2 by norm_num)] with y hy
    rw [tailArc_eq_fingerArc d (by linarith), fingerArc_of_ge d hy.le]
  have hvt0 : (deriv v 0).im ≠ 0 := by
    have h : HasDerivAt (fun y => (tailArc d y).im) (2 / 9) (13 / 2 : ℝ) := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (htop.fun_comp Complex.im)
      show HasDerivAt (fun y : ℝ => (5 + 2 * y) / 9) (2 / 9) (13 / 2)
      simpa using (((hasDerivAt_id' (13 / 2 : ℝ)).const_mul (2 : ℝ)).const_add 5).div_const 9
    have h' : HasDerivAt (fun y => (tailArc d y).im) (deriv (tailArc d) (13 / 2)).im (13 / 2) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt _
        ((contDiff_tailArc d).differentiable (by simp) _).hasDerivAt
    rw [hvd, hm0, Complex.smul_im, ← h.unique h']
    exact smul_ne_zero (by linarith) (by norm_num)
  have hvt1 : (deriv v 1).im ≠ 0 := by
    rw [hvd, hm1, Complex.smul_im]
    exact smul_ne_zero (by linarith) deriv_tailArc_im_tailFoot.ne
  have hvs0 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), (v s).re = -1 := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(hmd 0).continuousAt.eventually (hm0.symm ▸ htop)] with s hs
    simp only [v, hs]
  have hvs1 : ∀ᶠ s in 𝓝[≤] (1 : ℝ), (v s).re = 1 :=
    ((hmd 1).continuousAt.eventually (hm1.symm ▸ tailArc_eventually_re)).filter_mono
      nhdsWithin_le_nhds
  have hv0 : v 0 = -1 + 2 * Complex.I := by
    simp only [v, hm0, tailArc_top]; apply Complex.ext <;> simp
  have hv1 : v 1 = 1 + 2 * Complex.I := by
    simp only [v, hm1, tailArc_tailFoot]; apply Complex.ext <;> simp
  obtain ⟨θ, T, hθ, hθr, himg, hfix⟩ := hφ.exists_halfArcMotionTo hγ hd hne hγ₁ hd₁ hne₁ h₁ hγ₂
    hd₂ hne₂ h₂ hτ hpq hlen hp hq harc hbefore hafter hR hRc hv (fun s hs => by
      rw [hvd]
      exact smul_ne_zero (by linarith)
        (deriv_tailArc_ne_zero hd0 (tailFoot_pos.le.trans (hmem s hs).1)))
    hvi hv0 hv1 hvmem hvt0 hvt1 hvs0 hvs1
  exact ⟨θ, T, hθ, hθr, himg.trans (by rw [← hmI, image_image (tailArc d) m]), hfix⟩

end IsBandChart

end Canon
