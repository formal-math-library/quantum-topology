/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RibbonBox
import Canon.Lemmas.Skein.Wall.OrientedWallDisc
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.WallBoxes

/-!
# Moving a ribbon of a tangle through a wall chart

The wall form of the ribbon engine (`Canon/Lemmas/Skein/Wall/RibbonBox.lean`).  Let a stated
tangle `T`, transverse to the wall over a curve `c`, be, in the image of an open set `Ω` of the
box of a wall chart, the ribbon at the time `0` of a ribbon move (`Skein.IsRibbonMove`).  If the
wall parameters of the base curve do not depend on the time, are crossed transversally, and
carry heights which stay apart from each other and from the other points of `T` over the
component of the wall through the chart, then the tangle with the moving part of the ribbon
replaced by that at the time `1` is wall isotopic to `T`.

The isotopy is the image of a parametrisation of `T`, transverse to the wall, under the maps
of an ambient push (`Skein.IsRibbonPush`): a vertical transversal of the old parametrisation
over the wall either misses the moving part of the ribbon, and is fixed with a neighbourhood,
or lies in one fibre of the ribbon, and is carried to a fibre of the new ribbon.

## Main results

* `Skein.IsOrientedWallDisc.isTransverseAtB_of_eventuallyEq`: transversality to the wall, read
  in a wall chart.
* `Skein.IsRibbonMove.transversal_subset`: the transversals of the ribbon.
* `Skein.IsRibbonPush.isVerticalCrossing_comp`: crossings of the wall after an ambient push.
* `Skein.StatedTangle.exists_isWallIsotopic_of_isRibbonMove`: the wall form of the engine.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {c : Set S} {ψ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ}

/-- **Transversality read in a wall chart.**  A curve of the surface which near the time `t` is
the image under a wall chart of a curve `ζ` of the plane, continuous at `t`, whose coordinate
`x₀` has a nonzero derivative at `t`, crosses the wall transversally at `t`. -/
theorem IsOrientedWallDisc.isTransverseAtB_of_eventuallyEq (hψ : IsOrientedWallDisc o c ψ)
    {ζ : ℝ → EuclideanSpace ℝ (Fin 2)} {η : ℝ → S} {t d : ℝ} (heq : η =ᶠ[𝓝 t] ψ ∘ ζ)
    (hζ : ContinuousAt ζ t) (hd : d ≠ 0) (hder : HasDerivAt (fun s => ζ s 0) d t) :
    IsTransverseAtB I c η t := by
  obtain ⟨Φ, hbΦ, hΦ⟩ := hψ.isLocalDiffeomorphAt (ζ t)
  have hηt : η t = ψ (ζ t) := heq.self_of_nhds
  have hmem : ψ (ζ t) ∈ Φ.target := by
    rw [hΦ hbΦ]
    exact Φ.map_source hbΦ
  have hright : ∀ z ∈ Φ.target, ψ (Φ.symm z) = z := by
    intro z hz
    exact (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  refine ⟨Φ.target, hηt ▸ Φ.open_target.mem_nhds hmem, fun z => (Φ.symm z) 0, ?_, ?_, d, hd, ?_⟩
  · have h1 : ContMDiffOn I (𝓡 2) ∞ Φ.symm Φ.target := Φ.contMDiffOn_invFun
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y 0) :=
      (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contMDiff
    exact h2.comp_contMDiffOn h1
  · ext z
    constructor
    · rintro ⟨hzc, hzU⟩
      refine ⟨hzU, ?_⟩
      rw [← hright z hzU] at hzc
      exact (hψ.2.2.2 _).1 hzc
    · rintro ⟨hzU, hz0⟩
      refine ⟨?_, hzU⟩
      rw [← hright z hzU]
      exact (hψ.2.2.2 _).2 hz0
  · have hev : ∀ᶠ s in 𝓝 t, ζ s ∈ Φ.source := hζ.eventually (Φ.open_source.mem_nhds hbΦ)
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [heq, hev] with s hs hs'
    show (Φ.symm (η s)) 0 = ζ s 0
    rw [hs, comp_apply, hΦ hs']
    exact congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (Φ.left_inv hs')

variable {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
  {m : ℝ → ℝ → ℝ} {A a b B : ℝ} {W L : Set (ℝ × ℝ × ℝ)} {Ψ : ℝ → S × ℝ → S × ℝ}
  {B₀ : Set (S × ℝ)}

/-- **The transversals of the ribbon.**  Let a set be, in the image of the region of a wall
chart, the ribbon at the time `0` of a ribbon move.  A vertical segment of the set over the
point of the base curve at a moving parameter `τ`, one of whose points lies in the image of the
region, lies in the fibre of the ribbon over `τ`. -/
theorem IsRibbonMove.transversal_subset [T2Space S] (h : IsRibbonMove Ω γ m A a b B)
    (hψ : IsOrientedWallDisc o c ψ) (hf : IsHeightChange f) (hΩ : Ω ⊆ wallBall)
    (hpic : B₀ ∩ Prod.map ψ f '' Ω = Prod.map ψ f '' (ribbon (γ 0) (m 0) ∩ Ω))
    {V : ℝ → S × ℝ} (hVc : ContinuousOn V (Icc (-1 : ℝ) 1))
    (hVB : ∀ s ∈ Icc (-1 : ℝ) 1, V s ∈ B₀) {τ : ℝ} (hτ : τ ∈ Icc a b)
    (hV1 : ∀ s ∈ Icc (-1 : ℝ) 1, (V s).1 = ψ (γ 0 τ)) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1)
    (hs₀Ω : V s₀ ∈ Prod.map ψ f '' Ω) :
    ∀ s ∈ Icc (-1 : ℝ) 1, ∃ σ ∈ Icc (-1 : ℝ) 1,
      V s = Prod.map ψ f (ribbonMap (γ 0) (m 0) (τ, σ)) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hτAB : τ ∈ Icc A B := ⟨h.le.1.trans hτ.1, hτ.2.trans h.le.2.2⟩
  have hτd : γ 0 τ ∈ wallDisc :=
    (hΩ (h.mem 0 h00 τ hτ 0 ⟨by norm_num, by norm_num⟩)).1
  -- a point of the segment in the image of the region is in the fibre
  have step : ∀ s ∈ Icc (-1 : ℝ) 1, V s ∈ Prod.map ψ f '' Ω → ∃ σ ∈ Icc (-1 : ℝ) 1,
      V s = Prod.map ψ f (ribbonMap (γ 0) (m 0) (τ, σ)) := by
    intro s hs hsΩ
    have h1 : V s ∈ Prod.map ψ f '' (ribbon (γ 0) (m 0) ∩ Ω) := hpic ▸ ⟨hVB s hs, hsΩ⟩
    obtain ⟨y, hy, hyeq⟩ := h1
    obtain ⟨τ', σ', hσ', rfl⟩ := exists_eq_ribbonMap hy.1
    have hτ'AB := h.param_mem τ' σ' hσ' hy.2
    have h2 : ψ (γ 0 τ') = ψ (γ 0 τ) := by
      rw [← hV1 s hs, ← hyeq]
      rfl
    have h3 : τ' = τ := h.injOn 0 h00 hτ'AB hτAB (hψ.2.2.1 (hΩ hy.2).1 hτd h2)
    exact ⟨σ', hσ', by rw [← hyeq, h3]⟩
  -- the fibre is closed and the image of the region is open
  set F : Set (S × ℝ) :=
    Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' ({τ} ×ˢ Icc (-1 : ℝ) 1)) with hF
  have hqc : Continuous (Prod.map ψ f) := hψ.1.continuous.prodMap hf.1.continuous
  have hRc : Continuous (ribbonMap (γ 0) (m 0)) := by
    have hγ0 : Continuous (γ 0) :=
      (h.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)).continuous
    have hm0 : Continuous (m 0) :=
      (h.contDiff_height.comp (contDiff_const.prodMk contDiff_id)).continuous
    exact (hγ0.comp continuous_fst).prodMk
      ((hm0.comp continuous_fst).add (continuous_snd.div_const 4))
  have hFc : IsClosed F :=
    (((isCompact_singleton.prod isCompact_Icc).image hRc).image hqc).isClosed
  have hΩo : IsOpen (Prod.map ψ f '' Ω) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt h.isOpen
      fun z _ => hψ.isLocalDiffeomorphAt_prodMap hf z
  obtain ⟨u₁, hu₁, hu₁eq⟩ := (continuousOn_iff'.1 hVc) _ hΩo
  obtain ⟨u₂, hu₂, hu₂eq⟩ := (continuousOn_iff'.1 hVc) _ hFc.isOpen_compl
  have e₁ : ∀ s ∈ Icc (-1 : ℝ) 1, (V s ∈ Prod.map ψ f '' Ω ↔ s ∈ u₁) := fun s hs =>
    ⟨fun hV => ((Set.ext_iff.1 hu₁eq s).1 ⟨hV, hs⟩).1,
      fun hu => ((Set.ext_iff.1 hu₁eq s).2 ⟨hu, hs⟩).1⟩
  have e₂ : ∀ s ∈ Icc (-1 : ℝ) 1, (V s ∉ F ↔ s ∈ u₂) := fun s hs =>
    ⟨fun hV => ((Set.ext_iff.1 hu₂eq s).1 ⟨hV, hs⟩).1,
      fun hu => ((Set.ext_iff.1 hu₂eq s).2 ⟨hu, hs⟩).1⟩
  have hFΩ : F ⊆ Prod.map ψ f '' Ω := by
    rintro _ ⟨_, ⟨⟨τ', σ⟩, ⟨hτ', hσ⟩, rfl⟩, rfl⟩
    obtain rfl : τ' = τ := hτ'
    exact ⟨_, h.mem 0 h00 τ' hτ σ hσ, rfl⟩
  have hmemF : ∀ s ∈ Icc (-1 : ℝ) 1, V s ∈ F := by
    by_contra hcon
    rw [not_forall₂] at hcon
    obtain ⟨s₁, hs₁, hs₁F⟩ := hcon
    have hcover : Icc (-1 : ℝ) 1 ⊆ u₁ ∪ u₂ := by
      intro s hs
      by_cases hsF : V s ∈ F
      · exact Or.inl ((e₁ s hs).1 (hFΩ hsF))
      · exact Or.inr ((e₂ s hs).1 hsF)
    have hne₁ : (Icc (-1 : ℝ) 1 ∩ u₁).Nonempty := ⟨s₀, hs₀, (e₁ s₀ hs₀).1 hs₀Ω⟩
    have hne₂ : (Icc (-1 : ℝ) 1 ∩ u₂).Nonempty := ⟨s₁, hs₁, (e₂ s₁ hs₁).1 hs₁F⟩
    obtain ⟨s, hs, hsu₁, hsu₂⟩ := isPreconnected_Icc u₁ u₂ hu₁ hu₂ hcover hne₁ hne₂
    obtain ⟨σ, hσ, heq⟩ := step s hs ((e₁ s hs).2 hsu₁)
    exact (e₂ s hs).2 hsu₂ ⟨_, ⟨(τ, σ), ⟨rfl, hσ⟩, rfl⟩, heq.symm⟩
  exact fun s hs => step s hs (hFΩ (hmemF s hs))

/-- **Crossings of the wall after an ambient push.**  Let a set be, in the image of the region
of a wall chart, the ribbon at the time `0` of a ribbon move whose wall parameters do not
depend on the time and are crossed transversally, and let `bd` be a band of the set which, at
its points over the wall, crosses the wall vertically and transversally.  Then the image of the
band under a map of an ambient push, at a time of `[0, 1]`, crosses the wall vertically and
transversally at its points over the wall. -/
theorem IsRibbonPush.isVerticalCrossing_comp [T2Space S]
    (hP : IsRibbonPush I Ω γ m A a b B (Prod.map ψ f) W L Ψ)
    (hψ : IsOrientedWallDisc o c ψ) (hf : IsHeightChange f) (h : IsRibbonMove Ω γ m A a b B)
    (hΩ : Ω ⊆ wallBall)
    (hpic : B₀ ∩ Prod.map ψ f '' Ω = Prod.map ψ f '' (ribbon (γ 0) (m 0) ∩ Ω))
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, (γ u τ) 0 = 0 ↔ (γ 0 τ) 0 = 0)
    (htrans : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, (γ u τ) 0 = 0 →
      deriv (fun τ' => (γ u τ') 0) τ ≠ 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {bd : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hp2 : p.2 ∈ Icc (-1 : ℝ) 1) (hbB : ∀ s ∈ Icc (-1 : ℝ) 1, bd (p.1, s) ∈ B₀)
    (hbB' : ∀ᶠ t in 𝓝 p.1, bd (t, p.2) ∈ B₀)
    (hbc : ContinuousOn (fun s => bd (p.1, s)) (Icc (-1 : ℝ) 1))
    (hbs : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => bd (t, p.2)) p.1)
    (hold : (bd p).1 ∈ c → IsVerticalCrossing I c bd p) (hnew : (Ψ u (bd p)).1 ∈ c) :
    IsVerticalCrossing I c (fun z => Ψ u (bd z)) p := by
  have hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f) z := fun z _ => hψ.isLocalDiffeomorphAt_prodMap hf z
  have hinj : InjOn (Prod.map ψ f) Ω := (hψ.injOn_prodMap hf).mono hΩ
  have hpB : bd p ∈ B₀ := hbB p.2 hp2
  have hbcont : ContinuousAt (fun t => bd (t, p.2)) p.1 := hbs.continuousAt
  by_cases hxM : bd p ∈ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
  · -- the point is on the moving part of the ribbon
    obtain ⟨_, ⟨⟨τ, σ₀⟩, ⟨hτ, hσ₀⟩, rfl⟩, hbp⟩ := hxM
    have hnew' : Ψ u (bd p) = Prod.map ψ f (ribbonMap (γ u) (m u) (τ, σ₀)) := by
      rw [← hbp, hP.apply_ribbon hu hτ hσ₀]
    have hwu : (γ u τ) 0 = 0 := by
      rw [hnew'] at hnew
      exact (hψ.2.2.2 _).1 hnew
    have hw0 : (γ 0 τ) 0 = 0 := (hwall u hu τ hτ).1 hwu
    have hpc : (bd p).1 ∈ c := by
      rw [← hbp]
      exact (hψ.2.2.2 _).2 hw0
    obtain ⟨h1, h2, h3⟩ := hold hpc
    have hfib := h.transversal_subset hψ hf hΩ hpic hbc hbB hτ
      (fun s hs => by rw [h1 s hs, ← hbp]; rfl) hp2
      (⟨_, h.mem 0 ⟨le_rfl, zero_le_one⟩ τ hτ σ₀ hσ₀, hbp⟩ :
        bd (p.1, p.2) ∈ Prod.map ψ f '' Ω)
    choose! σf hσf hσeq using hfib
    have hpush : ∀ s ∈ Icc (-1 : ℝ) 1,
        Ψ u (bd (p.1, s)) = Prod.map ψ f (ribbonMap (γ u) (m u) (τ, σf s)) := fun s hs => by
      rw [hσeq s hs, hP.apply_ribbon hu hτ (hσf s hs)]
    have hmono := strictMono_of_deriv_pos hf.2
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · show (Ψ u (bd (p.1, s))).1 = (Ψ u (bd p)).1
      rw [hpush s hs, hnew']
      rfl
    · intro s hs s' hs' hlt
      show (Ψ u (bd (p.1, s))).2 < (Ψ u (bd (p.1, s'))).2
      rw [hpush s hs, hpush s' hs']
      have hlt' : (bd (p.1, s)).2 < (bd (p.1, s')).2 := h2 hs hs' hlt
      rw [hσeq s hs, hσeq s' hs'] at hlt'
      have h4 : m 0 τ + σf s / 4 < m 0 τ + σf s' / 4 := hmono.lt_iff_lt.1 hlt'
      exact hmono (show m u τ + σf s / 4 < m u τ + σf s' / 4 by linarith)
    · -- transversality: read the curve through the tube
      show IsTransverseAtB I c (fun t => (Ψ u (bd (t, p.2))).1) p.1
      set q₀ : ℝ × ℝ × ℝ → S × ℝ := Prod.map ψ f ∘ ribbonTube γ m 0 with hq₀
      have hq₀inj : InjOn q₀ W := fun z hz z' hz' hzz' =>
        hP.injOn (Or.inl hz) (Or.inl hz') (hinj (hP.mapsTo z hz) (hP.mapsTo z' hz') hzz')
      have hz₀K : ((0, τ, σ₀) : ℝ × ℝ × ℝ) ∈
          ({0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ × ℝ)) := ⟨rfl, hτ, hσ₀⟩
      have hz₀W : ((0, τ, σ₀) : ℝ × ℝ × ℝ) ∈ W := hP.subset (hP.moving_subset hz₀K)
      have hq₀z₀ : q₀ (0, τ, σ₀) = bd (p.1, p.2) := by
        rw [hq₀, comp_apply, ribbonTube_zero]
        exact hbp
      set zc : ℝ → ℝ × ℝ × ℝ := fun t => invFunOn q₀ W (bd (t, p.2)) with hzc
      have hzc0 : zc p.1 = (0, τ, σ₀) := by
        simp only [hzc]
        rw [← hq₀z₀]
        exact hq₀inj.leftInvOn_invFunOn hz₀W
      have hinv : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn q₀ W)
          (bd (p.1, p.2)) := by
        rw [← hq₀z₀]
        exact (Manifold.isLocalDiffeomorphAt_invFunOn hP.isOpen hq₀inj hz₀W
          (hP.isLocalDiffeomorphAt _ hz₀W)).contMDiffAt
      have hzcsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ zc p.1 :=
        ContMDiffAt.comp p.1 hinv hbs
      have hzcd : DifferentiableAt ℝ zc p.1 :=
        (contMDiffAt_iff_contDiffAt.1 hzcsm).differentiableAt (by simp)
      have hopenW : IsOpen (q₀ '' W) :=
        Manifold.isOpen_image_of_isLocalDiffeomorphAt hP.isOpen hP.isLocalDiffeomorphAt
      have hev1 : ∀ᶠ t in 𝓝 p.1, bd (t, p.2) ∈ q₀ '' W :=
        hbcont.eventually (hopenW.mem_nhds ⟨_, hz₀W, hq₀z₀⟩)
      have hev2 : ∀ᶠ t in 𝓝 p.1, Ψ u (Prod.map ψ f (ribbonTube γ m 0 (zc t))) =
          Prod.map ψ f (ribbonTube γ m u (zc t)) := by
        have h5 := hP.apply_moving u hu _ hz₀K
        rw [← hzc0] at h5
        exact hzcd.continuousAt.eventually h5
      -- near the time the curve runs on the ribbon
      have hstruct : ∀ᶠ t in 𝓝 p.1, (zc t).1 = 0 ∧ q₀ (zc t) = bd (t, p.2) := by
        filter_upwards [hev1, hbB'] with t ht htB
        obtain ⟨z, hz, hzeq⟩ := ht
        have hzct : zc t = z := by
          simp only [hzc]
          rw [← hzeq]
          exact hq₀inj.leftInvOn_invFunOn hz
        have htB' : q₀ z ∈ B₀ := by
          rw [hzeq]
          exact htB
        have hy := mem_ribbon_of_image_mem hinj hpic (hP.mapsTo z hz) htB'
        obtain ⟨τ', σ', hσ', heq'⟩ := exists_eq_ribbonMap hy
        have hτ'AB := h.param_mem τ' σ' hσ' (heq' ▸ hP.mapsTo z hz)
        have hz' : z = (0, τ', σ') :=
          hP.injOn (Or.inl hz) (Or.inr ⟨rfl, hτ'AB, hσ'⟩) (by rw [heq', ribbonTube_zero])
        rw [hzct]
        exact ⟨by rw [hz'], hzeq⟩
      have hcurve : (fun t => (Ψ u (bd (t, p.2))).1) =ᶠ[𝓝 p.1]
          ψ ∘ fun t => γ u (zc t).2.1 := by
        filter_upwards [hstruct, hev2] with t ht hΨ
        obtain ⟨ht0, htq⟩ := ht
        have h6 : zc t = (0, (zc t).2.1, (zc t).2.2) := Prod.ext ht0 rfl
        show (Ψ u (bd (t, p.2))).1 = ψ (γ u (zc t).2.1)
        rw [← htq, hq₀, comp_apply, hΨ, h6, ribbonTube_zero]
        rfl
      have hcurve₀ : (fun t => (bd (t, p.2)).1) =ᶠ[𝓝 p.1] ψ ∘ fun t => γ 0 (zc t).2.1 := by
        filter_upwards [hstruct] with t ht
        obtain ⟨ht0, htq⟩ := ht
        have h6 : zc t = (0, (zc t).2.1, (zc t).2.2) := Prod.ext ht0 rfl
        show (bd (t, p.2)).1 = ψ (γ 0 (zc t).2.1)
        rw [← htq, hq₀, comp_apply, h6, ribbonTube_zero]
        rfl
      -- the parameter along the curve
      have hτcd : DifferentiableAt ℝ (fun t => (zc t).2.1) p.1 := hzcd.snd.fst
      have hτc0 : (zc p.1).2.1 = τ := by rw [hzc0]
      -- its derivative is not zero, by the transversality of the old curve
      obtain ⟨U, hU, φ, hφ, hcU, d₀, hd₀, hder₀⟩ := h3
      have hγc : ∀ v, ContDiff ℝ ∞ (γ v) := fun v =>
        h.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)
      have hκ : DifferentiableAt ℝ (fun τ' => φ (ψ (γ 0 τ'))) τ := by
        have h7 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun τ' => ψ (γ 0 τ')) τ :=
          (hψ.1.comp (hγc 0).contMDiff).contMDiffAt
        have h8 : ContMDiffAt I 𝓘(ℝ) ∞ φ (ψ (γ 0 τ)) := by
          refine hφ.contMDiffAt ?_
          have h9 : (bd (p.1, p.2)).1 = ψ (γ 0 τ) := by
            rw [← hbp]
            rfl
          rw [← h9]
          exact hU
        have h10 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun τ' => φ (ψ (γ 0 τ'))) τ :=
          ContMDiffAt.comp τ h8 h7
        exact (contMDiffAt_iff_contDiffAt.1 h10).differentiableAt (by simp)
      have hchain : HasDerivAt (fun t => φ (ψ (γ 0 (zc t).2.1)))
          (deriv (fun τ' => φ (ψ (γ 0 τ'))) τ * deriv (fun t => (zc t).2.1) p.1) p.1 :=
        HasDerivAt.comp_of_eq (h₂ := fun τ' => φ (ψ (γ 0 τ'))) p.1 hκ.hasDerivAt
          hτcd.hasDerivAt hτc0.symm
      have hder₀' : HasDerivAt (fun t => φ (ψ (γ 0 (zc t).2.1))) d₀ p.1 := by
        refine hder₀.congr_of_eventuallyEq ?_
        filter_upwards [hcurve₀] with t ht
        show φ (ψ (γ 0 (zc t).2.1)) = φ ((bd (t, p.2)).1)
        rw [ht]
        rfl
      have hτ'ne : deriv (fun t => (zc t).2.1) p.1 ≠ 0 := by
        intro h0
        have h11 := hchain.unique hder₀'
        rw [h0, mul_zero] at h11
        exact hd₀ h11.symm
      have hgu : DifferentiableAt ℝ (fun τ' => (γ u τ') 0) τ :=
        differentiableAt_of_deriv_ne_zero (htrans u hu τ hτ hwu)
      refine hψ.isTransverseAtB_of_eventuallyEq hcurve ?_
        (mul_ne_zero (htrans u hu τ hτ hwu) hτ'ne) ?_
      · exact (hγc u).continuous.continuousAt.comp hτcd.continuousAt
      · exact HasDerivAt.comp_of_eq (h₂ := fun τ' => (γ u τ') 0) p.1 hgu.hasDerivAt
          hτcd.hasDerivAt hτc0.symm
  · -- the point is fixed, with its transversal and a neighbourhood
    have hfix : Ψ u (bd p) = bd p := hP.apply_of_mem h hinj hpic u hpB hxM
    rw [hfix] at hnew
    obtain ⟨h1, h2, h3⟩ := hold hnew
    have hfibA : ∀ s ∈ Icc (-1 : ℝ) 1, bd (p.1, s) ∉
        Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) := by
      rintro s hs ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, hbs'⟩
      have hfib := h.transversal_subset hψ hf hΩ hpic hbc hbB hτ
        (fun s' hs' => by rw [h1 s' hs', ← h1 s hs, ← hbs']; rfl) hs
        (⟨_, h.mem 0 ⟨le_rfl, zero_le_one⟩ τ hτ σ hσ, hbs'⟩ :
          bd (p.1, s) ∈ Prod.map ψ f '' Ω)
      obtain ⟨σ', hσ', heq⟩ := hfib p.2 hp2
      exact hxM ⟨_, ⟨(τ, σ'), ⟨hτ, hσ'⟩, rfl⟩, heq.symm⟩
    have hfixs : ∀ s ∈ Icc (-1 : ℝ) 1, Ψ u (bd (p.1, s)) = bd (p.1, s) := fun s hs =>
      hP.apply_of_mem h hinj hpic u (hbB s hs) (hfibA s hs)
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · show (Ψ u (bd (p.1, s))).1 = (Ψ u (bd p)).1
      rw [hfixs s hs, hfix]
      exact h1 s hs
    · refine h2.congr fun s hs => ?_
      show (bd (p.1, s)).2 = (Ψ u (bd (p.1, s))).2
      rw [hfixs s hs]
    · refine h3.congr_of_eventuallyEq ?_
      have hev := hP.eventually_apply_of_mem h hinj hpic u hpB hxM
      filter_upwards [hbcont.eventually hev] with t ht
      show (Ψ u (bd (t, p.2))).1 = (bd (t, p.2)).1
      rw [ht]

/-- **Moving a ribbon through a wall chart.**  Let `T` be a stated tangle transverse to the wall
`c` which in the image of the open set `Ω` of the box of a wall chart `ψ × f` is the ribbon at
the time `0` of a ribbon move.  Suppose that at all times of `[0, 1]`

* `hwall`: the parameters at which the curve is on the wall `x₀ = 0` are those of the time `0`;
* `htrans`: there the curve crosses the wall transversally;
* `hsep`: the heights of two different wall points of the moving part differ by more than
  `1/2`;
* `hother`: no other point of `T` over the connected component of the wall through the chart
  has its height in the range of a wall point of the moving part.

Then `T` is wall isotopic to the stated tangle with the moving part of the ribbon replaced by
that at the time `1`, with the same states. -/
theorem StatedTangle.exists_isWallIsotopic_of_isRibbonMove [T2Space S]
    (hc : IsWallCurve I c) (hψ : IsOrientedWallDisc o c ψ)
    (hf : IsHeightChange f) (h : IsRibbonMove Ω γ m A a b B) (hΩ : Ω ⊆ wallBall)
    {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse c)
    (hpic : T.1.1 ∩ Prod.map ψ f '' Ω = Prod.map ψ f '' (ribbon (γ 0) (m 0) ∩ Ω))
    (hwall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, (γ u τ) 0 = 0 ↔ (γ 0 τ) 0 = 0)
    (htrans : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, (γ u τ) 0 = 0 →
      deriv (fun τ' => (γ u τ') 0) τ ≠ 0)
    (hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b, (γ 0 τ) 0 = 0 →
      (γ 0 τ') 0 = 0 → τ ≠ τ' → 1 / 2 < |m u τ - m u τ'|)
    (hother : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc a b, (γ 0 τ) 0 = 0 → ∀ p ∈ T.1.1,
      p ∉ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) →
      p.1 ∈ connectedComponentIn c (ψ 0) → p.2 ∉ f '' Icc (m u τ - 1 / 4) (m u τ + 1 / 4)) :
    ∃ T' : StatedSurfaceTangle I S, StatedTangle.IsWallIsotopic c T T' ∧
      T'.1.1 = (T.1.1 \ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) ∪
        Prod.map ψ f '' (ribbonMap (γ 1) (m 1) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ∧
      T'.1.2 = T.1.2 := by
  have hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f) z := fun z _ => hψ.isLocalDiffeomorphAt_prodMap hf z
  have hinj : InjOn (Prod.map ψ f) Ω := (hψ.injOn_prodMap hf).mono hΩ
  have hmono := strictMono_of_deriv_pos hf.2
  obtain ⟨n, k, cl, ar, σ, hp, hTeq, hvc, hva, hdist⟩ := hT
  have hB : T.1.1 = bandSystemSet cl ar := congrArg Prod.fst hTeq
  have he : T.1.2 = bandEnds ar σ := congrArg Prod.snd hTeq
  rw [hB] at hpic hother hdist ⊢
  obtain ⟨W, L, Ψ, hP⟩ := h.exists_isRibbonPush (I := I) hloc hinj
  have hT' := fun u hu => hP.isTangleParam_comp hloc hinj h hp hpic (u := u) hu
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hAB : ∀ τ ∈ Icc a b, τ ∈ Icc A B := fun τ hτ => ⟨h.le.1.trans hτ.1, hτ.2.trans h.le.2.2⟩
  refine ⟨StatedTangle.ofParam (hT' 1 h11) σ, ⟨n, k, fun u i => Ψ u ∘ cl i,
    fun u j => Ψ u ∘ ar j, σ, ⟨fun i => ?_, fun j => ?_⟩, fun u hu => ⟨hT' u hu, ?_, ?_, ?_⟩,
    ?_, rfl⟩, ?_, ?_⟩
  · exact hP.contMDiff.comp
      (contDiff_fst.contMDiff.prodMk ((hp.1.1.1 i).comp contDiff_snd.contMDiff))
  · exact hP.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hp.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · -- the closed bands cross the wall vertically
    intro i p hp2 hpc
    refine hP.isVerticalCrossing_comp hψ hf h hΩ hpic hwall htrans hu hp2
      (fun s hs => Or.inl ⟨i, p.1, s, abs_le.2 hs, rfl⟩)
      (Filter.Eventually.of_forall fun t => Or.inl ⟨i, t, p.2, abs_le.2 hp2, rfl⟩)
      ((hp.1.1.1 i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      ?_ (hvc i p hp2) hpc
    exact ((hp.1.1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffAt
  · -- the arcs cross the wall vertically
    intro j p hpR hpc
    have hint : p.1 ∈ Ioo (0 : ℝ) 1 := by
      by_contra hnot
      have hend : p.1 = 0 ∨ p.1 = 1 := by
        by_contra hne
        rw [not_or] at hne
        exact hnot ⟨lt_of_le_of_ne hpR.1.1 (Ne.symm hne.1), lt_of_le_of_ne hpR.1.2 hne.2⟩
      have hbdry : ar j p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := (hp.1.2.2.2.2.1 j p hpR).2 hend
      have hfixp : Ψ u (ar j p) = ar j p := hP.apply_of_mem_boundary hloc u hbdry
      have hpc' : (ar j p).1 ∈ c := hfixp ▸ hpc
      exact Set.disjoint_left.1 hc.disjoint_boundary hpc'
        (TangleStack.mem_boundary_prod_real_iff.1 hbdry)
    have hmemR : ∀ t ∈ Ioo (0 : ℝ) 1, (t, p.2) ∈ bandRect := fun t ht =>
      ⟨⟨ht.1.le, ht.2.le⟩, hpR.2⟩
    refine hP.isVerticalCrossing_comp hψ hf h hΩ hpic hwall htrans hu hpR.2
      (fun s hs => Or.inr (mem_iUnion.2 ⟨j, (p.1, s), ⟨hpR.1, hs⟩, rfl⟩))
      ?_ ?_ ?_ (hva j p hpR) hpc
    · filter_upwards [Ioo_mem_nhds hint.1 hint.2] with t ht
      exact Or.inr (mem_iUnion.2 ⟨j, (t, p.2), hmemR t ht, rfl⟩)
    · exact (hp.1.2.1 j).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hpR.1, hs⟩
    · have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => ar j (t, p.2))
          (Ioo (0 : ℝ) 1) :=
        (hp.1.2.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn hmemR
      exact h1.contMDiffAt (Ioo_mem_nhds hint.1 hint.2)
  · -- distinct heights over each component of the wall
    rw [TangleStack.bandSystemSet_comp]
    have hclass : ∀ x ∈ bandSystemSet cl ar, (Ψ u x).1 ∈ c →
        (x ∉ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ∧
          Ψ u x = x) ∨
        ∃ τ ∈ Icc a b, ∃ σ' ∈ Icc (-1 : ℝ) 1,
          Ψ u x = Prod.map ψ f (ribbonMap (γ u) (m u) (τ, σ')) ∧ (γ 0 τ) 0 = 0 ∧
            (γ u τ) 0 = 0 := by
      intro x hx hxc
      by_cases hxM : x ∈ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
      · obtain ⟨_, ⟨⟨τ, σ'⟩, ⟨hτ, hσ'⟩, rfl⟩, rfl⟩ := hxM
        rw [hP.apply_ribbon hu hτ hσ'] at hxc ⊢
        have hwu : (γ u τ) 0 = 0 := (hψ.2.2.2 _).1 hxc
        exact Or.inr ⟨τ, hτ, σ', hσ', rfl, (hwall u hu τ hτ).1 hwu, hwu⟩
      · exact Or.inl ⟨hxM, hP.apply_of_mem h hinj hpic u hx hxM⟩
    -- a moving point and a fixed point over the wall have different heights
    have hmf : ∀ τ ∈ Icc a b, ∀ σ' ∈ Icc (-1 : ℝ) 1, (γ 0 τ) 0 = 0 → (γ u τ) 0 = 0 →
        ∀ y ∈ bandSystemSet cl ar,
        y ∉ Prod.map ψ f '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) →
        y.1 ∈ c → connectedComponentIn c (ψ (γ u τ)) = connectedComponentIn c y.1 →
        f (m u τ + σ' / 4) ≠ y.2 := by
      intro τ hτ σ' hσ' hw0 hwu y hy hyM hyc hcomp heq
      have h1 : y.1 ∈ connectedComponentIn c (ψ 0) := by
        rw [connectedComponentIn_eq (hψ.mem_connectedComponentIn hwu), hcomp]
        exact mem_connectedComponentIn hyc
      refine hother u hu τ hτ hw0 y hy hyM h1 ⟨m u τ + σ' / 4, ⟨?_, ?_⟩, heq⟩
      · linarith [hσ'.1]
      · linarith [hσ'.2]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxc hyc hcomp hheight
    rcases hclass x hx hxc with ⟨hxM, hxfix⟩ | ⟨τ, hτ, σx, hσx, hxeq, hw0, hwu⟩
    · rcases hclass y hy hyc with ⟨hyM, hyfix⟩ | ⟨τ', hτ', σy, hσy, hyeq, hw0', hwu'⟩
      · rw [hxfix] at hxc hcomp hheight ⊢
        rw [hyfix] at hyc hcomp hheight ⊢
        exact hdist x hx y hy hxc hyc hcomp hheight
      · rw [hxfix] at hxc hcomp hheight
        rw [hyeq] at hcomp hheight
        exact absurd hheight.symm (hmf τ' hτ' σy hσy hw0' hwu' x hx hxM hxc hcomp.symm)
    · rcases hclass y hy hyc with ⟨hyM, hyfix⟩ | ⟨τ', hτ', σy, hσy, hyeq, hw0', hwu'⟩
      · rw [hyfix] at hyc hcomp hheight
        rw [hxeq] at hcomp hheight
        exact absurd hheight (hmf τ hτ σx hσx hw0 hwu y hy hyM hyc hcomp)
      · rw [hxeq, hyeq] at hheight ⊢
        have h1 : m u τ + σx / 4 = m u τ' + σy / 4 := hmono.injective hheight
        by_cases hττ : τ = τ'
        · subst hττ
          have h2 : σx = σy := by linarith
          rw [h2]
        · have h2 := hsep u hu τ hτ τ' hτ' hw0 hw0' hττ
          have h3 : |m u τ - m u τ'| ≤ 1 / 2 := by
            rw [abs_le]
            constructor <;> linarith [hσx.1, hσx.2, hσy.1, hσy.2]
          exact absurd h2 (not_lt.2 h3)
  · rw [hTeq]
    simp only [hP.zero, id_comp]
  · show bandSystemSet (fun i => Ψ 1 ∘ cl i) (fun j => Ψ 1 ∘ ar j) = _
    rw [TangleStack.bandSystemSet_comp]
    exact hP.image_eq h hinj hpic h11
  · show bandEnds (fun j => Ψ 1 ∘ ar j) σ = T.1.2
    rw [hp.bandEnds_comp_of_fix (fun x _ hxb => hP.apply_of_mem_boundary hloc 1 hxb) σ, he]

end Skein
