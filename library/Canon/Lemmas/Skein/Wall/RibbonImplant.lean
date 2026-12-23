/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RibbonTube
import Canon.Lemmas.Manifold.ImplantMapOn
import Canon.Lemmas.RibbonGraph.Cutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The ambient maps of a ribbon move

A ribbon move (`Skein.IsRibbonMove`) in an open set `Ω` of the thickened plane, read in a chart
`q` of a thickened surface `S × ℝ` which is an injective local diffeomorphism on `Ω`, is
realised by a smooth family of maps `Ψ u` of the thickened surface: near the moving part of
the ribbon `Ψ u` is the tube at the time `u` read through the tube at the time `0`, and the
family is cut off, in the time, away from the ribbon.  The maps `Ψ u` need not be injective;
they are local diffeomorphisms at the points of the moving part of the ribbon, and the
identity near the other points of a set which in `q '' Ω` is the ribbon.

## Main definitions and results

* `Skein.IsRibbonPush I Ω γ m A a b B q W L Ψ`: the family `Ψ` is an ambient push of the ribbon
  move, with the domain `W` of the tube and the support `L`.
* `Skein.IsRibbonMove.exists_isRibbonPush`: ambient pushes exist.
* `Skein.IsRibbonPush.apply_ribbon`, `Skein.IsRibbonPush.eventually_apply_eq`,
  `Skein.IsRibbonPush.isLocalDiffeomorphAt_apply`, `Skein.IsRibbonPush.apply_eq_or`: what an
  ambient push does on the ribbon and off it.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- A smooth function of the line which is the identity on `[0, 1]` and has its values in
`[-δ, 1 + δ]`. -/
theorem exists_contDiff_unitClamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u ∈ Icc (0 : ℝ) 1, θ u = u) ∧
      ∀ u, θ u ∈ Icc (-δ) (1 + δ) := by
  refine ⟨fun u => u * (Real.smoothTransition ((u + δ) / δ) *
    Real.smoothTransition ((1 + δ - u) / δ)), ?_, ?_, ?_⟩
  · exact contDiff_id.mul ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)))
  · intro u hu
    have h1 : 1 ≤ (u + δ) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [hu.1]
    have h2 : 1 ≤ (1 + δ - u) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [hu.2]
    simp [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  · intro u
    have hβ0 : 0 ≤ Real.smoothTransition ((u + δ) / δ) *
        Real.smoothTransition ((1 + δ - u) / δ) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hβ1 : Real.smoothTransition ((u + δ) / δ) *
        Real.smoothTransition ((1 + δ - u) / δ) ≤ 1 :=
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)
    by_cases h1 : u < -δ
    · have h3 : (u + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp only [Real.smoothTransition.zero_of_nonpos h3, zero_mul, mul_zero]
      constructor <;> linarith
    by_cases h2 : 1 + δ < u
    · have h3 : (1 + δ - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp only [Real.smoothTransition.zero_of_nonpos h3, mul_zero]
      constructor <;> linarith
    · rw [not_lt] at h1 h2
      constructor <;> nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
  {m : ℝ → ℝ → ℝ} {A a b B : ℝ}

variable (I) in
/-- The family of maps `Ψ u` of the thickened surface `S × ℝ` is an *ambient push* of the
ribbon move `γ`, `m`, read in the chart `q`: `W` is an open set of the space of the tube on
which the tube at the time `0`, read in the chart, is an injective local diffeomorphism, the
family is the identity off the image of the compact subset `L` of `W`, and near the moving part
`{0} × [a, b] × [-1, 1]` of the ribbon the map `Ψ u`, `u ∈ [0, 1]`, carries the tube at the
time `0` to the tube at the time `u`. -/
structure IsRibbonPush (Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
    (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (m : ℝ → ℝ → ℝ) (A a b B : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ) (W L : Set (ℝ × ℝ × ℝ))
    (Ψ : ℝ → S × ℝ → S × ℝ) : Prop where
  /-- The domain of the tube is open. -/
  isOpen : IsOpen W
  /-- The support is compact. -/
  isCompact : IsCompact L
  /-- The support lies in the domain of the tube. -/
  subset : L ⊆ W
  /-- The moving part of the ribbon lies in the support. -/
  moving_subset : {0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 ⊆ L
  /-- The tube at the time `0` is injective on its domain together with the ribbon. -/
  injOn : InjOn (ribbonTube γ m 0) (W ∪ {0} ×ˢ Icc A B ×ˢ Icc (-1 : ℝ) 1)
  /-- The tube at the time `0` carries its domain into the region. -/
  mapsTo : ∀ z ∈ W, ribbonTube γ m 0 z ∈ Ω
  /-- The tube at the time `0`, read in the chart, is a local diffeomorphism on its domain. -/
  isLocalDiffeomorphAt : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
    (q ∘ ribbonTube γ m 0) z
  /-- The family is jointly smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
    fun z : ℝ × S × ℝ => Ψ z.1 z.2
  /-- The family starts at the identity. -/
  zero : Ψ 0 = id
  /-- Near the moving part of the ribbon the map at the time `u` carries the tube at the time
  `0` to the tube at the time `u`. -/
  apply_moving : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z₀ ∈ {0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1,
    ∀ᶠ z in 𝓝 z₀, Ψ u (q (ribbonTube γ m 0 z)) = q (ribbonTube γ m u z)
  /-- The points of the tube over the parameters at which nothing moves are fixed. -/
  apply_fixed : ∀ u, ∀ z ∈ W, z.2.1 ∉ Icc a b →
    Ψ u (q (ribbonTube γ m 0 z)) = q (ribbonTube γ m 0 z)
  /-- The points off the image of the support are fixed. -/
  apply_of_notMem : ∀ u, ∀ x ∉ q '' (ribbonTube γ m 0 '' L), Ψ u x = x
  /-- The image of the tube stays in the image of the region. -/
  apply_mem : ∀ u, ∀ z ∈ W, Ψ u (q (ribbonTube γ m 0 z)) ∈ q '' Ω

/-- **Existence of the ambient push.**  A ribbon move in `Ω`, read in a chart `q` of a Hausdorff
thickened surface which is injective and a local diffeomorphism on `Ω`, has an ambient push:
the tube at the time `θ u * χ z` read through the tube at the time `0`, where `χ` is a cut-off
function equal to `1` near the moving part of the ribbon and `θ` is the identity on `[0, 1]`
and bounded. -/
theorem IsRibbonMove.exists_isRibbonPush [T2Space S]
    {q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ}
    (hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z)
    (hinj : InjOn q Ω) (h : IsRibbonMove Ω γ m A a b B) :
    ∃ (W L : Set (ℝ × ℝ × ℝ)) (Ψ : ℝ → S × ℝ → S × ℝ),
      IsRibbonPush I Ω γ m A a b B q W L Ψ := by
  obtain ⟨W, δ, hδ, hW, hKW, hWinj, hWloc, hWΩ⟩ := h.exists_tube
  have hK₀c : IsCompact ({0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ × ℝ)) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨L, hLc, hKL, hLW⟩ := exists_compact_between hK₀c hW hKW
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ :=
    exists_contDiff_one_nhds_of_subset_interior hK₀c.isClosed hKL
  obtain ⟨θ, hθ, hθid, hθr⟩ := exists_contDiff_unitClamp hδ
  have hv : ∀ u z, θ u * χ z ∈ Icc (-δ) (1 + δ) := by
    intro u z
    have h1 := hθr u
    have h2 := hχ01 z
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.1) h2.1, mul_nonneg hδ.le (sub_nonneg.2 h2.2)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.2) h2.1,
        mul_nonneg (add_nonneg zero_le_one hδ.le) (sub_nonneg.2 h2.2)]
  set q₀ : ℝ × ℝ × ℝ → S × ℝ := q ∘ ribbonTube γ m 0 with hq₀
  have h0δ : (0 : ℝ) ∈ Icc (-δ) (1 + δ) := ⟨by linarith, by linarith⟩
  have hWΩ0 : ∀ z ∈ W, ribbonTube γ m 0 z ∈ Ω := fun z hz => hWΩ 0 h0δ z hz
  have hq₀loc : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ q₀ z :=
    fun z hz => IsLocalDiffeomorphAt.comp _ _ (hWloc z hz) (hloc _ (hWΩ0 z hz))
  have hq₀inj : InjOn q₀ W := fun z hz z' hz' hzz' =>
    hWinj (Or.inl hz) (Or.inl hz') (hinj (hWΩ0 z hz) (hWΩ0 z' hz') hzz')
  set G : ℝ × ℝ × ℝ × ℝ → S × ℝ := fun p => q (ribbonTube γ m (θ p.1 * χ p.2) p.2) with hG
  have hGsm : ∀ u, ∀ z ∈ W,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ G (u, z) := by
    intro u z hz
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => ribbonTube γ m (θ p.1 * χ p.2) p.2 :=
      (contDiff_ribbonTube h.contDiff_curve h.contDiff_height).comp
        (((hθ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).prodMk contDiff_snd)
    exact ContMDiffAt.comp (u, z) (hloc _ (hWΩ _ (hv u z) z hz)).contMDiffAt
      h1.contMDiff.contMDiffAt
  have hGid : ∀ u, ∀ z ∈ W, z ∉ L → G (u, z) = q₀ z := by
    intro u z _ hzL
    simp [hG, hq₀, hχ0 z hzL]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨W, L, fun u => Manifold.implantMapOn q₀ W (fun z => G (u, z)), ?_⟩
  refine
    { isOpen := hW
      isCompact := hLc
      subset := hLW
      moving_subset := hKL.trans interior_subset
      injOn := hWinj
      mapsTo := hWΩ0
      isLocalDiffeomorphAt := hq₀loc
      contMDiff := Manifold.contMDiff_implantMapOn hW hq₀loc hq₀inj hLc hLW hGsm hGid
      zero := ?_
      apply_moving := ?_
      apply_fixed := ?_
      apply_of_notMem := ?_
      apply_mem := ?_ }
  · funext x
    have h1 : (fun z => G (0, z)) = q₀ := by
      funext z
      simp [hG, hq₀, hθid 0 h01]
    rw [h1]
    exact Manifold.implantMapOn_self hq₀inj x
  · intro u hu z₀ hz₀
    have h1 : ∀ᶠ z in 𝓝 z₀, χ z = 1 := hχ1.filter_mono (nhds_le_nhdsSet hz₀)
    filter_upwards [h1, hW.mem_nhds (hKW hz₀)] with z hz hzW
    show Manifold.implantMapOn q₀ W (fun z => G (u, z)) (q₀ z) = _
    rw [Manifold.implantMapOn_apply hq₀inj _ hzW]
    simp [hG, hz, hθid u hu]
  · intro u z hz hzab
    show Manifold.implantMapOn q₀ W (fun z => G (u, z)) (q₀ z) = _
    rw [Manifold.implantMapOn_apply hq₀inj _ hz]
    simp only [hG]
    rw [h.ribbonTube_eq _ hzab]
  · intro u x hx
    refine Manifold.implantMapOn_of_notMem_image hq₀inj (hGid u) ?_
    rwa [hq₀, image_comp]
  · intro u z hz
    show Manifold.implantMapOn q₀ W (fun z => G (u, z)) (q₀ z) ∈ _
    rw [Manifold.implantMapOn_apply hq₀inj _ hz]
    exact ⟨_, hWΩ _ (hv u z) z hz, rfl⟩

namespace IsRibbonPush

variable {q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ} {W L : Set (ℝ × ℝ × ℝ)}
  {Ψ : ℝ → S × ℝ → S × ℝ}

/-- Each map of an ambient push is smooth. -/
theorem contMDiff_apply (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ) (u : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Ψ u) :=
  hP.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- An ambient push carries the moving part of the ribbon at the time `0` to that at the time
`u`, parameter by parameter. -/
theorem apply_ribbon (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc a b) {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    Ψ u (q (ribbonMap (γ 0) (m 0) (τ, σ))) = q (ribbonMap (γ u) (m u) (τ, σ)) := by
  have h1 := (hP.apply_moving u hu (0, τ, σ) ⟨rfl, hτ, hσ⟩).self_of_nhds
  rwa [ribbonTube_zero, ribbonTube_zero] at h1

/-- A point which is moved by an ambient push lies in the image of the region, and so does its
image. -/
theorem apply_eq_or (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ) (u : ℝ) (x : S × ℝ) :
    Ψ u x = x ∨ (x ∈ q '' Ω ∧ Ψ u x ∈ q '' Ω) := by
  by_cases hx : x ∈ q '' (ribbonTube γ m 0 '' L)
  · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    exact Or.inr ⟨⟨_, hP.mapsTo z (hP.subset hz), rfl⟩, hP.apply_mem u z (hP.subset hz)⟩
  · exact Or.inl (hP.apply_of_notMem u x hx)

/-- An ambient push is the identity near a point which is not on the moving part of the ribbon
and which, if it lies in the image of the region, lies on the ribbon. -/
theorem eventually_apply_eq [T2Space S] (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (h : IsRibbonMove Ω γ m A a b B) (u : ℝ) {x : S × ℝ}
    (hx : x ∉ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)))
    (hx' : ∀ y ∈ Ω, q y = x → y ∈ ribbon (γ 0) (m 0)) : ∀ᶠ x' in 𝓝 x, Ψ u x' = x' := by
  by_cases hxL : x ∈ q '' (ribbonTube γ m 0 '' L)
  · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxL
    have hzW := hP.subset hz
    obtain ⟨τ, σ, hσ, heq⟩ := exists_eq_ribbonMap (hx' _ (hP.mapsTo z hzW) rfl)
    have hτAB : τ ∈ Icc A B := h.param_mem τ σ hσ (heq ▸ hP.mapsTo z hzW)
    have hz' : z = (0, τ, σ) :=
      hP.injOn (Or.inl hzW) (Or.inr ⟨rfl, hτAB, hσ⟩) (by rw [heq, ribbonTube_zero])
    have hτab : τ ∉ Icc a b := fun hτab =>
      hx ⟨_, ⟨(τ, σ), ⟨hτab, hσ⟩, rfl⟩, by rw [← heq]⟩
    have hN : IsOpen (W ∩ {z : ℝ × ℝ × ℝ | z.2.1 ∉ Icc a b}) :=
      hP.isOpen.inter
        (isClosed_Icc.preimage (continuous_fst.comp continuous_snd)).isOpen_compl
    have hNo := Manifold.isOpen_image_of_isLocalDiffeomorphAt hN
      (fun z hz => hP.isLocalDiffeomorphAt z hz.1)
    filter_upwards [hNo.mem_nhds ⟨z, ⟨hzW, by rw [hz']; exact hτab⟩, rfl⟩] with x' hx'
    obtain ⟨z', hz', rfl⟩ := hx'
    exact hP.apply_fixed u z' hz'.1 hz'.2
  · have hcl : IsClosed (q '' (ribbonTube γ m 0 '' L)) := by
      rw [← image_comp]
      exact Manifold.isClosed_image_of_isLocalDiffeomorphAt hP.isLocalDiffeomorphAt
        hP.isCompact hP.subset
    filter_upwards [hcl.isOpen_compl.mem_nhds hxL] with x' hx'
    exact hP.apply_of_notMem u x' hx'

/-- At the points of the moving part of the ribbon the maps of an ambient push at the times of
`[0, 1]` are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_apply (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z)
    (h : IsRibbonMove Ω γ m A a b B) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Icc a b) {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Ψ u)
      (q (ribbonMap (γ 0) (m 0) (τ, σ))) := by
  have hz₀ : ((0, τ, σ) : ℝ × ℝ × ℝ) ∈ ({0} ×ˢ Icc a b ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ × ℝ)) :=
    ⟨rfl, hτ, hσ⟩
  have hτ' : τ ∈ Icc A B := ⟨h.le.1.trans hτ.1, hτ.2.trans h.le.2.2⟩
  have h1 := hP.isLocalDiffeomorphAt _ (hP.subset (hP.moving_subset hz₀))
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (q ∘ ribbonTube γ m u) (0, τ, σ) :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_ribbonTube h.contDiff_curve
      h.contDiff_height σ (h.deriv_ne_zero u hu τ hτ'))
      (by rw [ribbonTube_zero]; exact hloc _ (h.mem u hu τ hτ σ hσ))
  have h3 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 h2
    (hP.apply_moving u hu _ hz₀)
  rwa [Function.comp_apply, ribbonTube_zero] at h3

end IsRibbonPush

end Skein
