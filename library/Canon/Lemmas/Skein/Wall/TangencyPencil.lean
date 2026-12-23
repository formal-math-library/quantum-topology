/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.FiniteGeneration.Transverse

/-!
# The pencil of pushes which makes the tangencies with a wall generic

A family of germs of tangles which moves only over the unit disc of a wall chart is pushed, in
the coordinates `q = (x, y, h)` of the chart, by the displacements
`(w₀ + w₁ y + w₂ h, b h, c y)`, damped by a function of the shadow and a function of the height
(`Skein.KRel.tangencyDisp`).  This file collects what is read on the coordinates of the cores:
the strands which leave the disc are stationary, the cores are immersed, and over the disc on
which the damping is `1` the first coordinate of the pushed cores is the pencil
`x + β (w₀ + w₁ y + w₂ h)`, whose tangencies with the wall are nondegenerate for generic
coefficients.

## Main definitions

* `Skein.KRel.tangencyDisp χ μ`: the displacement, as a function of the coefficients and the
  point.
* `Skein.KRel.coreCoord ψ C A k`: the coordinates of a core in the wall chart.
* `Skein.KRel.coreRegion e C A k r`: the times and parameters at which a core lies over the open
  disc of radius `r`.

## Main results

* `Skein.KRel.IsLocalTangleFamilyOn.eventually_core_eq`,
  `Skein.KRel.IsLocalTangleFamilyOn.deriv_chart_core_ne_zero`: the strands of a local family
  which leave its disc are stationary, and transverse to the wall if the beginning is.
* `Skein.KRel.IsWallChart.deriv_fibreInv_core_ne_zero`: the cores are immersed, in the
  coordinates of a wall chart.
* `Skein.KRel.IsTangleGermFamily.exists_heightBump`: a damping function of the height.
* `Skein.KRel.IsWallChart.nondegenerate_of_mem_coreRegion`: tangencies over the inner disc are
  nondegenerate for generic coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace Skein.KRel

open Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-! ### Stationary strands of a local family -/

omit [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Strands off the disc are stationary.**  In a family which moves only over the closed set
`D`, near a parameter whose point, at one time, does not lie over `D`, the transversals do not
move. -/
theorem IsLocalTangleFamilyOn.eventually_eq [ChartedSpace H S] {D : Set S} (hD : IsClosed D)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamilyOn D C A)
    {k : Fin n ⊕ Fin m} {s u : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hu : u ∈ Icc (0 : ℝ) 1) (hout : (core (C u) (A u) k s).1 ∉ D) :
    ∀ᶠ s' in 𝓝[coreDom (n := n) (m := m) k] s, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ t,
      Sum.elim (C u') (A u') k (s', t) = Sum.elim (C 0) (A 0) k (s', t) := by
  have hc : ContinuousWithinAt (fun s' => (core (C u) (A u) k s').1)
      (coreDom (n := n) (m := m) k) s :=
    (continuous_fst.comp_continuousOn ((hG.isTangleGerm hu).continuousOn_core k)) s hs
  have hev := hc.preimage_mem_nhdsWithin (hD.isOpen_compl.mem_nhds hout)
  filter_upwards [hev, self_mem_nhdsWithin] with s' hs' hmem
  rcases hloc k s' hmem with h | h
  · exact h
  · exact absurd (h u hu) hs'

omit [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- In a family which moves only over the closed set `D`, near an interior parameter whose
point, at one time, does not lie over `D`, the cores do not move. -/
theorem IsLocalTangleFamilyOn.eventually_core_eq [ChartedSpace H S] {D : Set S}
    (hD : IsClosed D) (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamilyOn D C A)
    {k : Fin n ⊕ Fin m} {s u : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hu : u ∈ Icc (0 : ℝ) 1) (hout : (core (C u) (A u) k s).1 ∉ D) :
    ∀ᶠ s' in 𝓝 s, ∀ u' ∈ Icc (0 : ℝ) 1,
      core (C u') (A u') k s' = core (C 0) (A 0) k s' := by
  have h := hloc.eventually_eq hD hG (interior_subset hs) hu hout
  rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hs)] at h
  filter_upwards [h] with s' hs' u' hu'
  rw [core_eq_elim, core_eq_elim]
  exact hs' u' hu' 0

/-- **A local family is transverse to the wall off its disc.**  In a family of germs of tangles
which moves only over the closed set `D` and begins with cores transverse to the wall, a wall
point of a core which does not lie over `D` is a transverse one, at all times. -/
theorem IsLocalTangleFamilyOn.deriv_chart_core_ne_zero {D : Set S} (hD : IsClosed D)
    (hG : IsTangleGermFamily I X C A) (hloc : IsLocalTangleFamilyOn D C A)
    (h0 : IsCoreTransverse o W (C 0) (A 0)) (hψ : IsWallChart o W e ψ) {k : Fin n ⊕ Fin m}
    {s u : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k) (hu : u ∈ Icc (0 : ℝ) 1)
    (hout : (core (C u) (A u) k s).1 ∉ D) (hsrc : (core (C u) (A u) k s).1 ∈ e.source)
    (hw : e (core (C u) (A u) k s).1 0 = 0) :
    deriv (fun s' => e (core (C u) (A u) k s').1 0) s ≠ 0 := by
  have hint := hψ.mem_interior_coreDom (hG.isTangleGerm hu) hs hsrc
  have hev := hloc.eventually_core_eq hD hG hint hu hout
  have heq : (fun s' => e (core (C u) (A u) k s').1 0) =ᶠ[𝓝 s]
      fun s' => e (core (C 0) (A 0) k s').1 0 := by
    filter_upwards [hev] with s' hs'
    rw [hs' u hu]
  have hcore : core (C u) (A u) k s = core (C 0) (A 0) k s := hev.self_of_nhds u hu
  rw [heq.deriv_eq]
  rw [hcore] at hsrc hw
  exact h0 e ψ hψ k s hs hsrc hw

/-! ### The cores are immersed, in the coordinates of a wall chart -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The core of a component of a germ of a tangle has injective differential at its interior
parameters. -/
theorem IsTangleGerm.injective_mfderiv_core {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (core c a k) s) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s =
      (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).fderiv
  have hinjι : Injective ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    fun x y hxy => congrArg Prod.fst hxy
  rcases k with i | j
  · have h1 : mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ => c i (s, 0)) s =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s) :=
      mfderiv_comp s ((hg.closed.1 i).mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp))
    change Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ => c i (s, 0)) s)
    rw [h1, h2]
    exact (hg.closed.2.2.1 i s).comp hinjι
  · rw [coreDom_inr, interior_Icc] at hs
    have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (s, 0) :=
      ((hg.contMDiffOn j).contMDiffAt hnhds).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ => a j (s, 0)) s =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (s, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s) :=
      mfderiv_comp s hd (hι.mdifferentiableAt (by simp))
    change Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ => a j (s, 0)) s)
    rw [h1, h2]
    have h3 := hg.injective_mfderivWithin j s ⟨hs.1.le, hs.2.le⟩
    rw [mfderivWithin_of_mem_nhds hnhds] at h3
    exact h3.comp hinjι

/-- **The cores are immersed, in the coordinates of a wall chart.**  The velocity of the core
of a component of a germ of a tangle, read in a wall chart, does not vanish. -/
theorem IsWallChart.deriv_fibreInv_core_ne_zero (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) :
    deriv (fun t => Fibred.fibreInv ψ (core c a k t)) s ≠ 0 := by
  have hF := hψ.isFibreChart
  have hr : core c a k s ∈ range ψ := hψ.mem_range_iff.2 hsrc
  have hγ := hψ.contMDiffAt_core hg hs hsrc
  obtain ⟨hΓ, -⟩ := hF.deriv_chart_shadow hγ hr
  have hΓd : DifferentiableAt ℝ (fun t => Fibred.fibreInv ψ (core c a k t)) s :=
    hΓ.differentiableAt (by simp)
  rw [← hF.injective_mfderiv_comp_iff hΓd]
  have hev : (fun t => ψ (Fibred.fibreInv ψ (core c a k t))) =ᶠ[𝓝 s] core c a k := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hF.isOpen_range.mem_nhds hr)] with t ht
    exact hF.apply_fibreInv ht
  rw [hev.mfderiv_eq]
  exact hg.injective_mfderiv_core (hψ.mem_interior_coreDom hg hs hsrc)

/-! ### The displacement -/

/-- The displacement of the perturbation, in the coordinates `q = (x, y, h)` of a wall chart, as
a function of the coefficients `((w₀, w₁, w₂), (b, c))` and the point: the point is moved by
`w₀ + w₁ y + w₂ h` across the wall, by `b h` along the wall and by `c y` upwards, damped by the
function `χ` of the shadow and by the function `μ` of the height. -/
def tangencyDisp (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (χ (shadowL z.2) * μ (z.2 2)) •
    ((z.1.1.1 + z.1.1.2.1 * z.2 1 + z.1.1.2.2 * z.2 2) •
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (z.1.2.1 * z.2 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (z.1.2.2 * z.2 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

section Disp

variable {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

/-- The displacement is smooth in the coefficients and the point. -/
theorem contDiff_tangencyDisp (hχ : ContDiff ℝ ∞ χ) (hμ : ContDiff ℝ ∞ μ) :
    ContDiff ℝ ∞ (tangencyDisp χ μ) := by
  have hq : ∀ i : Fin 3, ContDiff ℝ ∞
      fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => z.2 i := fun i =>
    (contDiff_piLp_apply (p := 2) (i := i)).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      χ (shadowL z.2) := hχ.comp (shadowL.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      μ (z.2 2) := hμ.comp (hq 2)
  have hw : ContDiff ℝ ∞
      fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => z.1.1 :=
    contDiff_fst.comp contDiff_fst
  have hw0 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      z.1.1.1 := contDiff_fst.comp hw
  have hw1 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      z.1.1.2.1 := contDiff_fst.comp (contDiff_snd.comp hw)
  have hw2 : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      z.1.1.2.2 := contDiff_snd.comp (contDiff_snd.comp hw)
  have hbc : ContDiff ℝ ∞
      fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => z.1.2 :=
    contDiff_snd.comp contDiff_fst
  have hb : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      z.1.2.1 := contDiff_fst.comp hbc
  have hc : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
      z.1.2.2 := contDiff_snd.comp hbc
  exact (h1.mul h2).smul (((((hw0.add (hw1.mul (hq 1))).add (hw2.mul (hq 2))).smul
    contDiff_const).add ((hb.mul (hq 2)).smul contDiff_const)).add
    ((hc.mul (hq 1)).smul contDiff_const))

/-- The displacement with coefficients zero vanishes. -/
@[simp]
theorem tangencyDisp_zero (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : tangencyDisp χ μ (0, q) = 0 := by
  simp [tangencyDisp]

/-- The points outside the cylinder over the support of `χ` with heights in the support of `μ`
are not displaced. -/
theorem tangencyDisp_of_notMem (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ Fibred.slideCyl χ μ) : tangencyDisp χ μ (a, q) = 0 := by
  by_cases h1 : shadowL q ∈ tsupport χ
  · have h2 : q 2 ∉ tsupport μ := fun h2 => hq ⟨h1, h2⟩
    have h3 : μ (q 2) = 0 := image_eq_zero_of_notMem_tsupport h2
    simp [tangencyDisp, h3]
  · have h3 : χ (shadowL q) = 0 := image_eq_zero_of_notMem_tsupport h1
    simp [tangencyDisp, h3]

/-- The first coordinate of the displacement. -/
theorem tangencyDisp_apply_zero (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    tangencyDisp χ μ (a, q) 0 =
      χ (shadowL q) * μ (q 2) * (a.1.1 + a.1.2.1 * q 1 + a.1.2.2 * q 2) := by
  simp [tangencyDisp]

/-- The second coordinate of the displacement. -/
theorem tangencyDisp_apply_one (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    tangencyDisp χ μ (a, q) 1 = χ (shadowL q) * μ (q 2) * (a.2.1 * q 2) := by
  simp [tangencyDisp]

/-- The third coordinate of the displacement. -/
theorem tangencyDisp_apply_two (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (a : (ℝ × ℝ × ℝ) × ℝ × ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    tangencyDisp χ μ (a, q) 2 = χ (shadowL q) * μ (q 2) * (a.2.2 * q 1) := by
  simp [tangencyDisp]

end Disp

/-! ### The coordinates of the cores -/

/-- The coordinates of a point of the wall chart: the point `ψ q` lies over the domain of the
base chart, its shadow has the coordinates `q 0`, `q 1` and its height is `q 2`. -/
theorem IsWallChart.chart_apply (hψ : IsWallChart o W e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    (ψ q).1 ∈ e.source ∧ e (ψ q).1 0 = q 0 ∧ e (ψ q).1 1 = q 1 ∧ (ψ q).2 = q 2 := by
  have hF := hψ.isFibreChart
  have h1 : (ψ q).1 ∈ e.source := hF.proj_mem_source q
  refine ⟨h1, ?_, ?_, hψ.height q⟩
  · rw [← hψ.fibreInv_apply_zero h1, hF.fibreInv_apply]
  · rw [← hψ.fibreInv_apply_one h1, hF.fibreInv_apply]

/-- The coordinates, in the wall chart `ψ`, of the point of the core of the component `k` of the
family at the time `p.1` and the parameter `p.2`. -/
def coreCoord (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (C : ℝ → Fin n → ℝ × ℝ → S × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Fibred.fibreInv ψ (core (C p.1) (A p.1) k p.2)

/-- The times strictly between `0` and `1` and the parameters of the component `k` at which the
core point of the family lies over the open disc of radius `r` of the base chart. -/
def coreRegion (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m)
    (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ interior (coreDom (n := n) (m := m) k) ∧
    (core (C p.1) (A p.1) k p.2).1 ∈ e.source ∧ ‖e (core (C p.1) (A p.1) k p.2).1‖ < r}

/-- The region of the times and parameters over an open disc of the base chart is open. -/
theorem IsWallChart.isOpen_coreRegion (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) (r : ℝ) :
    IsOpen (coreRegion e C A k r) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨u, s⟩ ⟨hu, hs, hsrc, hr⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ => e (core (C p.1) (A p.1) k p.2).1) (u, s) :=
    (hψ.contDiffAt_chart_core_family hG k hs hsrc).continuousAt
  have hc1 : ContinuousAt (fun p : ℝ × ℝ => (core (C p.1) (A p.1) k p.2).1) (u, s) :=
    continuous_fst.continuousAt.comp (hG.contMDiffAt_core k hs).continuousAt
  filter_upwards [(isOpen_Ioo.prod isOpen_interior).mem_nhds
      (show ((u, s) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ interior (coreDom (n := n) (m := m) k) from
        ⟨hu, hs⟩),
    hc1.preimage_mem_nhds (e.open_source.mem_nhds hsrc),
    hc.norm.eventually (gt_mem_nhds hr)] with p hp1 hp2 hp3
  exact ⟨hp1.1, hp1.2, hp2, hp3⟩

/-- The coordinates of the cores are smooth functions of the time and the parameter over the
domain of the base chart. -/
theorem IsWallChart.contDiffOn_coreCoord (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => coreCoord ψ C A k p i) (coreRegion e C A k r) := by
  rintro ⟨u, s⟩ ⟨-, hs, hsrc, -⟩
  have h := hψ.contDiffAt_fibreInv_core hG hs hsrc
  exact ((contDiff_piLp_apply (p := 2) (i := i)).contDiffAt.comp (u, s) h).contDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **A height bump for a family.**  There is a smooth function of the height with compact
support which is `1` at the heights of all the points of the cores of a family of germs of
tangles, at the times of `[0, 1]`. -/
theorem IsTangleGermFamily.exists_heightBump (hG : IsTangleGermFamily I X C A) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        μ (core (C u) (A u) k s).2 = 1 := by
  have hbound : ∀ k : Fin n ⊕ Fin m, ∃ Z : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ coreDom (n := n) (m := m) k, |(core (C u) (A u) k s).2| ≤ Z := by
    intro k
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (core (C q.1) (A q.1) k q.2).2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuous_snd.comp_continuousOn ((hG.continuousOn_core k).mono
        (prod_mono (subset_univ _) (Icc_subset_coreDom k)))
    obtain ⟨Z, hZ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    refine ⟨Z, fun u hu s hs => ?_⟩
    obtain ⟨s₁, hs₁, hsame⟩ := exists_mem_Icc_sameParam k hs
    have h3 := hZ (u, s₁) ⟨hu, hs₁⟩
    rw [Real.norm_eq_abs] at h3
    rw [hsame.core_eq (hG.isTangleGerm hu)]
    exact h3
  choose Z hZ using hbound
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, ∀ k, Z k ≤ Z₀ :=
    ⟨_, fun k => le_ciSup (Set.finite_range Z).bddAbove k⟩
  have hrpos : 0 < |Z₀| + 1 := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨|Z₀| + 1, |Z₀| + 1 + 1, hrpos, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun u hu k s hs => ?_⟩
  refine b.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact ((hZ k u hu s hs).trans (hZ₀ k)).trans ((le_abs_self _).trans (by simp [b]))

/-! ### Derivatives of functions of the time and the parameter which agree near a point -/

/-- Two functions of `(u, s)` which agree near a point have there the same derivative in `s`,
the same second derivative in `s` and the same derivative in `u`. -/
theorem deriv_eq_of_eventuallyEq_prod {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    deriv (fun s => F (p.1, s)) p.2 = deriv (fun s => G (p.1, s)) p.2 ∧
      deriv (deriv fun s => F (p.1, s)) p.2 = deriv (deriv fun s => G (p.1, s)) p.2 ∧
      deriv (fun u => F (u, p.2)) p.1 = deriv (fun u => G (u, p.2)) p.1 := by
  have hs : Tendsto (fun s : ℝ => ((p.1, s) : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => ((p.1, s) : ℝ × ℝ)).tendsto
      p.2
  have hu : Tendsto (fun u : ℝ => ((u, p.2) : ℝ × ℝ)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const : Continuous fun u : ℝ => ((u, p.2) : ℝ × ℝ)).tendsto
      p.1
  have h1 : (fun s => F (p.1, s)) =ᶠ[𝓝 p.2] fun s => G (p.1, s) := hs.eventually h
  have h2 : (fun u => F (u, p.2)) =ᶠ[𝓝 p.1] fun u => G (u, p.2) := hu.eventually h
  exact ⟨h1.deriv_eq, h1.deriv.deriv_eq, h2.deriv_eq⟩

/-! ### Tangencies over the inner disc -/

/-- At a tangency with the wall of a core of the pencil `x + β (w₀ + w₁ y + w₂ h)`, where
`(x, y, h)` are the coordinates of a core of a family of germs of tangles, the derivatives of
`y` and of `h` along the core do not both vanish: the cores are immersed. -/
theorem IsWallChart.deriv_coreCoord_ne_zero (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {β : ℝ → ℝ} {w : ℝ × ℝ × ℝ} {k : Fin n ⊕ Fin m}
    {p : ℝ × ℝ} (hu : p.1 ∈ Icc (0 : ℝ) 1) (hs : p.2 ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core (C p.1) (A p.1) k p.2).1 ∈ e.source)
    (hGs : deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
      w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 = 0) :
    deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 ≠ 0 ∨
      deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨ha, hb⟩ := hcon
  have hne := hψ.deriv_fibreInv_core_ne_zero (hG.isTangleGerm hu) hs hsrc
  have hΓ : DifferentiableAt ℝ (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 := by
    by_contra hnd
    exact hne (deriv_zero_of_not_differentiableAt hnd)
  have hcomp : ∀ i : Fin 3,
      HasDerivAt (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t) i)
        (deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 i) p.2 := fun i => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := Fibred.fibreInv ψ
      (core (C p.1) (A p.1) k p.2))).comp_hasDerivAt p.2 hΓ.hasDerivAt
    exact h
  have ha' : deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 1 = 0 := by
    rw [← (hcomp 1).deriv]
    exact ha
  have hb' : deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 2 = 0 := by
    rw [← (hcomp 2).deriv]
    exact hb
  have hs0 : deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
      w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 =
      deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 0 + β p.1 *
        (w.2.1 * deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 1 +
          w.2.2 * deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 2) :=
    ((hcomp 0).add (((((hcomp 1).const_mul w.2.1).const_add w.1).add
      ((hcomp 2).const_mul w.2.2)).const_mul (β p.1))).deriv
  rw [hs0, ha', hb'] at hGs
  have h0' : deriv (fun t => Fibred.fibreInv ψ (core (C p.1) (A p.1) k t)) p.2 0 = 0 := by
    simpa using hGs
  refine hne ?_
  ext i
  fin_cases i
  · simpa using h0'
  · simpa using ha'
  · simpa using hb'

/-- **Tangencies over the inner disc are nondegenerate, for generic coefficients.**  Let the
first coordinate of the cores of `(K, L)` be, over the region of the open disc of radius `r`,
the pencil `x + β (w₀ + w₁ y + w₂ h)` of the coordinates `(x, y, h)` of the cores of `(C, A)`,
and let `w` be generic for this pencil.  Then a tangency of `(K, L)` with the wall in the region
is nondegenerate and crosses the wall with nonzero speed; and the derivatives of `y` and `h`
along the core do not both vanish there. -/
theorem IsWallChart.nondegenerate_of_mem_coreRegion (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) {K : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {L : ℝ → Fin m → ℝ × ℝ → S × ℝ} {β : ℝ → ℝ} {w : ℝ × ℝ × ℝ} {k : Fin n ⊕ Fin m} {r : ℝ}
    (hF : ∀ p ∈ coreRegion e C A k r, e (core (K p.1) (L p.1) k p.2).1 0 =
      coreCoord ψ C A k p 0 + β p.1 * (w.1 + w.2.1 * coreCoord ψ C A k p 1 +
        w.2.2 * coreCoord ψ C A k p 2))
    (hgen : ∀ p ∈ coreRegion e C A k r,
      coreCoord ψ C A k p 0 + β p.1 * (w.1 + w.2.1 * coreCoord ψ C A k p 1 +
        w.2.2 * coreCoord ψ C A k p 2) = 0 →
      deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
        w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 = 0 →
      (deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 ≠ 0 ∨
        deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 ≠ 0) →
      deriv (fun u => coreCoord ψ C A k (u, p.2) 0 + β u * (w.1 +
          w.2.1 * coreCoord ψ C A k (u, p.2) 1 + w.2.2 * coreCoord ψ C A k (u, p.2) 2)) p.1 ≠ 0 ∧
        deriv (deriv fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
          w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ coreRegion e C A k r) (ht : IsTangentAt e K L p.1 k p.2) :
    deriv (deriv fun s => e (core (K p.1) (L p.1) k s).1 0) p.2 ≠ 0 ∧
      deriv (fun u => e (core (K u) (L u) k p.2).1 0) p.1 ≠ 0 ∧
      (deriv (fun s => coreCoord ψ C A k (p.1, s) 1) p.2 ≠ 0 ∨
        deriv (fun s => coreCoord ψ C A k (p.1, s) 2) p.2 ≠ 0) := by
  have hFG : (fun q : ℝ × ℝ => e (core (K q.1) (L q.1) k q.2).1 0) =ᶠ[𝓝 p] fun q =>
      coreCoord ψ C A k q 0 + β q.1 * (w.1 + w.2.1 * coreCoord ψ C A k q 1 +
        w.2.2 * coreCoord ψ C A k q 2) := by
    filter_upwards [(hψ.isOpen_coreRegion hG k r).mem_nhds hp] with q hq using hF q hq
  obtain ⟨h1, h2, h3⟩ := deriv_eq_of_eventuallyEq_prod hFG
  have hG0 : coreCoord ψ C A k p 0 + β p.1 * (w.1 + w.2.1 * coreCoord ψ C A k p 1 +
      w.2.2 * coreCoord ψ C A k p 2) = 0 := by
    rw [← hF p hp]
    exact ht.2.1
  have hGs : deriv (fun s => coreCoord ψ C A k (p.1, s) 0 + β p.1 * (w.1 +
      w.2.1 * coreCoord ψ C A k (p.1, s) 1 + w.2.2 * coreCoord ψ C A k (p.1, s) 2)) p.2 = 0 := by
    rw [← h1]
    exact ht.2.2
  have hab := hψ.deriv_coreCoord_ne_zero hG (Ioo_subset_Icc_self hp.1) (interior_subset hp.2.1)
    hp.2.2.1 hGs
  obtain ⟨hu', hss'⟩ := hgen p hp hG0 hGs hab
  exact ⟨by rw [h2]; exact hss', by rw [h3]; exact hu', hab⟩

end Skein.KRel
