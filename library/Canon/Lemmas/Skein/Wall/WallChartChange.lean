/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallFinite
import Canon.Lemmas.Skein.Fibred.Fragmentation

/-!
# Change of wall charts

Transversality of the cores of a germ of a tangle to a wall is read in the wall charts
(`Skein.KRel.IsCoreTransverse`).  It does not depend on the wall chart: the change of coordinates
between two wall charts maps the plane `x = 0` to itself, so its first coordinate has zero
differential along that plane, and the velocity of the first coordinate of a core at a wall
point in one chart is a multiple of its velocity in the other.

## Main results

* `Skein.KRel.IsWallChart.mem_range_iff`: the image of a wall chart is the set of the points
  over the domain of its base chart.
* `Skein.KRel.IsWallChart.contMDiffAt_core`: the cores of a germ of a tangle are smooth at the
  parameters whose points lie over the domain of a wall chart.
* `Skein.KRel.IsWallChart.translate`: a wall chart translated along the wall is a wall chart.
* `Skein.KRel.IsWallChart.deriv_ne_zero_of_deriv_ne_zero`: transversality at a wall point in one
  wall chart gives transversality in every wall chart at that point.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

namespace IsWallChart

variable {e e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- A wall chart in coordinates: the point over `e⁻¹ (x, y)` at the height `z`. -/
theorem apply_eq (hψ : IsWallChart o W e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    ψ q = (e.symm !₂[q 0, q 1], q 2) :=
  Prod.ext (hψ.isFibreChart.proj q) (hψ.height q)

/-- The image of a wall chart is the set of the points over the domain of its base chart. -/
theorem mem_range_iff (hψ : IsWallChart o W e ψ) {x : S × ℝ} :
    x ∈ range ψ ↔ x.1 ∈ e.source := by
  constructor
  · rintro ⟨q, rfl⟩
    exact hψ.isFibreChart.proj_mem_source q
  · intro hx
    refine ⟨!₂[e x.1 0, e x.1 1, x.2], ?_⟩
    have h1 : (!₂[(!₂[e x.1 0, e x.1 1, x.2] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[e x.1 0, e x.1 1, x.2] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2))
        = e x.1 := by
      ext i
      fin_cases i <;> simp
    rw [hψ.apply_eq, h1, e.left_inv hx]
    rfl

/-- Over the domain of the base chart of a wall chart, the first coordinate of the base chart is
the first coordinate of the inverse of the wall chart. -/
theorem chart_fst_apply_zero (hψ : IsWallChart o W e ψ) {x : S × ℝ} (hx : x.1 ∈ e.source) :
    e x.1 0 = Fibred.fibreInv ψ x 0 := by
  rw [hψ.isFibreChart.chart_proj_fibreInv (hψ.mem_range_iff.2 hx),
    Reidemeister.shadowL_apply_zero]

/-- The core of a component of a germ of a tangle is smooth at a parameter whose point lies over
the domain of a wall chart. -/
theorem contMDiffAt_core (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (core c a k) s := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  rcases k with i | j
  · exact ((hg.closed.1 i).comp hι).contMDiffAt
  · have hs' := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
    have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) Filter.univ_mem
    exact ContMDiffAt.comp (g := a j) s ((hg.contMDiffOn j).contMDiffAt hnhds) hι.contMDiffAt

/-- **A wall chart translated along the wall is a wall chart.** -/
theorem translate (hψ : IsWallChart o W e ψ) (y : ℝ) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ e'.source = e.source ∧
      ∀ x ∈ e.source, e' x = e x - !₂[0, y] := by
  refine ⟨e.transHomeomorph (Homeomorph.addRight (-!₂[0, y])),
    fun q => ψ (q + Fibred.planeLift !₂[0, y]),
    ⟨hψ.isFibreChart.translate !₂[0, y], fun q => ?_, fun x hx => ?_⟩, rfl,
    fun x _ => (sub_eq_add_neg _ _).symm⟩
  · rw [hψ.height]
    simp [Fibred.planeLift]
  · rw [hψ.mem_wall_iff x hx]
    change e x 0 = 0 ↔ (e x + -!₂[0, y]) 0 = 0
    simp

/-- **Transversality to the wall is read in one wall chart.**  If the first coordinate of the
shadow of a core has nonzero derivative at a wall point in one wall chart, it has in every wall
chart whose domain contains the point. -/
theorem deriv_ne_zero_of_deriv_ne_zero (hψ : IsWallChart o W e ψ) (hψ' : IsWallChart o W e' ψ')
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source)
    (hsrc' : (core c a k s).1 ∈ e'.source) (h0 : e (core c a k s).1 0 = 0)
    (hd : deriv (fun s' => e (core c a k s').1 0) s ≠ 0) :
    deriv (fun s' => e' (core c a k s').1 0) s ≠ 0 := by
  have hF := hψ.isFibreChart
  have hF' := hψ'.isFibreChart
  have hr : core c a k s ∈ range ψ := hψ.mem_range_iff.2 hsrc
  have hr' : core c a k s ∈ range ψ' := hψ'.mem_range_iff.2 hsrc'
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (core c a k) s :=
    hψ.contMDiffAt_core hg hs hsrc
  -- the core read in the second wall chart
  obtain ⟨hΓ', -⟩ := hF'.deriv_chart_shadow hγ hr'
  have hΓd' : HasDerivAt (fun t => Fibred.fibreInv ψ' (core c a k t))
      (deriv (fun t => Fibred.fibreInv ψ' (core c a k t)) s) s :=
    (hΓ'.differentiableAt (by simp)).hasDerivAt
  have hev : ∀ᶠ t in 𝓝 s, core c a k t ∈ range ψ :=
    hγ.continuousAt.preimage_mem_nhds (hF.isOpen_range.mem_nhds hr)
  have hev' : ∀ᶠ t in 𝓝 s, core c a k t ∈ range ψ' :=
    hγ.continuousAt.preimage_mem_nhds (hF'.isOpen_range.mem_nhds hr')
  -- the first coordinate of the change of charts is differentiable at the wall point
  have hT : DifferentiableAt ℝ (fun Q => Fibred.fibreInv ψ (ψ' Q) 0)
      (Fibred.fibreInv ψ' (core c a k s)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun Q => Fibred.fibreInv ψ (ψ' Q)) (Fibred.fibreInv ψ' (core c a k s)) := by
      refine ContMDiffAt.comp _ ?_ hF'.contMDiff.contMDiffAt
      rw [hF'.apply_fibreInv hr']
      exact hF.contMDiffAt_fibreInv hr
    have h2 : DifferentiableAt ℝ (fun Q => Fibred.fibreInv ψ (ψ' Q))
        (Fibred.fibreInv ψ' (core c a k s)) :=
      (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
    exact (EuclideanSpace.proj (0 : Fin 3)).differentiableAt.comp _ h2
  -- the wall point lies on the plane `x = 0` of the second chart
  have hQ0 : Fibred.fibreInv ψ' (core c a k s) 0 = 0 := by
    rw [← hψ'.chart_fst_apply_zero hsrc']
    exact (hψ'.mem_wall_iff _ hsrc').1 ((hψ.mem_wall_iff _ hsrc).2 h0)
  -- the first coordinate of the change of charts vanishes on the plane `x = 0`
  have hzero : ∀ Q : EuclideanSpace ℝ (Fin 3), Q 0 = 0 → ψ' Q ∈ range ψ →
      Fibred.fibreInv ψ (ψ' Q) 0 = 0 := by
    intro Q hQ hQr
    have hsQ : (ψ' Q).1 ∈ e.source := hψ.mem_range_iff.1 hQr
    have hsQ' : (ψ' Q).1 ∈ e'.source := hψ'.mem_range_iff.1 (mem_range_self Q)
    rw [← hψ.chart_fst_apply_zero hsQ]
    refine (hψ.mem_wall_iff _ hsQ).1 ((hψ'.mem_wall_iff _ hsQ').2 ?_)
    rw [hψ'.chart_fst_apply_zero hsQ', hF'.fibreInv_apply, hQ]
  -- hence its differential vanishes on the vectors of the plane `x = 0`
  have hker : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      fderiv ℝ (fun Q => Fibred.fibreInv ψ (ψ' Q) 0) (Fibred.fibreInv ψ' (core c a k s)) v
        = 0 := by
    intro v hv
    have hline : HasDerivAt (fun τ : ℝ => Fibred.fibreInv ψ' (core c a k s) + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add
        (Fibred.fibreInv ψ' (core c a k s))
    have hcomp : HasDerivAt
        (fun τ : ℝ => Fibred.fibreInv ψ (ψ' (Fibred.fibreInv ψ' (core c a k s) + τ • v)) 0)
        (fderiv ℝ (fun Q => Fibred.fibreInv ψ (ψ' Q) 0) (Fibred.fibreInv ψ' (core c a k s)) v)
        0 :=
      hT.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hcont : ContinuousAt
        (fun τ : ℝ => ψ' (Fibred.fibreInv ψ' (core c a k s) + τ • v)) 0 :=
      hF'.contMDiff.continuous.continuousAt.comp hline.continuousAt
    have hmem : ψ' (Fibred.fibreInv ψ' (core c a k s) + (0 : ℝ) • v) ∈ range ψ := by
      rw [zero_smul, add_zero, hF'.apply_fibreInv hr']
      exact hr
    have hev0 : (fun τ : ℝ =>
        Fibred.fibreInv ψ (ψ' (Fibred.fibreInv ψ' (core c a k s) + τ • v)) 0) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hcont.preimage_mem_nhds (hF.isOpen_range.mem_nhds hmem)] with τ hτ
      exact hzero _ (by simp [hQ0, hv]) hτ
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev0)
  -- the first coordinates of the shadow of the core in the two charts
  have hx : (fun s' => e (core c a k s').1 0) =ᶠ[𝓝 s] fun t =>
      Fibred.fibreInv ψ (ψ' (Fibred.fibreInv ψ' (core c a k t))) 0 := by
    filter_upwards [hev, hev'] with t ht ht'
    rw [hF'.apply_fibreInv ht']
    exact hψ.chart_fst_apply_zero (hψ.mem_range_iff.1 ht)
  have hx' : (fun s' => e' (core c a k s').1 0) =ᶠ[𝓝 s] fun t =>
      EuclideanSpace.proj (0 : Fin 3) (Fibred.fibreInv ψ' (core c a k t)) := by
    filter_upwards [hev'] with t ht'
    exact hψ'.chart_fst_apply_zero (hψ'.mem_range_iff.1 ht')
  have h1 : HasDerivAt
      (fun t => EuclideanSpace.proj (0 : Fin 3) (Fibred.fibreInv ψ' (core c a k t)))
      (EuclideanSpace.proj (0 : Fin 3) (deriv (fun t => Fibred.fibreInv ψ' (core c a k t)) s))
      s := by
    have h := (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hΓd'
    exact h
  have h2 : HasDerivAt (fun t => Fibred.fibreInv ψ (ψ' (Fibred.fibreInv ψ' (core c a k t))) 0)
      (fderiv ℝ (fun Q => Fibred.fibreInv ψ (ψ' Q) 0) (Fibred.fibreInv ψ' (core c a k s))
        (deriv (fun t => Fibred.fibreInv ψ' (core c a k t)) s)) s := by
    have h := hT.hasFDerivAt.comp_hasDerivAt s hΓd'
    exact h
  intro hd'
  apply hd
  rw [hx.deriv_eq, h2.deriv]
  refine hker _ ?_
  rw [hx'.deriv_eq, h1.deriv] at hd'
  exact hd'

end IsWallChart

end Skein.KRel
