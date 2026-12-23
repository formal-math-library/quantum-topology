/-
Pieces of the compactified configurations.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Chart
import Canon.Lemmas.Manifold.CompactConfigurations.Placement
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Pieces of the compactified configurations

Let `M` be a three-manifold.  A piece of the compactified space of `m` points of `M` is given by a
nested family with fixed screens, charts of `M` in which the points are seen and coordinates in the
quadrant.

## Main definitions

* `Manifold.ConfigurationPiece m M`: the data of a piece.
* `Manifold.ConfigurationPiece.points`: the configuration with given coordinates.
* `Manifold.ConfigurationPiece.domain`: the coordinates that belong to the piece.

## Main results

* `Manifold.ConfigurationPiece.exists_pointGap`: in any chart the difference of two points is the
  product of their common scales times a smooth vector that is not zero.
-/

open Set Filter Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]

/-- The data of a piece of the compactified configurations: a nested family with fixed screens,
charts of `M` for the points and coordinates in the quadrant. -/
structure ConfigurationPiece (m : ℕ) (M : Type u) where
  /-- The family of sets with its screens. -/
  family : ScreenFamily m
  /-- The centres of the charts. -/
  base : Fin m → M
  /-- The points of a set of the family are seen in one chart. -/
  base_eq : ∀ S ∈ family.sets, ∀ i ∈ S, ∀ j ∈ S, base i = base j
  /-- The coordinates. -/
  chart : family.Chart

namespace ConfigurationPiece

variable (P : ConfigurationPiece m M)

/-- The points of the configuration with given coordinates. -/
def points (z : EuclideanSpace ℝ (Fin (3 * m))) (i : Fin m) : M :=
  (extChartAt (𝓡 3) (P.base i)).symm (placement (P.chart.toFun z) i)

/-- The coordinates that belong to the piece: no scale but those of the family may vanish, and the
points stay apart from each other except for their common scales. -/
def domain : Set (EuclideanSpace ℝ (Fin (3 * m))) :=
  {z | (∀ k ∉ range P.chart.face, 0 < z k) ∧
    (∀ i, placement (P.chart.toFun z) i ∈ (extChartAt (𝓡 3) (P.base i)).target) ∧
    ∀ i k, i ≠ k → (P.base i = P.base k → placementGap (P.chart.toFun z) i k ≠ 0) ∧
      (P.base i ≠ P.base k → P.points z i ≠ P.points z k)}

variable {P} {z₀ : EuclideanSpace ℝ (Fin (3 * m))}

variable [IsManifold (𝓡 3) ∞ M]

/-- The points depend smoothly on the coordinates. -/
theorem contMDiffAt_points {i : Fin m}
    (h : placement (P.chart.toFun z₀) i ∈ (extChartAt (𝓡 3) (P.base i)).target) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (3 * m))) (𝓡 3) ∞ (P.points · i) z₀ :=
  ((contMDiffOn_extChartAt_symm (n := ∞) (P.base i)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds h)).comp z₀
      ((contDiff_placement i).comp P.chart.contDiff_toFun).contMDiff.contMDiffAt

/-- A point read in a chart depends smoothly on the coordinates. -/
theorem contDiffAt_extChartAt_points {i : Fin m} {c : M}
    (h : placement (P.chart.toFun z₀) i ∈ (extChartAt (𝓡 3) (P.base i)).target)
    (hc : P.points z₀ i ∈ (chartAt E3 c).source) :
    ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 3) c (P.points z i)) z₀ :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hc).comp z₀ (contMDiffAt_points h))

/-- So it does nearby. -/
theorem eventually_contDiffAt_extChartAt_points {i : Fin m} {c : M}
    (h : placement (P.chart.toFun z₀) i ∈ (extChartAt (𝓡 3) (P.base i)).target)
    (hc : P.points z₀ i ∈ (chartAt E3 c).source) :
    ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 3) c (P.points z i)) z := by
  have h1 : ContDiff ℝ ∞ fun z => placement (P.chart.toFun z) i :=
    (contDiff_placement i).comp P.chart.contDiff_toFun
  filter_upwards [h1.continuous.continuousAt.eventually ((isOpen_extChartAt_target _).mem_nhds h),
    (contMDiffAt_points h).continuousAt.eventually ((chartAt E3 c).open_source.mem_nhds hc)]
    with z hz1 hz2
  exact contDiffAt_extChartAt_points hz1 hz2

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the points of one chart have no common scale zero, they are apart. -/
theorem points_ne {i k : Fin m} (hz : z₀ ∈ P.domain) (hik : i ≠ k)
    (h : commonScale (P.chart.toFun z₀).2.2 {i, k} ≠ 0) : P.points z₀ i ≠ P.points z₀ k := by
  by_cases hb : P.base i = P.base k
  · intro he
    have h1 := hz.2.1 i
    rw [points, points, hb] at he
    rw [hb] at h1
    have h2 := (extChartAt (𝓡 3) (P.base k)).symm.injOn h1 (hz.2.1 k) he
    refine smul_ne_zero h ((hz.2.2 i k hik).1 hb) ?_
    rw [← ScreenFamily.placement_sub_placement (P.chart.isCoordinates z₀), h2, sub_self]
  · exact (hz.2.2 i k hik).2 hb

/-- **The difference of two points in a chart** is the product of their common scales times a smooth
vector that is not zero. -/
theorem exists_pointGap {i k : Fin m} {c : M} (hz : z₀ ∈ P.domain) (hik : i ≠ k)
    (hi : P.points z₀ i ∈ (chartAt E3 c).source) (hk : P.points z₀ k ∈ (chartAt E3 c).source) :
    ∃ E : EuclideanSpace ℝ (Fin (3 * m)) → E3, E z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ E z ∧
      extChartAt (𝓡 3) c (P.points z i) - extChartAt (𝓡 3) c (P.points z k) =
        commonScale (P.chart.toFun z).2.2 {i, k} • E z := by
  set r : EuclideanSpace ℝ (Fin (3 * m)) → ℝ := fun z => commonScale (P.chart.toFun z).2.2 {i, k}
  have hr : ContDiff ℝ ∞ r := (contDiff_commonScale _).comp
    (contDiff_snd.comp (contDiff_snd.comp P.chart.contDiff_toFun))
  by_cases hr0 : r z₀ = 0
  swap
  · have hsm : ∀ l, P.points z₀ l ∈ (chartAt E3 c).source →
        ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (fun z => extChartAt (𝓡 3) c (P.points z l)) z := fun l hl =>
      eventually_contDiffAt_extChartAt_points (hz.2.1 l) hl
    refine ⟨fun z => (r z)⁻¹ • (extChartAt (𝓡 3) c (P.points z i) -
      extChartAt (𝓡 3) c (P.points z k)), smul_ne_zero (inv_ne_zero hr0) (sub_ne_zero.2 fun e =>
        points_ne hz hik hr0 ((extChartAt (𝓡 3) c).injOn ?_ ?_ e)), ?_⟩
    · rwa [extChartAt_source]
    · rwa [extChartAt_source]
    · filter_upwards [hsm i hi, hsm k hk, hr.continuous.continuousAt.eventually_ne hr0]
        with z h1 h2 h3
      exact ⟨(hr.contDiffAt.inv h3).smul (h1.sub h2), (smul_inv_smul₀ h3 _).symm⟩
  -- the two points have a common scale that is zero
  have hb : P.base i = P.base k := by
    by_contra hb
    refine one_ne_zero ((Finset.prod_eq_one fun T _ => if_neg fun h => hb ?_).symm.trans hr0)
    exact P.base_eq T.1 T.2 i (h (by simp)) k (h (by simp))
  set φ := extChartAt (𝓡 3) (P.base k)
  set ψ := extChartAt (𝓡 3) c
  set p := fun z => placement (P.chart.toFun z) k
  set D := fun z => placementGap (P.chart.toFun z) i k
  have hp : ContDiff ℝ ∞ p := (contDiff_placement k).comp P.chart.contDiff_toFun
  have hD : ContDiff ℝ ∞ D := (contDiff_placementGap i k).comp P.chart.contDiff_toFun
  have hpi : ∀ z, placement (P.chart.toFun z) i = p z + r z • D z := fun z =>
    sub_eq_iff_eq_add'.1 (ScreenFamily.placement_sub_placement (P.chart.isCoordinates z) i k)
  have hpt : p z₀ ∈ φ.target := hz.2.1 k
  have hks : φ.symm (p z₀) ∈ ψ.source := by
    rw [extChartAt_source]
    exact hk
  -- the change of charts
  have hnear : ∀ᶠ x in 𝓝 (p z₀), x ∈ φ.target ∧ φ.symm x ∈ ψ.source :=
    Eventually.and ((isOpen_extChartAt_target _).mem_nhds hpt)
      (((continuousOn_extChartAt_symm _).continuousAt
        ((isOpen_extChartAt_target _).mem_nhds hpt)).eventually
          ((isOpen_extChartAt_source _).mem_nhds hks))
  have hg : ∀ᶠ x in 𝓝 (p z₀), ContDiffAt ℝ ∞ (ψ ∘ φ.symm) x := hnear.mono fun x hx => by
    have h1 : φ.symm x ∈ (chartAt E3 c).source := by
      rw [← extChartAt_source (𝓡 3)]
      exact hx.2
    exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' h1).comp x
      ((contMDiffOn_extChartAt_symm (n := ∞) _).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds hx.1)))
  obtain ⟨H, W, hH, hWo, haW, h1, h2⟩ := Hadamard.exists_twoPointQuotient (a := p z₀)
    (g := fun x : E3 × E3 => (ψ ∘ φ.symm) x.2)
    (((continuous_snd.tendsto (p z₀, p z₀)).eventually hg).mono fun x hx =>
      hx.comp x contDiffAt_snd)
  have hE : ContDiff ℝ ∞ fun z => H (p z, r z, D z) := hH.comp (hp.prodMk (hr.prodMk hD))
  refine ⟨fun z => H (p z, r z, D z), ?_, ?_⟩
  · have hinv : ∀ᶠ x in 𝓝 (p z₀), (φ ∘ ψ.symm) ((ψ ∘ φ.symm) x) = x := hnear.mono fun x hx => by
      rw [Function.comp_apply, Function.comp_apply, ψ.left_inv hx.2, φ.right_inv hx.1]
    have hd : DifferentiableAt ℝ (φ ∘ ψ.symm) ((ψ ∘ φ.symm) (p z₀)) := by
      have h3 : ψ.symm ((ψ ∘ φ.symm) (p z₀)) ∈ (chartAt E3 (P.base k)).source := by
        rw [Function.comp_apply, ψ.left_inv hks, ← extChartAt_source (𝓡 3)]
        exact φ.map_target hpt
      exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (n := ∞) h3).comp _
        ((contMDiffOn_extChartAt_symm (n := ∞) _).contMDiffAt
          ((isOpen_extChartAt_target _).mem_nhds (ψ.map_source hks))))).differentiableAt (by simp)
    have hcomp := (hd.hasFDerivAt.comp (p z₀)
      (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (f₁ := id) (hinv.mono fun x hx => hx.symm)
    have hid := hcomp.unique (hasFDerivAt_id _)
    intro h0
    refine (hz.2.2 i k hik).1 hb ?_
    have h3 : fderiv ℝ (ψ ∘ φ.symm) (p z₀) (D z₀) = 0 := by
      rw [← h2 (p z₀) (D z₀) haW, ← hr0]
      exact h0
    have h4 := DFunLike.congr_fun hid (D z₀)
    rw [ContinuousLinearMap.comp_apply, h3, map_zero] at h4
    exact h4.symm
  · have hW1 : ∀ᶠ z in 𝓝 z₀, (p z, p z) ∈ W :=
      (hp.continuous.prodMk hp.continuous).continuousAt.eventually (hWo.mem_nhds haW)
    have hW2 : ∀ᶠ z in 𝓝 z₀, (p z, p z + r z • D z) ∈ W := by
      refine (hp.continuous.prodMk (hp.continuous.add
        (hr.continuous.smul hD.continuous))).continuousAt.eventually (hWo.mem_nhds ?_)
      show (p z₀, p z₀ + r z₀ • D z₀) ∈ W
      rwa [hr0, zero_smul, add_zero]
    filter_upwards [hW1, hW2] with z hz1 hz2
    refine ⟨hE.contDiffAt, ?_⟩
    rw [h1 _ _ _ hz1 hz2, points, points, hb, hpi]
    rfl

end ConfigurationPiece

end Manifold

end
