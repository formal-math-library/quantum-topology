/-
Lemmas only: the boundary near a hyperbolic crossing moved to the standard crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Nearby

/-!
# The raised boundary

In each window a nearby boundary runs along the line `X = ± Θ` at the height of its branch, with
`Θ` increasing.  Inside `|Θ| ≤ 3 μ` its height is moved, along the stages `u`, to the hills of the
standard crossing of scale `μ`.

## Main definitions

* `SkeinsOnBranes.HyperbolicData.Reference.windowCoord`: the coordinate `Θ`.
* `SkeinsOnBranes.HyperbolicData.Reference.raisedBoundary`: the moved boundary.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.eventually_windowCoord`: `Θ` is near the coordinate of
  the window and increases.
* `SkeinsOnBranes.HyperbolicData.Reference.eventually_contMDiff_raisedBoundary`: smoothness.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- The point over `Θ` of the line `w` at the stage `u` of the move at scale `μ`. -/
def raisedPoint (ζ μ g u : ℝ) (w : Fin 2) (Θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (strandSign w * Θ) Θ (μ * raised ζ (g / μ) u w (Θ / μ))

/-- The level scales. -/
theorem mul_level_div {μ : ℝ} (hμ : μ ≠ 0) (g : ℝ) (w : Fin 2) :
    μ * level (g / μ) w = level g w := by
  fin_cases w <;> simp [level, mul_div_cancel₀ _ hμ]

/-- Nothing is moved at the stage `0`. -/
theorem raisedPoint_stage_zero {μ : ℝ} (hμ : μ ≠ 0) (ζ g : ℝ) (w : Fin 2) (Θ : ℝ) :
    raisedPoint ζ μ g 0 w Θ = point (strandSign w * Θ) Θ (level g w) := by
  rw [raisedPoint, raised_stage_zero, mul_level_div hμ]

/-- Nothing is moved away from the crossing. -/
theorem raisedPoint_of_le {μ : ℝ} (hμ : 0 < μ) (ζ g u : ℝ) (w : Fin 2) {Θ : ℝ}
    (h : 3 * μ ≤ |Θ|) : raisedPoint ζ μ g u w Θ = point (strandSign w * Θ) Θ (level g w) := by
  rw [raisedPoint, raised_of_three_le _ _ _ _
    (by rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]; exact h), mul_level_div hμ.ne']

/-- The moved points depend smoothly on parameter, stage and coordinate. -/
theorem contDiff_raisedPoint (ζ μ : ℝ) (w : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => raisedPoint ζ μ p.1 p.2.1 w p.2.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [raisedPoint, point] using contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  · simp only [raisedPoint, point, PiLp.toLp_apply]
    exact contDiff_snd.comp contDiff_snd
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        μ * raised ζ (p.1 / μ) p.2.1 w (p.2.2 / μ) :=
      contDiff_const.mul ((contDiff_raised ζ w).comp ((contDiff_fst.div_const μ).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).div_const μ))))
    simpa [raisedPoint, point] using h

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData.Reference

/-- The coordinate along the branch of the point of a nearby boundary at the coordinate `θ` of a
window. -/
def windowCoord (R : d.Reference) (t : ℝ) (a : Fin R.count → ℝ → ℝ × ℂ) (w : Fin 2) (θ : ℝ) : ℝ :=
  d.coords t (SolidTorus.cover (a (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) 1

/-- A nearby boundary with its heights moved in the windows, at the stage `p.2` and the parameter
`p.1`. -/
def raisedBoundary (R : d.Reference) (ζ μ t : ℝ) (a : Fin R.count → ℝ → ℝ × ℂ) :
    Fin R.count → ℝ × ℝ → Circle × ℂ :=
  R.wins.glue (fun i p => SolidTorus.cover (a i p.1))
    fun w p => d.chart t (raisedPoint ζ μ (d.param t) p.2 w (R.windowCoord t a w p.1))

variable (R : d.Reference)

/-- The coordinate along the branch converges with its derivative. -/
theorem tendsto_windowCoord (hγ : Continuous γ) (w : Fin 2) {θ₀ : ℝ} (hθ₀ : |θ₀| < R.wins.half) :
    Tendsto (fun q : (ℝ × (Fin R.count → ℝ → ℝ × ℂ)) × ℝ =>
        (R.windowCoord q.1.1 q.1.2 w q.2, deriv (R.windowCoord q.1.1 q.1.2 w) q.2))
      (R.nearby ×ˢ 𝓝 θ₀) (𝓝 (θ₀, 1)) := by
  have hτ : Tendsto Prod.fst R.nearby (𝓝[d.times] t₀) :=
    R.tendsto_fst_nearby.mono_right (nhdsWithin_mono _ sdiff_subset)
  have haff : ContDiff ℝ ∞ fun θ => R.wins.pos w + R.wins.speed w * θ :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  obtain ⟨hin, hlim⟩ := d.tendsto_coords hτ hγ
    (f := fun (q : ℝ × (Fin R.count → ℝ → ℝ × ℂ)) θ =>
      q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))
    (f₀ := fun θ => R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))
    ((R.contDiff_core (R.wins.idx w)).comp haff)
    ((R.eventually_isNearby one_pos).mono fun q hq => (hq.contDiff _).comp haff)
    (R.tendsto_nearby_window w θ₀) (R.map_core_window_mem w hθ₀.le).1
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  have h0 : deriv (fun θ => d.coords t₀ (SolidTorus.cover
      (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)))) θ₀ 1 = 1 := by
    have hev : (fun θ => d.coords t₀ (SolidTorus.cover
        (R.core (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)))) =ᶠ[𝓝 θ₀]
        fun θ => point (strandSign w * θ) θ 0 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hθ₀] with θ hθ
      exact (R.map_core_window_mem w (le_of_lt hθ)).2
    have hd : HasDerivAt (fun θ : ℝ => point (strandSign w * θ) θ 0)
        (point (strandSign w) 1 0) θ₀ := by
      have h := (hasDerivAt_id θ₀).smul_const (point (strandSign w) 1 0)
      simp only [smul_point, id_eq, one_mul, mul_zero] at h
      simpa [mul_comm] using h
    rw [hev.deriv_eq, hd.deriv]
    simp [point]
  have hθ := (P.continuous.tendsto _).comp hlim.fst_nhds
  have hd := (P.continuous.tendsto _).comp hlim.snd_nhds
  rw [(R.map_core_window_mem w hθ₀.le).2] at hθ
  refine Tendsto.prodMk_nhds (by simpa [P, point, windowCoord, Function.comp_def] using hθ) ?_
  simp only [P, Function.comp_def, PiLp.proj_apply, h0] at hd
  refine hd.congr' ?_
  filter_upwards [hin, (R.eventually_isNearby one_pos).prod_inl (𝓝 θ₀),
    (R.eventually_times).prod_inl (𝓝 θ₀)] with q hq hn ht
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords q.1.1)
      (SolidTorus.cover (q.1.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * q.2))) :=
    contMDiffAt_coords ht.1 hq
  have h2 : DifferentiableAt ℝ (fun θ => d.coords q.1.1 (SolidTorus.cover
      (q.1.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)))) q.2 :=
    ((ContMDiffAt.comp (f := fun θ => SolidTorus.cover
        (q.1.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))) q.2 h1
      (SolidTorus.contMDiff_cover.contMDiffAt.comp q.2
        ((hn.contDiff (R.wins.idx w)).comp haff).contMDiff.contMDiffAt)).mdifferentiableAt
        (by simp)).differentiableAt
  exact (P.hasFDerivAt.comp_hasDerivAt q.2 h2.hasDerivAt).deriv.symm

/-- The coordinate along the branch is near the coordinate of the window and increases. -/
theorem eventually_windowCoord (hγ : Continuous γ) {a δ : ℝ} (ha : a < R.wins.half) (hδ : 0 < δ) :
    ∀ᶠ q in R.nearby, ∀ (w : Fin 2), ∀ θ ∈ Icc (-a) a,
      |R.windowCoord q.1 q.2 w θ - θ| < δ ∧ 0 < deriv (R.windowCoord q.1 q.2 w) θ := by
  refine eventually_all.2 fun w => eventually_forall_mem_of_isCompact isCompact_Icc fun θ₀ hθ₀ => ?_
  have h := R.tendsto_windowCoord hγ w ((abs_le.2 hθ₀).trans_lt ha)
  have h1 := (h.fst_nhds.sub (tendsto_snd (f := R.nearby) (g := 𝓝 θ₀))).abs
  rw [sub_self, abs_zero] at h1
  exact ((h1.eventually (Iio_mem_nhds hδ)).and (h.snd_nhds.eventually (Ioi_mem_nhds one_pos))).mono
    (fun q hq => ⟨hq.1, hq.2⟩) |>.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

/-- The coordinate along the branch is near the coordinate of the window up to its ends. -/
theorem eventually_abs_windowCoord_sub (hγ : Continuous γ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in R.nearby, ∀ (w : Fin 2), ∀ θ ∈ Icc (-R.wins.half) R.wins.half,
      |R.windowCoord q.1 q.2 w θ - θ| < δ := by
  have hτ : Tendsto Prod.fst R.nearby (𝓝[d.times] t₀) :=
    R.tendsto_fst_nearby.mono_right (nhdsWithin_mono _ sdiff_subset)
  refine eventually_all.2 fun w => eventually_forall_mem_of_isCompact isCompact_Icc fun θ₀ hθ₀ => ?_
  have h := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).tendsto _).comp
    (d.tendsto_coords_value hτ hγ
      (f := fun (q : ℝ × (Fin R.count → ℝ → ℝ × ℂ)) θ =>
        q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ))
      (R.tendsto_nearby_window w θ₀).fst_nhds (R.map_core_window_mem w (abs_le.2 hθ₀)).1).2
  rw [(R.map_core_window_mem w (abs_le.2 hθ₀)).2] at h
  have h1 := (h.sub (tendsto_snd (f := R.nearby) (g := 𝓝 θ₀))).abs
  simp only [point, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self,
    abs_zero] at h1
  exact (h1.eventually (Iio_mem_nhds hδ)).filter_mono
    (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

/-- At the stage `0`, and away from the windows of radius `4 μ`, nothing is moved. -/
theorem eventually_raisedBoundary_eq (hγ : Continuous γ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ q in R.nearby,
      (∀ k x, R.raisedBoundary ζ μ q.1 q.2 k (x, 0) = SolidTorus.cover (q.2 k x)) ∧
      ∀ (w : Fin 2) θ u, 4 * μ ≤ |θ| → |θ| ≤ R.wins.half →
        d.chart q.1 (raisedPoint ζ μ (d.param q.1) u w (R.windowCoord q.1 q.2 w θ)) =
          SolidTorus.cover (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)) := by
  filter_upwards [R.eventually_window hγ, R.eventually_times, R.eventually_isNearby one_pos,
    R.eventually_abs_windowCoord_sub hγ hμ] with
    q hwin ht hn hΘ
  obtain ⟨hqt, -⟩ := ht
  have hval : ∀ (w : Fin 2) θ, |θ| ≤ R.wins.half →
      d.chart q.1 (point (strandSign w * R.windowCoord q.1 q.2 w θ) (R.windowCoord q.1 q.2 w θ)
        (level (d.param q.1) w)) =
      SolidTorus.cover (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)) := fun w θ hθ => by
    obtain ⟨hdom, hpt⟩ := hwin w θ (abs_le.1 hθ)
    rw [windowCoord, ← hpt]
    exact chart_coords hqt hdom
  refine ⟨fun k x => ?_, fun w θ u hθ hθ' => ?_⟩
  · by_cases h : ∃ w, R.wins.Mem R.wins.half w k x
    · obtain ⟨w, hw⟩ := h
      obtain ⟨m, hm⟩ := R.wins.exists_eq_coord w x
      rw [raisedBoundary, R.wins.glue_of_mem hw]
      dsimp only
      rw [raisedPoint_stage_zero hμ.ne', hval w _ hw.2.le, hw.1]
      conv_rhs => rw [hm]
      exact (cover_add_int (hn.periodic k) _ m).symm
    · push Not at h
      rw [raisedBoundary, R.wins.glue_of_notMem h]
  · have h := hΘ w θ (abs_le.1 hθ')
    have h3 : 3 * μ ≤ |R.windowCoord q.1 q.2 w θ| := by
      have := abs_sub_abs_le_abs_sub θ (R.windowCoord q.1 q.2 w θ)
      rw [abs_sub_comm] at h
      linarith
    rw [raisedPoint_of_le hμ _ _ _ _ h3]
    exact hval w θ hθ' 

/-- The moved boundary is smooth. -/
theorem eventually_contMDiff_raisedBoundary (hγ : Continuous γ) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hle : 4 * μ < R.wins.half) :
    ∀ᶠ q in R.nearby, ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (R.raisedBoundary ζ μ q.1 q.2 k) := by
  filter_upwards [R.eventually_raisedBoundary_eq hγ ζ hμ, R.eventually_window hγ,
    R.eventually_times, R.eventually_isNearby one_pos] with q hf hwin ht hn k
  obtain ⟨-, hfar⟩ := hf
  obtain ⟨hqt, -⟩ := ht
  have hp := fun i => (SolidTorus.contMDiff_cover.comp
    ((hn.contDiff i).comp contDiff_fst).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun p : ℝ × ℝ =>
        SolidTorus.cover (q.2 i p.1))
  refine R.wins.contMDiff_glue (a := 4 * μ) hle (fun w θ u h1 h2 => hfar w θ u h1 h2)
    (fun i x _ => (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (hn.periodic i x)) hp
    (fun w p hpw => ?_) k
  obtain ⟨hdom, -⟩ := hwin w p.1 (abs_le.1 hpw.le)
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords q.1)
      (SolidTorus.cover (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * p.1))) :=
    contMDiffAt_coords hqt hdom
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × ℝ => d.coords q.1 (SolidTorus.cover
        (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * p.1)))) p :=
    ContMDiffAt.comp (f := fun p : ℝ × ℝ => SolidTorus.cover
        (q.2 (R.wins.idx w) (R.wins.pos w + R.wins.speed w * p.1))) p h1
      (SolidTorus.contMDiff_cover.contMDiffAt.comp p
        ((hn.contDiff (R.wins.idx w)).comp (contDiff_const.add
          (contDiff_const.mul contDiff_fst))).contMDiff.contMDiffAt)
  have hΘ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => R.windowCoord q.1 q.2 w p.1) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp p
      (contMDiffAt_iff_contDiffAt.1 h2)
  exact (HyperbolicData.contMDiff_chart hqt _).comp p
    ((contDiff_raisedPoint ζ μ w).contDiffAt.comp p
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk hΘ))).contMDiffAt

end HyperbolicData.Reference

end SkeinsOnBranes

end
