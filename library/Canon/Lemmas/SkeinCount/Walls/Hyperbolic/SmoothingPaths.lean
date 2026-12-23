/-
Lemmas only: curves along the boundary of the smoothing over the cores of the smoothed bands.
-/
import Canon.Lemmas.SkeinCount.Bands.Reparam
import Canon.Lemmas.SkeinCount.Bands.Velocity
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.SmoothingBands

/-!
# The boundary of the smoothing over the smoothed bands

Outside the crossing a nearby smoothed curve is reparametrised over the nodal one, and inside its
chart its boundary is the two lines, parametrised by `θ`.  Over each core of the smoothed bands
this gives a curve in the boundary: inside it has the `θ` of the core, outside the parameter of
the loops of the nodal curve, and in between it interpolates.

## Main definitions

* `SkeinsOnBranes.HyperbolicData.smoothingPath`: the curves.
* `SkeinsOnBranes.HyperbolicData.IsReparam`: a reparametrisation over the part away from the node.
* `SkeinsOnBranes.HyperbolicData.Reference.IsNodalLoops`: the loops of the nodal curve.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.smoothingPath_isPath`: the curves are
  periodic, in the boundary and run forward.
* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.exists_smoothingPath_eq`: they meet
  every boundary circle.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- A smooth map of the line into a given neighbourhood of a point, the identity near it. -/
theorem exists_squash (x₀ : ℝ) {O : Set ℝ} (hO : O ∈ 𝓝 x₀) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, φ x ∈ O) ∧ φ =ᶠ[𝓝 x₀] id := by
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨fun x => x₀ + plateau (δ / 4) (x - x₀) * (x - x₀), contDiff_const.add
    (((contDiff_plateau _).comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_id.sub contDiff_const)), fun x => hδO ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    rcases lt_or_ge |x - x₀| (δ / 2) with h | h
    · rw [abs_mul, abs_of_nonneg
        (show 0 ≤ plateau (δ / 4) (x - x₀) from Real.smoothTransition.nonneg _)]
      calc plateau (δ / 4) (x - x₀) * |x - x₀| ≤ 1 * |x - x₀| :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (abs_nonneg _)
        _ < δ := by linarith
    · rw [plateau_eq_zero (by linarith) (by linarith), zero_mul, abs_zero]
      exact hδ
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (by linarith : 0 < δ / 4)] with x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    simp [plateau_eq_one (by linarith : 0 < δ / 4) hx]

/-- The line of a coordinate `X ≠ 0`: `0` for `X > 0`, `1` for `X < 0`. -/
def side (x : ℝ) : Fin 2 :=
  if 0 < x then 0 else 1

/-- The side of a positive multiple of the sign of a line is that line. -/
theorem side_eq {w : Fin 2} {x : ℝ} (h : 0 < strandSign w * x) : side x = w := by
  fin_cases w
  · simp [strandSign] at h
    simp [side, h]
  · simp [strandSign] at h
    simp [side, le_of_lt h]

end Hyperbolic

open Hyperbolic

section Velocity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I 1 Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  [IsManifold J 1 Z]

/-- The velocities of a path which is over the region near a parameter converge there. -/
theorem tendsto_tangentMap_velocity_of_eventually {u : Y → Z} (hu : ContMDiff I J 1 u)
    {R : Set Y} {γ : ℝ → Y} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {θ₀ : ℝ}
    (hR : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ R) :
    Tendsto (fun q : (Y → Z) × ℝ => tangentMap I J q.1 (tangentMap 𝓘(ℝ, ℝ) I γ ⟨q.2, (1 : ℝ)⟩))
      (c1Filter I J u R ×ˢ 𝓝 θ₀)
      (𝓝 (tangentMap I J u (tangentMap 𝓘(ℝ, ℝ) I γ ⟨θ₀, (1 : ℝ)⟩))) := by
  obtain ⟨φ, hφ, hφR, hid⟩ := exists_squash θ₀ hR
  have e : ∀ θ, φ =ᶠ[𝓝 θ] id →
      tangentMap 𝓘(ℝ, ℝ) I (γ ∘ φ) ⟨θ, (1 : ℝ)⟩ = tangentMap 𝓘(ℝ, ℝ) I γ ⟨θ, (1 : ℝ)⟩ :=
    fun θ hθ => by
      have h : γ ∘ φ =ᶠ[𝓝 θ] γ := hθ.fun_comp γ
      exact Bundle.TotalSpace.ext h.self_of_nhds
        (heq_of_eq (DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)))
  have h := tendsto_tangentMap_velocity hu (R := R) (γ := γ ∘ φ)
    (hγ.comp (hφ.contMDiff.of_le (by simp))) (fun θ => hφR θ) θ₀
  rw [e θ₀ hid] at h
  refine h.congr' ?_
  filter_upwards [(eventually_eventually_nhds.2 hid).prod_inr _] with q hq
  rw [e q.2 hq]

end Velocity

section BoundarySpeed

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {γ γ' : ℝ → S}
  {x : ℝ}

/-- The speed along the boundary is local. -/
theorem boundarySpeed_congr (h : γ =ᶠ[𝓝 x] γ') :
    BorderedRiemannSurface.boundarySpeed γ univ x =
      BorderedRiemannSurface.boundarySpeed γ' univ x := by
  rw [BorderedRiemannSurface.boundarySpeed, BorderedRiemannSurface.boundarySpeed, derivWithin_univ,
    derivWithin_univ, h.self_of_nhds]
  exact (h.fun_comp fun p => (chartAt (EuclideanHalfSpace 2) (γ' x) p).val 1).deriv_eq

end BoundarySpeed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The coordinates `(X, θ, h)` of the real part of a point of the chart of the time `t`. -/
def coordsAt (t : ℝ) (y : X) : EuclideanSpace ℝ (Fin 3) :=
  modelEquiv.symm (realCoord (d.coord t y))

/-- On the Lagrangian they are the coordinates. -/
theorem coordsAt_map (t : ℝ) (m : Circle × ℂ) :
    d.coordsAt t (B.map (S.time (γ t)) m) = d.coords t m :=
  rfl

/-- The parameter on the lines of the time `t` over the point `q` of a core: its `θ` near the
crossing, and that of the image under `g` of the point `P q` away from it. -/
def smoothingParam {Y : Type*} (t μ : ℝ) (g : Y → X) (P : Circle × ℂ → Y) (q : Circle × ℂ) : ℝ :=
  plateau (7 / 2 * μ) (d.coords t₀ q 1) * d.coords t₀ q 1 +
    (1 - plateau (7 / 2 * μ) (d.coords t₀ q 1)) * d.coordsAt t (g (P q)) 1

open Classical in
/-- The point of the boundary of the smoothed curve of the time `t` over the point `q` of a
core. -/
def smoothingPath (t μ : ℝ) (ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt t)).carrier)
    (ψ : (S.curve d.nodal).carrier → (S.curve (d.smoothAt t)).carrier)
    (P : Circle × ℂ → (S.curve d.nodal).carrier) (q : Circle × ℂ) :
    (S.curve (d.smoothAt t)).carrier :=
  if B.map (S.time (γ t₀)) q ∈ d.dom t₀ ∧ |d.coords t₀ q 1| < 7 * μ then
    ℓ (side (d.coords t₀ q 0))
      (d.smoothingParam t μ ((S.curve (d.smoothAt t)).toFun ∘ ψ) P q)
  else ψ (P q)

/-- A reparametrisation of the smoothed curve of the time `t` over the part of the nodal curve
away from `U`. -/
structure IsReparam (t : ℝ) (U : Set X) (V : Set (S.curve d.nodal).carrier)
    (ψ : (S.curve d.nodal).carrier → (S.curve (d.smoothAt t)).carrier) : Prop where
  isOpen : IsOpen V
  subset : (S.curve d.nodal).toFun ⁻¹' Uᶜ ⊆ V
  contMDiffOn : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V
  props : ∀ p ∈ V,
    (S.curve d.nodal).orientation.PreservesAt (S.curve (d.smoothAt t)).orientation ψ p ∧
      (p ∈ (𝓡∂ 2).boundary (S.curve d.nodal).carrier ↔
        ψ p ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier)

/-- In the band between the middle of the window and its end the points over the cores are in the
chart of the time `t`, on the line of the core, and the parameter increases. -/
def IsStraightOnBand {Y : Type*} {m : ℕ} (μ t : ℝ) (g : Y → X) (P : Circle × ℂ → Y)
    (bz : Fin m → ℝ × ℝ → Circle × ℂ) : Prop :=
  ∀ k s, B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ →
    3 * μ ≤ |d.coords t₀ (bz k (s, 0)) 1| → |d.coords t₀ (bz k (s, 0)) 1| ≤ 8 * μ →
      g (P (bz k (s, 0))) ∈ d.dom t ∧
        0 < strandSign (side (d.coords t₀ (bz k (s, 0)) 0)) *
          d.coordsAt t (g (P (bz k (s, 0)))) 0 ∧
        0 < deriv (fun x => d.smoothingParam t μ g P (bz k (x, 0))) s

variable {d}

/-- The coordinates of the charts are smooth on their domains. -/
theorem contMDiffAt_coordsAt {t : ℝ} (ht : t ∈ d.times) {y : X} (hy : y ∈ d.dom t) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coordsAt t) y :=
  modelEquiv.symm.contDiff.contMDiff.contMDiffAt.comp y (realCoord.contMDiff.contMDiffAt.comp y
    (((d.isAdaptedChart t ht).2.2.1 y hy).contMDiffAt ((d.isAdaptedChart t ht).1.mem_nhds hy)))

namespace Reference

/-- The loops of the reference carried to the nodal curve, and the boundary point over a point of
a reference core off the double point. -/
structure IsNodalLoops (R : d.Reference) (L : Fin R.count → ℝ → (S.curve d.nodal).carrier)
    (P : Circle × ℂ → (S.curve d.nodal).carrier) : Prop where
  contMDiff : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (L j)
  periodic : ∀ j x, L j (x + 1) = L j x
  mem_boundary : ∀ j x, L j x ∈ (𝓡∂ 2).boundary (S.curve d.nodal).carrier
  speed_pos : ∀ j x, 0 < BorderedRiemannSurface.boundarySpeed (L j) univ x
  toFun_eq : ∀ j x, (S.curve d.nodal).toFun (L j x) =
    B.map (S.time (γ t₀)) (SolidTorus.cover (R.core j x))
  exists_eq : ∀ p ∈ (𝓡∂ 2).boundary (S.curve d.nodal).carrier, ∃ j x, L j x = p
  point_eq : ∀ j x, ¬ (B.map (S.time (γ t₀)) (SolidTorus.cover (R.core j x)) ∈ d.dom t₀ ∧
    d.coords t₀ (SolidTorus.cover (R.core j x)) 1 = 0) →
      P (SolidTorus.cover (R.core j x)) = L j x
  node : ∀ p q, s(p, q) ∈ (S.curve d.nodal).nodes →
    (S.curve d.nodal).toFun p = B.map (S.time (γ t₀)) (d.chart t₀ (point 0 0 0))

/-- The loops of the nodal curve exist. -/
theorem exists_isNodalLoops (R : d.Reference) : ∃ L P, R.IsNodalLoops L P := by
  classical
  obtain ⟨e, he, hev, hnodes⟩ := d.isomorphic
  have hev' : ∀ y, (S.curve d.nodal).toFun (e.symm y) = (S.curve c).toFun y := fun y =>
    (hev (e.symm y)).symm.trans (congrArg (S.curve c).toFun (e.apply_symm_apply y))
  let L : Fin R.count → ℝ → (S.curve d.nodal).carrier := fun j x => e.symm (R.loop j x)
  have huniq : ∀ i j x y, ¬ (B.map (S.time (γ t₀)) (SolidTorus.cover (R.core i x)) ∈ d.dom t₀ ∧
      d.coords t₀ (SolidTorus.cover (R.core i x)) 1 = 0) →
      SolidTorus.cover (R.core i x) = SolidTorus.cover (R.core j y) → L i x = L j y := by
    intro i j x y hne hxy
    rcases R.cover_core_eq hxy with ⟨rfl, n, rfl⟩ | ⟨⟨w, hw, hw0⟩, -⟩
    · have hp : Function.Periodic (R.loop i) 1 := fun z => ((R.isBoundaryLoops.1 i).2 z).1
      have := hp.int_mul n x
      rw [mul_one] at this
      exact congrArg e.symm this.symm
    · refine absurd ?_ hne
      obtain ⟨k, hk⟩ := R.wins.exists_eq_coord w x
      have hc := R.cover_core_window w k (θ := R.wins.coord w x)
        (by rw [hw0, abs_zero]; exact R.wins.half_pos.le)
      rw [← hk, hw, hw0, mul_zero] at hc
      rw [hc, coords_chart d.mem_times]
      exact ⟨map_chart_mem d.mem_times _, by simp [point]⟩
  let P : Circle × ℂ → (S.curve d.nodal).carrier := fun q =>
    if h : ∃ jx : Fin R.count × ℝ, SolidTorus.cover (R.core jx.1 jx.2) = q then
      L h.choose.1 h.choose.2
    else L (R.wins.idx 0) 0
  have hb : ∀ j x, L j x ∈ (𝓡∂ 2).boundary (S.curve d.nodal).carrier := fun j x =>
    (BorderedRiemannSurface.apply_mem_boundary_iff e.symm _).2 ((R.isBoundaryLoops.1 j).2 x).2.1
  refine ⟨L, P, fun j => e.symm.contMDiff.comp (R.isBoundaryLoops.1 j).1,
    fun j x => congrArg e.symm ((R.isBoundaryLoops.1 j).2 x).1, hb, fun j x => ?_,
    fun j x => (hev' _).trans (R.map_core j x).symm, fun p hp => ?_, fun j x hne => ?_,
    fun p q hpq => ?_⟩
  · exact boundarySpeed_comp_pos
      (u := { S.curve c with
        nodes := {s(d.branch false 0, d.branch true 0)}
        isNodeSet := d.isomorphic.isNodeSet })
      (v := S.curve d.nodal) (R.isBoundaryLoops.1 j).1
      (fun z => ((R.isBoundaryLoops.1 j).2 z).2.1) isOpen_univ (fun _ => mem_univ _)
      e.symm.contMDiff.contMDiffOn (hb j) ((R.isBoundaryLoops.1 j).2 x).2.2
      (NodalMap.preservesAt_biholomorphism ⟨he.2, he.1⟩ _)
  · obtain ⟨⟨j, x⟩, ⟨-, hx⟩, -⟩ :=
      R.isBoundaryLoops.2 _ ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    exact ⟨j, x, (congrArg e.symm hx).trans (e.symm_apply_apply p)⟩
  · have h : ∃ jx : Fin R.count × ℝ,
        SolidTorus.cover (R.core jx.1 jx.2) = SolidTorus.cover (R.core j x) := ⟨(j, x), rfl⟩
    simp only [P, dif_pos h]
    exact (huniq j h.choose.1 x h.choose.2 hne h.choose_spec.symm).symm
  · have hmem : Sym2.map e s(p, q) ∈
        (({s(d.branch false 0, d.branch true 0)} : Finset (Sym2 (S.curve c).carrier)) :
          Set (Sym2 (S.curve c).carrier)) :=
      hnodes ▸ mem_image_of_mem _ (Finset.mem_coe.2 hpq)
    rw [Finset.coe_singleton, mem_singleton_iff, Sym2.map_mk, Sym2.eq_iff] at hmem
    obtain ⟨w, hw⟩ : ∃ w, e p = d.branch (branchOf w) 0 := by
      rcases hmem with ⟨h, -⟩ | ⟨h, -⟩
      exacts [⟨0, h⟩, ⟨1, h⟩]
    have h0 : |(0 : ℝ)| ≤ R.wins.half := by simpa using R.wins.half_pos.le
    have hl := R.loop_window w 0 0 h0
    rw [mul_zero (2 : ℝ), Complex.ofReal_zero, ← hw] at hl
    have hc := R.cover_core_window w 0 h0
    rw [mul_zero (strandSign w)] at hc
    rw [← hc, R.map_core, hl]
    exact (hev p).symm

namespace IsSmoothedBands

variable {R : d.Reference} {μ : ℝ} {bp : Fin R.count → ℝ × ℝ → Circle × ℂ} {m : ℕ}
  {bz : Fin m → ℝ × ℝ → Circle × ℂ} (h : R.IsSmoothedBands μ bp bz)
include h

/-- The cores are continuous. -/
theorem continuous_core (k : Fin m) : Continuous fun x => bz k (x, 0) :=
  (h.isBandFamily.1 k).continuous.comp (continuous_id.prodMk continuous_const)

/-- A closed piece of the window. -/
theorem isClosed_window (k : Fin m) (b : ℝ) :
    IsClosed {s | B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ b} := by
  have hK : IsClosed (⋃ w, (d.chart t₀ ∘ graphArc μ 0 1 w) '' Icc (-b) b) :=
    (isCompact_iUnion fun w => isCompact_Icc.image ((contMDiff_chart d.mem_times).continuous.comp
      (continuous_graphArc_zero_one μ w))).isClosed
  convert hK.preimage (h.continuous_core k) using 1
  ext s
  simp only [mem_preimage, mem_iUnion, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨hd, hle⟩
    obtain ⟨w, hw⟩ := h.exists_arc hd
    exact ⟨w, _, abs_le.1 hle, hw.symm⟩
  · rintro ⟨w, θ, hθ, he⟩
    refine ⟨he ▸ map_chart_mem d.mem_times _, ?_⟩
    rw [← he, coords_chart d.mem_times]
    simpa [graphArc, point] using abs_le.2 hθ

/-- An open piece of the window. -/
theorem isOpen_window (k : Fin m) (b : ℝ) :
    IsOpen {s | B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| < b} := by
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  have hopen : IsOpen (B.map (S.time (γ t₀)) ⁻¹' d.dom t₀) :=
    (d.isAdaptedChart t₀ d.mem_times).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  filter_upwards [(h.continuous_core k).continuousAt.preimage_mem_nhds (hopen.mem_nhds hs.1),
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
      ((contMDiffAt_coords d.mem_times hs.1).continuousAt.comp (f := fun x => bz k (x, 0))
        (h.continuous_core k).continuousAt)).abs.eventually (Iio_mem_nhds hs.2)] with x h1 h2
  exact ⟨h1, h2⟩

/-- Near a parameter in the chart the cores are on one line, of one side. -/
theorem eventually_side {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀) :
    ∃ w, ∀ᶠ x in 𝓝 s, B.map (S.time (γ t₀)) (bz k (x, 0)) ∈ d.dom t₀ ∧
      side (d.coords t₀ (bz k (x, 0)) 0) = w ∧
      bz k (x, 0) = d.chart t₀ (graphArc μ 0 1 w (d.coords t₀ (bz k (x, 0)) 1)) := by
  obtain ⟨w, hw⟩ := h.eventually_arc hd
  refine ⟨w, hw.mono fun x hx => ⟨hx.1, side_eq ?_, hx.2⟩⟩
  rw [hx.2, coords_chart d.mem_times, graphArc_zero_one]
  simp only [point]
  have hp := mul_pos h.pos (smoothAbs_pos (d.coords t₀ (bz k (x, 0)) 1 / μ))
  fin_cases w <;> simp [strandSign] <;> exact hp

variable {L : Fin R.count → ℝ → (S.curve d.nodal).carrier}
  {P : Circle × ℂ → (S.curve d.nodal).carrier} (hL : R.IsNodalLoops L P)
include hL

/-- Outside the middle of the window the points over the cores follow the loops forward. -/
theorem eventually_point {k : Fin m} {s : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 5 / 2 * μ)) :
    ∃ (j : Fin R.count) (a w : ℝ), 0 < w ∧ ∀ᶠ x in 𝓝 s,
      bz k (x, 0) = SolidTorus.cover (R.core j (a + w * x)) ∧
        P (bz k (x, 0)) = L j (a + w * x) := by
  obtain ⟨j, a, w, hw, hev⟩ := h.eventually_core hout
  refine ⟨j, a, w, hw, ?_⟩
  filter_upwards [hev, (h.isClosed_window k (5 / 2 * μ)).isOpen_compl.mem_nhds hout] with x hx hxo
  refine ⟨hx, ?_⟩
  rw [hx, hL.point_eq _ _ fun hc => hxo ?_]
  rw [← hx] at hc
  exact ⟨hc.1, by rw [hc.2, abs_zero]; linarith [h.pos]⟩

/-- Outside the middle of the window the points over the cores are outside a small neighbourhood
of the node. -/
theorem point_notMem {U : Set X}
    (hU : ∀ y ∈ U, y ∈ d.dom t₀ ∧ |d.coordsAt t₀ y 1| < 2 * μ) {k : Fin m} {s : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 5 / 2 * μ)) :
    P (bz k (s, 0)) ∈ (S.curve d.nodal).toFun ⁻¹' Uᶜ := by
  obtain ⟨j, a, w, -, hev⟩ := h.eventually_point hL hout
  obtain ⟨e, eP⟩ := hev.self_of_nhds
  rw [mem_preimage, eP, hL.toFun_eq, ← e]
  intro hc
  obtain ⟨hd, hθ⟩ := hU _ hc
  rw [coordsAt_map] at hθ
  exact hout ⟨hd, by linarith [h.pos]⟩

variable {t : ℝ} (ht : t ∈ d.times) {ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt t)).carrier}
  (hℓ : d.IsSmoothingLines t ℓ) {U : Set X}
  (hU : ∀ y ∈ U, y ∈ d.dom t₀ ∧ |d.coordsAt t₀ y 1| < 2 * μ)
  {V : Set (S.curve d.nodal).carrier}
  {ψ : (S.curve d.nodal).carrier → (S.curve (d.smoothAt t)).carrier}
  (hψ : d.IsReparam t U V ψ)
  (hband : d.IsStraightOnBand μ t ((S.curve (d.smoothAt t)).toFun ∘ ψ) P bz)
include ht hℓ hU hψ hband

/-- Up to `8 μ` the curve over the core follows the line with the parameter of the core. -/
theorem smoothingPath_eq_line {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
    (hθ : |d.coords t₀ (bz k (s, 0)) 1| < 8 * μ) :
    d.smoothingPath t μ ℓ ψ P (bz k (s, 0)) = ℓ (side (d.coords t₀ (bz k (s, 0)) 0))
      (d.smoothingParam t μ ((S.curve (d.smoothAt t)).toFun ∘ ψ) P (bz k (s, 0))) := by
  have hμ := h.pos
  by_cases h7 : |d.coords t₀ (bz k (s, 0)) 1| < 7 * μ
  · rw [smoothingPath, if_pos ⟨hd, h7⟩]
  rw [smoothingPath, if_neg fun hc => h7 hc.2, smoothingParam,
    plateau_eq_zero (by positivity) (by linarith [not_lt.1 h7]), zero_mul, zero_add, sub_zero,
    one_mul]
  rw [not_lt] at h7
  have hout : ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 5 / 2 * μ) := fun hc => by linarith [hc.2]
  obtain ⟨hg, hsign, -⟩ := hband k s hd (by linarith) hθ.le
  obtain ⟨j, a, v, -, hev⟩ := h.eventually_point hL hout
  have hy : ψ (P (bz k (s, 0))) ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier :=
    (hψ.props _ (hψ.subset (h.point_notMem hL hU hout))).2.1
      (hev.self_of_nhds.2 ▸ hL.mem_boundary _ _)
  obtain ⟨w, θ, he⟩ := hℓ.exists_eq _ hy hg
  have hc : d.coordsAt t ((S.curve (d.smoothAt t)).toFun (ψ (P (bz k (s, 0))))) =
      point (strandSign w * Real.sqrt (θ * θ + d.smoothingRadius t * d.smoothingRadius t)) θ 0 := by
    rw [← he, hℓ.toFun_eq, coordsAt_map, coords_chart ht]
  have hs : 0 < Real.sqrt (θ * θ + d.smoothingRadius t * d.smoothingRadius t) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (mul_self_nonneg _)
      (mul_self_pos.2 (d.smoothingRadius_pos t).ne'))
  simp only [Function.comp_apply, hc, point] at hsign ⊢
  rw [show side (d.coords t₀ (bz k (s, 0)) 0) = w by
    generalize side (d.coords t₀ (bz k (s, 0)) 0) = v at hsign ⊢
    fin_cases w <;> fin_cases v <;> simp [strandSign] at hsign ⊢ <;> linarith]
  simp [he]

/-- **The curves over the cores.** -/
theorem smoothingPath_isPath (k : Fin m) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun x => d.smoothingPath t μ ℓ ψ P (bz k (x, 0))) ∧
      ∀ s, d.smoothingPath t μ ℓ ψ P (bz k (s + 1, 0)) =
          d.smoothingPath t μ ℓ ψ P (bz k (s, 0)) ∧
        d.smoothingPath t μ ℓ ψ P (bz k (s, 0)) ∈
          (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier ∧
        0 < BorderedRiemannSurface.boundarySpeed
          (fun x => d.smoothingPath t μ ℓ ψ P (bz k (x, 0))) univ s := by
  classical
  have hμ := h.pos
  set g := (S.curve (d.smoothAt t)).toFun ∘ ψ with hgdef
  set η := fun x => d.smoothingPath t μ ℓ ψ P (bz k (x, 0)) with hη
  suffices hloc : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ η s ∧
      η s ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed η univ s from
    ⟨fun s => (hloc s).1, fun s => ⟨by rw [h.isBandFamily.2.1], (hloc s).2⟩⟩
  intro s
  by_cases hin : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| < 8 * μ
  · -- on a line
    obtain ⟨w, hw⟩ := h.eventually_side hin.1
    set φ := fun x => d.smoothingParam t μ g P (bz k (x, 0)) with hφdef
    have hev : η =ᶠ[𝓝 s] ℓ w ∘ φ := by
      filter_upwards [hw, (h.isOpen_window k (8 * μ)).mem_nhds hin] with x hx hx8
      rw [hη, Function.comp_apply, hφdef]
      simp only
      rw [h.smoothingPath_eq_line hL ht hℓ hU hψ hband hx8.1 hx8.2, hx.2.1]
    have hφ : ContDiffAt ℝ ∞ φ s ∧ 0 < deriv φ s := by
      set θ := fun x => d.coords t₀ (bz k (x, 0)) 1
      have hθs : ContDiffAt ℝ ∞ θ s :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp s
          ((h.contDiffAt_coords_bz hin.1).comp s (f := fun y : ℝ => (y, (0 : ℝ)))
            (contDiffAt_id.prodMk contDiffAt_const))
      rcases lt_or_ge |θ s| (7 / 2 * μ) with hlt | hge
      · have he : φ =ᶠ[𝓝 s] θ := by
          filter_upwards [(h.isOpen_window k (7 / 2 * μ)).mem_nhds ⟨hin.1, hlt⟩] with x hx
          simp [hφdef, smoothingParam, plateau_eq_one (by positivity) hx.2.le, θ]
        exact ⟨hθs.congr_of_eventuallyEq he,
          he.deriv_eq ▸ h.deriv_coords_pos hin.1 (hlt.trans (by linarith))⟩
      · obtain ⟨hg, -, hpos⟩ := hband k s hin.1 (by linarith) hin.2.le
        refine ⟨?_, hpos⟩
        have hout : ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧ |θ s| ≤ 5 / 2 * μ) :=
          fun hc => by linarith [hc.2]
        obtain ⟨j, a, v, -, hpt⟩ := h.eventually_point hL hout
        have hp : P (bz k (s, 0)) ∈ V := hψ.subset (h.point_notMem hL hU hout)
        have hloop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun x => L j (a + v * x) :=
          (hL.contMDiff j).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
        have hgs : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ g (L j (a + v * s)) := by
          rw [← hpt.self_of_nhds.2]
          exact (S.curve (d.smoothAt t)).contMDiff_toFun.contMDiffAt.comp _
            ((hψ.contMDiffOn _ hp).contMDiffAt (hψ.isOpen.mem_nhds hp))
        have hg' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun x => g (L j (a + v * x))) s :=
          ContMDiffAt.comp (f := fun x => L j (a + v * x)) s hgs hloop.contMDiffAt
        have hY : ContDiffAt ℝ ∞ (fun x => d.coordsAt t (g (L j (a + v * x)))) s :=
          contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := fun x => g (L j (a + v * x))) s
            (contMDiffAt_coordsAt ht
              (show g (L j (a + v * s)) ∈ d.dom t from hpt.self_of_nhds.2 ▸ hg)) hg')
        have hpl : ContDiffAt ℝ ∞ (fun x => plateau (7 / 2 * μ) (θ x)) s :=
          (contDiff_plateau _).contDiffAt.comp s hθs
        refine ((hpl.mul hθs).add (((contDiffAt_const (c := (1 : ℝ))).sub hpl).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp s
            hY))).congr_of_eventuallyEq ?_
        filter_upwards [hpt] with x hx
        simp [hφdef, smoothingParam, θ, hx.2]
    refine ⟨((hℓ.contMDiff w).contMDiffAt.comp s hφ.1.contMDiffAt).congr_of_eventuallyEq hev,
      hev.self_of_nhds ▸ hℓ.mem_boundary w _, ?_⟩
    rw [boundarySpeed_congr hev]
    exact boundarySpeed_comp_reparam_pos (hℓ.contMDiff w) hφ.2 (hℓ.speed_pos w _)
  · -- over the loops
    have hout : ∀ b < 8 * μ, ¬ (B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
        |d.coords t₀ (bz k (s, 0)) 1| ≤ b) := fun b hb hc => hin ⟨hc.1, hc.2.trans_lt hb⟩
    obtain ⟨j, a, v, hv, hpt⟩ := h.eventually_point hL (hout _ (by linarith))
    have hnhds : ∀ᶠ x in 𝓝 s, η x = ψ (L j (a + v * x)) ∧ L j (a + v * x) ∈ V := by
      filter_upwards [hpt, (h.isClosed_window k (7 * μ)).isOpen_compl.mem_nhds
        (hout _ (by linarith)), (h.isClosed_window k (5 / 2 * μ)).isOpen_compl.mem_nhds
        (hout _ (by linarith))] with x hx hx7 hx5
      refine ⟨?_, hx.2 ▸ hψ.subset (h.point_notMem hL hU hx5)⟩
      rw [hη, ← hx.2]
      exact if_neg fun hc => hx7 ⟨hc.1, hc.2.le⟩
    obtain ⟨φ, hφ, hφV, hid⟩ := exists_squash s (hnhds.mono fun x hx => hx.2)
    set γL := fun x => L j (a + v * φ x) with hγL
    have hγLs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γL :=
      (hL.contMDiff j).comp (contDiff_const.add (contDiff_const.mul hφ)).contMDiff
    have hev : η =ᶠ[𝓝 s] ψ ∘ γL := by
      filter_upwards [hnhds, hid] with x hx hx'
      rw [hx.1, Function.comp_apply, hγL]
      simp only [show φ x = x from hx']
    have hbd : ∀ x, ψ (γL x) ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier := fun x =>
      (hψ.props _ (hφV x)).2.1 (hL.mem_boundary _ _)
    refine ⟨((hψ.contMDiffOn.comp_contMDiff hγLs hφV).contMDiffAt).congr_of_eventuallyEq hev,
      hev.self_of_nhds ▸ hbd s, ?_⟩
    rw [boundarySpeed_congr hev]
    refine boundarySpeed_comp_pos hγLs (fun x => hL.mem_boundary _ _) hψ.isOpen hφV
      hψ.contMDiffOn hbd ?_ (hψ.props _ (hφV s)).1
    have hd' : deriv (fun x => a + v * φ x) s = v := by
      rw [(show (fun x => a + v * φ x) =ᶠ[𝓝 s] fun x => a + v * x from
        hid.mono fun x hx => by simp [show φ x = x from hx]).deriv_eq]
      simp
    exact boundarySpeed_comp_reparam_pos (φ := fun x => a + v * φ x) (hL.contMDiff j)
      (hd'.symm ▸ hv) (hL.speed_pos _ _)

omit ht hU hband in
/-- **The curves meet every boundary circle.** -/
theorem exists_smoothingPath_eq
    (hnear : ∀ j x, L j x ∈ V → B.map (S.time (γ t₀)) (SolidTorus.cover (R.core j x)) ∈ d.dom t₀ →
      |d.coords t₀ (SolidTorus.cover (R.core j x)) 1| ≤ 8 * μ →
      (S.curve (d.smoothAt t)).toFun (ψ (L j x)) ∈ d.dom t)
    (hrest : (S.curve (d.smoothAt t)).toFun '' (ψ '' V)ᶜ ⊆ d.dom t) {n' : ℕ}
    {γ' : Fin n' → ℝ → (S.curve (d.smoothAt t)).carrier} (hγ' : IsBoundaryLoops γ')
    (j : Fin n') : ∃ k x x', d.smoothingPath t μ ℓ ψ P (bz k (x, 0)) = γ' j x' := by
  classical
  have hμ := h.pos
  have hper : ∀ i, Function.Periodic (γ' i) 1 := fun i z => ((hγ'.1 i).2 z).1
  have hyb := ((hγ'.1 j).2 0).2.1
  by_cases hdom : (S.curve (d.smoothAt t)).toFun (γ' j 0) ∈ d.dom t
  · obtain ⟨w, θ₁, hθ₁⟩ := hℓ.exists_eq _ hyb hdom
    have hcl : ∀ i, IsClosed {θ | ℓ w θ ∈ range (γ' i)} := fun i => by
      have hc : IsClosed (range (γ' i)) := by
        rw [← (hper i).image_Icc one_pos 0]
        exact (isCompact_Icc.image (hγ'.1 i).1.continuous).isClosed
      exact hc.preimage (hℓ.contMDiff w).continuous
    have hcompl : {θ | ℓ w θ ∈ range (γ' j)}ᶜ =
        ⋃ i ∈ ({i | i ≠ j} : Set (Fin n')), {θ | ℓ w θ ∈ range (γ' i)} := by
      ext θ
      simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq, mem_range]
      constructor
      · intro hne
        obtain ⟨⟨i, x⟩, ⟨-, hx⟩, -⟩ := hγ'.2 _ (hℓ.mem_boundary w θ)
        exact ⟨i, fun hij => hne ⟨x, hij ▸ hx⟩, x, hx⟩
      · rintro ⟨i, hij, x, hx⟩ ⟨y, hy⟩
        exact hij (hγ'.eq_iff (hx.trans hy.symm)).1
    have huniv : {θ | ℓ w θ ∈ range (γ' j)} = univ := by
      refine IsClopen.eq_univ ⟨hcl j, ?_⟩ ⟨θ₁, 0, hθ₁.symm⟩
      rw [← isClosed_compl_iff, hcompl]
      exact (Set.toFinite _).isClosed_biUnion fun i _ => hcl i
    obtain ⟨x', hx'⟩ := huniv.ge (mem_univ (0 : ℝ))
    obtain ⟨k, s, hks⟩ := h.exists_core_arc w (θ := 0) (by simp; linarith)
    refine ⟨k, s, x', ?_⟩
    have hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ :=
      hks ▸ map_chart_mem d.mem_times _
    have hc : d.coords t₀ (bz k (s, 0)) = graphArc μ 0 1 w 0 := by
      rw [hks, coords_chart d.mem_times]
    have h1 : d.coords t₀ (bz k (s, 0)) 1 = 0 := by simp [hc, graphArc, point]
    have hside : side (d.coords t₀ (bz k (s, 0)) 0) = w := by
      refine side_eq ?_
      rw [hc, graphArc_zero_one]
      simp only [point]
      have := mul_pos hμ (smoothAbs_pos (0 / μ))
      fin_cases w <;> simp [strandSign] <;> simpa using this
    rw [smoothingPath, if_pos ⟨hd, by rw [h1, abs_zero]; linarith⟩, hside, smoothingParam, h1,
      plateau_eq_one (by positivity) (by rw [abs_zero]; positivity), one_mul, sub_self, zero_mul,
      add_zero, hx']
  · obtain ⟨p, hpV, hp⟩ : γ' j 0 ∈ ψ '' V := by
      by_contra hc
      exact hdom (hrest ⟨_, hc, rfl⟩)
    obtain ⟨i, x, rfl⟩ := hL.exists_eq p ((hψ.props p hpV).2.2 (hp ▸ hyb))
    have hout : ∀ b ≤ 8 * μ, ¬ (B.map (S.time (γ t₀)) (SolidTorus.cover (R.core i x)) ∈ d.dom t₀ ∧
        |d.coords t₀ (SolidTorus.cover (R.core i x)) 1| ≤ b) := fun b hb hc =>
      hdom (hp ▸ hnear i x hpV hc.1 (hc.2.trans hb))
    obtain ⟨k, s, hks⟩ := h.exists_core_loop i x (hout _ (by linarith))
    refine ⟨k, s, 0, ?_⟩
    rw [smoothingPath, hks, if_neg fun hc => hout (7 * μ) (by linarith) ⟨hc.1, hc.2.le⟩,
      hL.point_eq i x fun hc => hout 0 (by linarith) ⟨hc.1, by rw [hc.2, abs_zero]⟩, hp]

end IsSmoothedBands

end Reference

end HyperbolicData

end SkeinsOnBranes

end
