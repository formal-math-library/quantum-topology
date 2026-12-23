/-
Lemmas only: moving the boundary of the smoothing to the standard picture.
-/
import Canon.Lemmas.SkeinCount.Bands.Near
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Profile
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.ReferenceExists
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.SmoothingModel
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Systems

/-!
# The move of the smoothing to the standard picture

The boundary of the smoothed curve is moved downstairs inside the window `|θ| ≤ 3 μ` of the chart,
where the vector field is vertical and the moved lines are horizontal, so framed by the vector
field it keeps its class.  This class is therefore the one of any system of curves along the
boundary, meeting each of its circles, read after the move.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.graphArc`: the two lines during the move.
* `SkeinsOnBranes.HyperbolicData.smoothingMove`: the move.

## Main results

* `SkeinsOnBranes.NodalMap.IsBoundaryBand.mk_eq_of_hit`: bands along curves in the boundary which
  meet each of its circles.
* `SkeinsOnBranes.HyperbolicData.eq_linkClass_of_smoothingMove`: the class after the move.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}

section Curves

variable {u : NodalMap E X} {s : ℝ}

/-- A family of bands framed by the vector field along curves in the boundary which run forward
and meet each boundary circle has the class of the framed boundary. -/
theorem NodalMap.IsBoundaryBand.mk_eq_of_hit {n n' : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    {b' : Fin n' → ℝ × ℝ → Circle × ℂ} (h' : u.IsBoundaryBand B s b')
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) {η : Fin n → ℝ → u.carrier}
    (hη : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (η k) ∧ ∀ θ, η k θ ∈ (𝓡∂ 2).boundary u.carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (η k) univ θ)
    (hcore : ∀ k θ, B.map s (b k (θ, 0)) = u.toFun (η k θ) ∧ ∃ r q : ℝ, 0 < r ∧
      (show EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (0, 1)) =
        r • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (b k (θ, 0))) +
          q • (show EuclideanSpace ℝ (Fin 1) × ℂ from
            mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b k) (θ, 0) (1, 0)))
    (hhit : ∀ γ : Fin n' → ℝ → u.carrier, IsBoundaryLoops γ → ∀ j, ∃ k θ θ', η k θ = γ j θ') :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk b' h'.1 := by
  obtain ⟨hb', γ', hγ', hγu', hcore'⟩ := h'
  have hmatch : ∀ i θ j θ', b i (θ, 0) = b' j (θ', 0) → η i θ = γ' j θ' := by
    intro i θ j θ' heq
    obtain ⟨⟨k, τ⟩, ⟨-, hkτ⟩, -⟩ := hγu' _ ((hη i).2 θ).1
    simp only at hkτ
    have e : b' k (τ, 0) = b' j (θ', 0) := by
      rw [← heq]
      exact B.injective_map s ((hcore' k τ).1.trans ((hkτ ▸ (hcore i θ).1).symm))
    obtain ⟨rfl, -, m, hm⟩ := hb'.2.2.2.1 k j τ 0 θ' 0 (by simp) (by simp) e
    have hp : Function.Periodic (γ' k) 1 := fun x => ((hγ' k).2 x).1
    have := hp.int_mul m τ
    rw [mul_one, ← hm] at this
    rw [this, hkτ]
  refine SolidTorus.mk_eq_of_framed hb hb' (fun i θ => ?_) (fun j => ?_) (fun i θ j θ' heq => ?_)
    (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m)) (fun i θ => (hcore i θ).2)
    fun j θ => (hcore' j θ).2
  · obtain ⟨⟨j, θ'⟩, ⟨-, hj⟩, -⟩ := hγu' _ ((hη i).2 θ).1
    simp only at hj
    exact ⟨j, θ', B.injective_map s ((hcore i θ).1.trans (hj ▸ (hcore' j θ').1).symm)⟩
  · obtain ⟨k, θ, θ', h⟩ := hhit γ' ⟨hγ', hγu'⟩ j
    exact ⟨k, θ, θ', B.injective_map s ((hcore k θ).1.trans (h ▸ (hcore' j θ').1.symm))⟩
  · have e := u.mfderiv_map_core B (hb.1 i) (hη i).1 (fun x => ((hη i).2 x).1)
      (fun x => (hcore i x).1) θ
    have e' := u.mfderiv_map_core B (hb'.1 j) (hγ' j).1 (fun x => ((hγ' j).2 x).2.1)
      (fun x => (hcore' j x).1) θ'
    rw [← hmatch i θ j θ' heq, ← heq] at e'
    have hc : 0 < BorderedRiemannSurface.boundarySpeed (η i) univ θ := ((hη i).2 θ).2
    have hc' : 0 < BorderedRiemannSurface.boundarySpeed (γ' j) univ θ' := ((hγ' j).2 θ').2.2
    set c := BorderedRiemannSurface.boundarySpeed (η i) univ θ
    set c' := BorderedRiemannSurface.boundarySpeed (γ' j) univ θ'
    refine ⟨c / c', div_pos hc hc', ((B.isLagrangian s).1.injective_mfderiv (b i (θ, 0))) ?_⟩
    let D : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (b i (θ, 0))
    refine e.trans (Eq.trans ?_ (map_smul D (c / c') _).symm)
    rw [show c • u.partialDeriv (η i θ) 1 = (c / c') • (c' • u.partialDeriv (η i θ) 1) by
      rw [smul_smul, div_mul_cancel₀ _ hc'.ne'], ← e']
    rfl

/-- Along a curve in the boundary of a transverse curve the velocity on the Lagrangian and the
vector field are independent. -/
theorem NodalMap.IsTransverse.linearIndependent_velocity (htr : u.IsTransverse B s)
    {η : ℝ → u.carrier} (hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ η)
    (hηb : ∀ x, η x ∈ (𝓡∂ 2).boundary u.carrier) {m : ℝ → Circle × ℂ}
    (hm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m) (h : ∀ x, B.map s (m x) = u.toFun (η x))
    {θ : ℝ} (hθ : 0 < BorderedRiemannSurface.boundarySpeed η univ θ) :
    LinearIndependent ℝ ![(show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m θ (1 : ℝ)),
      (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (m θ))] := by
  let D : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (m θ)
  have h1 := ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)
    (x := m θ)).hasMFDerivAt.comp θ (hm.mdifferentiableAt (by simp) (x := θ)).hasMFDerivAt
  have h2 := (u.contMDiff_toFun.mdifferentiableAt (by simp) (x := η θ)).hasMFDerivAt.comp θ
    (hη.mdifferentiableAt (by simp) (x := θ)).hasMFDerivAt
  rw [show B.map s ∘ m = u.toFun ∘ η from funext h] at h1
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (η θ)
  have e : D (show EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m θ (1 : ℝ)) =
      BorderedRiemannSurface.boundarySpeed η univ θ • u.partialDeriv (η θ) 1 :=
    (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)).trans
      ((congrArg D' (mfderiv_boundary_curve hη hηb θ)).trans (map_smul D' _ _))
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h0 := congrArg D hxy
  rw [map_add, map_smul, map_smul, map_zero, e, smul_smul] at h0
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1
    ((htr.2.1 _ ⟨hηb θ, notMem_empty _⟩).2 (m θ) (h θ)) _ _ h0
  exact ⟨(mul_eq_zero.1 e1).resolve_right hθ.ne', e2⟩

end Curves

namespace Hyperbolic

/-- The line `X > 0` (for `w = 0`) or `X < 0` (for `w = 1`) at the stage `st` of the move, in the
chart: `X = ± μ · rounded (r / μ) st (θ / μ)`. -/
def graphArc (μ r st : ℝ) (w : Fin 2) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (strandSign w * (μ * rounded (r / μ) st (θ / μ))) θ 0

variable {μ r : ℝ}

/-- At the beginning it is the line of the smoothing. -/
theorem graphArc_stage_zero (hμ : 0 < μ) (r : ℝ) (w : Fin 2) (θ : ℝ) :
    graphArc μ r 0 w θ = point (strandSign w * Real.sqrt (θ * θ + r * r)) θ 0 := by
  rw [graphArc, rounded_stage_zero]
  congr 2
  conv_lhs => rw [← Real.sqrt_sq hμ.le, ← Real.sqrt_mul (sq_nonneg μ)]
  rw [Real.sqrt_sq hμ.le]
  congr 1
  field_simp

/-- Outside `|θ| < 3 μ` nothing is moved. -/
theorem graphArc_of_three_le (hμ : 0 < μ) (r st : ℝ) (w : Fin 2) {θ : ℝ}
    (h : 3 * μ ≤ |θ|) : graphArc μ r st w θ = graphArc μ r 0 w θ := by
  have h' : 3 ≤ |θ / μ| := by rwa [abs_div, abs_of_pos hμ, le_div_iff₀ hμ]
  rw [graphArc, graphArc, rounded_of_three_le _ _ h', rounded_of_three_le _ _ h']

/-- The lines depend smoothly on the stage and the parameter. -/
theorem contDiff_graphArc (hμ : μ ≠ 0) (hr : r ≠ 0) (w : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => graphArc μ r p.1 w p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => rounded (r / μ) p.1 (p.2 / μ) :=
    (contDiff_rounded (div_ne_zero hr hμ)).comp (contDiff_fst.prodMk (contDiff_snd.div_const μ))
  refine (contDiff_piLp (p := 2)).2 fun k => ?_
  fin_cases k <;> simp [graphArc, point]
  · exact contDiff_const.mul (contDiff_const.mul h)
  · exact contDiff_snd
  · exact contDiff_const

/-- The first coordinate of the lines keeps its sign. -/
theorem sign_graphArc (hμ : 0 < μ) (hr : r ≠ 0) {st : ℝ} (hst : st ∈ Icc (0 : ℝ) 1)
    (w : Fin 2) (θ : ℝ) : Real.sign (graphArc μ r st w θ 0) = strandSign w := by
  have h := mul_pos hμ (rounded_pos (div_ne_zero hr hμ.ne') hst (θ / μ))
  fin_cases w
  · simpa [graphArc, point, strandSign] using Real.sign_of_pos h
  · simpa [graphArc, point, strandSign] using Real.sign_of_neg (neg_lt_zero.2 h)

/-- The two lines are disjoint and injectively parametrised. -/
theorem graphArc_inj (hμ : 0 < μ) (hr : r ≠ 0) {st : ℝ} (hst : st ∈ Icc (0 : ℝ) 1)
    {w w' : Fin 2} {θ θ' : ℝ} (h : graphArc μ r st w θ = graphArc μ r st w' θ') :
    w = w' ∧ θ = θ' := by
  have hs := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => Real.sign (p 0)) h
  simp only [sign_graphArc hμ hr hst] at hs
  refine ⟨?_, (point_inj.1 h).2.1⟩
  fin_cases w <;> fin_cases w' <;> simp [strandSign] at hs ⊢ <;> linarith

end Hyperbolic

namespace HyperbolicData

variable {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  (d : HyperbolicData S γ t₀ c)

open Classical in
/-- The move of the boundary of the smoothing of the time `t`: in the chart a point `(X, θ, h)`
goes to `(± μ · rounded (r / μ) st (θ / μ), θ, h)`, the sign that of `X`. -/
def smoothingMove (t μ st : ℝ) (m : Circle × ℂ) : Circle × ℂ :=
  if B.map (S.time (γ t)) m ∈ d.dom t then
    d.chart t (point (Real.sign (d.coords t m 0) *
      (μ * rounded (d.smoothingRadius t / μ) st (d.coords t m 1 / μ))) (d.coords t m 1)
        (d.coords t m 2))
  else m

variable {d} {t μ : ℝ} (ht : t ∈ d.times) (hμ : 0 < μ)
  {ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt t)).carrier} (hℓ : d.IsSmoothingLines t ℓ)
include ht hμ

/-- The move carries the lines along themselves. -/
theorem smoothingMove_arc (st : ℝ) (w : Fin 2) (θ : ℝ) :
    d.smoothingMove t μ st (d.chart t (graphArc μ (d.smoothingRadius t) 0 w θ)) =
      d.chart t (graphArc μ (d.smoothingRadius t) st w θ) := by
  rw [smoothingMove, if_pos (map_chart_mem ht _), coords_chart ht,
    sign_graphArc hμ (r := d.smoothingRadius t) (d.smoothingRadius_pos t).ne'
      (left_mem_Icc.2 zero_le_one)]
  simp [graphArc, point]

include hℓ

omit ht in
/-- A boundary point of the smoothed curve in the chart is on one of the lines. -/
theorem IsSmoothingLines.exists_eq_arc {y : (S.curve (d.smoothAt t)).carrier}
    (hy : y ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier) {m : Circle × ℂ}
    (hm : B.map (S.time (γ t)) m = (S.curve (d.smoothAt t)).toFun y)
    (hd : B.map (S.time (γ t)) m ∈ d.dom t) :
    ∃ w θ, ℓ w θ = y ∧ m = d.chart t (graphArc μ (d.smoothingRadius t) 0 w θ) := by
  obtain ⟨w, θ, rfl⟩ := hℓ.exists_eq y hy (hm ▸ hd)
  exact ⟨w, θ, rfl, B.injective_map _ (hm.trans (by rw [graphArc_stage_zero hμ, hℓ.toFun_eq]))⟩

/-- At the beginning nothing is moved. -/
theorem IsSmoothingLines.move_zero {y : (S.curve (d.smoothAt t)).carrier}
    (hy : y ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier) {m : Circle × ℂ}
    (hm : B.map (S.time (γ t)) m = (S.curve (d.smoothAt t)).toFun y) :
    d.smoothingMove t μ 0 m = m := by
  by_cases hd : B.map (S.time (γ t)) m ∈ d.dom t
  · obtain ⟨w, θ, -, rfl⟩ := hℓ.exists_eq_arc hμ hy hm hd
    exact smoothingMove_arc ht hμ 0 w θ
  · rw [smoothingMove, if_neg hd]

/-- The move is injective on the image of the boundary. -/
theorem IsSmoothingLines.move_injective {st : ℝ} (hst : st ∈ Icc (0 : ℝ) 1)
    {y y' : (S.curve (d.smoothAt t)).carrier}
    (hy : y ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier)
    (hy' : y' ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier) {m m' : Circle × ℂ}
    (hm : B.map (S.time (γ t)) m = (S.curve (d.smoothAt t)).toFun y)
    (hm' : B.map (S.time (γ t)) m' = (S.curve (d.smoothAt t)).toFun y')
    (h : d.smoothingMove t μ st m = d.smoothingMove t μ st m') : m = m' := by
  by_cases hd : B.map (S.time (γ t)) m ∈ d.dom t <;>
    by_cases hd' : B.map (S.time (γ t)) m' ∈ d.dom t
  · obtain ⟨w, θ, -, rfl⟩ := hℓ.exists_eq_arc hμ hy hm hd
    obtain ⟨w', θ', -, rfl⟩ := hℓ.exists_eq_arc hμ hy' hm' hd'
    rw [smoothingMove_arc ht hμ, smoothingMove_arc ht hμ] at h
    obtain ⟨rfl, rfl⟩ := graphArc_inj hμ (d.smoothingRadius_pos t).ne' hst (injective_chart ht h)
    rfl
  · refine absurd ?_ hd'
    rw [smoothingMove, if_pos hd, smoothingMove, if_neg hd'] at h
    exact h ▸ map_chart_mem ht _
  · refine absurd ?_ hd
    rw [smoothingMove, if_neg hd, smoothingMove, if_pos hd'] at h
    exact h ▸ map_chart_mem ht _
  · rwa [smoothingMove, if_neg hd, smoothingMove, if_neg hd'] at h

section Path

variable {η : ℝ → (S.curve (d.smoothAt t)).carrier}
  (hηb : ∀ x, η x ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier) {m : ℝ → Circle × ℂ}
  (hm : ∀ x, B.map (S.time (γ t)) (m x) = (S.curve (d.smoothAt t)).toFun (η x))
include hηb hm

/-- Near a parameter inside the chart a boundary curve follows one line. -/
theorem IsSmoothingLines.eventually_eq_arc (hmc : Continuous m) {x₀ : ℝ}
    (hd : B.map (S.time (γ t)) (m x₀) ∈ d.dom t) :
    ∃ w, ∀ᶠ x in 𝓝 x₀, B.map (S.time (γ t)) (m x) ∈ d.dom t ∧
      m x = d.chart t (graphArc μ (d.smoothingRadius t) 0 w (d.coords t (m x) 1)) := by
  have hr : d.smoothingRadius t ≠ 0 := (d.smoothingRadius_pos t).ne'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w, θ, -, he⟩ := hℓ.exists_eq_arc hμ (hηb x₀) (hm x₀) hd
  have hopen : IsOpen (B.map (S.time (γ t)) ⁻¹' d.dom t) :=
    (d.isAdaptedChart t ht).1.preimage (B.isLagrangian _).1.contMDiff.continuous
  have hc : ContinuousAt (fun x => d.coords t (m x) 0) x₀ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    ℝ).continuous.continuousAt.comp
      ((contMDiffAt_coords ht hd).continuousAt.comp hmc.continuousAt)
  have hne : Real.sign (d.coords t (m x₀) 0) = strandSign w := by
    rw [he, coords_chart ht, sign_graphArc hμ hr h01]
  have hev : ∀ᶠ x in 𝓝 x₀, Real.sign (d.coords t (m x) 0) = strandSign w := by
    rcases lt_trichotomy (d.coords t (m x₀) 0) 0 with h | h | h
    · filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds h)] with x hx
      rw [Real.sign_of_neg hx, ← hne, Real.sign_of_neg h]
    · rw [h, Real.sign_zero] at hne
      fin_cases w <;> simp [strandSign] at hne
    · filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds h)] with x hx
      rw [Real.sign_of_pos hx, ← hne, Real.sign_of_pos h]
  refine ⟨w, ?_⟩
  filter_upwards [hev, hmc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hd)] with x hx hxd
  refine ⟨hxd, ?_⟩
  obtain ⟨w', θ', -, he'⟩ := hℓ.exists_eq_arc hμ (hηb x) (hm x) hxd
  rw [he', coords_chart ht, sign_graphArc hμ hr h01] at hx
  have hw : w' = w := by fin_cases w <;> fin_cases w' <;> simp [strandSign] at hx ⊢ <;> linarith
  rw [he', coords_chart ht, hw]
  rfl

/-- Near a parameter outside the chart a boundary curve is not moved. -/
theorem IsSmoothingLines.eventually_move_eq_self (hmc : Continuous m) {x₀ : ℝ}
    (hd : B.map (S.time (γ t)) (m x₀) ∉ d.dom t) :
    ∀ᶠ x in 𝓝 x₀, ∀ st, d.smoothingMove t μ st (m x) = m x := by
  set K : Set (Circle × ℂ) := ⋃ w, (fun θ => d.chart t (graphArc μ (d.smoothingRadius t) 0 w θ))
    '' Icc (-(3 * μ)) (3 * μ) with hKdef
  have hK : IsClosed K := (isCompact_iUnion fun w => isCompact_Icc.image
    ((contMDiff_chart ht).continuous.comp ((contDiff_graphArc hμ.ne'
      (d.smoothingRadius_pos t).ne' w).continuous.comp (continuous_const.prodMk continuous_id)))).isClosed
  have hx₀ : m x₀ ∉ K := by
    simp only [hKdef, mem_iUnion, mem_image, not_exists, not_and]
    exact fun w θ _ h => hd (h ▸ map_chart_mem ht _)
  filter_upwards [hmc.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx₀)] with x hx st
  by_cases hxd : B.map (S.time (γ t)) (m x) ∈ d.dom t
  · obtain ⟨w, θ, -, he⟩ := hℓ.exists_eq_arc hμ (hηb x) (hm x) hxd
    rw [he, smoothingMove_arc ht hμ, graphArc_of_three_le hμ _ _ _ (le_of_not_gt fun h => hx ?_)]
    exact mem_iUnion.2 ⟨w, θ, ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, he.symm⟩
  · rw [smoothingMove, if_neg hxd]

/-- The moved curves depend smoothly on the stage and the parameter. -/
theorem IsSmoothingLines.contMDiff_move
    (hms : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × ℝ => d.smoothingMove t μ p.1 (m p.2) := by
  rintro ⟨st₀, x₀⟩
  by_cases hd : B.map (S.time (γ t)) (m x₀) ∈ d.dom t
  · obtain ⟨w, hw⟩ := hℓ.eventually_eq_arc ht hμ hηb hm hms.continuous hd
    have hθ : ContDiffAt ℝ ∞ (fun x => d.coords t (m x) 1) x₀ :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp
        x₀ (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_coords ht hd).comp x₀ hms.contMDiffAt))
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => graphArc μ (d.smoothingRadius t) p.1 w
        (d.coords t (m p.2) 1)) (st₀, x₀) :=
      ((contDiff_graphArc hμ.ne' (d.smoothingRadius_pos t).ne' w).contDiffAt).comp (st₀, x₀)
        (f := fun p : ℝ × ℝ => (p.1, d.coords t (m p.2) 1))
        (contDiffAt_fst.prodMk (hθ.comp (st₀, x₀) contDiffAt_snd))
    refine ((contMDiff_chart ht).contMDiffAt.comp (st₀, x₀) h1.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hw] with p hp
    conv_lhs => rw [hp.2]
    exact smoothingMove_arc ht hμ _ _ _
  · refine (hms.contMDiffAt.comp (st₀, x₀)
      contDiff_snd.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (hℓ.eventually_move_eq_self ht hμ hηb hm hms.continuous hd)] with p hp
    exact hp p.1

/-- The moved curves are transverse to the vector field. -/
theorem IsSmoothingLines.linearIndependent_move
    (hms : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m) {V : ℝ × (ℝ × ℂ) → ℝ × ℂ}
    (hVξ : ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
      ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩)
    {st : ℝ} {f : ℝ → ℝ × ℂ} (hf : ContDiff ℝ ∞ f)
    (hcov : ∀ x, SolidTorus.cover (f x) = d.smoothingMove t μ st (m x)) {x₀ : ℝ}
    (hind : LinearIndependent ℝ ![(show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m x₀ (1 : ℝ)),
      (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField (S.time (γ t)) (m x₀))]) :
    LinearIndependent ℝ ![deriv f x₀, V (S.time (γ t), f x₀)] := by
  set τ := S.time (γ t)
  let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (f x₀)
  have hDV : D (V (τ, f x₀)) =
      (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField τ (SolidTorus.cover (f x₀))) :=
    congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
      (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ τ (f x₀))
  have hfd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) f x₀
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv f x₀)) :=
    (hf.differentiable (by simp) x₀).hasDerivAt.hasFDerivAt.hasMFDerivAt
  have hcf := (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := f x₀)).hasMFDerivAt.comp
    x₀ hfd
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 : a • D (deriv f x₀) + b • D (V (τ, f x₀)) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]
  by_cases hd : B.map τ (m x₀) ∈ d.dom t
  · obtain ⟨w, hw⟩ := hℓ.eventually_eq_arc ht hμ hηb hm hms.continuous hd
    set r := d.smoothingRadius t
    set θ : ℝ → ℝ := fun x => d.coords t (m x) 1 with hθdef
    have hθ : HasDerivAt θ (deriv θ x₀) x₀ :=
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp
        x₀ (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_coords ht hd).comp x₀ hms.contMDiffAt))
        |>.differentiableAt (by simp)).hasDerivAt
    have harc : ∀ st', ∃ v : EuclideanSpace ℝ (Fin 3), v 1 = 1 ∧ v 2 = 0 ∧
        HasDerivAt (graphArc μ r st' w) v (θ x₀) := fun st' => by
      have hA : HasDerivAt (graphArc μ r st' w) (deriv (graphArc μ r st' w) (θ x₀)) (θ x₀) :=
        (((contDiff_graphArc hμ.ne' (d.smoothingRadius_pos t).ne' w).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt
      refine ⟨_, ?_, ?_, hA⟩
      · refine (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ℝ).hasFDerivAt.comp_hasDerivAt _ hA).unique ?_)
        exact (hasDerivAt_id' (θ x₀)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [graphArc, point])
      · refine (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          ℝ).hasFDerivAt.comp_hasDerivAt _ hA).unique ?_)
        exact (hasDerivAt_const (θ x₀) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [graphArc, point])
    have hmem : B.map τ (SolidTorus.cover (f x₀)) ∈ d.dom t := by
      rw [hcov, hw.self_of_nhds.2, smoothingMove_arc ht hμ]
      exact map_chart_mem ht _
    obtain ⟨z, hz, hzξ⟩ := vectorField_coords ht hmem
    obtain ⟨v, hv1, hv2, hv⟩ := harc st
    let T : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t)
        (SolidTorus.cover (f x₀))
    have hQ : T (D (deriv f x₀)) = deriv θ x₀ • v := by
      have h1 := ((contMDiffAt_coords ht hmem).mdifferentiableAt (by simp)).hasMFDerivAt.comp x₀ hcf
      have hQ' : (d.coords t ∘ SolidTorus.cover ∘ f) =ᶠ[𝓝 x₀]
          fun x => graphArc μ r st w (θ x) := hw.mono fun x hx => by
        simp only [Function.comp_apply, hcov]
        rw [hx.2, smoothingMove_arc ht hμ, coords_chart ht]
      have h2 := ((hv.scomp x₀ hθ).hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq hQ')
      refine Eq.trans ?_ ((DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)).trans ?_)
      · exact congrArg T (congrArg D (by simp :
          deriv f x₀ = ContinuousLinearMap.toSpanSingleton ℝ (deriv f x₀) (1 : ℝ)))
      · exact one_smul ℝ _
    have hQV : T (D (V (τ, f x₀))) = point 0 0 z := by rw [hDV]; exact hzξ
    have h3 := congrArg T h0
    rw [map_add, map_smul, map_smul, map_zero, hQ, hQV] at h3
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h3
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h3
    simp [hv1, hv2, point] at e1 e2
    have hb : b = 0 := e2.resolve_right hz
    refine ⟨e1.resolve_right fun hθ0 => ?_, hb⟩
    -- the velocity does not vanish
    obtain ⟨v₀, -, -, hv₀⟩ := harc 0
    have hm0 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m x₀
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (d.chart t)
          (graphArc μ r 0 w (θ x₀))).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (deriv θ x₀ • v₀))) :=
      (((contMDiff_chart ht).mdifferentiableAt (by simp)).hasMFDerivAt.comp x₀
        (hv₀.scomp x₀ hθ).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
          (hw.mono fun x hx => hx.2)
    refine hind.ne_zero 0 ?_
    show (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m x₀ (1 : ℝ)) = 0
    rw [hm0.mfderiv, hθ0, zero_smul]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (d.chart t)
        (graphArc μ r 0 w (θ x₀))
    exact (congrArg L (smul_zero (1 : ℝ))).trans (map_zero L)
  · have hid := hℓ.eventually_move_eq_self ht hμ hηb hm hms.continuous hd
    have e0 : SolidTorus.cover (f x₀) = m x₀ := by rw [hcov]; exact hid.self_of_nhds st
    have h2 := (hms.mdifferentiableAt (by simp) (x := x₀)).hasMFDerivAt.congr_of_eventuallyEq
      (f₁ := SolidTorus.cover ∘ f) (hid.mono fun x hx => by simp [hcov, hx st])
    have e1 : D (deriv f x₀) = (show EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) m x₀ (1 : ℝ)) :=
      (congrArg D (by simp :
        deriv f x₀ = ContinuousLinearMap.toSpanSingleton ℝ (deriv f x₀) (1 : ℝ))).trans
        (DFunLike.congr_fun (hasMFDerivAt_unique hcf h2) (1 : ℝ))
    rw [e1, hDV, e0] at h0
    exact LinearIndependent.pair_iff.1 hind a b h0

end Path

/-- **The class after the move.**  Curves `η` along the boundary of the smoothed curve which run
forward and meet each of its circles give, moved and framed by the vector field, its class. -/
theorem eq_linkClass_of_smoothingMove [T2Space X]
    (htr : (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)))
    {L : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (hL : (S.curve (d.smoothAt t)).HasLink B (S.time (γ t)) L)
    {V : ℝ × (ℝ × ℂ) → ℝ × ℂ} (hV : ContDiff ℝ ∞ V)
    (hVper : ∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x))
    (hVξ : ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
      ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩)
    {n : ℕ} {η : Fin n → ℝ → (S.curve (d.smoothAt t)).carrier}
    (hη : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (η k) ∧ ∀ x, η k (x + 1) = η k x ∧
      η k x ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt t)).carrier ∧
      0 < BorderedRiemannSurface.boundarySpeed (η k) univ x)
    (hhit : ∀ {n'} (γ' : Fin n' → ℝ → (S.curve (d.smoothAt t)).carrier),
      IsBoundaryLoops γ' → ∀ j, ∃ k x x', η k x = γ' j x')
    {a : Fin n → ℝ → ℝ × ℂ} (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hcore : ∀ k x m, B.map (S.time (γ t)) m = (S.curve (d.smoothAt t)).toFun (η k x) →
      SolidTorus.cover (a k x) = d.smoothingMove t μ 1 m)
    (hgerm : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p =>
      SolidTorus.cover (SolidTorus.fieldLift (a k) (fun x => V (S.time (γ t), a k x)) p)) :
    L = hgerm.linkClass := by
  classical
  set τ := S.time (γ t)
  have hπ := SolidTorus.isLatticeCover_cover
  obtain ⟨n', bL, hbL, hubL, rfl⟩ := hL
  choose m hm using fun k x => htr.1 ((hη k).2 x).2.1
  have hms : ∀ k, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (m k) := fun k => by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ((S.curve (d.smoothAt t)).toFun ∘ η k) :=
      (S.curve (d.smoothAt t)).contMDiff_toFun.comp (hη k).1
    have he : B.map τ ∘ m k = (S.curve (d.smoothAt t)).toFun ∘ η k := funext (hm k)
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian τ).1.contMDiff
      (B.isLagrangian τ).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian τ).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  have hmper : ∀ k x, m k (x + 1) = m k x := fun k x => B.injective_map τ (by
    rw [hm, hm, ((hη k).2 x).1])
  -- the lifts of the moved curves
  choose g hg hgc using fun k => SolidTorus.exists_lift
    (hℓ.contMDiff_move ht hμ (fun x => ((hη k).2 x).2.1) (hm k) (hms k))
  have hmem : ∀ k, g k (1, 0) - a k 0 ∈ SolidTorus.deck := fun k =>
    (hπ.2.2.2 _ _).1 (by rw [hgc, hcore k 0 _ (hm k 0)])
  let F : ℝ → Fin n → ℝ → ℝ × ℂ := fun st k x => g k (st, x) - (g k (1, 0) - a k 0)
  have hF : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 k p.2 := fun k =>
    (hg k).sub contDiff_const
  have hFc : ∀ st k x, SolidTorus.cover (F st k x) = d.smoothingMove t μ st (m k x) :=
    fun st k x => ((hπ.2.2.2 _ _).2 (by simpa [F] using neg_mem (hmem k))).trans (hgc k (st, x))
  have hFs : ∀ st k, ContDiff ℝ ∞ (F st k) := fun st k =>
    (hF k).comp (contDiff_const.prodMk contDiff_id)
  have hFper : ∀ st k x, F st k (x + 1) - F st k x ∈ SolidTorus.deck := fun st k x =>
    (hπ.2.2.2 _ _).1 (by rw [hFc, hFc, hmper])
  have hF1 : ∀ k x, F 1 k x = a k x := fun k x => by
    have h := hπ.eq_of_forall_sub_mem (g := fun x => F 1 k x - a k x)
      ((hFs 1 k).continuous.sub (ha k).continuous)
      (fun y => (hπ.2.2.2 _ _).1 (by rw [hFc, hcore k y _ (hm k y)])) x 0
    simpa [F, sub_eq_zero] using h
  let G : ℝ → Fin n → ℝ → ℝ × ℂ := fun st k x => V (τ, F st k x)
  have hG : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 k p.2 := fun k =>
    hV.comp (contDiff_const.prodMk (hF k))
  have hGper : ∀ st k, Function.Periodic (G st k) 1 := fun st k x => by
    simp only [G]
    rw [← hVper τ (F st k x) _ (hFper st k x), add_sub_cancel]
  have hgerms : ∀ st ∈ Icc (0 : ℝ) 1, IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => SolidTorus.cover (SolidTorus.fieldLift (F st k) (G st k) p) := fun st hst => by
    refine isBandGerm_cover_fieldLift (hFs st) (fun k => hV.comp (contDiff_const.prodMk (hFs st k)))
      (hFper st) (hGper st) (fun k x => ?_) fun i j x y h => ?_
    · exact hℓ.linearIndependent_move ht hμ (fun z => ((hη k).2 z).2.1) (hm k) (hms k) hVξ
        (hFs st k) (hFc st k) (htr.linearIndependent_velocity (hη k).1
          (fun z => ((hη k).2 z).2.1) (hms k) (hm k) ((hη k).2 x).2.2)
    · have hmm := hℓ.move_injective ht hμ hst ((hη i).2 x).2.1 ((hη j).2 y).2.1 (hm i x) (hm j y)
        (by rw [← hFc, ← hFc, h])
      refine hgerm.2.2.2.1 i j x y ?_
      simp only [SolidTorus.fieldLift_core, hcore i x _ (hm i x), hcore j y _ (hm j y), hmm]
  have hend : (hgerms 1 (right_mem_Icc.2 zero_le_one)).linkClass = hgerm.linkClass :=
    IsBandGerm.linkClass_congr _ _ (funext fun k => funext fun p => by
      simp only [G, SolidTorus.fieldLift, hF1])
  rw [← hend, ← linkClass_fieldLift_eq hF hG hgerms]
  have h0 := hgerms 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨w, hw, hfam⟩ := h0.exists_pos_isBandFamily_thinBand
  rw [h0.linkClass_eq_mk_thinBand hw (hfam w hw le_rfl)]
  have hF0 : ∀ k x, SolidTorus.cover (F 0 k x) = m k x := fun k x =>
    (hFc 0 k x).trans (hℓ.move_zero ht hμ ((hη k).2 x).2.1 (hm k x))
  refine (hubL.mk_eq_of_hit (hfam w hw le_rfl) (η := η)
    (fun k => ⟨(hη k).1, fun x => ((hη k).2 x).2⟩)
    (fun k x => ?_) fun γ' hγ' j => hhit γ' hγ' j).symm
  have hpt : thinBand w (fun k p => SolidTorus.cover (SolidTorus.fieldLift (F 0 k) (G 0 k) p)) k
      (x, 0) = m k x := by rw [thinBand_apply, mul_zero, SolidTorus.fieldLift_core, hF0]
  refine ⟨by rw [hpt, hm], w, 0, hw, ?_⟩
  refine (mfderiv_thinBand_fieldLift_snd (a := F 0) (v := G 0) (hFs 0 k)
    (hV.comp (contDiff_const.prodMk (hFs 0 k))) w x).trans ?_
  refine Eq.trans ?_ ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm
  refine congrArg (w • ·) ?_
  exact ((congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
    (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) (hVξ τ (F 0 k x))).trans
    (congrArg (fun q => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField τ q))
      ((hF0 k x).trans hpt.symm)))

end HyperbolicData

end SkeinsOnBranes

end
