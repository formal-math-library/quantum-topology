/-
Lemmas only: the moved boundary of the smoothing tends to the cores of the smoothed bands.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Lifts
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.SmoothingPaths

/-!
# The limit of the moved smoothings

As the time tends to that of the crossing and the smoothed curve, reparametrised away from the
node, to the nodal one, the curves over the cores of the smoothed bands, moved, have lifts tending
to those of the cores with their derivatives.

## Main definitions

* `SkeinsOnBranes.HyperbolicData.smoothings`: the filter of the limit.

## Main results

* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.eventually_isStraightOnBand`: the
  curves run forward.
* `SkeinsOnBranes.HyperbolicData.Reference.IsSmoothedBands.eventually_exists_lifts`: the lifts.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- Near a parameter two lifts of one path differ by a translation. -/
theorem eventuallyEq_add_of_cover_eq {f g : ℝ → ℝ × ℂ} (hf : Continuous f) (hg : Continuous g)
    {x₀ : ℝ} (h : ∀ᶠ x in 𝓝 x₀, SolidTorus.cover (f x) = SolidTorus.cover (g x)) :
    f x₀ - g x₀ ∈ SolidTorus.deck ∧ f =ᶠ[𝓝 x₀] fun x => g x + (f x₀ - g x₀) := by
  have hπ := SolidTorus.isLatticeCover_cover
  have hz : f x₀ - g x₀ ∈ SolidTorus.deck := (hπ.2.2.2 _ _).1 h.self_of_nhds
  refine ⟨hz, ?_⟩
  filter_upwards [h, ((hf.sub (hg.add continuous_const)).fst.abs.continuousAt).eventually_lt
    continuousAt_const (show |(f x₀ - (g x₀ + (f x₀ - g x₀))).1| < 2 * π by
      simpa using Real.two_pi_pos)] with x hx hlt
  refine eq_of_cover_eq (hx.trans ((hπ.2.2.2 _ _).2 (by simpa using neg_mem hz))) ?_
  simpa using hlt

/-- Near a parameter where a translate of a lift is within half a turn of a curve, the nearby
lift over that curve is that translate. -/
theorem liftNear_eventuallyEq {f a₀ : ℝ → ℝ × ℂ} (hf : Continuous f) (ha₀ : Continuous a₀)
    {c : ℝ → Circle × ℂ} {z : ℝ × ℂ} (hz : z ∈ SolidTorus.deck) {x₀ : ℝ}
    (hlt : ‖f x₀ + z - a₀ x₀‖ < π) (hc : ∀ᶠ x in 𝓝 x₀, SolidTorus.cover (f x) = c x) :
    (fun x => liftNear (a₀ x) (c x)) =ᶠ[𝓝 x₀] fun x => f x + z := by
  filter_upwards [hc, ((hf.add continuous_const).sub ha₀).norm.continuousAt.eventually_lt
    continuousAt_const hlt] with x hx hlt'
  refine liftNear_eq (((SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (by simpa using hz)).trans hx)
    (lt_of_le_of_lt ?_ hlt')
  exact norm_fst_le (f x + z - a₀ x)

/-- What holds near a pair holds near the nearby ones. -/
theorem eventually_eventually_prod {α β : Type*} [TopologicalSpace β] {l : Filter α} {b : β}
    {p : α × β → Prop} (h : ∀ᶠ q in l ×ˢ 𝓝 b, p q) :
    ∀ᶠ q in l ×ˢ 𝓝 b, ∀ᶠ y in 𝓝 q.2, p (q.1, y) := by
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 h
  filter_upwards [hpa.prod_mk (eventually_eventually_nhds.2 hpb)] with q hq
  exact hq.2.mono fun y hy => hp hq.1 hy

/-- At the end of the move the lines are smooth in the radius up to `0`. -/
theorem contDiffAt_graphArc_zero {μ : ℝ} (w : Fin 2) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => graphArc μ p.1 1 w p.2) (0, θ) := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rounded (p.1 / μ) 1 (p.2 / μ)) (0, θ) := by
    refine ContDiffAt.comp (g := fun q : ℝ × ℝ => rounded q.1 1 q.2)
      (f := fun p : ℝ × ℝ => (p.1 / μ, p.2 / μ)) (0, θ) ?_
      ((contDiffAt_fst.div_const μ).prodMk (contDiffAt_snd.div_const μ))
    simpa using contDiffAt_rounded_zero (θ / μ)
  exact contDiff_point.contDiffAt.comp (0, θ)
    ((contDiffAt_const.mul (contDiffAt_const.mul h)).prodMk
    (contDiffAt_snd.prodMk (contDiffAt_const (c := (0 : ℝ)))))

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The times on the side of the smoothed curves with maps close in the first derivatives to the
nodal curve, and smooth, away from `U`. -/
def smoothings (U : Set X) : Filter (ℝ × ((S.curve d.nodal).carrier → X)) :=
  (𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E) (S.curve d.nodal).toFun
      ((S.curve d.nodal).toFun ⁻¹' Uᶜ)) ⊓
    𝓟 {p | ∀ y ∈ (S.curve d.nodal).toFun ⁻¹' Uᶜ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 y}

/-- What holds along the limit holds of the close maps at the close times which are smooth. -/
theorem eventually_smoothings_iff (U : Set X)
    (P : ℝ × ((S.curve d.nodal).carrier → X) → Prop) :
    (∀ᶠ p in d.smoothings U, P p) ↔
      ∀ᶠ p in 𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀ ×ˢ c1Filter (𝓡∂ 2) 𝓘(ℝ, E)
          (S.curve d.nodal).toFun ((S.curve d.nodal).toFun ⁻¹' Uᶜ),
        (∀ y ∈ (S.curve d.nodal).toFun ⁻¹' Uᶜ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 y) → P p :=
  eventually_inf_principal

variable {d} {U : Set X}

/-- The times tend to that of the crossing. -/
theorem tendsto_fst_smoothings : Tendsto Prod.fst (d.smoothings U) (𝓝[d.times] t₀) :=
  ((tendsto_fst.mono_left inf_le_left).mono_right (nhdsWithin_mono _ fun _ ht => ht.1))

/-- The times are times of the data on the side of the smoothed curves. -/
theorem eventually_smoothings_times :
    ∀ᶠ p in d.smoothings U, p.1 ∈ d.times ∧ 0 < d.smoothParam p.1 := by
  have h : ∀ᶠ t in 𝓝[{t ∈ d.times | 0 < d.smoothParam t}] t₀, t ∈ d.times ∧ 0 < d.smoothParam t :=
    eventually_nhdsWithin_of_forall fun t ht => ht
  exact (h.prod_inl _).filter_mono inf_le_left

/-- The radius of the smoothing tends to `0`. -/
theorem tendsto_smoothingRadius :
    Tendsto (fun p : ℝ × ((S.curve d.nodal).carrier → X) => d.smoothingRadius p.1)
      (d.smoothings U) (𝓝 0) :=
  d.tendsto_radius.comp (tendsto_fst.mono_left inf_le_left)

/-- The derivative of the coordinates of a path under a map. -/
theorem hasDerivAt_coordsAt {t : ℝ} (ht : t ∈ d.times) {g : (S.curve d.nodal).carrier → X}
    {q : ℝ → (S.curve d.nodal).carrier} {x : ℝ} (hd : g (q x) ∈ d.dom t)
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) g (q x))
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) q x) :
    HasDerivAt (fun y => d.coordsAt t (g (q y))) (modelEquiv.symm (realCoord
      (show Fin 3 → ℂ from (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t)
        (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) g (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) q ⟨x, (1 : ℝ)⟩))).2))) x := by
  have h1 := ((d.isAdaptedChart t ht).isPointChart.mdifferentiableAt hd).hasMFDerivAt.comp x
    (hg.hasMFDerivAt.comp x hq.hasMFDerivAt)
  let D₁ : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) (g (q x))
  let D₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) g (q x)
  let D₃ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) q x
  have h2 : HasFDerivAt (fun y => d.coord t (g (q y))) (D₁.comp (D₂.comp D₃)) x :=
    hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact modelEquiv.symm.hasFDerivAt.comp_hasDerivAt x
    (realCoord.hasFDerivAt.comp_hasDerivAt x h2.hasDerivAt)

namespace Reference

namespace IsSmoothedBands

variable {R : d.Reference} {μ : ℝ} {bp : Fin R.count → ℝ × ℝ → Circle × ℂ} {m : ℕ}
  {bz : Fin m → ℝ × ℝ → Circle × ℂ} (h : R.IsSmoothedBands μ bp bz)
include h

/-- Outside the middle of the window, below half its width, the cores run by increasing `θ`. -/
theorem deriv_coords_pos_of_outside {k : Fin m} {s : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀)
    (h1 : 5 / 2 * μ < |d.coords t₀ (bz k (s, 0)) 1|)
    (h2 : |d.coords t₀ (bz k (s, 0)) 1| < R.wins.half) :
    0 < deriv (fun x => d.coords t₀ (bz k (x, 0)) 1) s := by
  obtain ⟨j, a, v, hv, hev⟩ := h.eventually_core (k := k) (s := s) fun hc => h1.not_ge hc.2
  have hs := hev.self_of_nhds
  obtain ⟨w, θ, hθ, hwin⟩ := R.exists_window_of_mem_dom (hs ▸ hd)
  rw [hs, hθ, coords_chart d.mem_times] at h2
  have hθh : |θ| < R.wins.half := by simpa [point] using h2
  obtain ⟨hj, n, hn⟩ := hwin hθh.le
  have hsp := R.wins.speed_pos w
  let F : ℝ → ℝ := fun x => (a + v * x - R.wins.pos w - n) / R.wins.speed w
  have hF : HasDerivAt F (v / R.wins.speed w) s := by
    simpa [F] using (((((hasDerivAt_id s).const_mul v).const_add a).sub_const
      (R.wins.pos w)).sub_const (n : ℝ)).div_const (R.wins.speed w)
  have hFs : F s = θ := by
    simp only [F, hn]
    field_simp
    ring
  have he : (fun x => d.coords t₀ (bz k (x, 0)) 1) =ᶠ[𝓝 s] F := by
    filter_upwards [hev, hF.continuousAt.abs.eventually_lt continuousAt_const (hFs ▸ hθh)]
      with x hx hlt
    have hu : a + v * x = R.wins.pos w + R.wins.speed w * F x + n := by
      simp only [F]
      field_simp
      ring
    rw [hx, hu, ← hj, R.cover_core_window w n hlt.le, coords_chart d.mem_times]
    simp [point]
  rw [he.deriv_eq, hF.deriv]
  exact div_pos hv hsp

variable {L : Fin R.count → ℝ → (S.curve d.nodal).carrier}
  {P : Circle × ℂ → (S.curve d.nodal).carrier} (hL : R.IsNodalLoops L P)
  (hU : ∀ y ∈ U, y ∈ d.dom t₀ ∧ |d.coordsAt t₀ y 1| < 2 * μ)
include hL hU

/-- Outside the middle of the window the velocities of the nearby curves converge. -/
theorem tendsto_velocity {k : Fin m} {s₀ : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s₀, 0)) 1| ≤ 5 / 2 * μ)) {j : Fin R.count} {a v : ℝ}
    (hev : ∀ᶠ x in 𝓝 s₀, bz k (x, 0) = SolidTorus.cover (R.core j (a + v * x)) ∧
      P (bz k (x, 0)) = L j (a + v * x)) :
    (∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) q.1.2 (L j (a + v * q.2))) ∧
    Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ => (q.1.1,
        tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2
          (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩)))
      (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝[d.times] t₀ ×ˢ 𝓝 (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (S.curve d.nodal).toFun
        (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨s₀, (1 : ℝ)⟩))) := by
  have hR : ∀ᶠ x in 𝓝 s₀, L j (a + v * x) ∈ (S.curve d.nodal).toFun ⁻¹' Uᶜ := by
    filter_upwards [hev, (h.isClosed_window k (5 / 2 * μ)).isOpen_compl.mem_nhds hout]
      with x hx hxo
    exact hx.2 ▸ h.point_notMem hL hU hxo
  refine ⟨?_, (tendsto_fst_smoothings.comp tendsto_fst).prodMk
    ((tendsto_tangentMap_velocity_of_eventually
      ((S.curve d.nodal).contMDiff_toFun.of_le (by simp))
      (((hL.contMDiff j).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff).of_le (by simp))
      hR).comp ((tendsto_snd.mono_left inf_le_left).prodMap tendsto_id))⟩
  have hsm : ∀ᶠ p in d.smoothings U,
      ∀ y ∈ (S.curve d.nodal).toFun ⁻¹' Uᶜ, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ p.2 y :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hsm.prod_mk hR] with q hq
  exact (hq.1 _ hq.2).mdifferentiableAt (by simp)

/-- **The coordinates converge.**  In the chart, outside the middle of the window, the coordinates
of the nearby curves over the cores tend to those of the cores, with their derivatives. -/
theorem tendsto_coordsAt_point {k : Fin m} {s₀ : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀)
    (hout : 5 / 2 * μ < |d.coords t₀ (bz k (s₀, 0)) 1|) :
    (∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      q.1.2 (P (bz k (q.2, 0))) ∈ d.dom q.1.1 ∧
        DifferentiableAt ℝ (fun x => d.coordsAt q.1.1 (q.1.2 (P (bz k (x, 0))))) q.2) ∧
    Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        (d.coordsAt q.1.1 (q.1.2 (P (bz k (q.2, 0)))),
          deriv (fun x => d.coordsAt q.1.1 (q.1.2 (P (bz k (x, 0))))) q.2))
      (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝 (d.coords t₀ (bz k (s₀, 0)), deriv (fun x => d.coords t₀ (bz k (x, 0))) s₀)) := by
  have hno : ¬ (B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s₀, 0)) 1| ≤ 5 / 2 * μ) := fun hc => hout.not_ge hc.2
  obtain ⟨j, a, v, -, hev⟩ := h.eventually_point hL hno
  obtain ⟨hsm, hvel⟩ := h.tendsto_velocity hL hU hno hev
  have hqs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun x => L j (a + v * x) :=
    (hL.contMDiff j).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  set q₀ : TangentBundle (𝓡∂ 2) (S.curve d.nodal).carrier :=
    tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨s₀, (1 : ℝ)⟩ with hq₀
  have hy₀ : (S.curve d.nodal).toFun (L j (a + v * s₀)) ∈ d.dom t₀ := by
    rw [hL.toFun_eq, ← hev.self_of_nhds.1]
    exact hd
  obtain ⟨W, hW, hWev⟩ :=
    ChartFamily.eventually_mem d.isOpen_region d.mem_dom_iff d.mem_times hy₀
  have hval : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
      q.1.2 (L j (a + v * q.2))) (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝 ((S.curve d.nodal).toFun (L j (a + v * s₀)))) :=
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).tendsto _).comp
      (tendsto_snd.comp hvel)
  have hpt := eventually_eventually_prod (l := d.smoothings U) (hev.prod_inr _)
  have hgood : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      q.1.1 ∈ d.times ∧ q.1.2 (L j (a + v * q.2)) ∈ d.dom q.1.1 := by
    filter_upwards [((tendsto_fst_smoothings (U := U)).eventually hWev).prod_inl (𝓝 s₀),
      hval.eventually hW] with q hq hq'
    exact ⟨hq.1, hq.2 _ hq'⟩
  have hder : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      HasDerivAt (fun x => d.coordsAt q.1.1 (q.1.2 (P (bz k (x, 0)))))
        (modelEquiv.symm (realCoord (show Fin 3 → ℂ from
          (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord q.1.1) (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2
            (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩))).2))) q.2 := by
    filter_upwards [hgood, hsm, hpt] with q hq hq' hqp
    exact (hasDerivAt_coordsAt (q := fun x => L j (a + v * x)) hq.1 hq.2 hq'
      (hqs.mdifferentiableAt (by simp))).congr_of_eventuallyEq
      (hqp.mono fun x hx => by simp [hx.2])
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood, hder, hev.prod_inr _] with q hq hq' hqp
    exact ⟨hqp.2 ▸ hq.2, hq'.differentiableAt⟩
  -- the limit of the tangent vectors in the charts
  have hC1 := (ChartFamily.tendstoC1At_chart d.isOpen_region d.mem_dom_iff d.continuousOn_coord
    d.isAdaptedChart d.mem_times hy₀).2
      (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (S.curve d.nodal).toFun q₀) rfl
  have hT := hC1.comp hvel
  have hlim : Tendsto (fun v : TangentBundle 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) =>
      (modelEquiv.symm (realCoord v.proj),
        modelEquiv.symm (realCoord (show Fin 3 → ℂ from v.2))))
      (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀)
        (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (S.curve d.nodal).toFun q₀))) _ :=
    ((modelEquiv.symm.continuous.comp (realCoord.continuous.comp
      (FiberBundle.continuous_proj (Fin 3 → ℂ) (TangentSpace 𝓘(ℝ, Fin 3 → ℂ))))).prodMk
      (modelEquiv.symm.continuous.comp (realCoord.continuous.comp (continuous_snd.comp
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 3 → ℂ)).continuous)))).tendsto _
  have hd₀ : HasDerivAt (fun x => d.coords t₀ (bz k (x, 0)))
      (modelEquiv.symm (realCoord (show Fin 3 → ℂ from
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀)
          (tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (S.curve d.nodal).toFun q₀)).2))) s₀ :=
    (hasDerivAt_coordsAt (q := fun x => L j (a + v * x)) d.mem_times hy₀
      ((S.curve d.nodal).contMDiff_toFun.mdifferentiableAt (by simp))
      (hqs.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (hev.mono fun x hx => by simp only [hL.toFun_eq, coordsAt_map, hx.1])
  rw [hd₀.deriv, show d.coords t₀ (bz k (s₀, 0)) =
      d.coordsAt t₀ ((S.curve d.nodal).toFun (L j (a + v * s₀))) by
    rw [hL.toFun_eq, coordsAt_map, ← hev.self_of_nhds.1]]
  refine (hlim.comp hT).congr' ?_
  filter_upwards [hder, hev.prod_inr _] with q hq hqp
  refine Prod.ext ?_ hq.deriv.symm
  simp only [Function.comp_apply]
  rw [hqp.2]
  rfl

/-- **The parameters converge.**  In the chart the parameters on the lines tend to `θ` of the
cores, with their derivatives. -/
theorem tendsto_smoothingParam {k : Fin m} {s₀ : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀) :
    (∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      DifferentiableAt ℝ (fun x => d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0))) q.2) ∧
    Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        (d.smoothingParam q.1.1 μ q.1.2 P (bz k (q.2, 0)),
          deriv (fun x => d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0))) q.2))
      (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝 (d.coords t₀ (bz k (s₀, 0)) 1, deriv (fun x => d.coords t₀ (bz k (x, 0)) 1) s₀)) := by
  have hμ := h.pos
  set θ := fun x => d.coords t₀ (bz k (x, 0)) 1 with hθdef
  have hθs : ContDiffAt ℝ ∞ θ s₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp s₀
      ((h.contDiffAt_coords_bz hd).comp s₀ (f := fun y : ℝ => (y, (0 : ℝ)))
        (contDiffAt_id.prodMk contDiffAt_const))
  have hθd : ∀ᶠ x in 𝓝 s₀, DifferentiableAt ℝ θ x :=
    ((hθs.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp)
  have hθ' : Tendsto (deriv θ) (𝓝 s₀) (𝓝 (deriv θ s₀)) :=
    ((hθs.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).tendsto
  rcases lt_or_ge |θ s₀| (7 / 2 * μ) with hlt | hge
  · have hopen := eventually_eventually_prod (l := d.smoothings U)
      (((h.isOpen_window k (7 / 2 * μ)).eventually_mem
        (show s₀ ∈ _ from ⟨hd, hlt⟩)).prod_inr _)
    have he : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
        (fun x => d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0))) =ᶠ[𝓝 q.2] θ := by
      filter_upwards [hopen] with q hq
      filter_upwards [hq] with x hx
      simp [smoothingParam, θ, plateau_eq_one (by positivity : 0 < 7 / 2 * μ) hx.2.le]
    refine ⟨?_, ((hθs.continuousAt.tendsto.prodMk_nhds hθ').comp tendsto_snd).congr' ?_⟩
    · filter_upwards [he, hθd.prod_inr _] with q hq hq'
      exact hq'.congr_of_eventuallyEq hq
    · filter_upwards [he] with q hq
      exact Prod.ext hq.self_of_nhds.symm hq.deriv_eq.symm
  · have hθout : 5 / 2 * μ < |θ s₀| := by linarith
    obtain ⟨hYd, hY⟩ := h.tendsto_coordsAt_point hL hU hd hθout
    set χ := plateau (7 / 2 * μ)
    have hχ : ∀ x, HasDerivAt χ (deriv χ x) x := fun x =>
      (((contDiff_plateau _).differentiable (by simp)) x).hasDerivAt
    let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    have hder : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
        HasDerivAt (fun x => d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0)))
          (deriv χ (θ q.2) * deriv θ q.2 * θ q.2 + χ (θ q.2) * deriv θ q.2 +
            (-(deriv χ (θ q.2) * deriv θ q.2) *
                π₁ (d.coordsAt q.1.1 (q.1.2 (P (bz k (q.2, 0))))) +
              (1 - χ (θ q.2)) *
                π₁ (deriv (fun x => d.coordsAt q.1.1 (q.1.2 (P (bz k (x, 0))))) q.2))) q.2 := by
      filter_upwards [hYd, hθd.prod_inr _] with q hq hq'
      have h1 : HasDerivAt (fun x => χ (θ x)) (deriv χ (θ q.2) * deriv θ q.2) q.2 :=
        (hχ _).comp q.2 hq'.hasDerivAt
      exact (h1.mul hq'.hasDerivAt).add
        ((h1.const_sub 1).mul (π₁.hasFDerivAt.comp_hasDerivAt q.2 hq.2.hasDerivAt))
    refine ⟨hder.mono fun q hq => hq.differentiableAt, ?_⟩
    have hΘ : π₁ (d.coords t₀ (bz k (s₀, 0))) = θ s₀ := rfl
    have hΘ' : π₁ (deriv (fun x => d.coords t₀ (bz k (x, 0))) s₀) = deriv θ s₀ := by
      have hh : HasDerivAt (fun x => d.coords t₀ (bz k (x, 0)))
          (deriv (fun x => d.coords t₀ (bz k (x, 0))) s₀) s₀ :=
        (((h.contDiffAt_coords_bz hd).comp s₀ (f := fun y : ℝ => (y, (0 : ℝ)))
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
      exact (π₁.hasFDerivAt.comp_hasDerivAt s₀ hh).deriv.symm
    have hχc : Tendsto (fun x => (χ (θ x), deriv χ (θ x), θ x, deriv θ x)) (𝓝 s₀)
        (𝓝 (χ (θ s₀), deriv χ (θ s₀), θ s₀, deriv θ s₀)) :=
      ((contDiff_plateau _).continuous.continuousAt.comp hθs.continuousAt).tendsto.prodMk_nhds
        ((((contDiff_plateau _).continuous_deriv (by simp)).continuousAt.comp
          hθs.continuousAt).tendsto.prodMk_nhds (hθs.continuousAt.tendsto.prodMk_nhds hθ'))
    let G : (ℝ × ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ × ℝ :=
      fun z => (z.1.1 * z.1.2.2.1 + (1 - z.1.1) * π₁ z.2.1,
        z.1.2.1 * z.1.2.2.2 * z.1.2.2.1 + z.1.1 * z.1.2.2.2 +
          (-(z.1.2.1 * z.1.2.2.2) * π₁ z.2.1 + (1 - z.1.1) * π₁ z.2.2))
    have hG : Continuous G := by fun_prop
    have hlim := (hG.tendsto _).comp ((hχc.comp tendsto_snd).prodMk_nhds hY)
    have e : G ((χ (θ s₀), deriv χ (θ s₀), θ s₀, deriv θ s₀), d.coords t₀ (bz k (s₀, 0)),
        deriv (fun x => d.coords t₀ (bz k (x, 0))) s₀) = (θ s₀, deriv θ s₀) := by
      simp only [G, hΘ, hΘ']
      exact Prod.ext (by ring) (by ring)
    rw [e] at hlim
    refine hlim.congr' ?_
    filter_upwards [hder] with q hq
    exact Prod.ext rfl hq.deriv.symm

/-- **The band is eventually straight.** -/
theorem eventually_isStraightOnBand :
    ∀ᶠ p in d.smoothings U, d.IsStraightOnBand μ p.1 p.2 P bz := by
  have hμ := h.pos
  suffices hk : ∀ k, ∀ᶠ p in d.smoothings U, ∀ s ∈ Icc (0 : ℝ) 1,
      B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ →
      3 * μ ≤ |d.coords t₀ (bz k (s, 0)) 1| → |d.coords t₀ (bz k (s, 0)) 1| ≤ 8 * μ →
      p.2 (P (bz k (s, 0))) ∈ d.dom p.1 ∧
        0 < strandSign (side (d.coords t₀ (bz k (s, 0)) 0)) *
          d.coordsAt p.1 (p.2 (P (bz k (s, 0)))) 0 ∧
        0 < deriv (fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0))) s by
    filter_upwards [eventually_all.2 hk] with p hp k s hd h1 h2
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Icc s
    have hper : Function.Periodic (fun x => bz k (x, 0)) 1 := fun x => h.isBandFamily.2.1 k x 0
    have e : bz k (s - n, 0) = bz k (s, 0) := by simpa using hper.sub_int_mul_eq n (x := s)
    have e' : deriv (fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0))) (s - n) =
        deriv (fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0))) s := by
      have hf : (fun x => d.smoothingParam p.1 μ p.2 P (bz k (x + (-n : ℝ), 0))) =
          fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0)) := funext fun x => by
        rw [show bz k (x + -(n : ℝ), 0) = bz k (x, 0) by
          simpa [sub_eq_add_neg] using hper.sub_int_mul_eq n (x := x)]
      have := congrArg (deriv · s) hf
      simp only [deriv_comp_add_const (f := fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0)))]
        at this
      rwa [← sub_eq_add_neg] at this
    have := hp k (s - n) hn
    rw [e, e'] at this
    exact this hd h1 h2
  intro k
  -- the predicate is wanted on a compact set
  set K : Set ℝ := Icc 0 1 ∩ ({s | B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| ≤ 8 * μ} ∩
    {s | B.map (S.time (γ t₀)) (bz k (s, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s, 0)) 1| < 3 * μ}ᶜ) with hKdef
  have hK : IsCompact K := isCompact_Icc.inter_right
    ((h.isClosed_window k _).inter (h.isOpen_window k _).isClosed_compl)
  suffices hK' : ∀ᶠ p in d.smoothings U, ∀ s ∈ K, p.2 (P (bz k (s, 0))) ∈ d.dom p.1 ∧
      0 < strandSign (side (d.coords t₀ (bz k (s, 0)) 0)) *
        d.coordsAt p.1 (p.2 (P (bz k (s, 0)))) 0 ∧
      0 < deriv (fun x => d.smoothingParam p.1 μ p.2 P (bz k (x, 0))) s from
    hK'.mono fun p hp s hs hd h1 h2 =>
      hp s ⟨hs, ⟨hd, h2⟩, fun hc => hc.2.not_ge h1⟩
  refine eventually_forall_mem_of_isCompact hK fun s hs => ?_
  refine Eventually.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds) ?_
  obtain ⟨-, ⟨hd, h8⟩, hs5⟩ := hs
  have h5 : 5 / 2 * μ < |d.coords t₀ (bz k (s, 0)) 1| := by
    by_contra hc
    exact hs5 ⟨hd, by linarith [not_lt.1 hc]⟩
  obtain ⟨w, hw⟩ := h.eventually_side hd
  have hpos : 0 < deriv (fun x => d.coords t₀ (bz k (x, 0)) 1) s :=
    h.deriv_coords_pos_of_outside hd h5
      (by linarith [h.le, mul_lt_mul_of_pos_left six_lt_radius hμ])
  have hparam := (h.tendsto_smoothingParam hL hU hd).2.snd_nhds.eventually (Ioi_mem_nhds hpos)
  have hsign : 0 < strandSign w * d.coords t₀ (bz k (s, 0)) 0 := by
    rw [hw.self_of_nhds.2.2, coords_chart d.mem_times, graphArc_zero_one]
    simp only [point]
    have hp := mul_pos hμ (smoothAbs_pos (d.coords t₀ (bz k (s, 0)) 1 / μ))
    fin_cases w <;> simp [strandSign] <;> exact hp
  obtain ⟨hYd, hY⟩ := h.tendsto_coordsAt_point hL hU hd h5
  have h0 := (((continuous_const (y := strandSign w)).mul
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).tendsto _).comp hY.fst_nhds
  filter_upwards [hYd, hparam, hw.prod_inr _,
      h0.eventually (Ioi_mem_nhds (show 0 < strandSign w * d.coords t₀ (bz k (s, 0)) 0 from hsign))]
      with q hq hq' hqw hq0
  exact ⟨hq.1, by rw [hqw.2.1]; exact hq0, hq'⟩

variable (hγ : Continuous γ) {a₀ : Fin m → ℝ → ℝ × ℂ} (ha₀ : ∀ k, ContDiff ℝ ∞ (a₀ k))
  (hcov : ∀ k x, SolidTorus.cover (a₀ k x) = bz k (x, 0))
include hγ ha₀ hcov

/-- **The lifts on the lines.**  In the chart the lifts of the moved lines tend to those of the
cores, with their derivatives. -/
theorem tendsto_lift_line {k : Fin m} {s₀ : ℝ}
    (hd : B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀) :
    Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        (liftNear (a₀ k q.2) (d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 1
            (side (d.coords t₀ (bz k (q.2, 0)) 0))
            (d.smoothingParam q.1.1 μ q.1.2 P (bz k (q.2, 0))))),
          deriv (fun x => liftNear (a₀ k x) (d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 1
            (side (d.coords t₀ (bz k (x, 0)) 0))
            (d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0)))))) q.2))
      (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 (a₀ k s₀, deriv (a₀ k) s₀)) := by
  obtain ⟨hφd, hφ⟩ := h.tendsto_smoothingParam hL hU hd
  obtain ⟨w, hw⟩ := h.eventually_side hd
  set θ := fun x => d.coords t₀ (bz k (x, 0)) 1 with hθdef
  set p₀ := a₀ k s₀ with hp₀
  set q₀ := graphArc μ 0 1 w (θ s₀) with hq₀
  let G : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun t q => liftNear p₀ (d.chart t q)
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => graphArc μ z.1 1 w z.2
  let φ : (ℝ × ((S.curve d.nodal).carrier → X)) → ℝ → ℝ := fun q x =>
    d.smoothingParam q.1 μ q.2 P (bz k (x, 0))
  have hchart : SolidTorus.cover p₀ = d.chart t₀ q₀ := by
    rw [hp₀, hcov]
    exact hw.self_of_nhds.2.2
  have harg : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
      (d.smoothingRadius q.1.1, φ q.1 q.2)) (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 (0, θ s₀)) :=
    (tendsto_smoothingRadius.comp tendsto_fst).prodMk_nhds hφ.fst_nhds
  have hFs : ContDiffAt ℝ ∞ F (0, θ s₀) := contDiffAt_graphArc_zero w _
  have hz : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
      (q.1.1, F (d.smoothingRadius q.1.1, φ q.1 q.2))) (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝[d.times] t₀ ×ˢ 𝓝 q₀) :=
    (tendsto_fst_smoothings.comp tendsto_fst).prodMk (hFs.continuousAt.tendsto.comp harg)
  have hG := (d.tendsto_liftNear_chart hγ hchart).comp hz
  have hFd : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      DifferentiableAt ℝ F (d.smoothingRadius q.1.1, φ q.1 q.2) :=
    harg.eventually (((hFs.of_le (m := 1) (by simp)).eventually (by simp)).mono fun z hz' =>
      hz'.differentiableAt (by simp))
  have hGd : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      DifferentiableAt ℝ (G q.1.1) (F (d.smoothingRadius q.1.1, φ q.1 q.2)) := by
    filter_upwards [((eventually_smoothings_times (d := d) (U := U)).prod_inl (𝓝 s₀)),
      ((tendsto_const_nhds (x := p₀)).prodMk_nhds (hchart ▸ d.tendsto_chart hγ q₀)).comp hz
        |>.eventually (isOpen_nearPairs.mem_nhds (mem_nearPairs p₀))] with q hq hq'
    exact ((contMDiffAt_liftNear contMDiffAt_const (contMDiff_chart hq.1).contMDiffAt
      hq').mdifferentiableAt (by simp)).differentiableAt
  -- the lift near the moving point is that near `p₀`
  have hπ : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      |(G q.1.1 (F (d.smoothingRadius q.1.1, φ q.1 q.2))).1 - (a₀ k q.2).1| < π := by
    have hlim : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        |(G q.1.1 (F (d.smoothingRadius q.1.1, φ q.1 q.2))).1 - (a₀ k q.2).1|)
        (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 |p₀.1 - (a₀ k s₀).1|) :=
      (((continuous_fst.tendsto _).comp hG.fst_nhds).sub
        (((ha₀ k).continuous.fst.tendsto s₀).comp tendsto_snd)).abs
    exact hlim.eventually_lt_const (by simpa [hp₀] using Real.pi_pos)
  have heq : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      (fun x => liftNear (a₀ k x) (d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 1
        (side (d.coords t₀ (bz k (x, 0)) 0)) (φ q.1 x)))) =ᶠ[𝓝 q.2]
      fun x => G q.1.1 (F (d.smoothingRadius q.1.1, φ q.1 x)) := by
    filter_upwards [eventually_eventually_prod hπ, eventually_eventually_prod (hw.prod_inr _)]
      with q hq hqw
    filter_upwards [hq, hqw] with x hx hxw
    simp only [hxw.2.1]
    exact liftNear_eq (cover_liftNear _ _) hx
  have hder : ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      HasDerivAt (fun x => G q.1.1 (F (d.smoothingRadius q.1.1, φ q.1 x)))
        (fderiv ℝ (G q.1.1) (F (d.smoothingRadius q.1.1, φ q.1 q.2))
          (fderiv ℝ F (d.smoothingRadius q.1.1, φ q.1 q.2) (0, deriv (φ q.1) q.2))) q.2 := by
    filter_upwards [hFd, hGd, hφd] with q hq hq' hq''
    exact hq'.hasFDerivAt.comp_hasDerivAt q.2 (hq.hasFDerivAt.comp_hasDerivAt q.2
      (f := fun x => (d.smoothingRadius q.1.1, φ q.1 x))
      ((hasDerivAt_const q.2 _).prodMk hq''.hasDerivAt))
  -- at the crossing
  have hθs : ContDiffAt ℝ ∞ θ s₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp s₀
      ((h.contDiffAt_coords_bz hd).comp s₀ (f := fun y : ℝ => (y, (0 : ℝ)))
        (contDiffAt_id.prodMk contDiffAt_const))
  have hG₀ : DifferentiableAt ℝ (G t₀) q₀ :=
    ((contMDiffAt_liftNear contMDiffAt_const (contMDiff_chart d.mem_times).contMDiffAt
      (hchart ▸ mem_nearPairs p₀)).mdifferentiableAt (by simp)).differentiableAt
  have h0 : deriv (a₀ k) s₀ =
      fderiv ℝ (G t₀) q₀ (fderiv ℝ F (0, θ s₀) (0, deriv θ s₀)) := by
    have hd₀ : HasDerivAt (fun x => G t₀ (F (0, θ x)))
        (fderiv ℝ (G t₀) q₀ (fderiv ℝ F (0, θ s₀) (0, deriv θ s₀))) s₀ :=
      HasFDerivAt.comp_hasDerivAt (l := G t₀) s₀ (hG₀.hasFDerivAt :
          HasFDerivAt (G t₀) (fderiv ℝ (G t₀) q₀) (F (0, θ s₀)))
        ((hFs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s₀
          (f := fun x => ((0 : ℝ), θ x))
          ((hasDerivAt_const s₀ (0 : ℝ)).prodMk (hθs.differentiableAt (by simp)).hasDerivAt))
    refine (hd₀.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hw, (((ha₀ k).continuous.fst.sub continuous_const).abs.continuousAt
      ).eventually_lt continuousAt_const
        (show |(a₀ k s₀).1 - p₀.1| < π by simpa [hp₀] using Real.pi_pos)] with x hx hlt
    exact (liftNear_eq ((hcov k x).trans hx.2.2) hlt).symm
  have hfin : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
      (G q.1.1 (F (d.smoothingRadius q.1.1, φ q.1 q.2)),
        fderiv ℝ (G q.1.1) (F (d.smoothingRadius q.1.1, φ q.1 q.2))
          (fderiv ℝ F (d.smoothingRadius q.1.1, φ q.1 q.2) (0, deriv (φ q.1) q.2))))
      (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 (p₀, deriv (a₀ k) s₀)) := by
    rw [h0]
    refine hG.fst_nhds.prodMk_nhds ?_
    have hv : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        fderiv ℝ F (d.smoothingRadius q.1.1, φ q.1 q.2) (0, deriv (φ q.1) q.2))
        (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 (fderiv ℝ F (0, θ s₀) (0, deriv θ s₀))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp
        (((hFs.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp harg).prodMk_nhds
          ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hφ.snd_nhds))
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hG.snd_nhds.prodMk_nhds hv)
  refine hfin.congr' ?_
  filter_upwards [heq, hder] with q hq hq'
  exact Prod.ext hq.self_of_nhds.symm (hq.deriv_eq.trans hq'.deriv).symm

/-- **The lifts over the loops.**  Outside the middle of the window the lifts of the velocities of
the nearby curves are near those of the cores. -/
theorem eventually_lift_point {k : Fin m} {s₀ : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s₀, 0)) 1| ≤ 5 / 2 * μ)) {j : Fin R.count} {a v : ℝ}
    (hev : ∀ᶠ x in 𝓝 s₀, bz k (x, 0) = SolidTorus.cover (R.core j (a + v * x)) ∧
      P (bz k (x, 0)) = L j (a + v * x)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      ∀ y y' : ℝ × ℂ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map (S.time (γ q.1.1)))
          (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨y, y'⟩) =
          tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2
            (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩) →
        ∃ z ∈ SolidTorus.deck, ‖y + z - a₀ k q.2‖ < δ ∧ ‖y' - deriv (a₀ k) q.2‖ < δ := by
  let b₀ : ℝ → ℝ × ℂ := fun x => R.core j (a + v * x)
  have haff : ContDiff ℝ ∞ fun x => a + v * x := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hb₀ : ContDiff ℝ ∞ b₀ := (R.contDiff_core j).comp haff
  obtain ⟨hz₀, hab⟩ := eventuallyEq_add_of_cover_eq (f := a₀ k) (g := b₀) (ha₀ k).continuous
    hb₀.continuous (hev.mono fun x hx => (hcov k x).trans hx.1)
  have hde : deriv (a₀ k) s₀ = deriv b₀ s₀ := hab.deriv_eq.trans (deriv_add_const _)
  obtain ⟨-, hvel⟩ := h.tendsto_velocity hL hU hout hev
  have he := B.tangentMap_cover_deriv (s := S.time (γ t₀)) (θ := s₀)
    (hb₀.differentiable (by simp) s₀)
    (((hL.contMDiff j).comp haff.contMDiff).mdifferentiableAt (by simp))
    ((S.curve d.nodal).contMDiff_toFun.mdifferentiableAt (by simp))
    (fun x => (hL.toFun_eq j (a + v * x)).symm)
  have hsc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  have h1 : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ => (S.time (γ q.1.1),
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2
        (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩)))
      (d.smoothings U ×ˢ 𝓝 s₀) (𝓝 (S.time (γ t₀), tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E)
        (B.map (S.time (γ t₀))) (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
          ⟨b₀ s₀, deriv b₀ s₀⟩))) := by
    rw [he]
    exact (((hsc.tendsto t₀).mono_left nhdsWithin_le_nhds).comp
      (tendsto_fst.comp hvel)).prodMk_nhds (tendsto_snd.comp hvel)
  filter_upwards [h1.eventually (B.eventually_forall_cover (S.time (γ t₀)) (b₀ s₀) (deriv b₀ s₀)
      (half_pos hδ)),
    (((ha₀ k).continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).and
      (((ha₀ k).continuous_deriv (by simp)).continuousAt.eventually
        (Metric.ball_mem_nhds _ (half_pos hδ)))).prod_inr _] with q hq ⟨hq1, hq2⟩ y y' hy
  obtain ⟨z, hz, -, hz1, hz2⟩ := hq y y' hy
  rw [dist_eq_norm, norm_sub_rev] at hq1 hq2
  refine ⟨z + (a₀ k s₀ - b₀ s₀), add_mem hz hz₀, ?_, ?_⟩
  · rw [show y + (z + (a₀ k s₀ - b₀ s₀)) - a₀ k q.2 =
      (y + z - b₀ s₀) + (a₀ k s₀ - a₀ k q.2) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [show y' - deriv (a₀ k) q.2 = (y' - deriv b₀ s₀) + (deriv (a₀ k) s₀ - deriv (a₀ k) q.2) by
      rw [hde]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)

omit ha₀ hcov in
/-- **Nothing is moved outside.**  Outside the window the points over the cores are away from the
moved pieces of the lines. -/
theorem eventually_notMoved [T2Space X] {k : Fin m} {s₀ : ℝ}
    (hout : ¬ (B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s₀, 0)) 1| ≤ 3 * μ)) :
    ∀ᶠ q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ in d.smoothings U ×ˢ 𝓝 s₀,
      ∀ (w : Fin 2), ∀ θ ∈ Icc (-(3 * μ)) (3 * μ),
        B.map (S.time (γ q.1.1)) (d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 0 w θ)) ≠
          q.1.2 (P (bz k (q.2, 0))) := by
  have hμ := h.pos
  have h5 : ¬ (B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∈ d.dom t₀ ∧
      |d.coords t₀ (bz k (s₀, 0)) 1| ≤ 5 / 2 * μ) := fun hc => hout ⟨hc.1, by linarith [hc.2]⟩
  obtain ⟨j, a, v, -, hev⟩ := h.eventually_point hL h5
  obtain ⟨-, hvel⟩ := h.tendsto_velocity hL hU h5 hev
  refine eventually_all.2 fun w => ?_
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z =>
    point (strandSign w * Real.sqrt (z.2 * z.2 + z.1 * z.1)) z.2 0
  have hF : Continuous F := contDiff_point.continuous.comp
    ((continuous_const.mul (((continuous_snd.mul continuous_snd).add
      (continuous_fst.mul continuous_fst)).sqrt)).prodMk
        (continuous_snd.prodMk continuous_const))
  let f₀ : ℝ → X := fun θ => B.map (S.time (γ t₀)) (d.chart t₀ (F (0, θ)))
  have hf₀ : Continuous f₀ := ((B.isLagrangian _).1.contMDiff.continuous.comp
    ((contMDiff_chart d.mem_times).continuous.comp
      (hF.comp (continuous_const.prodMk continuous_id))))
  have hne : B.map (S.time (γ t₀)) (bz k (s₀, 0)) ∉ f₀ '' Icc (-(3 * μ)) (3 * μ) := by
    rintro ⟨θ, hθ, he⟩
    have hq := B.injective_map _ he
    refine hout ⟨hq ▸ map_chart_mem d.mem_times _, ?_⟩
    rw [← hq, coords_chart d.mem_times]
    simpa [F, point] using abs_le.2 hθ
  obtain ⟨O, O', hO, hO', hOK, hqO, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_Icc.image hf₀) isCompact_singleton (disjoint_singleton_right.2 hne)
  have hsc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  have hline : ∀ᶠ p in d.smoothings U, ∀ θ ∈ Icc (-(3 * μ)) (3 * μ),
      B.map (S.time (γ p.1)) (d.chart p.1 (graphArc μ (d.smoothingRadius p.1) 0 w θ)) ∈ O := by
    refine eventually_forall_mem_of_isCompact isCompact_Icc fun θ hθ => ?_
    refine Eventually.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds) ?_
    have h1 : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        d.chart q.1.1 (F (d.smoothingRadius q.1.1, q.2))) (d.smoothings U ×ˢ 𝓝 θ)
        (𝓝 (d.chart t₀ (F (0, θ)))) :=
      (d.tendsto_chart hγ (F (0, θ))).comp ((tendsto_fst_smoothings.comp tendsto_fst).prodMk
        ((hF.tendsto _).comp ((tendsto_smoothingRadius.comp tendsto_fst).prodMk_nhds tendsto_snd)))
    have h2 : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
        B.map (S.time (γ q.1.1)) (d.chart q.1.1 (F (d.smoothingRadius q.1.1, q.2))))
        (d.smoothings U ×ˢ 𝓝 θ) (𝓝 (f₀ θ)) :=
      (B.contMDiff_map.continuous.tendsto (S.time (γ t₀), d.chart t₀ (F (0, θ)))).comp
        ((((hsc.tendsto t₀).mono_left nhdsWithin_le_nhds).comp
          (tendsto_fst_smoothings.comp tendsto_fst)).prodMk_nhds h1)
    filter_upwards [h2.eventually (hO.mem_nhds (hOK ⟨θ, hθ, rfl⟩))] with q hq
    rw [graphArc_stage_zero hμ]
    exact hq
  have hval : Tendsto (fun q : (ℝ × ((S.curve d.nodal).carrier → X)) × ℝ =>
      q.1.2 (L j (a + v * q.2))) (d.smoothings U ×ˢ 𝓝 s₀)
      (𝓝 (B.map (S.time (γ t₀)) (bz k (s₀, 0)))) := by
    rw [hev.self_of_nhds.1, ← hL.toFun_eq]
    exact ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).tendsto _).comp
      (tendsto_snd.comp hvel)
  filter_upwards [hline.prod_inl (𝓝 s₀), hval.eventually (hO'.mem_nhds (hqO rfl)), hev.prod_inr _]
    with q hq hq' hqp θ hθ he
  rw [hqp.2] at he
  exact Set.disjoint_left.1 hdisj (hq θ hθ) (he ▸ hq')

/-- **The lifts.**  Near the crossing the moved curves over the cores of the smoothed bands have
lifts with derivatives and values of the field near those of the cores. -/
theorem eventually_exists_lifts [T2Space X] {Vf : ℝ × (ℝ × ℂ) → ℝ × ℂ} (hVf : Continuous Vf)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in d.smoothings U, ∀ ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt p.1)).carrier,
      d.IsSmoothingLines p.1 ℓ →
      ∀ (Vs : Set (S.curve d.nodal).carrier)
        (ψ : (S.curve d.nodal).carrier → (S.curve (d.smoothAt p.1)).carrier),
      d.IsReparam p.1 U Vs ψ → p.2 = (S.curve (d.smoothAt p.1)).toFun ∘ ψ →
      (S.curve (d.smoothAt p.1)).IsTransverse B (S.time (γ p.1)) →
      ∀ k, ∃ a : ℝ → ℝ × ℂ, ContDiff ℝ ∞ a ∧ (∀ x, a (x + 1) - a x ∈ SolidTorus.deck) ∧
        (∀ x m', B.map (S.time (γ p.1)) m' =
            (S.curve (d.smoothAt p.1)).toFun (d.smoothingPath p.1 μ ℓ ψ P (bz k (x, 0))) →
          SolidTorus.cover (a x) = d.smoothingMove p.1 μ 1 m') ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ‖a x - a₀ k x‖ < ε ∧ ‖deriv a x - deriv (a₀ k) x‖ < ε ∧
          ‖Vf (S.time (γ p.1), a x) - Vf (S.time (γ t₀), a₀ k x)‖ < ε := by
  classical
  have hμ := h.pos
  set τ₀ := S.time (γ t₀) with hτ₀
  have hπ := SolidTorus.isLatticeCover_cover
  have hsc : Continuous fun t => S.time (γ t) := S.continuous_time.comp hγ
  -- a common bound
  obtain ⟨δ₁, hδ₁, huc⟩ : ∃ δ₁ > 0, ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, ∀ (s : ℝ) (y : ℝ × ℂ),
      |s - τ₀| < δ₁ → ‖y - a₀ k x‖ < δ₁ → ‖Vf (s, y) - Vf (τ₀, a₀ k x)‖ < ε := by
    have hKc : IsCompact (⋃ k, (fun x => (τ₀, a₀ k x)) '' Icc (0 : ℝ) 1) :=
      isCompact_iUnion fun k => isCompact_Icc.image
        (continuous_const.prodMk (ha₀ k).continuous)
    obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.mem_uniformity_dist.1
      (hKc.uniformContinuousAt_of_continuousAt Vf (fun y _ => hVf.continuousAt)
        (Metric.dist_mem_uniformity hε))
    refine ⟨δ₁, hδ₁, fun k x hx s y hs hy => ?_⟩
    have hh := hδ (a := (τ₀, a₀ k x)) (b := (s, y))
      (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev]
          exact max_lt hs hy) (mem_iUnion.2 ⟨k, x, hx, rfl⟩)
    rwa [mem_ofPred_eq, dist_comm, dist_eq_norm] at hh
  set δ := min (min ε δ₁) π with hδdef
  have hδ : 0 < δ := lt_min (lt_min hε hδ₁) Real.pi_pos
  -- lifts of the moved curves are near those of the cores
  let Q : Fin m → (ℝ × ((S.curve d.nodal).carrier → X)) → ℝ → Prop := fun k p x =>
    ∀ ℓ : Fin 2 → ℝ → (S.curve (d.smoothAt p.1)).carrier, d.IsSmoothingLines p.1 ℓ →
    ∀ (Vs : Set (S.curve d.nodal).carrier)
      (ψ : (S.curve d.nodal).carrier → (S.curve (d.smoothAt p.1)).carrier),
    d.IsReparam p.1 U Vs ψ → p.2 = (S.curve (d.smoothAt p.1)).toFun ∘ ψ →
    ∀ m' : ℝ → Circle × ℂ, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m' →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun y => d.smoothingPath p.1 μ ℓ ψ P (bz k (y, 0))) →
      (∀ y, B.map (S.time (γ p.1)) (m' y) =
        (S.curve (d.smoothAt p.1)).toFun (d.smoothingPath p.1 μ ℓ ψ P (bz k (y, 0)))) →
    ∀ f : ℝ → ℝ × ℂ, ContDiff ℝ ∞ f →
      (∀ y, SolidTorus.cover (f y) = d.smoothingMove p.1 μ 1 (m' y)) →
      ∃ z ∈ SolidTorus.deck, ‖f x + z - a₀ k x‖ < δ ∧ ‖deriv f x - deriv (a₀ k) x‖ < δ
  have hstraight := h.eventually_isStraightOnBand hL hU (P := P)
  have hQ : ∀ k, ∀ᶠ p in d.smoothings U, ∀ x ∈ Icc (0 : ℝ) 1, Q k p x := fun k => by
    refine eventually_forall_mem_of_isCompact isCompact_Icc fun s₀ _ => ?_
    refine Eventually.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds) ?_
    by_cases hin : B.map τ₀ (bz k (s₀, 0)) ∈ d.dom t₀ ∧
        |d.coords t₀ (bz k (s₀, 0)) 1| < 8 * μ
    · -- on the lines
      have h0 : Tendsto (fun x => (a₀ k x, deriv (a₀ k) x)) (𝓝 s₀)
          (𝓝 (a₀ k s₀, deriv (a₀ k) s₀)) :=
        ((ha₀ k).continuous.prodMk ((ha₀ k).continuous_deriv (by simp))).tendsto s₀
      have hd0 := (h.tendsto_lift_line hL hU hγ ha₀ hcov hin.1).sub
        (h0.comp (tendsto_snd (f := d.smoothings U)))
      rw [sub_self] at hd0
      have hopen := eventually_eventually_prod (l := d.smoothings U)
        (((h.isOpen_window k (8 * μ)).eventually_mem (show s₀ ∈ _ from hin)).prod_inr _)
      filter_upwards [hd0.eventually (Metric.ball_mem_nhds _ hδ), hopen,
        hstraight.prod_inl (𝓝 s₀), (eventually_smoothings_times (d := d) (U := U)).prod_inl (𝓝 s₀)]
        with q hq hqw hqs hqt ℓ hℓ Vs ψ hψ he m' hm's _ hm' f hf hfc
      rw [he] at hqs
      set M : ℝ → Circle × ℂ := fun x => d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 1
        (side (d.coords t₀ (bz k (x, 0)) 0)) (d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0))))
      have hM : ∀ᶠ x in 𝓝 q.2, SolidTorus.cover (f x) = M x := by
        filter_upwards [hqw] with x hx
        have hη := h.smoothingPath_eq_line hL hqt.1 hℓ hU hψ hqs hx.1 hx.2
        have hm0 : m' x = d.chart q.1.1 (graphArc μ (d.smoothingRadius q.1.1) 0
            (side (d.coords t₀ (bz k (x, 0)) 0))
            (d.smoothingParam q.1.1 μ q.1.2 P (bz k (x, 0)))) :=
          B.injective_map _ (by rw [hm', hη, hℓ.toFun_eq, graphArc_stage_zero hμ, he])
        rw [hfc, hm0, smoothingMove_arc hqt.1 hμ]
      rw [dist_zero_right, Prod.norm_def, max_lt_iff] at hq
      simp only [Prod.fst_sub, Prod.snd_sub, Function.comp_apply] at hq
      set z := liftNear (a₀ k q.2) (M q.2) - f q.2 with hzdef
      have hz : z ∈ SolidTorus.deck :=
        (hπ.2.2.2 _ _).1 ((cover_liftNear _ _).trans hM.self_of_nhds.symm)
      have hlt : ‖f q.2 + z - a₀ k q.2‖ < δ := by
        rw [hzdef, add_sub_cancel]
        exact hq.1
      refine ⟨z, hz, hlt, ?_⟩
      have he' := liftNear_eventuallyEq hf.continuous (ha₀ k).continuous hz
        (hlt.trans_le (min_le_right _ _)) hM
      rw [show deriv f q.2 = deriv (fun x => liftNear (a₀ k x) (M x)) q.2 by
        rw [he'.deriv_eq, deriv_add_const]]
      exact hq.2
    · -- over the loops
      have hout : ∀ b < 8 * μ, ¬ (B.map τ₀ (bz k (s₀, 0)) ∈ d.dom t₀ ∧
          |d.coords t₀ (bz k (s₀, 0)) 1| ≤ b) := fun b hb hc => hin ⟨hc.1, hc.2.trans_lt hb⟩
      obtain ⟨j, a, v, -, hev⟩ := h.eventually_point hL (hout _ (by linarith))
      have h7 := (h.isClosed_window k (7 * μ)).isOpen_compl.eventually_mem
        (show s₀ ∈ _ from hout _ (by linarith))
      filter_upwards [h.eventually_lift_point hL hU hγ ha₀ hcov (hout _ (by linarith)) hev hδ,
        eventually_eventually_prod (h.eventually_notMoved hL hU hγ (hout _ (by linarith))),
        eventually_eventually_prod ((hev.and h7).prod_inr (d.smoothings U)),
        (h.tendsto_velocity hL hU (hout _ (by linarith)) hev).1,
        (eventually_smoothings_times (d := d) (U := U)).prod_inl (𝓝 s₀)]
        with q hq hqn hqp hqd hqt ℓ hℓ Vs ψ hψ he m' hm's hη hm' f hf hfc
      set η := fun y => d.smoothingPath q.1.1 μ ℓ ψ P (bz k (y, 0)) with hηdef
      have hηeq : ∀ᶠ x in 𝓝 q.2, η x = ψ (L j (a + v * x)) ∧ L j (a + v * x) ∈ Vs ∧
          d.smoothingMove q.1.1 μ 1 (m' x) = m' x := by
        filter_upwards [hqn, hqp] with x hxn ⟨⟨_, hxP⟩, hx7⟩
        have hηx : η x = ψ (L j (a + v * x)) := by
          rw [hηdef, ← hxP]
          exact if_neg fun hc => hx7 ⟨hc.1, hc.2.le⟩
        have hx5 : ¬ (B.map τ₀ (bz k (x, 0)) ∈ d.dom t₀ ∧
            |d.coords t₀ (bz k (x, 0)) 1| ≤ 5 / 2 * μ) := fun hc => hx7 ⟨hc.1, by linarith [hc.2]⟩
        have hmem : L j (a + v * x) ∈ Vs := hxP ▸ hψ.subset (h.point_notMem hL hU hx5)
        refine ⟨hηx, hmem, ?_⟩
        by_cases hdm : B.map (S.time (γ q.1.1)) (m' x) ∈ d.dom q.1.1
        · have hb : η x ∈ (𝓡∂ 2).boundary (S.curve (d.smoothAt q.1.1)).carrier :=
            hηx ▸ (hψ.props _ hmem).2.1 (hL.mem_boundary _ _)
          obtain ⟨w, θ, -, hθ⟩ := hℓ.exists_eq_arc hμ hb (hm' x) hdm
          rw [hθ, smoothingMove_arc hqt.1 hμ, graphArc_of_three_le hμ]
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          refine hxn w θ ⟨hlt.1.le, hlt.2.le⟩ ?_
          rw [← hθ, hxP, he, Function.comp_apply, ← hηx]
          exact hm' x
        · rw [smoothingMove, if_neg hdm]
      -- a lift of the curve itself
      obtain ⟨g, hg, hgc⟩ := SolidTorus.exists_lift (hm's.comp contDiff_fst.contMDiff)
      let b : ℝ → ℝ × ℂ := fun y => g (y, 0)
      have hb : ContDiff ℝ ∞ b := hg.comp (contDiff_id.prodMk contDiff_const)
      have hbc : ∀ y, SolidTorus.cover (b y) = m' y := fun y => hgc (y, 0)
      obtain ⟨hz₁, hfb⟩ := eventuallyEq_add_of_cover_eq (f := b) (g := f) hb.continuous
        hf.continuous (x₀ := q.2) (hηeq.mono fun x hx => by rw [hbc, hfc, hx.2.2])
      have hqL : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun x => L j (a + v * x) :=
        (hL.contMDiff j).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (L j (a + v * q.2)) :=
        ((hψ.contMDiffOn _ hηeq.self_of_nhds.2.1).contMDiffAt
          (hψ.isOpen.mem_nhds hηeq.self_of_nhds.2.1)).mdifferentiableAt (by simp)
      have hvel : tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (S.curve (d.smoothAt q.1.1)).toFun
          (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) η ⟨q.2, (1 : ℝ)⟩) =
          tangentMap (𝓡∂ 2) 𝓘(ℝ, E) q.1.2
            (tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩) := by
        have hev' : η =ᶠ[𝓝 q.2] ψ ∘ fun x => L j (a + v * x) := hηeq.mono fun x hx => hx.1
        rw [show tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) η ⟨q.2, (1 : ℝ)⟩ =
            tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (ψ ∘ fun x => L j (a + v * x)) ⟨q.2, (1 : ℝ)⟩ from
          Bundle.TotalSpace.ext hev'.self_of_nhds
            (heq_of_eq (DFunLike.congr_fun hev'.mfderiv_eq (1 : ℝ))),
          tangentMap_comp_at _ hψd (hqL.mdifferentiableAt (by simp)), he]
        exact (tangentMap_comp_at _
          ((S.curve (d.smoothAt q.1.1)).contMDiff_toFun.mdifferentiableAt (by simp)) hψd).symm
      obtain ⟨z, hz, hz1, hz2⟩ := hq (b q.2) (deriv b q.2)
        ((B.tangentMap_cover_deriv (hb.differentiable (by simp) q.2)
          (hη.mdifferentiableAt (by simp))
          ((S.curve (d.smoothAt q.1.1)).contMDiff_toFun.mdifferentiableAt (by simp))
          (fun y => by rw [hbc]; exact hm' y)).trans hvel)
      refine ⟨z + (b q.2 - f q.2), add_mem hz hz₁, ?_, ?_⟩
      · rwa [show f q.2 + (z + (b q.2 - f q.2)) - a₀ k q.2 = b q.2 + z - a₀ k q.2 by abel]
      · rw [hfb.deriv_eq, deriv_add_const] at hz2
        exact hz2
  have htime : ∀ᶠ p in d.smoothings U, |S.time (γ p.1) - τ₀| < δ₁ := by
    have h1 : Tendsto (fun p : ℝ × ((S.curve d.nodal).carrier → X) => S.time (γ p.1))
        (d.smoothings U) (𝓝 τ₀) :=
      ((hsc.tendsto t₀).mono_left nhdsWithin_le_nhds).comp tendsto_fst_smoothings
    filter_upwards [h1.eventually (Metric.ball_mem_nhds _ hδ₁)] with p hp
    simpa [Real.dist_eq] using hp
  filter_upwards [eventually_all.2 hQ, eventually_smoothings_times, hstraight, htime]
    with p hQp hpt hps hpτ ℓ hℓ Vs ψ hψ he htr k
  rw [he] at hps
  obtain ⟨hη, hηp⟩ := h.smoothingPath_isPath hL hpt.1 hℓ hU hψ hps k
  set η := fun y => d.smoothingPath p.1 μ ℓ ψ P (bz k (y, 0)) with hηdef
  choose m' hm' using fun y => htr.1 (hηp y).2.1
  have hms : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m' := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ((S.curve (d.smoothAt p.1)).toFun ∘ η) :=
      (S.curve (d.smoothAt p.1)).contMDiff_toFun.comp hη
    have he' : B.map (S.time (γ p.1)) ∘ m' = (S.curve (d.smoothAt p.1)).toFun ∘ η := funext hm'
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian _).1.contMDiff
      (B.isLagrangian _).1.injective_mfderiv ?_ (he' ▸ hs)
    exact (B.isLagrangian _).1.isEmbedding.continuous_iff.2 (he' ▸ hs.continuous)
  have hmper : ∀ y, m' (y + 1) = m' y := fun y => B.injective_map _ (by
    rw [hm', hm', (hηp y).1])
  obtain ⟨g, hg, hgc⟩ := SolidTorus.exists_lift
    (hℓ.contMDiff_move hpt.1 hμ (fun y => (hηp y).2.1) hm' hms)
  let f : ℝ → ℝ × ℂ := fun y => g (1, y)
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_const.prodMk contDiff_id)
  have hfc : ∀ y, SolidTorus.cover (f y) = d.smoothingMove p.1 μ 1 (m' y) := fun y => hgc (1, y)
  have hfper : ∀ y, f (y + 1) - f y ∈ SolidTorus.deck := fun y =>
    (hπ.2.2.2 _ _).1 (by rw [hfc, hfc, hmper])
  have h0per : ∀ y, a₀ k (y + 1) - a₀ k y ∈ SolidTorus.deck := fun y =>
    (hπ.2.2.2 _ _).1 (by rw [hcov, hcov, h.isBandFamily.2.1])
  -- near every parameter
  have hall : ∀ y, ∃ z ∈ SolidTorus.deck, ‖f y + z - a₀ k y‖ < δ ∧
      ‖deriv f y - deriv (a₀ k) y‖ < δ := fun y => by
    obtain ⟨n, hn⟩ := exists_int_sub_mem_Icc y
    obtain ⟨z, hz, hz1, hz2⟩ := hQp k (y - n) hn ℓ hℓ Vs ψ hψ he m' hms hη hm' f hf hfc
    have hmem : ∀ {F : ℝ → ℝ × ℂ}, (∀ y, F (y + 1) - F y ∈ SolidTorus.deck) →
        F y - F (y - n) ∈ SolidTorus.deck := fun {F} hF =>
      (hπ.2.2.2 _ _).1 (by simpa using cover_add_int hF (y - n) n)
    have e1 := (deriv_periodic hf.continuous hfper).sub_int_mul_eq n (x := y)
    have e2 := (deriv_periodic (ha₀ k).continuous h0per).sub_int_mul_eq n (x := y)
    simp only [mul_one] at e1 e2
    refine ⟨z - (f y - f (y - n)) + (a₀ k y - a₀ k (y - n)),
      add_mem (sub_mem hz (hmem hfper)) (hmem h0per), ?_, by rwa [e1, e2] at hz2⟩
    rwa [show f y + (z - (f y - f (y - n)) + (a₀ k y - a₀ k (y - n))) - a₀ k y =
      f (y - n) + z - a₀ k (y - n) by abel]
  choose z hz hz1 hz2 using hall
  let a : ℝ → ℝ × ℂ := fun y => liftNear (a₀ k y) (SolidTorus.cover (f y))
  have hae : ∀ y, a =ᶠ[𝓝 y] fun x => f x + z y := fun y =>
    liftNear_eventuallyEq hf.continuous (ha₀ k).continuous (hz y)
      ((hz1 y).trans_le (min_le_right _ _)) (Eventually.of_forall fun _ => rfl)
  refine ⟨a, contDiff_iff_contDiffAt.2 fun y =>
    ((hf.add contDiff_const).contDiffAt).congr_of_eventuallyEq (hae y),
    fun y => ?_, fun y m'' hm'' => ?_, fun y hy => ?_⟩
  · exact (hπ.2.2.2 _ _).1 (by simp only [a, cover_liftNear, hfc, hmper])
  · simp only [a, cover_liftNear, hfc]
    rw [B.injective_map _ ((hm' y).trans hm''.symm)]
  · have e1 : ‖a y - a₀ k y‖ < δ := by
      rw [(hae y).self_of_nhds]
      exact hz1 y
    have hle : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨e1.trans_le hle, ?_, huc k y hy _ _ hpτ
      (e1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
    rw [(hae y).deriv_eq, deriv_add_const]
    exact (hz2 y).trans_le hle

end IsSmoothedBands

end Reference

end HyperbolicData

end SkeinsOnBranes

end
