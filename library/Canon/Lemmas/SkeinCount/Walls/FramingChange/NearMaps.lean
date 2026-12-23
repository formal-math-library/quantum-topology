/-
Lemmas only: the nearby curves of a framing change as maps of the critical one.
-/
import Canon.Lemmas.SkeinCount.Tangency.BoundaryDirection
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data

/-!
# The maps near a framing change

A reparametrisation makes the nearby curves maps of the surface of the critical one
(`SkeinsOnBranes.FramingChangeData.IsNearMap`).  Near the tangency their imaginary parts turn with
the direction of the boundary (`SkeinsOnBranes.FramingChangeData.exists_segment_ne_zero`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- A segment that avoids zero still does when its ends are multiplied by positive numbers. -/
theorem smul_segment_ne_zero {p q : ℂ} {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • p + s • l • q ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • r • p + s • q ≠ 0 := by
  have h1 : 0 ≤ (1 - s) * r := mul_nonneg (sub_nonneg.2 hs.2) hr.le
  have h2 : 0 ≤ s / l := div_nonneg hs.1 hl.le
  have h3 : 0 < (1 - s) * r + s / l := by
    rcases hs.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hr
    · exact add_pos_of_nonneg_of_pos h1 (div_pos h0 hl)
  set k := (1 - s) * r + s / l with hk
  refine fun h0 => h (s / l / k) ⟨by positivity, (div_le_one h3).2 (by linarith)⟩ ?_
  have e1 : 1 - s / l / k = k⁻¹ * ((1 - s) * r) := by
    rw [eq_inv_mul_iff_mul_eq₀ h3.ne', mul_sub, mul_div_cancel₀ _ h3.ne']
    linarith
  have e2 : s / l / k * l = k⁻¹ * s := by
    field_simp
  have e : (1 - s / l / k) • p + (s / l / k) • l • q = k⁻¹ • ((1 - s) • r • p + s • q) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, e1, e2, mul_assoc]
  rw [e, h0, smul_zero]

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c)

/-- What is used of a nearby curve, as a map of the surface of the critical one: on the boundary the
coordinates run along the arc of the model, and their imaginary parts turn with `J`. -/
def IsNearMap (t : ℝ) (h : (S.curve c).carrier → X) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ h ∧
    ∀ q ∈ (𝓡∂ 2).boundary (S.curve c).carrier, h q ∈ d.dom t →
      ∀ w : EuclideanSpace ℝ (Fin 2), 0 < w 0 → ∃ (m : M) (y : F) (r a l : ℝ),
        B.map (S.time (γ t)) m = h q ∧ 0 < r ∧ 0 < l ∧
        d.coord t (h q) = tangencyCurve d.sgn (d.param t) a ∧
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) (B.map (S.time (γ t)) m)
            (mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t))) m y) : Fin 3 → ℂ) =
          l • ![((2 * a : ℝ) : ℂ), ((3 * a ^ 2 + d.param t : ℝ) : ℂ), (d.sgn : ℂ)] ∧
        ∀ i, ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t ∘ h) q w : Fin 3 → ℂ) i).im =
          r * ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) (B.map (S.time (γ t)) m)
            (S.almostComplex (γ t) _ (mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t))) m y)) :
              Fin 3 → ℂ) i).im

/-- The nearby curves are such maps after a reparametrisation. -/
theorem isNearMap_comp {t : ℝ} (ht : t ∈ d.times) {c' : S.Point} (hc' : d.curveAt t = c')
    {ψ : (S.curve c).carrier → (S.curve c').carrier} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hp : ∀ q, (S.curve c).orientation.PreservesAt (S.curve c').orientation ψ q ∧
      (q ∈ (𝓡∂ 2).boundary (S.curve c).carrier ↔ ψ q ∈ (𝓡∂ 2).boundary (S.curve c').carrier)) :
    d.IsNearMap t ((S.curve c').toFun ∘ ψ) := by
  subst hc'
  refine ⟨(S.curve _).contMDiff_toFun.comp hψ, fun q hq hqU w hw => ?_⟩
  have hmem := (d.curveAt_mem ht).2
  have hψq := (hp q).2.1 hq
  obtain ⟨a, l, hl, hpt, hdir⟩ := d.exists_pos_smul_partialDeriv ht hψq hqU
  obtain ⟨m, y, r, hm, hr, hy, him⟩ := NodalMap.exists_pos_im_mfderiv_eq (d.isAdaptedChart t ht)
    (S.isMapTo _ _ hmem).1 (S.isHolomorphicAlongBoundary _ _ hmem)
    (hψ.mdifferentiableAt (by simp)) (hp q).1 hψq hqU hw
  exact ⟨m, y, r, a, l, hm, hr, hl, hpt, hy.trans hdir, him⟩

/-- The critical curve is such a map at its time. -/
theorem isNearMap_zero : d.IsNearMap t₀ (S.curve c).toFun :=
  d.isNearMap_comp d.mem_times d.curveAt_zero contMDiff_id fun q =>
    ⟨Manifold.Orientation.preservesAt_id _ q, Iff.rfl⟩

/-- **The direction of the maps at the boundary.**  There is a map `β` of the plane such that near
the tangency the segment from the normal direction of the maps, carried by `β`, to the direction
`(2a, 3 a² + g)` of the boundary avoids zero, except at the tangency itself. -/
theorem exists_segment_ne_zero (hγ : Continuous γ) :
    ∃ β : ℂ →L[ℝ] ℂ, β.det ≠ 0 ∧ (∀ w : EuclideanSpace ℝ (Fin 2), 0 < w 0 →
        0 < β.det * (d.sgn * ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀ ∘ (S.curve c).toFun)
          d.point w : Fin 3 → ℂ) 2).im)) ∧
      ∃ N ∈ 𝓝 ((S.curve c).toFun d.point), ∀ᶠ t in 𝓝[d.times] t₀, ∀ h, d.IsNearMap t h →
        ∀ q ∈ (𝓡∂ 2).boundary (S.curve c).carrier, h q ∈ N → h q ∈ d.dom t →
          ∀ a, a = d.sgn * (d.coord t (h q) 2).re → (a = 0 → d.param t ≠ 0) →
          ∀ w : EuclideanSpace ℝ (Fin 2), 0 < w 0 → ∀ s ∈ Icc (0 : ℝ) 1,
            (1 - s) • β (normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t ∘ h) q w)) +
              s • (⟨2 * a, 3 * a ^ 2 + d.param t⟩ : ℂ) ≠ 0 := by
  obtain ⟨m₀, hm₀, -⟩ := d.dependent
  have hm₀U : B.map (S.time (γ t₀)) m₀ ∈ d.dom t₀ := hm₀ ▸ d.point_mem
  obtain ⟨β, hβ, hsgn, hev⟩ := ChartFamily.exists_eventually_segment_ne_zero d.isOpen_region
    d.mem_dom_iff d.continuousOn_coord d.isAdaptedChart
    (S.continuous_time.comp hγ).continuousWithinAt d.mem_times hm₀U
    ⟨_, S.isTamed (γ t₀), S.isCompatible (γ t₀)⟩
  refine ⟨β, hβ, fun w hw => ?_, ?_⟩
  · obtain ⟨m, y, r, a, l, hm, hr, hl, hpt, hy, him⟩ := d.isNearMap_zero.2 d.point
      d.point_mem_boundary d.point_mem w hw
    have hmm : m = m₀ := B.injective_map _ (hm.trans hm₀.symm)
    subst hmm
    have ha : a = 0 := by
      have h2 := congrFun (hpt.symm.trans d.exists_pos_smul_point.1) 2
      simpa [tangencyCurve, d.sgn_ne_zero] using h2
    have hy' : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) (B.map (S.time (γ t₀)) m)
        (mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t₀))) m y) : Fin 3 → ℂ) =
          Pi.single 2 ((l * d.sgn : ℝ) : ℂ) := by
      refine hy.trans (funext fun i => ?_)
      fin_cases i <;> simp [ha, d.param_zero]
    have h3 := (hsgn _ (S.isTamed (γ t₀)) (S.isCompatible (γ t₀)) y (l * d.sgn)
      (mul_ne_zero hl.ne' d.sgn_ne_zero) hy').2
    rw [him 2]
    have h4 := mul_pos (div_pos hr hl) h3
    refine h4.trans_eq ?_
    field_simp
  · obtain ⟨pt, hpt, pm, hpm, hP⟩ := eventually_prod_iff.1 hev
    obtain ⟨V, hV, hVm⟩ := B.exists_nhds_forall_map_eq (S.time (γ t₀)) m₀ hpm
    obtain ⟨A, hA, N, hN, hAN⟩ := mem_nhds_prod_iff.1 hV
    refine ⟨N, hm₀ ▸ hN, ?_⟩
    filter_upwards [hpt, ((S.continuous_time.comp hγ).continuousWithinAt.tendsto hA)]
      with t ht htA h hh q hq hqN hqU a ha ha0 w hw s hs
    obtain ⟨m, y, r, a', l, hm, hr, hl, hcoord, hy, him⟩ := hh.2 q hq hqU w hw
    have haa : a = a' := by
      have h2 := d.sgn_mul_self
      rw [ha, hcoord]
      simp [tangencyCurve, ← mul_assoc, h2]
    subst haa
    have hn : normalPart (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t ∘ h) q w) =
        r • normalPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) (B.map (S.time (γ t)) m)
            (S.almostComplex (γ t) _ (mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t))) m y))) := by
      refine (normalPart_apply _).trans (Eq.trans ?_ (congrArg (r • ·) (normalPart_apply _)).symm)
      apply Complex.ext
      · simpa using him 0
      · simpa using him 1
    have ht' : tangentPart (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) (B.map (S.time (γ t)) m)
        (mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t))) m y)) =
          l • (⟨2 * a, 3 * a ^ 2 + d.param t⟩ : ℂ) := by
      refine (congrArg tangentPart hy).trans ((tangentPart_apply _).trans ?_)
      apply Complex.ext <;> simp [mul_add, -Complex.ofReal_pow]
    have hne : (⟨2 * a, 3 * a ^ 2 + d.param t⟩ : ℂ) ≠ 0 := fun h0 => by
      have e0 : a = 0 := by simpa using congrArg Complex.re h0
      have e1 := congrArg Complex.im h0
      simp only [e0, Complex.zero_im] at e1
      exact ha0 e0 (by simpa using e1)
    rw [hn, map_smul]
    refine smul_segment_ne_zero hr hl (fun s hs => ?_) hs
    rw [← ht']
    exact hP ht (hVm _ _ (hAN ⟨htA, hm ▸ hqN⟩)) _ (S.isTamed (γ t)) (S.isCompatible (γ t)) y
      (ht' ▸ smul_ne_zero hl.ne' hne) s hs

end FramingChangeData

end SkeinsOnBranes
