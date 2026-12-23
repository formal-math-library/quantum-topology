/-
Orientation-preserving charts of an oriented surface at its boundary run along the boundary in
the same direction.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Skein.Stated
import Mathlib.Topology.UnitInterval

/-!
# The direction of the boundary of an oriented surface

An orientation-preserving chart `ψ` of an oriented surface at its boundary
(`Skein.IsOrientedHalfDisc`) restricts to a curve `u ↦ ψ (0, u)` in the boundary.  Read in a
chart of the surface at a boundary point, the velocity of this curve is tangent to the boundary
line of the half-plane, and its sign along this line is the same for all orientation-preserving
charts through the point.  So two such charts never run along a common piece of the boundary in
opposite directions, and a change of parameter between two of them is increasing.

## Main statements

* `Skein.BoundaryDirection.exists_hasDerivAt_chart`: the velocities of two
  orientation-preserving charts at a common boundary point, read in a chart of the surface, have
  second coordinates of the same sign.
* `Skein.BoundaryDirection.not_forall_eq_bpt_add`: two orientation-preserving charts do not run
  along one arc of the boundary in opposite directions.
* `Skein.BoundaryDirection.strictMono_of_forall_eq`: a homeomorphism of the unit interval that
  relates the restrictions of two orientation-preserving charts to the boundary is increasing.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace BoundaryDirection

open HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The differentials of two maps from the half-plane that preserve orientation at two points
with the same image have determinants of the same sign. -/
theorem det_mul_det_pos {ψ ψ' : EuclideanHalfSpace 2 → S} {p p' : EuclideanHalfSpace 2}
    (h : halfPlaneOrientation.PreservesAt o ψ p) (h' : halfPlaneOrientation.PreservesAt o ψ' p')
    (hpp : ψ p = ψ' p') {D D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ p = D) (hD' : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ' p' = D') :
    0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearMap.det (D' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨A, hA, hAo⟩ := h
  obtain ⟨A', hA', hAo'⟩ := h'
  let B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let B' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A'
  let σ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := halfPlaneOrientation.toFun p
  have hB : (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ext fun v => (hA v).trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD)
  have hB' : (B' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (D' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ext fun v => (hA' v).trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) hD')
  have e1 : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr B.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B σ) =
        o.toFun (ψ p) := hAo
  have e2 : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr B'.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B' σ) =
        o.toFun (ψ' p') := hAo'
  have e3 : (o.toFun (ψ p) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) = o.toFun (ψ' p') :=
    congrArg (fun y : S => (id (o.toFun y) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))) hpp
  simp only [finCongr_refl, _root_.Orientation.reindex_refl] at e1 e2
  have e4 : _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B σ =
      _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B' σ :=
    e1.trans (e3.trans e2.symm)
  rw [← hB, ← hB']
  rcases _root_.Orientation.eq_or_eq_neg
    (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) B σ) σ
    (Fintype.card_fin _) with h1 | h1
  · have h2 := h1
    rw [e4] at h2
    exact mul_pos ((_root_.Orientation.map_eq_iff_det_pos σ B (Fintype.card_fin _)).1 h1)
      ((_root_.Orientation.map_eq_iff_det_pos σ B' (Fintype.card_fin _)).1 h2)
  · have h2 := h1
    rw [e4] at h2
    exact mul_pos_of_neg_of_neg
      ((_root_.Orientation.map_eq_neg_iff_det_neg σ B (Fintype.card_fin _)).1 h1)
      ((_root_.Orientation.map_eq_neg_iff_det_neg σ B' (Fintype.card_fin _)).1 h2)

/-- **The differential of a chart at a boundary point.**  For an orientation-preserving chart
`ψ` of the surface at its boundary, read in the chart of the surface at the point `ψ (0, u)`:
the curve `s ↦ ψ (0, s)` has at `u` the velocity `D (0, 1)`, where `D` is the differential of
`ψ` at `(0, u)`; this velocity is tangent to the boundary line of the half-plane, and `D (1, 0)`
does not point out of the half-plane. -/
theorem exists_mfderiv_boundary {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (u : ℝ) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (bpt u) = D ∧
      HasDerivAt (fun s : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ (bpt s)))
        (D (EuclideanSpace.single 1 1)) u ∧
      D (EuclideanSpace.single 1 1) 0 = 0 ∧ 0 ≤ D (EuclideanSpace.single 0 1) 0 := by
  obtain ⟨hsm, -, -, hbd⟩ := hψ
  have hmd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (bpt u) :=
    (hsm (bpt u)).mdifferentiableAt (by simp)
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y =>
    extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ ((𝓡∂ 2).symm y)) with hF
  set a : EuclideanSpace ℝ (Fin 2) := (𝓡∂ 2) (bpt u) with ha
  set D := fderivWithin ℝ F (range (𝓡∂ 2)) a with hDdef
  have hD : HasFDerivWithinAt F D (range (𝓡∂ 2)) a :=
    ((mdifferentiableAt_iff ψ (bpt u)).1 hmd).2.hasFDerivWithinAt
  have hmf : mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (bpt u) = D := by
    rw [hmd.mfderiv]
    rfl
  have hge : ∀ z, 0 ≤ F z 0 := fun z => nonneg_of_mem_range_model
    ⟨chartAt (EuclideanHalfSpace 2) (ψ (bpt u)) (ψ ((𝓡∂ 2).symm z)), rfl⟩
  have hFa : F a = extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ (bpt u)) := by
    change extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt u)))) = _
    rw [(𝓡∂ 2).left_inv]
  have hFa0 : F a 0 = 0 := by
    rw [hFa]
    have h2 : ψ (bpt u) ∈ (𝓡∂ 2).boundary S := (hbd (bpt u)).2 (bpt_val_zero u)
    have h3 : extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ (bpt u)) ∈ frontier (range (𝓡∂ 2)) := h2
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h3
    exact h3.symm
  have hmin : IsLocalMinOn (fun z => F z 0) (range (𝓡∂ 2)) a :=
    Filter.Eventually.of_forall fun z => by
      change F a 0 ≤ F z 0
      rw [hFa0]
      exact hge z
  have hD0 : HasFDerivWithinAt (fun z => F z 0)
      ((EuclideanSpace.proj (0 : Fin 2)).comp D) (range (𝓡∂ 2)) a :=
    ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := F a)).comp_hasFDerivWithinAt a hD
  have ha0 : a 0 = 0 := bpt_val_zero u
  have hcone : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 →
      y ∈ posTangentConeAt (range (𝓡∂ 2)) a := by
    intro y hy
    refine mem_posTangentConeAt_of_segment_subset ?_
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    refine mem_range_model ?_
    have : (a + θ • (a + y - a)) 0 = a 0 + θ * y 0 := by simp
    rw [this, ha0]
    have := mul_nonneg hθ.1 hy
    linarith
  have h0 := hmin.hasFDerivWithinAt_nonneg hD0 (hcone (EuclideanSpace.single 0 1) (by simp))
  have h1 := hmin.hasFDerivWithinAt_nonneg hD0 (hcone (EuclideanSpace.single 1 1) (by simp))
  have h1' := hmin.hasFDerivWithinAt_nonneg hD0 (hcone (-EuclideanSpace.single 1 1) (by simp))
  refine ⟨D, hmf, ?_, ?_, ?_⟩
  · have hc : HasDerivAt (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.single 1 1) u := by
      have h1 : (fun t : ℝ => ((𝓡∂ 2) (bpt t) : EuclideanSpace ℝ (Fin 2))) =
          fun t => t • EuclideanSpace.single 1 (1 : ℝ) := funext model_bpt
      rw [h1]
      simpa using (hasDerivAt_id u).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hcomp := hasDerivWithinAt_univ.1
      (hD.comp_hasDerivWithinAt u hc.hasDerivWithinAt (s := univ) fun t _ => mem_range_self _)
    have hFc : (F ∘ fun t : ℝ => ((𝓡∂ 2) (bpt t))) =
        fun t => extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ (bpt t)) := by
      funext t
      change extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ ((𝓡∂ 2).symm ((𝓡∂ 2) (bpt t)))) = _
      rw [(𝓡∂ 2).left_inv]
    rw [hFc] at hcomp
    exact hcomp
  · have e1 : 0 ≤ D (EuclideanSpace.single 1 1) 0 := by simpa using h1
    have e1' : 0 ≤ -(D (EuclideanSpace.single 1 1) 0) := by simpa using h1'
    linarith
  · simpa using h0

/-- **The velocities of two charts at a common boundary point.**  If two orientation-preserving
charts `ψ` and `ψ'` of the surface at its boundary take the same value at the boundary points
`(0, u)` and `(0, u')`, then, read in the chart of the surface at this value, the velocities of
the curves `s ↦ ψ (0, s)` at `u` and `s ↦ ψ' (0, s)` at `u'` have second coordinates of the same
sign. -/
theorem exists_hasDerivAt_chart {ψ ψ' : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hψ' : IsOrientedHalfDisc o ψ') {u u' : ℝ}
    (h : ψ (bpt u) = ψ' (bpt u')) :
    ∃ w w' : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun s : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ (bpt s))) w u ∧
      HasDerivAt (fun s : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt u)) (ψ' (bpt s))) w' u' ∧
      0 < w 1 * w' 1 := by
  obtain ⟨D, hD, hc, h10, h00⟩ := exists_mfderiv_boundary hψ u
  obtain ⟨D', hD', hc', h10', h00'⟩ := exists_mfderiv_boundary hψ' u'
  rw [← h] at hc'
  refine ⟨D (EuclideanSpace.single 1 1), D' (EuclideanSpace.single 1 1), hc, hc', ?_⟩
  have hdet := det_mul_det_pos (hψ.2.1 (bpt u)) (hψ'.2.1 (bpt u')) h hD hD'
  rw [det_eq, det_eq, h10, h10'] at hdet
  have h2 : 0 < D (EuclideanSpace.single 0 1) 0 * D' (EuclideanSpace.single 0 1) 0 *
      (D (EuclideanSpace.single 1 1) 1 * D' (EuclideanSpace.single 1 1) 1) := by
    have e : (D (EuclideanSpace.single 0 1) 0 * D (EuclideanSpace.single 1 1) 1 -
        0 * D (EuclideanSpace.single 0 1) 1) *
        (D' (EuclideanSpace.single 0 1) 0 * D' (EuclideanSpace.single 1 1) 1 -
          0 * D' (EuclideanSpace.single 0 1) 1) =
        D (EuclideanSpace.single 0 1) 0 * D' (EuclideanSpace.single 0 1) 0 *
          (D (EuclideanSpace.single 1 1) 1 * D' (EuclideanSpace.single 1 1) 1) := by
      ring
    rw [e] at hdet
    exact hdet
  by_contra hcon
  have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h00 h00') (not_lt.mp hcon)
  linarith

/-- Two orientation-preserving charts of an oriented surface at its boundary do not run along
one arc of the boundary in opposite directions. -/
theorem not_forall_eq_bpt_add {ψ ψ' : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hψ' : IsOrientedHalfDisc o ψ') (c : ℝ) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, ψ (bpt (-t)) = ψ' (bpt (t + c)) := by
  intro h
  have hz : ψ (bpt (-(1 / 2))) = ψ' (bpt (1 / 2 + c)) := h (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨w, w', hw, hw', hpos⟩ := exists_hasDerivAt_chart hψ hψ' hz
  have h1 : HasDerivAt (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-(1 / 2)))) (ψ (bpt (-t))))
      (-w) (1 / 2) := by
    have h0 := HasDerivAt.scomp (1 / 2 : ℝ) hw (hasDerivAt_neg (1 / 2 : ℝ))
    rw [neg_one_smul] at h0
    exact h0
  have h2 : HasDerivAt
      (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-(1 / 2)))) (ψ' (bpt (t + c)))) w' (1 / 2) := by
    have h0 := HasDerivAt.scomp (1 / 2 : ℝ) hw' ((hasDerivAt_id (1 / 2 : ℝ)).add_const c)
    rw [one_smul] at h0
    exact h0
  have heq : (fun t : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-(1 / 2)))) (ψ' (bpt (t + c))))
      =ᶠ[𝓝 (1 / 2)] fun t => extChartAt (𝓡∂ 2) (ψ (bpt (-(1 / 2)))) (ψ (bpt (-t))) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    rw [h t ht]
  have h3 : -w = w' := (h1.congr_of_eventuallyEq heq).unique h2
  rw [← h3] at hpos
  have h4 : 0 < w 1 * -(w 1) := hpos
  nlinarith [mul_self_nonneg (w 1)]

/-- Near a point where the derivative of a real function does not vanish, the increments of
the function have the sign given by the derivative. -/
theorem exists_forall_slope_mul_pos {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a)
    (hf' : f' ≠ 0) :
    ∃ δ > 0, ∀ s, s ≠ a → |s - a| < δ → 0 < (f s - f a) / (s - a) * f' := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mul_const f'
  have h2 : ∀ᶠ s in 𝓝[≠] a, 0 < slope f a s * f' :=
    h1.eventually (lt_mem_nhds (mul_self_pos.2 hf'))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, h3⟩ := h2
  refine ⟨δ, hδ, fun s hs hd => ?_⟩
  have h4 := h3 (show dist s a < δ by rwa [Real.dist_eq]) hs
  rwa [slope_def_field] at h4

/-- **A change of parameter between two charts is increasing.**  If the restrictions
`t ↦ ψ' (0, -t)` and `t ↦ ψ (0, -t)` to the unit interval of two orientation-preserving charts of
an oriented surface at its boundary differ by a homeomorphism `φ` of the unit interval, then `φ`
is increasing. -/
theorem strictMono_of_forall_eq {ψ ψ' : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hψ' : IsOrientedHalfDisc o ψ')
    {φ : unitInterval ≃ₜ unitInterval}
    (h : ∀ t : unitInterval, ψ' (bpt (-(t : ℝ))) = ψ (bpt (-(φ t : ℝ)))) : StrictMono φ := by
  rcases φ.continuous.strictMono_of_inj_boundedOrder' φ.injective with hm | ha
  · exact hm
  exfalso
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hz : ψ (bpt (-(φ m : ℝ))) = ψ' (bpt (-(1 / 2))) := (h m).symm
  obtain ⟨w, w', hw, hw', hpos⟩ := exists_hasDerivAt_chart hψ hψ' hz
  have hH : HasDerivAt
      (fun s : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-(φ m : ℝ)))) (ψ (bpt s)) 1) (w 1)
      (-(φ m : ℝ)) :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw
  have hK : HasDerivAt
      (fun s : ℝ => extChartAt (𝓡∂ 2) (ψ (bpt (-(φ m : ℝ)))) (ψ' (bpt s)) 1) (w' 1)
      (-(1 / 2)) :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw'
  have hw1 : w 1 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hw1' : w' 1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨δH, hδH, hHs⟩ := exists_forall_slope_mul_pos hH hw1
  obtain ⟨δK, hδK, hKs⟩ := exists_forall_slope_mul_pos hK hw1'
  have hcont : ContinuousAt (fun t : unitInterval => (φ t : ℝ)) m :=
    (continuous_subtype_val.comp φ.continuous).continuousAt
  obtain ⟨δφ, hδφ, hφs⟩ := Metric.continuousAt_iff.1 hcont δH hδH
  set ε : ℝ := min (min δK δφ) (1 / 2) / 2 with hε
  have hmin : 0 < min (min δK δφ) (1 / 2) := lt_min (lt_min hδK hδφ) (by norm_num)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < δK := by
    have := (min_le_left (min δK δφ) (1 / 2)).trans (min_le_left δK δφ)
    linarith
  have hε2 : ε < δφ := by
    have := (min_le_left (min δK δφ) (1 / 2)).trans (min_le_right δK δφ)
    linarith
  have hε3 : ε ≤ 1 / 4 := by
    have := min_le_right (min δK δφ) (1 / 2)
    linarith
  let t : unitInterval := ⟨1 / 2 + ε, by linarith, by linarith⟩
  have htm : m < t := Subtype.mk_lt_mk.2 (by linarith)
  have hφt : (φ t : ℝ) < φ m := ha htm
  have hdist : dist t m < δφ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |1 / 2 + ε - 1 / 2| < δφ
    rw [add_sub_cancel_left, abs_of_pos hε0]
    exact hε2
  have h1 : dist (φ t : ℝ) (φ m : ℝ) < δH := hφs hdist
  rw [Real.dist_eq] at h1
  have sK := hKs (-(t : ℝ)) (by
    change -(1 / 2 + ε) ≠ -(1 / 2)
    intro e
    linarith) (by
    change |-(1 / 2 + ε) - -(1 / 2)| < δK
    rw [show -(1 / 2 + ε) - -(1 / 2) = -ε by ring, abs_neg, abs_of_pos hε0]
    exact hε1)
  have sH := hHs (-(φ t : ℝ)) (by
    intro e
    linarith) (by
    rw [show -(φ t : ℝ) - -(φ m : ℝ) = -((φ t : ℝ) - φ m) by ring, abs_neg]
    exact h1)
  simp only at sK sH
  rw [h t, ← hz] at sK
  have hdK : -(t : ℝ) - -(1 / 2) < 0 := by
    change -(1 / 2 + ε) - -(1 / 2) < 0
    linarith
  have hdH : 0 < -(φ t : ℝ) - -(φ m : ℝ) := by linarith
  rw [div_mul_eq_mul_div] at sK sH
  have e1 := ((div_pos_iff.1 sK).resolve_left fun h2 => absurd h2.2 (not_lt.2 hdK.le)).1
  have e2 := ((div_pos_iff.1 sH).resolve_right fun h2 => absurd h2.2 (not_lt.2 hdH.le)).1
  nlinarith [mul_neg_of_neg_of_pos e1 e2, mul_nonneg (mul_self_nonneg
    (extChartAt (𝓡∂ 2) (ψ (bpt (-(φ m : ℝ)))) (ψ (bpt (-(φ t : ℝ)))) 1 -
      extChartAt (𝓡∂ 2) (ψ (bpt (-(φ m : ℝ)))) (ψ (bpt (-(φ m : ℝ)))) 1)) hpos.le]

end BoundaryDirection

end Skein
