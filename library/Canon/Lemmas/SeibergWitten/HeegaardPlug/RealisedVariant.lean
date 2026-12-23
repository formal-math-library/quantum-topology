/-
The lines of the fields of a plug in an ellipsoid.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CubicZero
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallTubes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformProduct
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# The lines of the fields of a plug

A line of the field of a plug in an ellipsoid that never leaves the plug runs from a zero to a zero,
through a common point of the curves of the diagram. All other lines are long. So the fields with
thin handles are variants of themselves.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.exists_strip_eq_of_mem_interior`: lines in the plug.
* `SeibergWitten.HeegaardPlug.IsThinning.eventually_disjoint_middle`: the middle of the plug.
* `SeibergWitten.HeegaardPlug.Realisation.eventually_isVariant`: the fields of a plug.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u L : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

/-- A function that converges along a trajectory has the speed zero at its limit points. -/
theorem ExactField.IsTrajectory.mfderiv_eq_zero [T2Space M] [CompactSpace M] {F : ExactField o}
    {γ : ℝ → M} (hγ : F.IsTrajectory γ) {τ : M → ℝ} (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ)
    {l : Filter ℝ} (hl : ∀ r : ℝ, Tendsto (r + ·) l l) {k : ℝ}
    (h : Tendsto (fun t => τ (γ t)) l (𝓝 k)) {x : M} (hx : MapClusterPt x l γ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x (F.vector (F.field x) x)) = 0 := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨Θ, hΘ, hΘ0, hΘc, -⟩ := exists_contMDiff_flow F.contMDiff_vector isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have h1 (r t : ℝ) : γ (r + t) = Θ r (γ t) := by
    have h2 : IsMIntegralCurve (fun r => γ (r + t)) fun x => F.vector (F.field x) x :=
      hγ.comp_add t
    exact congrFun (isMIntegralCurve_eq_of_contMDiff (t₀ := 0)
      (fun _ => BoundarylessManifold.isInteriorPoint) (F.contMDiff_vector.of_le (by norm_num)) h2
      (hΘc (γ t)) (by simp [hΘ0])) r
  have h2 (r : ℝ) : τ (Θ r x) = k := by
    have h3 : Continuous fun y => τ (Θ r y) := hτ.continuous.comp
      (hΘ.continuous.comp (continuous_const.prodMk continuous_id))
    have h4 : MapClusterPt (τ (Θ r x)) l ((fun y => τ (Θ r y)) ∘ γ) :=
      hx.continuousAt_comp (f := fun y => τ (Θ r y)) h3.continuousAt
    have h5 : Tendsto ((fun y => τ (Θ r y)) ∘ γ) l (𝓝 k) :=
      (h.comp (hl r)).congr fun t => congrArg τ (h1 r t)
    exact eq_of_nhds_neBot (ClusterPt.mono (show ClusterPt _ (map _ l) from h4) h5)
  have h3 := (show F.IsTrajectory fun r => Θ r x from hΘc x).hasDerivAt (t := 0)
    (hτ.mdifferentiableAt (by simp))
  simp only [h2] at h3
  rw [hΘ0] at h3
  exact h3.unique (hasDerivAt_const 0 k)

namespace Realisation

/-- A trajectory through a point on the side of the plug leaves the plug. -/
theorem apply_eq_line [T2Space M] (R : Realisation E P u thin) (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {γ : ℝ → M} (hγ : R.IsTrajectory γ) {t : ℝ} {q : ℂ × ℝ}
    (hq : q.2 ∈ Icc (1 / 2) (5 / 2)) (hq' : 1 ≤ ‖q.1‖)
    (h : γ t = P.outer (E.line (1 / 2 + s * q.1, q.2))) {r : ℝ} (hr : r ∈ Ioo (-1) 3) :
    γ (t + r) = P.outer (E.line (1 / 2 + s * q.1, q.2 + r)) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hD : cylinder (2 / 3) (2 / 3) (7 / 3) ⊆ β.source :=
    (prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
      (by norm_num))).trans (hβ.cylinder_subset hs hs1)
  have h1 : IsMIntegralCurveOn (fun r => P.outer (E.line (1 / 2 + s * q.1, q.2 + r)))
      (fun x => R.vector (R.field x) x) (Ioo (-1) 3) := by
    intro r hr
    have h2 : E.line (1 / 2 + s * q.1, q.2 + r) ∈ P.outer.source :=
      P.line_mem_source hs hs1 hβ (q := (q.1, q.2 + r)) (by linarith [hq.1, hr.1])
        (by linarith [hq.2, hr.2]) fun _ => by linarith
    have h3 : E.line (1 / 2 + s * q.1, q.2 + r) ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3) := by
      refine hβ.line_notMem hs (q := (q.1, q.2 + r)) hD (fun p hp => ?_) fun h => ?_
      · have h3 := hp.2
        rw [abs_lt]
        constructor <;> linarith [hq.1, hq.2, hr.1, hr.2, h3.1, h3.2]
      · linarith [mem_closedBall_zero_iff.1 h.1]
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (fun r : ℝ => ((1 / 2 + s * q.1 : ℂ), q.2 + r)) r
        ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const _ r).prodMk ((hasFDerivAt_id r).const_add q.2).hasMFDerivAt
    have h5 := (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt h2).hasMFDerivAt.comp r
      ((E.contMDiff_line.mdifferentiableAt (by simp)).hasMFDerivAt.comp r h4)
    refine (h5.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => ?_)).hasMFDerivWithinAt
    have h6 := R.vector_outer h2 h3
    rw [← (E.isProductAt (1 / 2 + s * q.1, q.2 + r)).mfderiv_apply] at h6
    have h7 : ((0 : ℂ), a) = a • ((0 : ℂ), (1 : ℝ)) := by simp
    refine Eq.trans ?_ (congrArg (a • ·) h6.symm)
    change mfderiv (𝓡 3) (𝓡 3) P.outer (E.line (1 / 2 + s * q.1, q.2 + r))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (1 / 2 + s * q.1, q.2 + r) ((0 : ℂ), a)) = _
    rw [h7]
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  have h2 : IsMIntegralCurve (fun r => γ (r + t)) fun x => R.vector (R.field x) x := hγ.comp_add t
  have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by norm_num)
    (R.contMDiff_vector.of_le (by norm_num)) (h2.isMIntegralCurveOn (Ioo (-1) 3)) h1
    (by simpa using h) hr
  rw [add_comm]
  exact h3

/-- A trajectory that is not always in the plug, and is not the short orbit, runs through a line
outside the plug. -/
theorem exists_eq_line [T2Space M] [T2Space X] [CompactSpace X] (R : Realisation E P u thin)
    (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {γ : ℝ → M}
    (hγ : R.IsTrajectory γ) {t : ℝ} (ht : γ t ∉ interior (core β P.outer))
    (h0 : ∀ r, γ t ≠ P.outer (E.short (r, 0))) : ∃ r, ∃ q : ℂ × ℝ,
      q.2 ∈ Ioo (5 / 2) (T + 1 / 2) ∧ γ r = P.outer (E.line (1 / 2 + s * q.1, q.2)) := by
  have hβ' := hβ.cylinder_subset hs hs1
  obtain ⟨x', -, hxb, hxx⟩ := P.exists_of_notMem_interior_core hβ' ht
  obtain ⟨p, rfl⟩ := E.mem_range_line x' fun h => by
    obtain ⟨r, rfl⟩ := (E.winding_eq_zero_iff x').1 h
    exact h0 r hxx.symm
  obtain ⟨q, hq, hpq⟩ : ∃ q : ℂ × ℝ, q.2 ∈ Ico (1 / 2) (1 / 2 + T) ∧
      E.line p = E.line (1 / 2 + s * q.1, q.2) := by
    have hT0 : 0 < T := by linarith
    set k := toIcoDiv hT0 (1 / 2) p.2
    refine ⟨((exp (-(2 * π * (-k : ℤ) * T * I)) * p.1 - 1 / 2) / s, p.2 - k • T),
      toIcoMod_mem_Ico hT0 (1 / 2) p.2, (E.line_eq_iff _ _).2 ⟨-k, Prod.ext ?_ ?_⟩⟩
    · simp only
      rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hs.ne'), add_sub_cancel]
    · simp [sub_eq_add_neg]
  by_cases h1 : 5 / 2 < q.2
  · exact ⟨t, q, ⟨h1, by linarith [hq.2]⟩, by rw [← hxx, hpq]⟩
  have h2 : 1 ≤ ‖q.1‖ := by
    by_contra! h2
    have h3 : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 3 :=
      ⟨by simpa using h2, by linarith [hq.1], by linarith⟩
    exact hxb ⟨q, h3, (hβ.apply _ (hβ' (prod_mono ball_subset_closedBall
      Ioo_subset_Icc_self h3))).trans hpq.symm⟩
  refine ⟨t + (11 / 4 - q.2), (q.1, 11 / 4), ⟨by norm_num, by linarith⟩, ?_⟩
  rw [R.apply_eq_line hT hs hs1 hβ hγ ⟨hq.1, not_lt.1 h1⟩ h2 (hpq ▸ hxx.symm)
    ⟨by linarith, by linarith [hq.1]⟩, add_sub_cancel]

/-- **The trajectories in the plug** run from a zero to a zero, along the line of a point in which a
lower and an upper curve meet. -/
theorem exists_strip_eq_of_mem_interior [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    (R : Realisation E P u thin) (hu : 0 < u) (hβ : cylinder 1 0 3 ⊆ β.source)
    (hμ : IsAreaPrimitive a b c μ) {γ : ℝ → M} (hγ : R.IsTrajectory γ) (h0 : R.field (γ 0) ≠ 0)
    (h : ∀ t, γ t ∈ interior (core β P.outer)) :
    StrictMono (fun t => P.time (γ t)) ∧ Tendsto (fun t => P.time (γ t)) atBot (𝓝 1) ∧
      Tendsto (fun t => P.time (γ t)) atTop (𝓝 2) ∧ ∃ i j, ∃ p ∈ range (a i) ∩ range (b j),
        (∀ t, (p, P.time (γ t)) ∈ P.strip.source ∧ P.strip (p, P.time (γ t)) = γ t) ∧
          Tendsto γ atBot (𝓝 (P.lower i 0)) ∧ Tendsto γ atTop (𝓝 (P.upper j 0)) := by
  have hγ0 := hγ.field_ne_zero h0
  have hmono : StrictMono fun t => P.time (γ t) := strictMono_of_deriv_pos fun t => by
    rw [(hγ.hasDerivAt (P.contMDiff_time.mdifferentiableAt (by simp))).deriv]
    exact R.mfderiv_time_pos hu (h t)
      (fun i h => hγ0 t (by rw [h, ← R.lower_zero, (R.isFlatZero_lower i).field_zero]))
      fun i h => hγ0 t (by rw [h, ← R.upper_zero, (R.isFlatZero_upper i).field_zero])
  have hI (t : ℝ) : P.time (γ t) ∈ Icc 0 3 :=
    P.time_mem_Icc_of_mem_core R.isPositiveFrame hβ (interior_subset (h t))
  -- the limit points are zeros
  have hlim {l : Filter ℝ} [l.NeBot] (hl : ∀ r : ℝ, Tendsto (r + ·) l l) {k : ℝ}
      (hk : Tendsto (fun t => P.time (γ t)) l (𝓝 k)) : (k = 1 ∨ k = 2) ∧
        ∀ q ∈ P.strip.source, ¬Tendsto γ l (𝓝 (P.strip q)) := by
    obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map γ l)
    have h1 := hγ.mfderiv_eq_zero P.contMDiff_time hl hk hx
    have h2 : P.time x = k := eq_of_nhds_neBot (ClusterPt.mono (show ClusterPt _ (map _ l) from
      MapClusterPt.continuousAt_comp P.contMDiff_time.continuous.continuousAt hx) hk)
    have h3 : x ∈ core β P.outer := (P.isClosed_core hβ).closure_subset
      (mem_closure_iff_clusterPt.2 (hx.mono (tendsto_principal.2
        (.of_forall fun t => interior_subset (h t)))))
    have h4 : x ∈ interior (core β P.outer) := by
      by_contra h4
      have h5 : x ∉ R.handles := fun h => h4 (R.handles_subset h).1
      rw [R.mfderiv_time x h3 h5, R.dotProduct_self x h3 h5] at h1
      exact one_ne_zero h1
    refine ⟨?_, fun q hq h5 => ?_⟩
    · by_contra! h5
      refine (R.mfderiv_time_pos hu h4 (fun i h6 => h5.1 ?_) fun i h6 => h5.2 ?_).ne' h1
      · rw [← h2, h6, P.time_lower i 0 (P.lower_source i)]
        simp
      · rw [← h2, h6, P.time_upper i 0 (P.upper_source i)]
        simp
    · obtain rfl : x = P.strip q := eq_of_nhds_neBot (hx.mono h5)
      obtain ⟨m, hm, hv⟩ := R.exists_vector_strip hq hu hμ
      have h6 := P.mfderiv_time_strip hq (0, 1)
      rw [hv, map_smul] at h1
      exact (mul_pos hm (one_pos.trans_eq h6.symm)).ne' h1
  obtain ⟨k₁, hk₁⟩ : ∃ k, Tendsto (fun t => P.time (γ t)) atBot (𝓝 k) :=
    ⟨_, tendsto_atBot_ciInf hmono.monotone ⟨0, by rintro _ ⟨t, rfl⟩; exact (hI t).1⟩⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, Tendsto (fun t => P.time (γ t)) atTop (𝓝 k) :=
    ⟨_, tendsto_atTop_ciSup hmono.monotone ⟨3, by rintro _ ⟨t, rfl⟩; exact (hI t).2⟩⟩
  have htime (t : ℝ) : k₁ < P.time (γ t) ∧ P.time (γ t) < k₂ :=
    ⟨(hmono.monotone.le_of_tendsto hk₁ (t - 1)).trans_lt (hmono (by linarith)),
      (hmono (lt_add_one t)).trans_le (hmono.monotone.ge_of_tendsto hk₂ (t + 1))⟩
  have h1 := hlim (fun r => tendsto_atBot_add_const_left _ r tendsto_id) hk₁
  have h2 := hlim (fun r => tendsto_atTop_add_const_left _ r tendsto_id) hk₂
  obtain ⟨rfl, rfl⟩ : k₁ = 1 ∧ k₂ = 2 := by
    have h3 := (htime 0).1.trans (htime 0).2
    rcases h1.1 with rfl | rfl <;> rcases h2.1 with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | norm_num at h3
  refine ⟨hmono, hk₁, hk₂, ?_⟩
  obtain ⟨p, hp⟩ := R.exists_strip_eq hu hμ hγ fun t => P.mem_strip _ (h t) (htime t)
  have hs := (hp 0).1
  rw [P.strip_source] at hs
  have hpi : ∃ i, p ∈ range (a i) := by
    by_contra! h3
    have h4 : (p, (1 : ℝ)) ∈ P.strip.source := by
      rw [P.strip_source]
      exact ⟨hs.1, by norm_num, fun _ => h3, fun h => by norm_num at h⟩
    refine h1.2 _ h4 (((P.strip.continuousAt h4).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hk₁)).congr fun t => (hp t).2)
  have hpj : ∃ j, p ∈ range (b j) := by
    by_contra! h3
    have h4 : (p, (2 : ℝ)) ∈ P.strip.source := by
      rw [P.strip_source]
      exact ⟨hs.1, by norm_num, fun h => by norm_num at h, fun _ => h3⟩
    refine h2.2 _ h4 (((P.strip.continuousAt h4).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hk₂)).congr fun t => (hp t).2)
  obtain ⟨i, hi⟩ := hpi
  obtain ⟨j, hj⟩ := hpj
  refine ⟨i, j, p, ⟨hi, hj⟩, hp, (((P.tendsto_lower i p hs.1).2 hi).comp
    (tendsto_nhdsWithin_iff.2 ⟨hk₁, .of_forall fun t => (htime t).1⟩)).congr fun t => (hp t).2,
    (((P.tendsto_upper j p hs.1).2 hj).comp
      (tendsto_nhdsWithin_iff.2 ⟨hk₂, .of_forall fun t => (htime t).2⟩)).congr fun t => (hp t).2⟩

end Realisation

section Zeros

variable (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
  (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))

omit [IsManifold (𝓡 3) ∞ X]

/-- The line of a point exists between the times one and two. -/
theorem Plug.mem_strip_source_of_mem_Ioo (P : Plug o ι a b c μ β) {p : S}
    (hp : p ∉ c.symm '' closedBall 0 1) {t : ℝ} (ht : t ∈ Ioo 1 2) : (p, t) ∈ P.strip.source := by
  rw [P.strip_source]
  exact ⟨hp, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => (ht.1.not_ge h).elim,
    fun h => (ht.2.not_ge h).elim⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
private theorem notMem_of_disjoint {K : Set S} (h : Disjoint K (c.symm '' closedBall 0 2)) {p : S}
    (hp : p ∈ K) : p ∉ c.symm '' closedBall 0 1 := fun h' =>
  disjoint_left.1 h hp (image_mono (closedBall_subset_closedBall one_le_two) h')

include hca hcb

/-- The zeros of a field of the plug are the points at which the lines of the curves begin or end.
-/
theorem PlugField.zero_eq [T2Space M] {F : PlugField o ι a b c thin T L}
    (hF : ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → F.page q = P.strip q) (i : Fin g) :
    F.lower i 0 = P.lower i 0 ∧ F.upper i 0 = P.upper i 0 := by
  have h1 {p : S} (hp : p ∉ c.symm '' closedBall 0 1) {t : ℝ} (ht : t ∈ Ioo 1 2) :
      P.strip (p, t) = F.page (p, t) :=
    (hF _ (P.mem_strip_source_of_mem_Ioo hp ht) ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
  have h2 := notMem_of_disjoint (hca i) (mem_range_self 1)
  have h3 := notMem_of_disjoint (hcb i) (mem_range_self 1)
  constructor
  · refine tendsto_nhds_unique (F.tendsto_lower i _ (mem_range_self 1))
      (((P.tendsto_lower i _ h2).2 (mem_range_self 1)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with t ht using h1 h2 ht
  · refine tendsto_nhds_unique (F.tendsto_upper i _ (mem_range_self 1))
      (((P.tendsto_upper i _ h3).2 (mem_range_self 1)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT one_lt_two] with t ht using h1 h3 ht

/-- The lines of different curves begin or end at different points. -/
theorem Plug.injective_zero (P : Plug o ι a b c μ β)
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    Function.Injective (Sum.elim (fun i => P.lower i 0) fun i => P.upper i 0) := by
  refine Function.Injective.sumElim (fun i j h => ?_) (fun i j h => ?_) fun i j h => ?_
  · by_contra hij
    have h1 := notMem_of_disjoint (hca i) (mem_range_self 1)
    refine disjoint_left.1 (ha hij) (mem_range_self 1) ((P.tendsto_lower j _ h1).1 ?_)
    exact (congrArg 𝓝 h : 𝓝 (P.lower i 0) = 𝓝 (P.lower j 0)) ▸
      (P.tendsto_lower i _ h1).2 (mem_range_self 1)
  · by_contra hij
    have h1 := notMem_of_disjoint (hcb i) (mem_range_self 1)
    refine disjoint_left.1 (hb hij) (mem_range_self 1) ((P.tendsto_upper j _ h1).1 ?_)
    exact (congrArg 𝓝 h : 𝓝 (P.upper i 0) = 𝓝 (P.upper j 0)) ▸
      (P.tendsto_upper i _ h1).2 (mem_range_self 1)
  · have h1 := congrArg P.time h
    rw [P.time_lower i 0 (P.lower_source i), P.time_upper j 0 (P.upper_source j)] at h1
    norm_num at h1

end Zeros

/-- The integral of the one-form over a trajectory from the time one to the time two. -/
theorem Realisation.integral_density (R : Realisation E P u thin) (hu : 0 < u)
    (hμ : IsAreaPrimitive a b c μ) {γ : ℝ → M} (hγ : R.IsTrajectory γ) {p : S}
    (hp : ∀ t, (p, P.time (γ t)) ∈ P.strip.source ∧ P.strip (p, P.time (γ t)) = γ t)
    (hmono : StrictMono fun t => P.time (γ t))
    (h1 : Tendsto (fun t => P.time (γ t)) atBot (𝓝 1))
    (h2 : Tendsto (fun t => P.time (γ t)) atTop (𝓝 2)) :
    ∫ t, R.density (γ t) = ∫ t in (1 : ℝ)..2, R.form (P.strip (p, t)) fun _ =>
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip (p, t) ((0 : ℂ), (1 : ℝ)) := by
  have hr : (fun t => P.time (γ t)) '' univ = Ioo 1 2 := by
    rw [image_univ]
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨(hmono.monotone.le_of_tendsto h1 (t - 1)).trans_lt (hmono (by linarith)),
        (hmono (lt_add_one t)).trans_le (hmono.monotone.ge_of_tendsto h2 (t + 1))⟩
    · exact mem_range_of_exists_le_of_exists_ge (P.contMDiff_time.continuous.comp hγ.continuous)
        (h1.eventually_le_const hr.1).exists (h2.eventually_const_le hr.2).exists
  rw [intervalIntegral.integral_of_le one_le_two, integral_Ioc_eq_integral_Ioo, ← hr,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ (fun t _ => (hγ.hasDerivAt
      (P.contMDiff_time.mdifferentiableAt (by simp))).hasDerivWithinAt) hmono.injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h3 {q : S × ℝ} (hq : q ∈ P.strip.source) {x : M} (hx : P.strip q = x) : R.density x =
      |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x))| •
        R.form (P.strip q) fun _ =>
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q ((0 : ℂ), (1 : ℝ)) := by
    subst hx
    obtain ⟨k, hk, hv⟩ := R.exists_vector_strip hq hu hμ
    have h4 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (P.strip q)
        (R.vector (R.field (P.strip q)) (P.strip q))) = k := by
      rw [hv, map_smul]
      exact (congrArg (k * ·) (P.mfderiv_time_strip hq (0, 1))).trans (mul_one k)
    rw [h4, abs_of_pos hk, ExactField.density, hv]
    exact form_smul (E := EuclideanSpace ℝ (Fin 3)) _ _ _
  exact h3 (hp t).1 (hp t).2

/-- A trajectory that stays in the plug is the line of a common point of the curves. -/
theorem Realisation.exists_mem_range [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    (R : Realisation E P u thin) (hu : 0 < u) (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hβ : E.IsBox s β) (hμ : IsAreaPrimitive a b c μ) {F : PlugField o ι a b c thin T L}
    (hFR : F.toExactField = R.toExactField)
    (hFp : ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → F.page q = P.strip q)
    (hFb : ∀ q ∈ F.back.source, F.back q = P.outer (E.line (1 / 2 + s * q.1, q.2)))
    (hFs : ∀ t, F.short (t, 0) = P.outer (E.short (t, 0))) {γ : ℝ → M} (hγ : F.IsTrajectory γ)
    (h0 : F.field (γ 0) ≠ 0) (h : ∀ t, γ t ∉ F.outside) (hw : ∀ t, F.winding (γ t) ≠ 0) :
    ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), F.page (p, 3 / 2) ∈ range γ ∧
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (5 / 4) (7 / 4) → F.page q ∈ range γ → q.1 = p) ∧
      Tendsto γ atBot (𝓝 (P.lower i 0)) ∧ Tendsto γ atTop (𝓝 (P.upper j 0)) ∧
      ∫ t, F.density (γ t) = F.lineLength p := by
  have hin (t : ℝ) : γ t ∈ interior (core β P.outer) := by
    by_contra ht
    obtain ⟨r, q, hq, hqr⟩ := R.exists_eq_line hT hs hs1 hβ (hFR ▸ hγ) ht fun r h1 =>
      hw t ((F.winding_eq_zero_iff _).2 ⟨r, h1.trans (hFs r).symm⟩)
    have h1 : q ∈ F.back.source := by
      rw [F.back_source]
      exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => (hq.1.not_ge h).elim⟩
    exact h r ⟨q, ⟨mem_univ _, hq⟩, (hFb q h1).trans hqr.symm⟩
  obtain ⟨hmono, h1, h2, i, j, p, hp, hpt, hi, hj⟩ := R.exists_strip_eq_of_mem_interior hu
    (hβ.cylinder_subset hs hs1) hμ (hFR ▸ hγ) (hFR ▸ h0) hin
  have hpc : p ∉ c.symm '' closedBall 0 1 := by
    have h3 := (hpt 0).1
    rw [P.strip_source] at h3
    exact h3.1
  have hF {t : ℝ} (ht : t ∈ Ioo 1 2) : (p, t) ∈ F.page.source ∧ F.page =ᶠ[𝓝 (p, t)] P.strip := by
    refine ⟨F.mem_page_source_of_mem_Ioo ?_ ht, ?_⟩
    · rintro rfl
      exact hpc ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    · filter_upwards [P.strip.open_source.mem_nhds (P.mem_strip_source_of_mem_Ioo hpc ht),
        continuousAt_snd (Ioo_mem_nhds ht.1 ht.2)] with q hq hqt
      exact hFp q hq ⟨by linarith [hqt.1], by linarith [hqt.2]⟩
  have hτ (t : ℝ) : P.time (γ t) ∈ Ioo 1 2 :=
    ⟨(hmono.monotone.le_of_tendsto h1 (t - 1)).trans_lt (hmono (by linarith)),
      (hmono (lt_add_one t)).trans_le (hmono.monotone.ge_of_tendsto h2 (t + 1))⟩
  refine ⟨i, j, p, hp, ?_, fun q hq _ ⟨t, ht⟩ => ?_, hi, hj, ?_⟩
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (P.contMDiff_time.continuous.comp hγ.continuous) (h1.eventually_le_const
        (show (1 : ℝ) < 3 / 2 by norm_num)).exists (h2.eventually_const_le
        (show (3 / 2 : ℝ) < 2 by norm_num)).exists
    refine ⟨t, (hpt t).2.symm.trans ((congrArg (fun r => P.strip (p, r)) ht).trans ?_)⟩
    exact (hF ⟨by norm_num, by norm_num⟩).2.self_of_nhds.symm
  · obtain ⟨h3, h4⟩ := hF (hτ t)
    have h5 := h4.self_of_nhds.trans ((hpt t).2.trans ht)
    exact congrArg Prod.fst (F.page.injOn h3 hq h5).symm
  · have h3 := R.integral_density hu hμ (hFR ▸ hγ) hpt hmono h1 h2
    rw [← hFR] at h3
    refine h3.trans ?_
    rw [PlugField.lineLength, intervalIntegral.integral_of_le one_le_two,
      intervalIntegral.integral_of_le one_le_two, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [(hF ht).2.mfderiv_eq, (hF ht).2.self_of_nhds]

/-- The integral of the one-form over the lines outside the plug. -/
theorem Realisation.lt_integral_line [CompactSpace M] (R : Realisation E P u thin) (hT : 6 < T)
    (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (hd : ∀ x, 0 ≤ R.density x) (w : ℂ) :
    T / 2 - 2 < ∫ t in (5 / 2)..(T + 1 / 2), R.density (P.outer (E.line (1 / 2 + s * w, t))) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn R.continuous_density.continuousOn
  have h1 : IntegrableOn (fun t => R.density (P.outer (E.line (1 / 2 + s * w, t))))
      (Ioo (5 / 2) (T + 1 / 2)) := by
    refine .of_bound measure_Ioo_lt_top (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) B
      (.of_forall fun t => hB _ (mem_univ _))
    refine R.continuous_density.comp_continuousOn (P.outer.continuousOn.comp
      (E.contMDiff_line.continuous.comp (by fun_prop)).continuousOn fun t ht => ?_)
    exact (P.line_mem_source_diff hT hs hs1 hβ (q := (w, t)) ⟨by linarith [ht.1], ht.2⟩
      fun h => (ht.1.not_ge h).elim).1
  have h2 : Ioo 3 T ⊆ Ioo (5 / 2) (T + 1 / 2) := Ioo_subset_Ioo (by norm_num) (by linarith)
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  calc T / 2 - 2 < (T - 3) * (1 / 2) := by linarith
    _ = ∫ t in Ioo 3 T, (1 / 2 : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    _ ≤ ∫ t in Ioo 3 T, R.density (P.outer (E.line (1 / 2 + s * w, t))) := by
        refine setIntegral_mono_on (by simp) (h1.mono_set h2) measurableSet_Ioo fun t ht => ?_
        refine R.half_le_density fun h => P.apply_notMem_core ?_ (interior_subset h)
        refine hβ.line_notMem hs (q := (w, t)) (hβ.cylinder_subset hs hs1) (fun p hp => ?_)
          fun h => (ht.1.not_ge h.2.2).elim
        rw [abs_lt]
        constructor <;> linarith [hp.2.1, hp.2.2, ht.1, ht.2]
    _ ≤ _ := setIntegral_mono_set h1 (.of_forall fun t => hd _) (LE.le.eventuallyLE h2)

/-- The value of the one-form on the field at the short orbit does not depend on the handles. -/
theorem Realisation.density_short [T2Space X] {thin' : Set (S × ℝ)} (R : Realisation E P u thin)
    (R' : Realisation E P u thin') (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β)
    (h : R.form = R'.form) (t : ℝ) :
    R.density (P.outer (E.short (t, 0))) = R'.density (P.outer (E.short (t, 0))) := by
  obtain ⟨r, hr, -, -, -, h1⟩ := hβ.exists_radius hs hs1
  have h2 {r s t : ℝ} (hr : r ≤ 1) (hs : 0 ≤ s) (ht : t ≤ 3) (t' : ℝ) :
      E.short (t', 0) ∉ β '' cylinder r s t := fun h => (h1 _ (image_mono (Set.prod_mono
    (closedBall_subset_closedBall hr) (Icc_subset_Icc hs ht)) h)).1 ⟨(t', 0), by simpa, rfl⟩
  have h3 : E.short (t, 0) ∈ P.outer.source := by
    rw [P.outer_source]
    exact h2 (by norm_num) (by norm_num) (by norm_num) t
  have h4 := h2 (r := 2 / 3) (s := 2 / 3) (t := 7 / 3) (by norm_num) (by norm_num) (by norm_num) t
  rw [ExactField.density, ExactField.density, R.vector_outer h3 h4, R'.vector_outer h3 h4, h]

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L}

private theorem IsThinning.eventually_disjoint (hF : IsThinning F) (hT : 6 < T) {A : ℕ → Set M}
    (hA : ∀ x ∈ (F 0).visible, ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ A p.1)
    (hA' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ t : ℝ,
      (|t - 1| < ε ∨ |t - 2| < ε) ∧ (F 0).winding x = exp (2 * π / T * (t * I))) :
    ∀ᶠ n in atTop, Disjoint (A n) (F n).middle := by
  have hr := (F 0).short.radius_pos
  set K : Set M := (F 0).short '' (Icc 0 1 ×ˢ closedBall 0 ((F 0).short.radius / 2))
  have hsub : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) ((F 0).short.radius / 2) ⊆
      {p | ‖p.2‖ < (F 0).short.radius} := fun p hp =>
    (mem_closedBall_zero_iff.1 hp.2).trans_lt (half_lt_self hr)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((F 0).short.contMDiffOn.continuousOn.mono hsub)
  have h1 : ∀ᶠ p in atTop ×ˢ 𝓝ˢ K, p.2 ∉ A p.1 :=
    hK.mem_prod_nhdsSet_of_forall fun x hx => hA x (.inr (by
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, hsub hp, rfl⟩))
  filter_upwards [hA' (1 / 4) (by norm_num), h1.curry] with n h2 h3
  have hT0 : 0 < T := by linarith
  refine disjoint_left.2 fun x hx hxm => ?_
  obtain ⟨t, ht, he⟩ := h2 x hx
  rw [abs_lt, abs_lt] at ht
  rcases hxm with (⟨q, ⟨hq, hq'⟩, rfl⟩ | ⟨q, ⟨-, hq⟩, rfl⟩) | ⟨p, hp, rfl⟩
  · rw [← hF.winding_eq n, (F n).winding_page q hq] at he
    have hq1 : 5 / 4 < q.2 := hq'.1
    have hq2 : q.2 < 7 / 4 := hq'.2
    have h4 := eq_of_exp_eq hT0 (t := q.2) (t' := t) (h := (F n).height q.1) (h' := 0)
      (by rw [abs_lt]; rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2])
      (by rwa [ofReal_zero, zero_add])
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  · rw [← hF.winding_eq n, (F n).winding_back q (by
      rw [(F n).back_source]
      exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => (hq.1.not_ge h).elim⟩)] at he
    have h4 := eq_of_exp_eq hT0 (t := q.2) (t' := t) (h := (F n).backHeight q.1) (h' := 0)
      (by rw [abs_lt]; rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2, hq.1, hq.2])
      (by rwa [ofReal_zero, zero_add])
    rcases ht with ht | ht <;> linarith [ht.2, hq.1]
  · rw [(hF.short_eq n).2] at hx
    rw [mem_ofPred_eq, (hF.short_eq n).1] at hp
    refine h3.self_of_nhdsSet _ ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hp⟩, ?_⟩ hx
    refine ((F 0).short.eq_iff (Int.fract p.1, p.2) p (hp.trans_lt (half_lt_self hr))
      (hp.trans_lt (half_lt_self hr))).2 ⟨rfl, ⌊p.1⌋, ?_⟩
    rw [(F 0).short_period, mul_one, Int.fract_add_floor]

/-- **The middle of the plug** does not meet the handles, if they are thin. -/
theorem IsThinning.eventually_disjoint_middle (hF : IsThinning F) (hT : 6 < T) :
    ∀ᶠ n in atTop, Disjoint (F n).handles (F n).middle :=
  hF.eventually_disjoint hT hF.eventually_notMem_handles hF.eventually_handles

/-- The middle of the plug does not meet small neighbourhoods of the handles. -/
theorem IsShrinking.eventually_disjoint_middle (hF : IsThinning F) (hT : 6 < T) {A : ℕ → Set M}
    (hA : IsShrinking F A) : ∀ᶠ n in atTop, Disjoint (A n) (F n).middle :=
  hF.eventually_disjoint hT hA.eventually_notMem hA.eventually_time

end

/-- **The fields of a plug in an ellipsoid**: their lines are known, if the handles are thin. -/
theorem Realisation.eventually_isVariant [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    [CompactSpace S] (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) (hμ : IsAreaPrimitive a b c μ)
    {C : ℝ} (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (hsC : s ^ 2 / (4 * π) * C < 1) {thin : ℕ → Set (S × ℝ)}
    (R : ∀ n, Realisation E P (s ^ 2 / (4 * π)) (thin n))
    {F : ∀ n, PlugField o ι a b c (thin n) T (T / 2 - 2)} (hF : IsThinning F)
    (hFR : ∀ n, (F n).toExactField = (R n).toExactField)
    (hFp : ∀ n, ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → (F n).page q = P.strip q)
    (hFb : ∀ n, ∀ q ∈ (F n).back.source, (F n).back q = P.outer (E.line (1 / 2 + s * q.1, q.2)))
    (hFs : ∀ n t, (F n).short (t, 0) = P.outer (E.short (t, 0)))
    (hF1 : ∫ t in (0 : ℝ)..1, (F 0).density ((F 0).short (t, 0)) = 1) :
    ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField (T / 2 - 2) 0 := by
  have hu : 0 < s ^ 2 / (4 * π) := by positivity
  have hl (n i) := (PlugField.zero_eq hca hcb (hFp n) i).1
  have hup (n i) := (PlugField.zero_eq hca hcb (hFp n) i).2
  have hmild (n) : (F n).HasMildZeros := by
    refine ExactField.hasMildZeros_of_isFlatZero (J := Fin g ⊕ Fin g) (σ := Sum.elim 1 (-1))
      (f := Sum.elim (F n).lower (F n).upper) ?_ (by rintro (i | i) <;> simp) (F n).scale_pos
      (fun x hx => ?_) fun x hx => ?_
    · rintro (i | i)
      exacts [(F n).isFlatZero_lower i, (F n).isFlatZero_upper i]
    · obtain ⟨i, h | h⟩ := (F n).eq_of_field_eq_zero x hx
      exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩]
    · rw [hFR n]
      refine (R n).density_pos hu hC hsC (fun i => ?_) fun i => ?_
      · rw [(R n).lower_zero, ← hl n]
        exact hx (.inl i)
      · rw [(R n).upper_zero, ← hup n]
        exact hx (.inr i)
  filter_upwards [hF.eventually_disjoint_middle hT,
    hF.eventually_isProductAt_of_subset hT hc hct (ε := 1 / 4) (by norm_num)] with n h1 h2
  exact {
    isClosed := (F n).isClosed_handles
    handles_subset := subset_rfl
    disjoint := h1
    isProductAt_page := fun q hq ht => by
      rw [hF.page_eq] at hq ⊢
      rw [hF.height_eq]
      exact h2 q hq ⟨by linarith [ht.1], by linarith [ht.2]⟩
    frame_eq := fun _ _ _ => rfl
    form_eq := fun _ _ => rfl
    hasMildZeros := hmild n
    isSimpleZero_lower := fun i => by
      simpa using ((F n).isFlatZero_lower i).isSimpleZero (F n).scale_pos one_ne_zero
    isSimpleZero_upper := fun i => by
      simpa using ((F n).isFlatZero_upper i).isSimpleZero (F n).scale_pos (by norm_num)
    eq_of_field_eq_zero := (F n).eq_of_field_eq_zero
    injective_zero := by
      simp only [hl, hup]
      exact P.injective_zero hca hcb ha hb
    lt_integral := fun w => by
      refine ((R n).lt_integral_line hT hs hs1 hβ (fun x => ?_) w).trans_eq ?_
      · rw [← hFR n]
        by_cases h : (F n).field x = 0
        · rw [ExactField.density, ExactField.form_vector, h]
          simp
        · exact ((hmild n).density_pos x h).le
      · rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
          (by linarith), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h3 : (w, t) ∈ (F n).back.source := by
          rw [(F n).back_source]
          exact ⟨⟨by linarith [ht.1], ht.2⟩, fun h => (ht.1.not_ge h).elim⟩
        rw [hFb n _ h3, hFR n]
    integral_short := by
      refine (intervalIntegral.integral_congr fun t _ => ?_).trans hF1
      rw [hFs, hFs, hFR, hFR]
      exact (R n).density_short (R 0) hs hs1 hβ (by rw [← hFR, ← hFR, hF.form_eq]) t
    exists_mem_range := fun γ hγ h0 h hw => by
      obtain ⟨i, j, p, hp, h3, h4, hi, hj, h5⟩ := (R n).exists_mem_range hu hT hs hs1 hβ hμ (hFR n)
        (hFp n) (hFb n) (hFs n) hγ h0 h hw
      exact ⟨i, j, p, hp, h3, h4, (hl n i).symm ▸ hi, (hup n j).symm ▸ hj, by
        rw [h5, sub_self, abs_zero]⟩ }

end SeibergWitten.HeegaardPlug
