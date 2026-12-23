/-
The lines of finite length of a field with a Heegaard plug.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Outside
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The lines of finite length

The long orbit of the ellipsoid has the length `T`, and a line that leaves the plug returns only
after the time `T - 3` at least. So the closed orbits that are not the short one are longer than
`T / 2 - 2`, and so are the lines from zero to zero, except those that stay in the plug. They run
through the points in which a lower and an upper curve of the diagram meet.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.lines`: the closed orbits and lines that are shorter.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A continuous function that tends to `l` at infinity takes all values near `l` arbitrarily early.
-/
theorem nhdsGT_le_map_atBot {α β : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [Nonempty α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] {f : α → β} (hf : Continuous f) {l : β} (h : Tendsto f atBot (𝓝 l))
    (h' : ∀ t, l < f t) : 𝓝[>] l ≤ map f atBot := by
  intro U hU
  obtain ⟨N, hN⟩ := mem_atBot_sets.1 (mem_map.1 hU)
  refine mem_of_superset (Ioo_mem_nhdsGT (h' N)) fun r hr => ?_
  obtain ⟨t, ht, ht'⟩ := ((h.eventually_lt_const hr.1).and (eventually_le_atBot N)).exists
  obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc ht' hf.continuousOn ⟨ht.le, hr.2.le⟩
  exact hN t' ht'.2

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {T s u C : ℝ}
  {E : Ellipsoid o' T} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

namespace Realisation

/-- The lines on the side of the plug stay there. -/
theorem eventually_notMem_interior_core (R : Realisation E P u thin) (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {γ : ℝ → M} (hγ : R.IsTrajectory γ) {t : ℝ} {q : ℂ × ℝ}
    (hq : q.2 ∈ Ioo (1 / 2) (5 / 2)) (hq' : 1 ≤ ‖q.1‖)
    (h : γ t = P.outer (E.line (1 / 2 + s * q.1, q.2))) :
    ∀ᶠ r in 𝓝 t, γ r ∉ interior (core β P.outer) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have h0 : ∀ᶠ r : ℝ in 𝓝 t, q.2 + (r - t) ∈ Ioo (1 / 2) (5 / 2) := by
    refine ContinuousAt.eventually_mem (by fun_prop) (Ioo_mem_nhds ?_ ?_) <;>
      simp only [sub_self, add_zero] <;> linarith [hq.1, hq.2]
  have h1 : γ =ᶠ[𝓝 t] fun r => P.outer (E.line (1 / 2 + s * q.1, q.2 + (r - t))) := by
    refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (I := 𝓡 3)
      ((R.contMDiff_vector.of_le (by norm_num)) _) (hγ.isMIntegralCurveAt t) ?_ (by simpa using h)
    filter_upwards [h0] with r hr
    have h2 := P.line_mem_source_diff hT hs hs1 hβ (q := (q.1, q.2 + (r - t)))
      ⟨hr.1, hr.2.trans (by linarith)⟩ fun _ => hq'
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (fun r : ℝ => ((1 / 2 + s * q.1 : ℂ), q.2 + (r - t))) r
        ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const _ r).prodMk
        (((hasFDerivAt_id r).sub_const t).const_add q.2).hasMFDerivAt
    have h4 := (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt h2.1).hasMFDerivAt.comp r
      ((E.contMDiff_line.mdifferentiableAt (by simp)).hasMFDerivAt.comp r h3)
    refine h4.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => ?_)
    have h5 := R.vector_outer h2.1 h2.2
    rw [← (E.isProductAt (1 / 2 + s * q.1, q.2 + (r - t))).mfderiv_apply] at h5
    have h6 : ((0 : ℂ), a) = a • ((0 : ℂ), (1 : ℝ)) := by simp
    refine Eq.trans ?_ (congrArg (a • ·) h5.symm)
    change mfderiv (𝓡 3) (𝓡 3) P.outer (E.line (1 / 2 + s * q.1, q.2 + (r - t)))
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (1 / 2 + s * q.1, q.2 + (r - t))
        ((0 : ℂ), a)) = _
    rw [h6]
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  filter_upwards [h0, h1] with r hr hr'
  rw [hr']
  exact P.line_notMem_interior_core hT hs hs1 hβ (q := (q.1, q.2 + (r - t))) hr hq'

/-- The trajectories in the region of the surface are its lines. -/
theorem exists_strip_eq (R : Realisation E P u thin) (hu : 0 < u) (hμ : IsAreaPrimitive a b c μ)
    {γ : ℝ → M} (hγ : R.IsTrajectory γ) (h : ∀ t, γ t ∈ P.strip.target) :
    ∃ p, ∀ t, (p, P.time (γ t)) ∈ P.strip.source ∧ P.strip (p, P.time (γ t)) = γ t := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by norm_num)
  have h0 := P.isSmoothChart_strip.mdifferentiable
  have h1 (x : M) (hx : x ∈ P.strip.target) : (show ℂ × ℝ from mfderiv (𝓡 3)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) P.strip.symm x (R.vector (R.field x) x)).1 = 0 := by
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ P.strip.source, P.strip q = x :=
      ⟨_, P.strip.map_target hx, P.strip.right_inv hx⟩
    obtain ⟨k, -, hk⟩ := R.exists_vector_strip hq hu hμ
    rw [hk, map_smul]
    exact (congrArg (fun v : ℂ × ℝ => (k • v).1) (congrArg (fun A => A ((0 : ℂ), (1 : ℝ)))
      (h0.symm_comp_deriv hq))).trans (smul_zero k)
  have h2 (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (P.strip.symm (γ t)).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace 𝓘(ℝ, ℂ) (P.strip.symm (γ t)).1)) := by
    refine ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) (x := P.strip.symm (γ t))).comp t
      ((h0.mdifferentiableAt_symm (h t)).hasMFDerivAt.comp t (hγ t))).congr_mfderiv
        (ContinuousLinearMap.ext fun (a : ℝ) => ?_)
    refine (congrArg (fun v : ℂ × ℝ => v.1) (map_smul (mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      P.strip.symm (γ t)) a (R.vector (R.field (γ t)) (γ t)))).trans ?_
    exact congrArg (a • ·) (h1 (γ t) (h t))
  have h3 := isMIntegralCurve_eq_of_contMDiff (I := 𝓘(ℝ, ℂ)) (t₀ := (0 : ℝ)) (v := fun _ => 0)
    (γ' := fun _ => (P.strip.symm (γ 0)).1) (fun _ => BoundarylessManifold.isInteriorPoint)
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)) h2
    (isMIntegralCurve_const rfl) rfl
  refine ⟨(P.strip.symm (γ 0)).1, fun t => ?_⟩
  have h4 := P.time_strip _ (P.strip.map_target (h t))
  rw [P.strip.right_inv (h t)] at h4
  rw [← congrFun h3 t, h4]
  exact ⟨P.strip.map_target (h t), P.strip.right_inv (h t)⟩

/-- A trajectory in the plug from a zero to a zero is the line of a point in which a lower and an
upper curve meet. -/
theorem exists_strip_mem_range (R : Realisation E P u thin) (hu : 0 < u)
    (hμ : IsAreaPrimitive a b c μ) {γ : ℝ → M} (hγ : R.IsTrajectory γ)
    (hin : ∀ t, γ t ∈ interior (core β P.outer)) (htime : ∀ t, P.time (γ t) ∈ Ioo 1 2) {i j : Fin g}
    (hi : Tendsto γ atBot (𝓝 (P.lower i 0))) (hj : Tendsto γ atTop (𝓝 (P.upper j 0))) :
    ∃ p ∈ range (a i) ∩ range (b j), P.strip (p, 3 / 2) ∈ range γ := by
  obtain ⟨p, hp⟩ := R.exists_strip_eq hu hμ hγ fun t => P.mem_strip _ (hin t) (htime t)
  have hpc : p ∉ c.symm '' closedBall 0 1 := by
    have h1 := (hp 0).1
    rw [P.strip_source] at h1
    exact h1.1
  have hτ : Continuous fun t => P.time (γ t) := P.contMDiff_time.continuous.comp hγ.continuous
  have hi1 : Tendsto (fun t => P.time (γ t)) atBot (𝓝 1) := by
    have h1 := (P.contMDiff_time.continuous.tendsto _).comp hi
    rw [P.time_lower i 0 (P.lower_source i)] at h1
    simpa [Function.comp_def] using h1
  have hj1 : Tendsto (fun t => P.time (γ t)) atTop (𝓝 2) := by
    have h1 := (P.contMDiff_time.continuous.tendsto _).comp hj
    rw [P.time_upper j 0 (P.upper_source j)] at h1
    simpa [Function.comp_def] using h1
  refine ⟨p, ⟨(P.tendsto_lower i p hpc).1 ?_, (P.tendsto_upper j p hpc).1 ?_⟩, ?_⟩
  · refine Tendsto.mono_left ?_ (nhdsGT_le_map_atBot hτ hi1 fun t => (htime t).1)
    exact tendsto_map'_iff.2 (hi.congr fun t => (hp t).2.symm)
  · refine Tendsto.mono_left ?_ (nhdsGT_le_map_atBot (α := ℝᵒᵈ) (β := ℝᵒᵈ) hτ hj1
      fun t => (htime t).2)
    exact tendsto_map'_iff.2 (hj.congr fun t => (hp t).2.symm)
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hτ (hi1.eventually_le_const
      (show (1 : ℝ) < 3 / 2 by norm_num)).exists (hj1.eventually_const_le
        (show (3 / 2 : ℝ) < 2 by norm_num)).exists
    exact ⟨t, (hp t).2.symm.trans (congrArg (fun r => P.strip (p, r)) ht)⟩

/-- The zeros of the field. -/
theorem time_eq_of_field_eq_zero [T2Space M] [CompactSpace X] (R : Realisation E P u thin)
    (hu : 0 < u) (hβ : cylinder 1 0 3 ⊆ β.source) {x : M} (hx : R.field x = 0) :
    x ∈ interior (core β P.outer) ∧
      ((P.time x = 1 ∧ ∃ i, x = P.lower i 0) ∨ (P.time x = 2 ∧ ∃ i, x = P.upper i 0)) := by
  obtain ⟨i, rfl | rfl⟩ := R.eq_of_field_eq_zero hu hβ hx
  · rw [R.lower_zero]
    refine ⟨interior_maximal (P.lower_target i) (P.lower i).open_target
      ((P.lower i).map_source (P.lower_source i)), .inl ⟨?_, i, rfl⟩⟩
    simp [P.time_lower i 0 (P.lower_source i)]
  · rw [R.upper_zero]
    refine ⟨interior_maximal (P.upper_target i) (P.upper i).open_target
      ((P.upper i).map_source (P.upper_source i)), .inr ⟨?_, i, rfl⟩⟩
    simp [P.time_upper i 0 (P.upper_source i)]

/-- A trajectory between the times one and two stays in the plug. -/
theorem forall_mem_interior_core [T2Space M] [T2Space X] [CompactSpace X]
    (R : Realisation E P u thin) (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8) (hβ : E.IsBox s β)
    {γ : ℝ → M} (hγ : R.IsTrajectory γ) {θ : ℝ → ℝ} (hθ : R.IsTime γ θ) {k : ℤ}
    (hk : ∀ t, 1 + k * T < θ t ∧ θ t < 2 + k * T) {N : ℝ} (hN : γ N ∈ interior (core β P.outer))
    (t : ℝ) : γ t ∈ interior (core β P.outer) := by
  have hβ' := hβ.cylinder_subset hs hs1
  refine eq_univ_iff_forall.1 (IsClopen.eq_univ (s := {t | γ t ∈ interior (core β P.outer)})
    ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_interior.preimage hγ.continuous⟩ ⟨N, hN⟩) t
  by_cases htc : γ t ∈ core β P.outer
  · obtain ⟨x', hx', hxb, hxx⟩ := P.exists_of_notMem_interior_core hβ' ht
    obtain ⟨q, hq, rfl⟩ := P.exists_of_mem_core hx' (hxx ▸ htc)
    obtain ⟨m, hm⟩ := hθ.exists_eq t htc
    have h1 := P.time_outer q hq
    rw [hxx] at h1
    obtain ⟨h2, h3⟩ := hk t
    rw [hm, h1] at h2 h3
    obtain rfl : m = k := by
      refine le_antisymm ?_ ?_ <;> by_contra! h
      · have h4 : (k + 1 : ℝ) ≤ m := by exact_mod_cast h
        nlinarith [hq.1.2.1]
      · have h4 : (m + 1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [hq.1.2.2]
    refine R.eventually_notMem_interior_core hT hs hs1 hβ hγ (q := q)
      ⟨by linarith, by linarith⟩ ?_ (hβ.apply q (hβ' hq.1) ▸ hxx.symm)
    by_contra! h
    exact hxb ⟨q, ⟨mem_ball_zero_iff.2 h, by linarith, by linarith⟩, rfl⟩
  · exact mem_of_superset (hγ.continuous.continuousAt
      ((P.isClosed_core hβ').isOpen_compl.mem_nhds htc)) fun r hr h => hr (interior_subset h)

/-- **The lines of finite length**: closed orbits shorter than `T / 2 - 2`, and lines between zeros.
-/
theorem lines [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]
    (R : Realisation E P u thin) (hT : 6 < T) (hs : 0 < s) (hs1 : s < 1 / 8)
    (hu : u = s ^ 2 / (4 * π)) (hβ : E.IsBox s β) (hμ : IsAreaPrimitive a b c μ)
    (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (huC : u * C < 1) :
    (∀ γ, R.IsTrajectory γ → R.field (γ 0) ≠ 0 → ∀ t > 0, γ t = γ 0 →
      ∫ τ in 0..t, R.density (γ τ) ≤ T / 2 - 2 →
        ∃ τ, γ 0 = P.outer (E.short (τ, 0)) ∨ γ 0 = P.outer (E.long (τ, 0))) ∧
    ∀ γ, R.IsTrajectory γ → R.field (γ 0) ≠ 0 → ∀ x y, Tendsto γ atBot (𝓝 x) →
      Tendsto γ atTop (𝓝 y) → R.field x = 0 → R.field y = 0 → ∫ τ, R.density (γ τ) ≤ T / 2 - 2 →
        ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), P.strip (p, 3 / 2) ∈ range γ := by
  have hu0 : 0 < u := hu ▸ by positivity
  have hβ' := hβ.cylinder_subset hs hs1
  refine ⟨fun γ hγ h0 t ht htt hI => ?_, fun γ hγ h0 x y hx hy hx0 hy0 hI => ?_⟩ <;>
    obtain ⟨θ, hθ⟩ := R.exists_isTime hT hs hs1 hu0 hβ hC huC hγ h0
  · obtain ⟨r, hr⟩ | ⟨k, hk⟩ := hθ.eq_short_or 0 t htt
    · exact ⟨r, .inl hr⟩
    refine absurd hI (not_le.2 (hθ.lt_integral 0 t ht.le (.inl ?_)))
    have h1 := hθ.strictMono ht
    have h2 : (1 : ℝ) ≤ k := by
      have h3 : 0 < k := by
        by_contra! h3
        have h4 : (k : ℝ) ≤ 0 := by exact_mod_cast h3
        nlinarith
      exact_mod_cast h3
    nlinarith
  · obtain ⟨hxc, hx1⟩ := R.time_eq_of_field_eq_zero hu0 hβ' hx0
    obtain ⟨hyc, hy1⟩ := R.time_eq_of_field_eq_zero hu0 hβ' hy0
    obtain ⟨N, hN⟩ := eventually_atBot.1 (hx (isOpen_interior.mem_nhds hxc))
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (hy (isOpen_interior.mem_nhds hyc))
    obtain ⟨k, hk⟩ := hθ.exists_forall_eq (Iio N) isOpen_Iio isPreconnected_Iio
      fun t (ht : t < N) => hN t ht.le
    obtain ⟨k', hk'⟩ := hθ.exists_forall_eq (Ioi N') isOpen_Ioi isPreconnected_Ioi
      fun t (ht : N' < t) => hN' t ht.le
    have hθx : Tendsto θ atBot (𝓝 (P.time x + k * T)) :=
      (((P.contMDiff_time.continuous.tendsto x).comp hx).add_const _).congr'
        ((eventually_lt_atBot N).mono fun t ht => (hk t ht).symm)
    have hθy : Tendsto θ atTop (𝓝 (P.time y + k' * T)) :=
      (((P.contMDiff_time.continuous.tendsto y).comp hy).add_const _).congr'
        ((eventually_gt_atTop N').mono fun t ht => (hk' t ht).symm)
    have hθt (t : ℝ) : P.time x + k * T < θ t ∧ θ t < P.time y + k' * T :=
      ⟨(hθ.strictMono.monotone.le_of_tendsto hθx (t - 1)).trans_lt (hθ.strictMono (by linarith)),
        (hθ.strictMono (by linarith)).trans_le (hθ.strictMono.monotone.ge_of_tendsto hθy (t + 1))⟩
    have hx2 : P.time x ∈ Icc 1 2 := by rcases hx1 with h | h <;> rw [h.1] <;> norm_num
    have hy2 : P.time y ∈ Icc 1 2 := by rcases hy1 with h | h <;> rw [h.1] <;> norm_num
    have hint : Integrable fun t => R.density (γ t) := by
      obtain ⟨B, hB⟩ := hθ.exists_integral_le
      refine integrable_of_intervalIntegral_norm_bounded (ι := ℕ) (l := atTop) (a := fun n => -n)
        (b := fun n => n) (|B| * (P.time y + k' * T - (P.time x + k * T)))
        (fun n => ((R.continuous_density.comp hγ.continuous).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
      have h1 : -(n : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      simp only [Real.norm_of_nonneg (hθ.density_pos _).le]
      have h2 := hθ.strictMono.monotone h1
      refine (hB _ _ h1).trans ((mul_le_mul_of_nonneg_right (le_abs_self B)
        (sub_nonneg.2 h2)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg B)))
      linarith [hθt (-n), hθt n]
    have hkk : k = k' := by
      refine le_antisymm ?_ ?_ <;> by_contra! h
      · have h1 : (k' + 1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [(hθt 0).1.trans (hθt 0).2, hx2.1, hy2.2]
      · have h1 : (k + 1 : ℝ) ≤ k' := by exact_mod_cast h
        obtain ⟨t, ht⟩ := (hθx.eventually_le_const
          (show P.time x + k * T < 3 + k * T by linarith [hx2.2])).exists
        obtain ⟨t', ht', htt⟩ := ((hθy.eventually_const_le (show (k + 1) * T < P.time y + k' * T by
          nlinarith [hy2.1])).and (eventually_ge_atTop t)).exists
        refine absurd hI (not_le.2 ((hθ.lt_integral t t' htt (.inr ⟨k, ht, ht'⟩)).trans_le ?_))
        rw [intervalIntegral.integral_of_le htt]
        exact setIntegral_le_integral hint (ae_of_all _ fun t => (hθ.density_pos t).le)
    subst hkk
    have hxy := (hθt 0).1.trans (hθt 0).2
    obtain ⟨hx1, i, rfl⟩ := hx1.resolve_right fun h => by linarith [h.1, hy2.2]
    obtain ⟨hy1, j, rfl⟩ := hy1.resolve_left fun h => by linarith [h.1]
    rw [hx1, hy1] at hθt
    have hin := R.forall_mem_interior_core hT hs hs1 hβ hγ hθ hθt (hN N le_rfl)
    obtain ⟨m, hm⟩ := hθ.exists_forall_eq univ isOpen_univ isPreconnected_univ fun t _ => hin t
    have hmk : (m : ℝ) * T = k * T := by
      have h1 := hk (N - 1) (sub_one_lt N)
      rw [hm _ (mem_univ _)] at h1
      exact add_left_cancel h1
    refine ⟨i, j, R.exists_strip_mem_range hu0 hμ hγ hin (fun t => ?_) hx hy⟩
    have h1 := hm t (mem_univ t)
    exact ⟨by linarith [hθt t], by linarith [hθt t]⟩

end Realisation

end SeibergWitten.HeegaardPlug
