/-
The projective connection as the finite part of the normalised bidifferential on the diagonal.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Bidifferential.Series
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# The normalised bidifferential of a curve

The bidifferential of a compact Riemann surface normalised on a Lagrangian subgroup `L` is
`(1 / (z - w)² + H(z, w)) dz dw` in a coordinate, with `H` holomorphic, is holomorphic off the
diagonal, and its periods in `z` against `L` vanish.  The projective connection normalised on `L` is
`6 H(z, z)` in this coordinate.

## Main definitions

* `FarTopology.ConformalBlocks.IsNormalisedBidifferential`: the bidifferential.

## Main results

* `FarTopology.ConformalBlocks.IsNormalisedBidifferential.isProjectiveConnectionSeries_iff`: the
  projective connection on the diagonal.
-/

open Set Filter Metric AlgebraicTopology BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- In the coordinate `e` the bidifferential `B` is `(1 / (z - w)² + H(z, w)) dz dw`, with `H`
holomorphic: it has a pole of order two on the diagonal, with coefficient one, and the **finite
part** `H`. -/
def HasFinitePart (B : (q : S.carrier) → TangentSpace (𝓡 2) q → CovectorField S.carrier)
    (e : OpenPartialHomeomorph S.carrier ℂ) (H : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ H (e.target ×ˢ e.target) ∧ ∀ y ∈ e.source, ∀ q ∈ e.source, y ≠ q →
    ∀ (v : TangentSpace (𝓡 2) y) (w : TangentSpace (𝓡 2) q),
      B q w y v = (1 / (e y - e q) ^ 2 + H (e y, e q)) *
        (coordinateDifferential e y v * coordinateDifferential e q w)

/-- `B` is the **bidifferential normalised on `L`**: a field of one-forms `B q w` on the surface,
which depends linearly on the tangent vector `w` at the point `q`.  Off the diagonal it is
`f(z, w) dz dw`, with `f` holomorphic, in any two coordinates; on the diagonal it has a pole of
order two with coefficient one; and its periods against `L` vanish. -/
structure IsNormalisedBidifferential (S : BordismB.ClosedOrientedManifold 2)
    [ChartedSpace ℂ S.carrier] (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (B : (q : S.carrier) → TangentSpace (𝓡 2) q → CovectorField S.carrier) : Prop where
  /-- Off the diagonal the coefficients are holomorphic. -/
  holomorphic : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier,
    ∀ e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier, ∃ f : ℂ × ℂ → ℂ,
      ∀ y ∈ e.source, ∀ q ∈ e'.source, y ≠ q → AnalyticAt ℂ f (e y, e' q) ∧
        ∀ (v : TangentSpace (𝓡 2) y) (w : TangentSpace (𝓡 2) q), B q w y v =
          f (e y, e' q) * (coordinateDifferential e y v * coordinateDifferential e' q w)
  /-- On the diagonal there is a finite part in every coordinate. -/
  pole : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier, ∃ H, HasFinitePart B e H
  /-- The periods vanish. -/
  periods : ∀ q w, HasZeroPeriods S (B q w) {q}ᶜ L

/-- The differential of a chart is continuous along the velocity of a smooth path. -/
theorem continuousAt_coordinateDifferential_velocity {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [ChartedSpace ℂ X] (hC : HasRegularCharts X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ atlas ℂ X)
    (hs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {γ : ℝ → X}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) {t : ℝ} (ht : γ t ∈ e.source) :
    ContinuousAt (fun t => coordinateDifferential e (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) t := by
  have hJ : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ.continuous
  have hd : ContDiffOn ℝ ∞ (e ∘ γ) (γ ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.1 (hs.comp hγ.contMDiffOn fun _ ht => ht)
  refine ((hd.continuousOn_deriv_of_isOpen hJ (by simp)).continuousAt (hJ.mem_nhds ht)).congr ?_
  filter_upwards [hJ.mem_nhds ht] with t ht
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t (hC _ he _ ht).1
    (hγ.mdifferentiableAt (by simp))]
  rfl

namespace IsNormalisedBidifferential

variable [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier]
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {B : (q : S.carrier) → TangentSpace (𝓡 2) q → CovectorField S.carrier}
  {x : S.carrier} {ξ : OpenPartialHomeomorph S.carrier ℂ}

/-- **The coefficients of the bidifferential in the second variable** are normalised differentials
of the second kind. -/
theorem exists_isNormalisedSecondKind (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hB : IsNormalisedBidifferential S L B)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier) (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    {H : ℂ × ℂ → ℂ} (hH : HasFinitePart B ξ H) {a : ℕ → ℂ} (m : ℕ)
    (ha : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun i => a i * z ^ i)
      (iteratedDeriv m (fun w => H (z, w)) 0 / m.factorial)) :
    ∃ η c, IsNormalisedSecondKind S L x ξ m η c ∧ ∀ n : ℕ, c.coeff n = a n / (m + 1) := by
  have h0 : (0 : ℂ) ∈ ξ.target := hξx ▸ ξ.map_source hx
  have hx0 : ξ.symm 0 = x := by rw [← hξx, ξ.left_inv hx]
  choose f hf using fun (e : OpenPartialHomeomorph S.carrier ℂ) he => hB.holomorphic e he ξ hξ
  have hτ : ∀ q : S.carrier, ∃ v : TangentSpace (𝓡 2) q, q ∈ ξ.source →
      coordinateDifferential ξ q v = 1 := fun q => by
    by_cases hq : q ∈ ξ.source
    · exact (hC.exists_eq_one hξ hq).imp fun v hv _ => hv
    · exact ⟨0, fun h => (hq h).elim⟩
  choose τ hτ using hτ
  -- the coefficients at the points near `x`
  have hΦ : ∀ e he, ∀ y ∈ e.source, ∀ w ∈ ξ.target, y ≠ ξ.symm w → ∀ v,
      B (ξ.symm w) (τ (ξ.symm w)) y v = f e he (e y, w) * coordinateDifferential e y v := by
    intro e he y hy w hw hyw v
    rw [(hf e he y hy _ (ξ.map_target hw) hyw).2, hτ _ (ξ.map_target hw), mul_one, ξ.right_inv hw]
  have hfa : ∀ e he, ∀ y ∈ e.source, ∀ w ∈ ξ.target, y ≠ ξ.symm w →
      AnalyticAt ℂ (f e he) (e y, w) := fun e he y hy w hw hyw => by
    simpa only [ξ.right_inv hw] using (hf e he y hy _ (ξ.map_target hw) hyw).1
  have hne : ∀ y ≠ x, ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ξ.target ∧ y ≠ ξ.symm w := fun y hy =>
    (ξ.open_target.eventually_mem h0).and
      ((ξ.continuousAt_symm h0).eventually_ne (hx0 ▸ hy.symm) |>.mono fun _ h => h.symm)
  let g (e : OpenPartialHomeomorph S.carrier ℂ) (he) (z : ℂ) : ℂ :=
    iteratedDeriv m (fun w => f e he (z, w)) 0 / (m + 1).factorial
  have hg : ∀ e he, ∀ y ∈ e.source, y ≠ x → ∀ v,
      iteratedDeriv m (fun w => B (ξ.symm w) (τ (ξ.symm w)) y v) 0 / (m + 1).factorial =
        g e he (e y) * coordinateDifferential e y v := by
    intro e he y hy hyx v
    have h1 : (fun w => B (ξ.symm w) (τ (ξ.symm w)) y v) =ᶠ[𝓝 0]
        fun w => f e he (e y, w) * coordinateDifferential e y v := by
      filter_upwards [hne y hyx] with w hw using hΦ e he y hy w hw.1 hw.2 v
    rw [h1.iteratedDeriv_eq, iteratedDeriv_mul_const_field]
    exact (div_mul_eq_mul_div _ _ _).symm
  let η : CovectorField S.carrier := fun y =>
    g (chartAt ℂ y) (IsManifold.chart_mem_maximalAtlas y) (chartAt ℂ y y) •
      coordinateDifferential (chartAt ℂ y) y
  have hη : ∀ y ≠ x, ∀ v, η y v =
      iteratedDeriv m (fun w => B (ξ.symm w) (τ (ξ.symm w)) y v) 0 / (m + 1).factorial :=
    fun y hy v => (hg _ _ y (mem_chart_source ℂ y) hy v).symm
  let c : LaurentSeries ℂ := HahnSeries.single (-((m : ℤ) + 2)) (1 : ℂ) +
    ((PowerSeries.mk fun n => a n / (m + 1) : PowerSeries ℂ) : LaurentSeries ℂ)
  have hco : ∀ n : ℕ, c.coeff n = a n / (m + 1) := fun n => by
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega), PowerSeries.coeff_coe,
      if_neg (by omega), zero_add, Int.natAbs_natCast, PowerSeries.coeff_mk]
  refine ⟨η, c, ⟨fun e he => ⟨g e he, ?_, fun y hy v => ?_⟩, fun b hb γ hγ hγx => ?_,
    fun k hk => ?_, g ξ hξ, ?_, fun y hy v => ?_⟩, hco⟩
  · rintro _ ⟨y, ⟨hy, hyx⟩, rfl⟩
    exact ((analyticAt_iteratedDeriv_snd (hfa e he y hy 0 h0 (hx0 ▸ hyx)) m
      ).differentiableAt.div_const _).differentiableWithinAt
  · rw [hη y hy.2, hg e he y hy.1 hy.2]
  · -- the periods
    have hR : IsClosed (range γ) := by
      rw [← hγ.2.1.image_Icc one_pos 0]
      exact (isCompact_Icc.image hγ.1.continuous).isClosed
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.1
      ((ξ.open_target.eventually_mem h0).and ((ξ.continuousAt_symm h0).eventually
        (hR.isOpen_compl.mem_nhds (hx0.symm ▸ fun h => hγx h rfl))))
    have hmiss : ∀ w ∈ closedBall (0 : ℂ) r, ∀ t, γ t ≠ ξ.symm w := fun w hw t h =>
      (hball hw).2 ⟨t, h⟩
    have hint : pathIntegral η γ = (∫ t in (0 : ℝ)..1, iteratedDeriv m (fun w =>
        B (ξ.symm w) (τ (ξ.symm w)) (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ))) 0) /
          (m + 1).factorial := by
      rw [← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun t _ => hη _ (hγx (mem_range_self t)) _
    refine hint.trans (div_eq_zero_iff.2 (.inl (integral_iteratedDeriv_eq_zero hr m
      (fun t _ => ?_) ?_ fun w hw => ?_)))
    · refine DifferentiableOn.diffContOnCl_ball (U := closedBall 0 r) (fun w hw => ?_) subset_rfl
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (γ t)
      have hy := mem_chart_source ℂ (γ t)
      refine (((hfa _ he _ hy w (hball hw).1 (hmiss w hw t)).differentiableAt.comp w
        ((differentiableAt_const _).prodMk differentiableAt_id)).mul_const
          (coordinateDifferential (chartAt ℂ (γ t)) (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ)))
            ).differentiableWithinAt.congr (fun u hu => ?_) ?_
      · exact hΦ _ he _ hy u (hball hu).1 (hmiss u hu t) _
      · exact hΦ _ he _ hy w (hball hw).1 (hmiss w hw t) _
    · rintro ⟨t, w⟩ ⟨-, hw⟩
      have hw' := sphere_subset_closedBall hw
      have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (γ t)
      have hy := mem_chart_source ℂ (γ t)
      have h1 := (hfa _ he _ hy w (hball hw').1 (hmiss w hw' t)).continuousAt.comp_of_eq
        (f := fun p : ℝ × ℂ => (chartAt ℂ (γ t) (γ p.1), p.2)) (x := (t, w))
        ((((chartAt ℂ (γ t)).continuousAt hy).comp_of_eq
          (hγ.1.continuous.continuousAt.comp continuousAt_fst) rfl).prodMk continuousAt_snd) rfl
      have h2 := (continuousAt_coordinateDifferential_velocity hC (chart_mem_atlas ℂ (γ t))
        (hs _ (chart_mem_atlas ℂ (γ t))) hγ.1 hy).comp_of_eq (f := Prod.fst) (x := (t, w))
          continuousAt_fst rfl
      refine (h1.mul h2).continuousWithinAt.congr_of_eventuallyEq ?_
        (hΦ _ he _ hy w (hball hw').1 (hmiss w hw' t) _)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_fst.preimage_mem_nhds
        ((hγ.1.continuous.continuousAt).preimage_mem_nhds
          ((chartAt ℂ (γ t)).open_source.mem_nhds hy)))] with p hp hpt
      have hp' := sphere_subset_closedBall hp.2
      exact hΦ _ he _ hpt p.2 (hball hp').1 (hmiss p.2 hp' p.1) _
    · exact hB.periods _ _ b hb γ hγ fun y ⟨t, ht⟩ h => hmiss w (sphere_subset_closedBall hw) t
        (ht.trans h)
  · rw [HahnSeries.coeff_add, HahnSeries.coeff_single, PowerSeries.coeff_coe, if_pos hk, add_zero]
    split_ifs <;> rfl
  · -- the expansion
    have hF : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasSum (fun n => a n / (m + 1) * z ^ n)
        (iteratedDeriv m (fun w => H (z, w)) 0 / m.factorial / (m + 1)) := by
      filter_upwards [nhdsWithin_le_nhds ha] with z hz
      exact (hz.div_const ((m : ℂ) + 1)).congr_fun fun n => by ring
    refine ((LaurentSeries.isExpansionAtZero_monomial _ 1).add_series
      (isExpansionAtZero_mk hF)).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ξ.open_target.mem_nhds h0)]
      with z (hz0 : z ≠ 0) hzt
    have h1 : (fun w => f ξ hξ (z, w)) =ᶠ[𝓝 0] fun w => 1 / (z - w) ^ 2 + H (z, w) := by
      filter_upwards [ξ.open_target.mem_nhds h0, isOpen_ne.mem_nhds hz0.symm]
        with w hwt (hwz : w ≠ z)
      have hne : ξ.symm z ≠ ξ.symm w := fun h => hwz (ξ.symm.injOn hwt hzt h.symm)
      have h2 := hΦ ξ hξ _ (ξ.map_target hzt) w hwt hne (τ (ξ.symm z))
      rw [hH.2 _ (ξ.map_target hzt) _ (ξ.map_target hwt) hne, hτ _ (ξ.map_target hzt),
        hτ _ (ξ.map_target hwt), ξ.right_inv hzt, ξ.right_inv hwt] at h2
      simpa using h2.symm
    have h3 : ContDiffAt ℂ m (fun w => 1 / (z - w) ^ 2) 0 :=
      contDiffAt_const.div ((contDiffAt_const.sub contDiffAt_id).pow 2) (by simpa using hz0)
    have h4 : ContDiffAt ℂ m (fun w => H (z, w)) 0 :=
      ((hH.1 (z, 0) ⟨hzt, h0⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).contDiffAt
    show _ = iteratedDeriv m (fun w => f ξ hξ (z, w)) 0 / ((m + 1).factorial : ℂ)
    rw [h1.iteratedDeriv_eq, iteratedDeriv_fun_add h3 h4, iteratedDeriv_one_div_sub_sq m hz0.symm]
    simp only [Pi.add_apply, one_mul, sub_zero]
    have h5 : ((m + 1).factorial : ℂ) = (m + 1) * m.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h6 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have h7 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    have h8 : z ^ (-((m : ℤ) + 2)) = (z ^ (m + 2))⁻¹ := by
      rw [zpow_neg]
      norm_cast
    rw [h5, h8]
    field_simp
  · rw [hη y hy.2, hg ξ hξ y hy.1 hy.2]

omit [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier] in
/-- **The projective connection is the finite part of the bidifferential on the diagonal**, six
times: if the normalised bidifferential is `(1 / (z - w)² + H(z, w)) dz dw` in a coordinate centred
at `x`, then the series of the projective connection at `x` is that of `6 H(z, z)`. -/
theorem isProjectiveConnectionSeries_iff (C : ComplexStructure S) (hL : S.IsCupLagrangian L)
    (hB : @IsNormalisedBidifferential S C.chartedSpace L B)
    (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) (hx : x ∈ ξ.source) (hξx : ξ x = 0)
    {H : ℂ × ℂ → ℂ} (hH : HasFinitePart B ξ H) {s : LaurentSeries ℂ} :
    @IsProjectiveConnectionSeries S C.chartedSpace L x ξ s ↔
      s.IsExpansionAtZero fun z => 6 * H (z, z) := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have h0 : (0 : ℂ) ∈ ξ.target := hξx ▸ ξ.map_source hx
  obtain ⟨r, hr, a, ha, hcol⟩ := exists_doubleSeries (hH.1 (0, 0) ⟨h0, h0⟩)
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < r := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz using mem_ball_zero_iff.1 hz
  choose η c hη hc using fun m => hB.exists_isNormalisedSecondKind C.hasRegularCharts
    C.contMDiffOn_chart hξ hx hξx hH (a := fun i => a (i, m)) m
      (hball.mono fun z hz => hcol m z hz)
  -- the series of the values on the diagonal
  let s₀ : LaurentSeries ℂ := ((PowerSeries.mk fun k =>
    6 * ∑ m ∈ Finset.range (k + 1), a (k - m, m) : PowerSeries ℂ) : LaurentSeries ℂ)
  have hs₀ : s₀.IsExpansionAtZero fun z => 6 * H (z, z) := isExpansionAtZero_mk (by
    filter_upwards [nhdsWithin_le_nhds hball] with z hz
    exact ((hasSum_diagonal (ha z z hz hz)).mul_left 6).congr_fun fun k => (mul_assoc ..))
  have hs₀' : IsProjectiveConnectionSeries S L x ξ s₀ := by
    refine ⟨⟨hξ, hx, hξx⟩, η, c, hη, fun k hk => ?_, fun k => ?_⟩
    · rw [PowerSeries.coeff_coe, if_pos hk]
    · rw [PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast, PowerSeries.coeff_mk]
      refine congrArg (6 * ·) (Finset.sum_congr rfl fun m hm => ?_)
      have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [← Nat.cast_sub hmk, hc, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
  constructor
  · intro h
    rwa [isProjectiveConnectionSeries_unique C hL EventuallyEq.rfl h hs₀']
  · intro h
    rwa [h.eq_series hs₀]

end IsNormalisedBidifferential

end FarTopology.ConformalBlocks
