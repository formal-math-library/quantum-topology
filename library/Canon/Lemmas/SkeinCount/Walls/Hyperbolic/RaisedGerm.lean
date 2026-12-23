/-
Lemmas only: the moved boundaries near a hyperbolic crossing are embedded and transverse.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Raised
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.ReferenceExists

/-!
# Germs along the move

Where the boundary is moved it runs in the chart with increasing `Θ` while the vector field is
vertical, and the two lines keep their heights apart on the side `ζ g < 0`.  So at every stage of
the move the lifts with the vector field give germs of bands
(`SkeinsOnBranes.HyperbolicData.Reference.eventually_isBandGerm_raised`).
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}
  {d : HyperbolicData S γ t₀ c}

namespace HyperbolicData

/-- A curve in the chart whose coordinate `θ` moves is transverse to the vector field. -/
theorem linearIndependent_of_coord_moves {t : ℝ} (ht : t ∈ d.times) {f : ℝ → ℝ × ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) {w : ℝ × ℂ}
    (hw : tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨f x, w⟩ =
      ⟨SolidTorus.cover (f x), B.vectorField (S.time (γ t)) (SolidTorus.cover (f x))⟩)
    (hdom : B.map (S.time (γ t)) (SolidTorus.cover (f x)) ∈ d.dom t)
    (hmove : deriv (fun y => d.coords t (SolidTorus.cover (f y)) 1) x ≠ 0) :
    LinearIndependent ℝ ![deriv f x, w] := by
  obtain ⟨r, hr, hrξ⟩ := vectorField_coords ht hdom
  set p := f x
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords t)
      (SolidTorus.cover p) := contMDiffAt_coords ht hdom
  let k : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => d.coords t (SolidTorus.cover p)
  have hk : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k p
      ((mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t)
        (SolidTorus.cover p)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover p)) :=
    (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)).hasMFDerivAt
  let L : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t)
        (SolidTorus.cover p)).comp
      (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover p)
  have hkf : HasFDerivAt k L p := hasMFDerivAt_iff_hasFDerivAt.1 hk
  have hξ : fderiv ℝ k p w = point 0 0 r := by
    rw [hkf.fderiv]
    refine Eq.trans ?_ hrξ
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) × ℂ =>
      (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (d.coords t)
          (SolidTorus.cover p)) v)
      (congrArg (fun y : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) =>
        (y.2 : EuclideanSpace ℝ (Fin 1) × ℂ)) hw)
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  have hθ : P (fderiv ℝ k p (deriv f x)) ≠ 0 := by
    have h := (P.hasFDerivAt.comp_hasDerivAt x (hkf.differentiableAt.hasFDerivAt.comp_hasDerivAt x
      hf.hasDerivAt)).deriv
    intro h0
    exact hmove (h.trans h0)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h := congrArg (fderiv ℝ k p) hab
  rw [map_add, map_smul, map_smul, map_zero, hξ] at h
  have ha : a = 0 := by
    have h' := congrArg P h
    rw [map_add, map_smul, map_smul, map_zero] at h'
    simp only [smul_eq_mul] at h'
    have hP : P (point 0 0 r) = 0 := by simp [P, point]
    rw [hP, mul_zero, add_zero] at h'
    exact (mul_eq_zero.1 h').resolve_right hθ
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at h
  exact (smul_eq_zero.1 h).resolve_right fun h0 => hr (by
    simpa [point] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h0)

namespace Reference

/-- **Germs along the move.**  On the side `ζ g < 0` the moved boundaries of an embedded nearby
curve give, lifted and with the vector field, germs of bands at every stage. -/
theorem eventually_isBandGerm_raised (R : d.Reference) (hγ : Continuous γ) {ζ μ : ℝ}
    (hμ : 0 < μ) (hle : 5 * μ < R.wins.half) {V : ℝ × (ℝ × ℂ) → ℝ × ℂ}
    (hV : ContDiff ℝ ∞ V) (hVper : ∀ s x, ∀ z ∈ SolidTorus.deck, V (s, x + z) = V (s, x))
    (hVξ : ∀ s x, tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover ⟨x, V (s, x)⟩ =
      ⟨SolidTorus.cover x, B.vectorField s (SolidTorus.cover x)⟩) :
    ∀ᶠ q in R.nearby, ζ * d.param q.1 < 0 → (S.curve (d.curveAt q.1)).IsEmbedded →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ F : Fin R.count → ℝ → ℝ × ℂ, (∀ k, ContDiff ℝ ∞ (F k)) →
        (∀ k θ, F k (θ + 1) - F k θ ∈ SolidTorus.deck) →
        (∀ k θ, SolidTorus.cover (F k θ) = R.raisedBoundary ζ μ q.1 q.2 k (θ, u)) →
        IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => SolidTorus.cover
          (SolidTorus.fieldLift (F k) (fun θ => V (S.time (γ q.1), F k θ)) p) := by
  filter_upwards [R.eventually_window hγ, R.eventually_times, R.eventually_isNearby one_pos,
    R.eventually_abs_windowCoord_sub hγ (half_pos hμ),
    R.eventually_windowCoord hγ (show 4 * μ < R.wins.half by linarith) hμ,
    R.eventually_isBandGerm hγ hV hVper hVξ] with q hwin ht hn hΘ hΘd hgerm hsign hemb u hu F hF
    hFp hFc
  obtain ⟨t, a⟩ := q
  obtain ⟨hqt, -⟩ := ht
  obtain ⟨hLI, hgerm⟩ := hgerm
  obtain ⟨hinjA, -⟩ := hgerm hemb
  simp only at hwin hn hΘ hΘd hLI hinjA hsign hFc hqt ⊢
  set m : Fin R.count → ℝ → Circle × ℂ := fun k x => R.raisedBoundary ζ μ t a k (x, u) with hm
  set Θ : Fin 2 → ℝ → ℝ := fun w x => R.windowCoord t a w (R.wins.coord w x) with hΘdef
  -- the unmoved boundary in a window
  have hval : ∀ (w : Fin 2) θ, |θ| ≤ R.wins.half →
      d.chart t (point (strandSign w * R.windowCoord t a w θ) (R.windowCoord t a w θ)
        (level (d.param t) w)) =
      SolidTorus.cover (a (R.wins.idx w) (R.wins.pos w + R.wins.speed w * θ)) := fun w θ hθ => by
    obtain ⟨hdom, hpt⟩ := hwin w θ (abs_le.1 hθ)
    rw [windowCoord, ← hpt]
    exact chart_coords hqt hdom
  have hcoverA : ∀ {w : Fin 2} {k : Fin R.count} {x : ℝ}, R.wins.Mem R.wins.half w k x →
      d.chart t (point (strandSign w * Θ w x) (Θ w x) (level (d.param t) w)) =
        SolidTorus.cover (a k x) := fun {w k x} hw => by
    obtain ⟨j, hj⟩ := R.wins.exists_eq_coord w x
    simp only [hΘdef]
    rw [hval w _ hw.2.le, hw.1]
    conv_rhs => rw [hj]
    exact (cover_add_int (hn.periodic k) _ j).symm
  have hmem : ∀ {w : Fin 2} {k : Fin R.count} {x : ℝ}, R.wins.Mem R.wins.half w k x →
      m k x = d.chart t (raisedPoint ζ μ (d.param t) u w (Θ w x)) := fun {w k x} hw => by
    simp only [hm, raisedBoundary]
    rw [R.wins.glue_of_mem hw]
  -- where nothing moves
  have hfix : ∀ k x, (∀ w, R.wins.Mem R.wins.half w k x → 3 * μ ≤ |Θ w x|) →
      m k x = SolidTorus.cover (a k x) := fun k x h => by
    by_cases hw : ∃ w, R.wins.Mem R.wins.half w k x
    · obtain ⟨w, hw⟩ := hw
      rw [hmem hw, raisedPoint_of_le hμ _ _ _ _ (h w hw), hcoverA hw]
    · push Not at hw
      simp only [hm, raisedBoundary]
      rw [R.wins.glue_of_notMem hw]
  have hclose : ∀ {w : Fin 2} {x : ℝ}, |R.wins.coord w x| ≤ R.wins.half →
      |Θ w x - R.wins.coord w x| < μ / 2 := fun {w x} hx => hΘ w _ (abs_le.1 hx)
  -- a moved point and an unmoved one differ
  have hmixed : ∀ {w : Fin 2} {k : Fin R.count} {x : ℝ} {j : Fin R.count} {y : ℝ},
      R.wins.Mem R.wins.half w k x → |Θ w x| < 3 * μ →
      (∀ v, R.wins.Mem R.wins.half v j y → 3 * μ ≤ |Θ v y|) → m k x ≠ m j y := by
    intro w k x j y hw hwx hy he
    rw [hmem hw, hfix j y hy] at he
    have hdom : B.map (S.time (γ t)) (SolidTorus.cover (a j y)) ∈ d.dom t :=
      he ▸ map_chart_mem hqt _
    obtain ⟨v, hv⟩ := R.exists_strand hn hqt hdom
    have hc : d.coords t (SolidTorus.cover (a j y)) 1 = Θ w x := by
      rw [← he, coords_chart hqt]
      simp [raisedPoint, point]
    rw [hc] at hv
    have hhalf := R.wins.half_pos
    have hcont : ContinuousOn (R.windowCoord t a v) (Icc (-R.wins.half) R.wins.half) :=
      fun θ hθ => by
        refine ((PiLp.continuous_apply 2 _ 1).continuousAt.comp ?_).continuousWithinAt
        exact ContinuousAt.comp
          (f := fun y => SolidTorus.cover (a (R.wins.idx v) (R.wins.pos v + R.wins.speed v * y)))
          (contMDiffAt_coords hqt (hwin v θ hθ).1).continuousAt
          (SolidTorus.contMDiff_cover.continuous.comp ((hn.contDiff (R.wins.idx v)).continuous.comp
            (continuous_const.add (continuous_const.mul continuous_id)))).continuousAt
    have e0 := abs_lt.1 (hΘ v (-R.wins.half) (left_mem_Icc.2 (by linarith)))
    have e1 := abs_lt.1 (hΘ v R.wins.half (right_mem_Icc.2 (by linarith)))
    obtain ⟨b0, b1⟩ := abs_lt.1 hwx
    obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Icc (by linarith) hcont
      (show Θ w x ∈ Icc (R.windowCoord t a v (-R.wins.half)) (R.windowCoord t a v R.wins.half) from
        ⟨by linarith [e0.1, e0.2], by linarith [e1.1, e1.2]⟩)
    have hθ' := abs_le.2 hθ
    have hlt : |θ| < R.wins.half := by
      have h := hΘ v θ hθ
      rw [hθv, abs_sub_comm] at h
      linarith [abs_sub_abs_le_abs_sub θ (Θ w x)]
    have heq : SolidTorus.cover (a (R.wins.idx v) (R.wins.pos v + R.wins.speed v * θ)) =
        SolidTorus.cover (a j y) := by
      rw [← hval v θ hθ', hθv, ← hv, chart_coords hqt hdom]
    obtain ⟨hj, i, hi⟩ := hinjA _ _ _ _ heq
    have hcoord : R.wins.coord v y = θ := hi ▸ R.wins.coord_apply v i hθ'
    have hvy : Θ v y = Θ w x := by simp only [hΘdef, hcoord]; exact hθv
    have := hy v ⟨hj, by rw [hcoord]; exact hlt⟩
    rw [hvy] at this
    linarith
  have hinj : ∀ i j x y, SolidTorus.cover (F i x) = SolidTorus.cover (F j y) →
      i = j ∧ ∃ l : ℤ, y = x + l := by
    intro i j x y he
    rw [hFc, hFc] at he
    by_cases hi : ∃ w, R.wins.Mem R.wins.half w i x ∧ |Θ w x| < 3 * μ
    · obtain ⟨w, hw, hwx⟩ := hi
      by_cases hj : ∃ v, R.wins.Mem R.wins.half v j y ∧ |Θ v y| < 3 * μ
      · obtain ⟨v, hv, -⟩ := hj
        have he' := injective_chart hqt ((hmem hw).symm.trans (he.trans (hmem hv)))
        simp only [raisedPoint, point_inj] at he'
        obtain ⟨hX, hθ, hh⟩ := he'
        by_cases hwv : w = v
        · subst hwv
          refine hinjA i j x y ?_
          rw [← hcoverA hw, ← hcoverA hv, hθ]
        · exfalso
          have h0 : Θ w x = 0 := by
            rw [← hθ] at hX
            fin_cases w <;> fin_cases v <;> simp [strandSign] at hwv hX ⊢ <;> linarith
          have hne := raised_zero_zero_ne (ζ := ζ) (g := d.param t / μ) (u := u)
            (by rw [mul_div_assoc']; exact div_neg_of_neg_of_pos hsign hμ) hu
          rw [← hθ, h0, zero_div] at hh
          have hh' := mul_left_cancel₀ hμ.ne' hh
          fin_cases w <;> fin_cases v <;> simp at hwv hh'
          exacts [hne hh', hne hh'.symm]
      · push Not at hj
        exact absurd he (hmixed hw hwx hj)
    · push Not at hi
      by_cases hj : ∃ v, R.wins.Mem R.wins.half v j y ∧ |Θ v y| < 3 * μ
      · obtain ⟨v, hv, hvy⟩ := hj
        exact absurd he.symm (hmixed hv hvy hi)
      · push Not at hj
        rw [show R.raisedBoundary ζ μ t a i (x, u) = m i x from rfl,
          show R.raisedBoundary ζ μ t a j (y, u) = m j y from rfl, hfix i x hi, hfix j y hj] at he
        exact hinjA i j x y he
  refine isBandGerm_cover_fieldLift hF (fun k => hV.comp (contDiff_const.prodMk (hF k))) hFp
    (fun k θ => ?_) (fun k x => ?_) hinj
  · show V (S.time (γ t), F k (θ + 1)) = V (S.time (γ t), F k θ)
    rw [← hVper (S.time (γ t)) (F k θ) _ (hFp k θ), add_sub_cancel]
  by_cases hcase : ∃ w, R.wins.Mem R.wins.half w k x ∧ |R.wins.coord w x| < 4 * μ
  · -- in the chart
    obtain ⟨w, hw, hwx⟩ := hcase
    obtain ⟨hdΘ, hpos⟩ := hΘd w _ (abs_le.1 hwx.le)
    have hev : ∀ᶠ y in 𝓝 x, d.coords t (SolidTorus.cover (F k y)) 1 =
        R.windowCoord t a w (R.wins.coord w y) := by
      filter_upwards [(R.wins.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const
        hw.2] with y hy
      rw [hFc, show R.raisedBoundary ζ μ t a k (y, u) = m k y from rfl, hmem ⟨hw.1, hy⟩,
        coords_chart hqt]
      simp [hΘdef, raisedPoint, point]
    refine linearIndependent_of_coord_moves hqt ((hF k).differentiable (by simp) x)
      (hVξ _ _) ?_ ?_
    · rw [hFc, show R.raisedBoundary ζ μ t a k (x, u) = m k x from rfl, hmem hw]
      exact map_chart_mem hqt _
    · have hev' : (fun y => d.coords t (SolidTorus.cover (F k y)) 1) =ᶠ[𝓝 x]
          fun y => R.windowCoord t a w (R.wins.coord w y) := hev
      rw [hev'.deriv_eq]
      obtain ⟨j, hj⟩ := R.wins.coord_eventually_eq hw.2.le
      have hd1 : HasDerivAt (fun y => R.wins.coord w y) (R.wins.speed w)⁻¹ x := by
        refine HasDerivAt.congr_of_eventuallyEq ?_ hj
        simpa using ((((hasDerivAt_id' x).sub_const (R.wins.pos w)).sub_const (j : ℝ)).div_const
          (R.wins.speed w))
      have hd2 : HasDerivAt (R.windowCoord t a w)
          (deriv (R.windowCoord t a w) (R.wins.coord w x)) (R.wins.coord w x) :=
        (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
      rw [show deriv (fun y => R.windowCoord t a w (R.wins.coord w y)) x =
        deriv (R.windowCoord t a w) (R.wins.coord w x) * (R.wins.speed w)⁻¹ from
        (hd2.comp x hd1).deriv]
      exact mul_ne_zero hpos.ne' (inv_ne_zero (R.wins.speed_pos w).ne')
  · -- away from the moved points
    push Not at hcase
    have hev : ∀ᶠ y in 𝓝 x, SolidTorus.cover (F k y) = SolidTorus.cover (a k y) := by
      have hout : ∀ᶠ y in 𝓝 x, ∀ w, R.wins.idx w = k → 7 / 2 * μ < |R.wins.coord w y| := by
        refine eventually_all.2 fun w => ?_
        by_cases hw : R.wins.idx w = k
        · have hge : 4 * μ ≤ |R.wins.coord w x| := by
            by_contra hlt
            rw [not_le] at hlt
            exact (hcase w ⟨hw, by linarith⟩).not_gt hlt
          exact (continuousAt_const.eventually_lt (R.wins.continuous_abs_coord w).continuousAt
            (by linarith)).mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h => absurd h hw
      filter_upwards [hout] with y hy
      rw [hFc]
      refine hfix k y fun w hw => ?_
      have h := hclose (w := w) hw.2.le
      rw [abs_sub_comm] at h
      linarith [hy w hw.1, abs_sub_abs_le_abs_sub (R.wins.coord w y) (Θ w y)]
    have hz : F k x - a k x ∈ SolidTorus.deck :=
      (SolidTorus.isLatticeCover_cover.2.2.2 _ _).1 hev.self_of_nhds
    set z := F k x - a k x
    have hFa : F k =ᶠ[𝓝 x] fun y => a k y + z := by
      have hc : ContinuousAt (fun y => |(F k y).1 - (a k y + z).1|) x :=
        ((hF k).continuous.fst.sub ((hn.contDiff k).continuous.add
        continuous_const).fst).abs.continuousAt
      filter_upwards [hev, hc.eventually_lt continuousAt_const
        (show |(F k x).1 - (a k x + z).1| < 2 * Real.pi by simp [z, Real.pi_pos])] with y hy hy'
      refine eq_of_cover_eq (hy.trans ?_) hy'
      exact ((SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (by simpa using hz)).symm
    rw [hFa.deriv_eq, deriv_add_const, hFa.self_of_nhds, hVper _ _ _ hz]
    exact hLI k x

end Reference

end HyperbolicData

end SkeinsOnBranes

end
