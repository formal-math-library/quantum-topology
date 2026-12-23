/-
The vector field to which a lift of the sewing parameter sums at a small parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.BandMotion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Lift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesFunctions
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Speeds from lifts

A lift whose higher orders are functions times one field sums at a small parameter `t` to a field
off two discs: its speeds have the sums of the series as expansions at the other points, and at
the branches they are the two readings of one series in `w` and `t / w` on the band.

## Main results

* `FarTopology.ConformalBlocks.exists_speeds_of_lift`: the field and the function on the band.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_coordinate_radius`: radii on
  which the coordinates of a smooth path are coordinate families.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The values of a function with coefficients bounded on a circle and poles of bounded order. -/
theorem norm_le_of_hasSum {c : ℤ → ℂ} {F w : ℂ} {A a : ℝ} {N : ℕ} (ha : 0 < a)
    (h0 : ∀ j < -(N : ℤ), c j = 0) (hc : ∀ j, ‖c j‖ ≤ A * a ^ (-j))
    (h : HasSum (fun j : ℤ => c j * w ^ j) F) {l u : ℝ} (hl : 0 < l) (hlw : l ≤ ‖w‖ / a)
    (hwu : ‖w‖ / a ≤ u) (hu : u < 1) : ‖F‖ ≤ A / (1 - u) * l⁻¹ ^ N := by
  have hw : w ≠ 0 := fun e => by simp [e] at hlw; linarith
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hc 0)
  have hu0 : 0 ≤ u := (le_trans hl.le hlw).trans hwu
  have hinj : Function.Injective fun m : ℕ => -(N : ℤ) + m := fun a b hab => by simpa using hab
  have h' := (hinj.hasSum_iff fun j hj => by
    rw [h0 j (lt_of_not_ge fun hle => hj ⟨(j + N).toNat, by simp only; omega⟩), zero_mul]).2 h
  have hg := ((hasSum_geometric_of_lt_one hu0 hu).mul_left (A * l⁻¹ ^ N))
  refine (h'.tsum_eq ▸ tsum_of_norm_bounded hg fun m => ?_).trans_eq (by ring)
  rw [Function.comp_apply, norm_mul, norm_zpow]
  refine (mul_le_mul_of_nonneg_right (hc _) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc, zpow_neg, inv_mul_eq_div, ← div_zpow,
    zpow_add₀ (by positivity), zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ hl hlw) N)
    (pow_le_pow_left₀ (by positivity) hwu m) (by positivity) (by positivity)) hA

/-- A series in a parameter of functions on a disc, with poles growing linearly in the order, is
holomorphic where it converges geometrically. -/
theorem differentiableAt_tsum_of_poles {cs : ℕ → LaurentSeries ℂ} {Fs : ℕ → ℂ → ℂ} {A S a : ℝ}
    {n d : ℕ} (ha : 0 < a) (hS : 0 ≤ S)
    (h0 : ∀ k, ∀ j < -((n + d * k : ℕ) : ℤ), (cs k).coeff j = 0)
    (hb : ∀ k j, ‖(cs k).coeff j‖ ≤ A * S ^ k * a ^ (-j))
    (hd : ∀ k, ∀ w ∈ ball (0 : ℂ) a, w ≠ 0 → DifferentiableAt ℂ (Fs k) w)
    (hsum : ∀ k, ∀ w ∈ ball (0 : ℂ) a, w ≠ 0 →
      HasSum (fun j : ℤ => (cs k).coeff j * w ^ j) (Fs k w))
    {z w : ℂ} (hw : w ∈ ball (0 : ℂ) a) (hw0 : w ≠ 0) (hz : ‖z‖ * S * (a / ‖w‖) ^ d < 1) :
    DifferentiableAt ℂ (fun v => ∑' k, z ^ k * Fs k v) w := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hq : ‖w‖ / a < 1 := (div_lt_one ha).2 (mem_ball_zero_iff.1 hw)
  obtain ⟨u, hwu, hu⟩ := exists_between hq
  have hcont : ContinuousAt (fun l : ℝ => ‖z‖ * S * l⁻¹ ^ d) (‖w‖ / a) :=
    (continuousAt_id.inv₀ (div_pos hwn ha).ne').pow d |>.const_mul _
  obtain ⟨l, ⟨hlz, hl0⟩, hlw⟩ :=
    ((((hcont.eventually_lt_const (u := 1)
      (show ‖z‖ * S * (‖w‖ / a)⁻¹ ^ d < 1 by rwa [inv_div])).and
      (lt_mem_nhds (div_pos hwn ha))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio (‖w‖ / a)))).exists
  set U : Set ℂ := {v | l < ‖v‖ / a} ∩ {v | ‖v‖ / a < u}
  have hU : IsOpen U := (isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))
  have hmem : ∀ v ∈ U, v ∈ ball (0 : ℂ) a ∧ v ≠ 0 := fun v hv => by
    refine ⟨mem_ball_zero_iff.2 ((div_lt_one ha).1 (hv.2.trans hu)), fun e => ?_⟩
    have h := hv.1
    simp [e] at h
    linarith
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (u := fun k => A / (1 - u) * l⁻¹ ^ n * (‖z‖ * S * l⁻¹ ^ d) ^ k)
    ((summable_geometric_of_lt_one (by positivity) hlz).mul_left _)
    (fun k v hv => ((hd k v (hmem v hv).1 (hmem v hv).2).const_mul _).differentiableWithinAt)
    hU fun k v hv => ?_).differentiableAt (hU.mem_nhds ⟨hlw, hwu⟩)
  have h := norm_le_of_hasSum ha (h0 k) (hb k) (hsum k v (hmem v hv).1 (hmem v hv).2) hl0 hv.1.le
    hv.2.le hu
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [pow_add, pow_mul, mul_pow, mul_pow]
  ring

variable {S : MarkedSurface} {m : ℕ}

namespace PointedCurve

/-- The differential of a holomorphic function in a coordinate at the points. -/
theorem coordinateDifferential_eq_deriv_mul (c : PointedCurve S m) (i : PointIndex S m)
    {y : S.surface.carrier} (hy : y ∈ c.coordDomain i) {f : S.surface.carrier → ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) f y)
    (v : TangentSpace (𝓡 2) y) :
    coordinateDifferential f y v =
      deriv (fun u => f (c.coordInv i u)) (c.coord i y) *
        coordinateDifferential (c.coord i) y v := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let φ := c.insertion.coord i
  have hd : DifferentiableAt ℂ (fun u => f (c.coordInv i u)) (c.coord i y) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ))
      (M' := c.complexStructure.Curve) _ ?_
      (((contMDiffOn_symm_of_mem_maximalAtlas (c.insertion.2 i).1).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt (by simp)))
    exact (congrArg (fun x => MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) f x)
      (c.coordInv_coord hy)).mpr hf
  have hev : f =ᶠ[𝓝 y] (fun u => f (c.coordInv i u)) ∘ c.coord i := by
    filter_upwards [(c.insertion.coord i).open_source.mem_nhds hy] with y' hy'
    exact (congrArg f (c.coordInv_coord hy')).symm
  rw [coordinateDifferential, hev.mfderiv_eq]
  exact DFunLike.congr_fun ((hd.hasDerivAt.complexToReal_fderiv.hasMFDerivAt).comp y
    (((c.contMDiffOn_coord i).contMDiffAt ((c.insertion.coord i).open_source.mem_nhds hy)
      ).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

/-- The coordinates of a smooth path are coordinate families on discs of a radius uniform in the
time. -/
theorem IsSmoothPath.exists_coordinate_radius {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (s₀ : ℝ) : ∃ d > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ i, ∀ w ∈ ball (0 : ℂ) d,
      IsCoordinateFamilyAt c (fun u => (c u).coord i) s ((c s).coordInv i w) := by
  have key : ∀ i, ∀ᶠ a : ℝ × ℂ in 𝓝 (s₀, 0),
      IsCoordinateFamilyAt c (fun u => (c u).coord i) a.1 ((c a.1).coordInv i a.2) := fun i => by
    obtain ⟨U, hU, hdom, hsm⟩ := hc.2 s₀ i
    obtain ⟨U', hUU, hU', hmem⟩ := mem_nhds_iff.1 hU
    have hev := hc.eventually_coordInv s₀ i
    have ht : ContinuousAt (fun a : ℝ × ℂ => (a.1, (c a.1).coordInv i a.2)) (s₀, 0) :=
      continuousAt_fst.prodMk hev.self_of_nhds.2.continuousAt
    filter_upwards [hev, ht.preimage_mem_nhds (hU'.mem_nhds (by
      show (s₀, (c s₀).coordInv i 0) ∈ U'
      rwa [coordInv_zero]))] with a ha haU
    have hsrc := ((c a.1).insertion.coord i).map_target ha.1
    refine ⟨U', hU'.mem_nhds haU, hsm.mono hUU, fun τ y hy => ?_,
      bijective_coordinateDifferential_of_preservesAt ((c a.1).preservesAt_coord hsrc)⟩
    let := (c τ).complexStructure.chartedSpace
    have : RiemannSurface S.surface.carrier := (c τ).complexStructure.isRiemannSurface
    exact ((contMDiffOn_of_mem_maximalAtlas ((c τ).insertion.2 i).1).mdifferentiableOn (by simp) _
      (hdom _ (hUU hy))).mdifferentiableAt (((c τ).insertion.coord i).open_source.mem_nhds
        (hdom _ (hUU hy)))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨d, hd, ?_⟩
  filter_upwards [ball_mem_nhds s₀ hd] with s hs i w hw
  exact hball (y := (s, w)) (by
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.1 hs) (mem_ball.1 hw)) i

end PointedCurve

/-- A term of a series in `t / w` and `w` whose constant term alone has the summand `r`, written
with the powers of `t` in front. -/
private theorem sub_mul_div_pow_mul_pow (r t x : ℂ) {w : ℂ} (hw : w ≠ 0) (i k : ℕ) :
    ((if i = 0 ∧ k = 0 then r else 0) - x) * (t / w) ^ i * w ^ k =
      (if k = 0 then if i = 0 then r else 0 else 0) - t ^ i * (x * (w ^ k / w ^ i * w)) / w := by
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne k 0 with rfl | hk
  all_goals simp [*, div_pow]
  all_goals field_simp

/-- **A lift sums at small parameters to the speeds of a motion of the plumbed curves.**  The
coordinates at the branches are asked to be coordinate families on the discs of the radius. -/
theorem exists_speeds_of_lift (n : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) :
    ∃ R', R ≤ R' ∧ ∀ {S : MarkedSurface} {m : ℕ} {p q : S.points} (c : ℝ → PointedCurve S m)
      (s : ℝ) {ρ : ℝ} {r : ℂ} {ℓ : ℕ → PointIndex S m → LaurentSeries ℂ}
      {V₀ Vv : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
      {v : PointIndex S m → LaurentSeries ℂ}
      {f : ℕ → markedFunctions (c s).insertion},
      IsDiscRadius (c s).insertion ρ → R⁻¹ ≤ ρ → ρ ≤ R →
      IsSewingLift p q r ℓ n M R →
      PointedCurve.IsMotion c s V₀ (ℓ 0) → PointedCurve.IsMotion (fun _ => c s) 0 Vv v →
      (∀ k, 1 ≤ k → ℓ k = expansionHom (c s).insertion (f k) * v ∧
        ∀ y ∈ discExterior (c s).insertion ρ, ‖(f k).1 y‖ ≤ M * R ^ k) →
      ∀ δ t : ℝ, 0 < t → 0 < δ → δ ≤ ρ → t * R' < δ ^ 2 →
        (∀ b, ∀ w ∈ ball (0 : ℂ) δ, PointedCurve.IsCoordinateFamilyAt c
          (fun u => (c u).coord (Sum.inl (cond b q p))) s
          ((c s).coordInv (Sum.inl (cond b q p)) w)) →
        ∃ (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y) (φ : ℂ → ℂ),
          (∀ x ∉ Set.range (c s).point ∪
              ((c s).coordPreimage (Sum.inl p) (closedBall 0 (δ / 2)) ∪
                (c s).coordPreimage (Sum.inl q) (closedBall 0 (δ / 2))),
            ∃ z, PointedCurve.IsCoordinateFamilyAt c z s x ∧
              ∃ W ∈ 𝓝 x, (c s).complexStructure.IsHolomorphicOn
                (PointedCurve.flowSpeed z s V) W) ∧
          (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → (liftSum ℓ n (t : ℂ) i).IsExpansionAtZero
            fun z => PointedCurve.flowSpeed (fun u => (c u).coord i) s V ((c s).coordInv i z)) ∧
          DifferentiableOn ℂ φ {w | t / δ < ‖w‖ ∧ ‖w‖ < δ} ∧
          (∀ w ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
            φ w = PointedCurve.flowSpeed (fun u => (c u).coord (Sum.inl p)) s V
              ((c s).coordInv (Sum.inl p) w)) ∧
          ∀ w ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
            φ ((t : ℂ) / w) = r * (t : ℂ) / w - (t : ℂ) / w ^ 2 *
              PointedCurve.flowSpeed (fun u => (c u).coord (Sum.inl q)) s V
                ((c s).coordInv (Sum.inl q) w) := by
  refine ⟨4 * R ^ 3, by nlinarith [le_self_pow₀ hR (show 3 ≠ 0 by norm_num)], ?_⟩
  intro S m p q c s ρ r ℓ V₀ Vv v f hρ _ hρR hlift hV₀ hVv hf δ t ht hδ hδρ htR hfam
  classical
  let C := (c s).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  let P : InsertionData S.surface.carrier (PointIndex S m) := (c s).insertion
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hδR : δ ≤ R := hδρ.trans hρR
  have htn : ‖(t : ℂ)‖ = t := by simp [ht.le]
  have hsmall : 4 * (t * R) < 1 ∧ 3 * (t * R ^ 2) < δ ∧ 2 * t < δ ^ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · have : 4 * (t * R) * R ^ 2 < 1 * R ^ 2 := by
        nlinarith [pow_le_pow_left₀ hδ.le hδR 2]
      exact lt_of_mul_lt_mul_right this (by positivity)
    · have : 3 * (t * R ^ 2) * R < δ * R := by
        nlinarith [mul_le_mul_of_nonneg_left hδR hδ.le, mul_nonneg ht.le (pow_nonneg hR0 3)]
      exact lt_of_mul_lt_mul_right this hR0
    · nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hR) ht.le]
  have htR1 : ‖(t : ℂ)‖ * R < 1 := by rw [htn]; linarith [hsmall.1, mul_nonneg ht.le hR0]
  -- the field
  let f' : ℕ → markedFunctions P := fun k => if k = 0 then 0 else f k
  let cs : ℕ → PointIndex S m → LaurentSeries ℂ := fun k => if k = 0 then 0 else ℓ k
  have hcs : ∀ k, cs k = expansionHom P (f' k) * v := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cs, f']
    · rw [show cs k = ℓ k from if_neg hk.ne', show f' k = f k from if_neg hk.ne']
      exact (hf k hk).1
  have hfb : ∀ k, ∀ y ∈ discExterior P ρ, ‖(f' k).1 y‖ ≤ M * R ^ k := fun k y hy => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [f'] using hM
    · rw [show f' k = f k from if_neg hk.ne']
      exact (hf k hk).2 y hy
  set Φ := seriesFunction P f' (t : ℂ) with hΦ
  choose X hX using fun y : S.surface.carrier =>
    (bijective_coordinateDifferential_of_preservesAt (C.preservesAt_chart _ (chart_mem_atlas ℂ y) y
      (mem_chart_source ℂ y))).2 (Φ y * coordinateDifferential (chartAt ℂ y) y (Vv y))
  have hspeed : ∀ (z : ℝ → S.surface.carrier → ℂ) (y : S.surface.carrier),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (z s) y →
      PointedCurve.flowSpeed z s (fun y => V₀ y + X y) y =
        PointedCurve.flowSpeed z s V₀ y + Φ y * coordinateDifferential (z s) y (Vv y) := by
    intro z y hz
    obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt
      (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source ℂ y)
      (((C.contMDiffOn_chart _ (chart_mem_atlas ℂ y)).contMDiffAt
        ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))).mdifferentiableAt (by simp)) hz
    show deriv (fun τ => z τ y) s + coordinateDifferential (z s) y (V₀ y + X y) =
      deriv (fun τ => z τ y) s + coordinateDifferential (z s) y (V₀ y) + _
    rw [map_add, ha (X y), ha (Vv y)]
    erw [hX y]
    ring_nf
    rfl
  -- the field read in the coordinates
  have hcoord : ∀ i, C.IsHolomorphicOn ((c s).coord i) ((c s).coordDomain i) := fun i y hy =>
    ((contMDiffOn_of_mem_maximalAtlas (P.2 i).1).mdifferentiableOn (by simp) _
      hy).mdifferentiableAt ((P.coord i).open_source.mem_nhds hy)
  let E : PointIndex S m → ℂ → ℂ := fun i w =>
    coordinateDifferential ((c s).coord i) ((c s).coordInv i w) (Vv ((c s).coordInv i w))
  have hEd : ∀ i, ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), w ≠ 0 → DifferentiableAt ℂ (E i) w := by
    intro i w hw hw0
    have hwt := hρ.subset_target i hw
    exact mdifferentiableAt_iff_differentiableAt.1
      (((PointedCurve.eventually_mdifferentiableAt_coordinateDifferential
        (hVv.1 _ (coord_symm_notMem_range hρ hw hw0)) (P.coord i).open_source
        ((c s).contMDiffOn_coord i) (hcoord i) ((P.coord i).map_target hwt)).self_of_nhds).comp
        (I' := 𝓘(ℂ)) w (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).contMDiffAt
          ((P.coord i).open_target.mem_nhds hwt)).mdifferentiableAt (by simp)))
  have hEx : ∀ i, (v i).IsExpansionAtZero (E i) := fun i =>
    (hVv.2 i).of_eventuallyEq (Eventually.of_forall fun w => by
      exact PointedCurve.flowSpeed_fun_const _ _ _ _)
  let F : ℕ → PointIndex S m → ℂ → ℂ := fun k i w => (f' k).1 ((c s).coordInv i w) * E i w
  have hFd : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), w ≠ 0 → DifferentiableAt ℂ (F k i) w :=
    fun k i w hw hw0 =>
      (differentiableAt_comp_coord_symm hρ (f' k).2.1 i hw hw0).mul (hEd i w hw hw0)
  have hFx : ∀ k i, (cs k i).IsExpansionAtZero (F k i) := fun k i => by
    rw [hcs]
    exact (isExpansionAtZero_expansionHom P (f' k) i).mul_series (hEx i)
  let a : ℝ := 3 * ρ / 2
  have ha : 0 < a := by have := hρ.pos; positivity
  have ha2 : ball (0 : ℂ) a ⊆ closedBall 0 (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by simp only [a]; linarith [hρ.pos]))
  have hFs : ∀ k i, ∀ w ∈ ball (0 : ℂ) a, w ≠ 0 →
      HasSum (fun j : ℤ => (cs k i).coeff j * w ^ j) (F k i w) := fun k i w hw hw0 =>
    hasSum_expansion_of_differentiableAt (hFx k i) (fun z hz => hFd k i z (ha2 hz)) hw hw0
  have hFb : ∀ i, ∃ A, 0 ≤ A ∧ ∀ k j, ‖(cs k i).coeff j‖ ≤ A * R ^ k * a ^ (-j) := by
    intro i
    have hsub : ∀ z ∈ sphere (0 : ℂ) a, z ∈ closedBall (0 : ℂ) (2 * ρ) ∧ z ≠ 0 := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨mem_closedBall_zero_iff.2 (by rw [hz]; simp only [a]; linarith [hρ.pos]),
        fun e => by rw [e, norm_zero] at hz; linarith⟩
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) a).exists_bound_of_continuousOn
      fun z hz => (hEd i z (hsub z hz).1 (hsub z hz).2).continuousAt.continuousWithinAt
    refine ⟨M * max B 0, by positivity, fun k j => ?_⟩
    refine ((hFx k i).norm_coeff_le ha (fun z hz hz0 => hFd k i z
      (closedBall_subset_closedBall (by simp only [a]; linarith [hρ.pos]) hz) hz0)
      (B := M * R ^ k * max B 0) (fun z hz => ?_) j).trans_eq (by ring)
    rw [norm_mul]
    exact mul_le_mul (hfb k _ (coord_symm_mem_discExterior hρ (hsub z hz).1
      (by rw [mem_sphere_zero_iff_norm.1 hz]; simp only [a]; linarith [hρ.pos])))
      ((hB z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hprod : ∀ i w, ∑' k, (t : ℂ) ^ k * F k i w = Φ ((c s).coordInv i w) * E i w :=
    fun i w => by
    rw [hΦ, seriesFunction, ← tsum_mul_right]
    exact tsum_congr fun k => (mul_assoc _ _ _).symm
  have hread : ∀ i, ∀ w ∈ closedBall (0 : ℂ) (2 * ρ),
      PointedCurve.flowSpeed (fun u => (c u).coord i) s (fun y => V₀ y + X y)
          ((c s).coordInv i w) =
        PointedCurve.flowSpeed (fun u => (c u).coord i) s V₀ ((c s).coordInv i w) +
          Φ ((c s).coordInv i w) * E i w := fun i w hw =>
    hspeed _ _ (hcoord i _ ((P.coord i).map_target (hρ.subset_target i hw)))
  have hcs0 : ∀ i, (i = Sum.inl p ∨ i = Sum.inl q) →
      ∀ k, ∀ j < -((0 + 1 * k : ℕ) : ℤ), (cs k i).coeff j = 0 := by
    intro i hi k j hj
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cs]
    · simp only [cs, if_neg hk.ne']
      rcases hi with rfl | rfl
      exacts [hlift.left_below k j (by omega), hlift.right_below k j (by omega)]
  have hcsn : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      ∀ k, ∀ j < -((n + 0 * k : ℕ) : ℤ), (cs k i).coeff j = 0 := by
    intro i hp hq k j hj
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [cs]
    · simp only [cs, if_neg hk.ne']
      exact hlift.poles k i hp hq j (by omega)
  -- the sums on the discs off the two small ones
  have hG : ∀ i, ∀ w ∈ ball (0 : ℂ) a, w ≠ 0 →
      ((i = Sum.inl p ∨ i = Sum.inl q) → δ / 2 < ‖w‖) →
      DifferentiableAt ℂ (fun u => Φ ((c s).coordInv i u) * E i u) w := by
    intro i w hw hw0 hbr
    obtain ⟨A, -, hA⟩ := hFb i
    simp only [← hprod]
    by_cases hi : i = Sum.inl p ∨ i = Sum.inl q
    · refine differentiableAt_tsum_of_poles (cs := fun k => cs k i) ha hR0 (hcs0 i hi) hA
        (fun k z hz => hFd k i z (ha2 hz)) (fun k => hFs k i) hw hw0 ?_
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [pow_one, htn, ← mul_div_assoc, div_lt_one hwn]
      have : t * R * a ≤ t * R * (3 * R / 2) :=
        mul_le_mul_of_nonneg_left (by simp only [a]; linarith) (by positivity)
      nlinarith [hbr hi, hsmall.2.1]
    · rw [not_or] at hi
      exact differentiableAt_tsum_of_poles (cs := fun k => cs k i) ha hR0 (hcsn i hi.1 hi.2) hA
        (fun k z hz => hFd k i z (ha2 hz)) (fun k => hFs k i) hw hw0 (by simpa using htR1)
  -- the two branches
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  let G₀ : Bool → ℂ → ℂ := fun b w =>
    PointedCurve.flowSpeed (fun u => (c u).coord (br b)) s V₀ ((c s).coordInv (br b) w)
  let G : ℕ → Bool → ℂ → ℂ := fun k b => if k = 0 then G₀ b else F k (br b)
  have hδ2 : closedBall (0 : ℂ) δ ⊆ closedBall 0 (2 * ρ) :=
    closedBall_subset_closedBall (by linarith [hρ.pos])
  have hGd : ∀ k b, ∀ w ∈ ball (0 : ℂ) δ, w ≠ 0 → DifferentiableAt ℂ (G k b) w := by
    intro k b w hw hw0
    have hw2 := hδ2 (ball_subset_closedBall hw)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [G, if_pos rfl]
      have hwt := hρ.subset_target (br b) hw2
      obtain ⟨z, hz, W, hW, hhol⟩ := hV₀.1 _ (coord_symm_notMem_range hρ hw2 hw0)
      obtain ⟨U, hU, hsm, hUh, -⟩ := hfam b w hw
      exact mdifferentiableAt_iff_differentiableAt.1
        ((PointedCurve.eventually_mdifferentiableAt_flowSpeed hz hW hhol hU hsm hUh
          ).self_of_nhds.comp (I' := 𝓘(ℂ)) w
          (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 (br b)).1).contMDiffAt
            ((P.coord (br b)).open_target.mem_nhds hwt)).mdifferentiableAt (by simp)))
    · simp only [G, if_neg hk.ne']
      exact hFd k _ w hw2 hw0
  have hGx : ∀ k b, (ℓ k (br b)).IsExpansionAtZero (G k b) := by
    intro k b
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [G, if_pos rfl]
      exact hV₀.2 (br b)
    · simpa [G, cs, hk.ne'] using hFx k (br b)
  have hGs : ∀ k b, ∀ w ∈ ball (0 : ℂ) δ, w ≠ 0 →
      HasSum (fun j : ℤ => (ℓ k (br b)).coeff j * w ^ j) (G k b w) := fun k b w hw hw0 =>
    hasSum_expansion_of_differentiableAt (hGx k b) (hGd k b) hw hw0
  let c₂ : ℕ → ℕ → ℂ := fun i k => (ℓ k (Sum.inl p)).coeff ((i : ℤ) - k + 1)
  have hc₂ : ∀ a₀, 0 < a₀ → a₀ < δ → DifferentiableOn ℂ (annulusSeries c₂ (t : ℂ))
        {w | w ≠ 0 ∧ a₀⁻¹ * ‖w‖ < 1 ∧ a₀⁻¹ * ‖(t : ℂ) / w‖ < 1} ∧
      ∀ w : ℂ, w ≠ 0 → a₀⁻¹ * ‖w‖ < 1 → a₀⁻¹ * ‖(t : ℂ) / w‖ < 1 →
        HasSum (fun x : ℕ × ℕ => c₂ x.1 x.2 * w ^ x.1 * ((t : ℂ) / w) ^ x.2)
          (annulusSeries c₂ (t : ℂ) w) := by
    intro a₀ ha₀ ha₀δ
    have hb : ∀ b, ∃ A, 0 ≤ A ∧ ∀ k, ∀ j : ℕ,
        ‖(ℓ k (br b)).coeff (j : ℤ)‖ ≤ A * R ^ k * a₀⁻¹ ^ j := by
      intro b
      obtain ⟨A, hA0, hA⟩ := hFb (br b)
      have hsub : closedBall (0 : ℂ) a₀ ⊆ ball 0 δ := closedBall_subset_ball ha₀δ
      obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) a₀).exists_bound_of_continuousOn
        fun z hz => (hGd 0 b z (hsub (sphere_subset_closedBall hz))
          (fun e => by rw [mem_sphere_zero_iff_norm, e, norm_zero] at hz; linarith)
          ).continuousAt.continuousWithinAt
      refine ⟨max A B, le_max_of_le_left hA0, fun k j => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h := (hGx 0 b).norm_coeff_le ha₀ (fun z hz => hGd 0 b z (hsub hz)) hB (j : ℤ)
        rw [zpow_neg, zpow_natCast, ← inv_pow] at h
        rw [pow_zero, mul_one]
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have h := hA k (j : ℤ)
        rw [show cs k = ℓ k from if_neg hk.ne', zpow_neg, zpow_natCast, ← inv_pow] at h
        refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (pow_le_pow_left₀ (inv_nonneg.2 ha.le) (inv_anti₀ ha₀ ?_) j) (by positivity)
          (mul_nonneg (le_max_of_le_left hA0) (by positivity)))
        simp only [a]
        linarith [hρ.pos]
    obtain ⟨A, hA0, hA⟩ := hb false
    obtain ⟨A', hA0', hA'⟩ := hb true
    refine differentiableOn_annulusSeries (B := A * a₀⁻¹ + A' * a₀⁻¹ + ‖r‖) (ρ := a₀⁻¹) (S := R)
      (fun i k hki => ?_) (fun i k hik => ?_) (by positivity) hR0 (z := (t : ℂ))
      (by rwa [mul_comm])
    · simp only [c₂, show (i : ℤ) - k + 1 = ((i - k + 1 : ℕ) : ℤ) by omega]
      refine (hA k _).trans (le_trans (le_of_eq (by rw [pow_succ]; ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (a := a₀⁻¹ ^ (i - k))
          (le_add_of_nonneg_right (norm_nonneg r) |>.trans' (le_add_of_nonneg_right
            (mul_nonneg hA0' (inv_nonneg.2 ha₀.le)))) (by positivity)) (by positivity)))
    · have hm : c₂ i k = (if i = 0 ∧ k = 0 then r else 0) -
          (ℓ i (br true)).coeff (((k - i + 1 : ℕ) : ℤ)) := by
        rw [← hlift.branches i k, show ((k - i + 1 : ℕ) : ℤ) = (k : ℤ) - i + 1 by omega]
        simp [c₂, br]
      rw [hm]
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(if i = 0 ∧ k = 0 then r else 0)‖ ≤ ‖r‖ * a₀⁻¹ ^ (k - i) * R ^ i := by
        split_ifs with h
        · simp [h.1, h.2]
        · simp; positivity
      refine (add_le_add h1 (hA' i _)).trans ?_
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg hA0 (inv_nonneg.2 ha₀.le))
        (mul_nonneg (pow_nonneg (inv_nonneg.2 ha₀.le) (k - i)) (pow_nonneg hR0 i))]
  have hband : ∀ {u : ℂ}, u ≠ 0 → ‖u‖ < δ → ‖(t : ℂ) / u‖ < δ →
      DifferentiableAt ℂ (annulusSeries c₂ (t : ℂ)) u ∧
        HasSum (fun x : ℕ × ℕ => c₂ x.1 x.2 * u ^ x.1 * ((t : ℂ) / u) ^ x.2)
          (annulusSeries c₂ (t : ℂ) u) := by
    intro u hu h1 h2
    obtain ⟨a₀, hlo, hhi⟩ := exists_between (max_lt h1 h2)
    rw [max_lt_iff] at hlo
    have ha₀ : 0 < a₀ := (norm_nonneg u).trans_lt hlo.1
    obtain ⟨hd, hs⟩ := hc₂ a₀ ha₀ hhi
    have hlt : ∀ {x : ℝ}, x < a₀ → a₀⁻¹ * x < 1 := fun h => by
      rwa [inv_mul_lt_iff₀ ha₀, mul_one]
    refine ⟨hd.differentiableAt ?_, hs u hu (hlt hlo.1) (hlt hlo.2)⟩
    refine mem_of_superset (x := {v : ℂ | v ≠ 0 ∧ ‖v‖ < a₀ ∧ ‖(t : ℂ) / v‖ < a₀})
      (IsOpen.mem_nhds ?_ ⟨hu, hlo.1, hlo.2⟩) fun v hv => ⟨hv.1, hlt hv.2.1, hlt hv.2.2⟩
    have hopen : {v : ℂ | v ≠ 0 ∧ ‖v‖ < a₀ ∧ ‖(t : ℂ) / v‖ < a₀} =
        {v : ℂ | v ≠ 0} ∩ ({v | ‖v‖ < a₀} ∩ {v | t < a₀ * ‖v‖}) := by
      ext v
      simp only [mem_ofPred_eq, mem_inter_iff, norm_div, htn]
      exact and_congr_right fun hv => and_congr_right fun _ => by
        rw [div_lt_iff₀ (norm_pos_iff.2 hv)]
    rw [hopen]
    exact isOpen_ne.inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop)))
  have hsum : ∀ b, ∀ w ∈ ball (0 : ℂ) δ, ∀ {X' : ℂ},
      HasSum (fun k => (t : ℂ) ^ k * G k b w) X' →
      X' = PointedCurve.flowSpeed (fun u => (c u).coord (br b)) s (fun y => V₀ y + X y)
        ((c s).coordInv (br b) w) := by
    intro b w hw X' hX'
    rw [hread _ w (hδ2 (ball_subset_closedBall hw)), ← hprod]
    have h := (hX'.sub (hasSum_ite_eq 0 (G₀ b w))).congr_fun
      (g := fun k => (t : ℂ) ^ k * F k (br b) w) fun k => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [F, G, f']
        · simp [G, hk.ne']
    rw [h.tsum_eq]
    simp only [G₀]
    ring
  have hcollar : ∀ w ∈ ball (0 : ℂ) δ \ closedBall 0 (δ / 2),
      w ≠ 0 ∧ ‖w‖ < δ ∧ ‖(t : ℂ) / w‖ < δ := by
    intro w hw
    have h1 : δ / 2 < ‖w‖ := not_le.1 fun h => hw.2 (mem_closedBall_zero_iff.2 h)
    have h0 : 0 < ‖w‖ := lt_trans (by linarith) h1
    refine ⟨norm_pos_iff.1 h0, mem_ball_zero_iff.1 hw.1, ?_⟩
    rw [norm_div, htn, div_lt_iff₀ h0]
    nlinarith [hsmall.2.2]
  refine ⟨fun y => V₀ y + X y, fun u => u * annulusSeries c₂ (t : ℂ) u, ?_, ?_, ?_, ?_, ?_⟩
  · -- off the points and the two small discs
    intro x hx
    obtain ⟨z, hz, W, hW, hhol⟩ := hV₀.1 x fun h => hx (Or.inl h)
    obtain ⟨U, hU, hzs, hzh, hzb⟩ := id hz
    obtain ⟨U', hUU, hU', hxU⟩ := _root_.mem_nhds_iff.1 hU
    obtain ⟨W', hWW, hW', hxW⟩ := _root_.mem_nhds_iff.1 hW
    set K : Set S.surface.carrier := range (c s).point ∪
      ((P.coord (Sum.inl p)).symm '' closedBall 0 (δ / 2) ∪
        (P.coord (Sum.inl q)).symm '' closedBall 0 (δ / 2))
    have hclosed : ∀ i, ∀ r₁ ≤ 2 * ρ,
        IsClosed ((P.coord i).symm '' closedBall (0 : ℂ) r₁) := fun i r₁ h =>
      ((isCompact_closedBall _ _).image_of_continuousOn ((P.coord i).continuousOn_symm.mono
        ((closedBall_subset_closedBall h).trans (hρ.subset_target i)))).isClosed
    have hxK : x ∉ K := by
      rintro (h | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact hx (Or.inl h)
      · have hwt := hρ.subset_target (Sum.inl p) (closedBall_subset_closedBall
          (show δ / 2 ≤ 2 * ρ by linarith [hρ.pos]) hw)
        exact hx (Or.inr (Or.inl ⟨(P.coord _).map_target hwt,
          show (P.coord (Sum.inl p)) _ ∈ closedBall (0 : ℂ) (δ / 2) by
            rwa [(P.coord (Sum.inl p)).right_inv hwt]⟩))
      · have hwt := hρ.subset_target (Sum.inl q) (closedBall_subset_closedBall
          (show δ / 2 ≤ 2 * ρ by linarith [hρ.pos]) hw)
        exact hx (Or.inr (Or.inr ⟨(P.coord _).map_target hwt,
          show (P.coord (Sum.inl q)) _ ∈ closedBall (0 : ℂ) (δ / 2) by
            rwa [(P.coord (Sum.inl q)).right_inv hwt]⟩))
    let O : Set S.surface.carrier := {y | (s, y) ∈ U'}
    have hO : IsOpen O := hU'.preimage (Continuous.prodMk_right s)
    let N := (O ∩ W') ∩ Kᶜ
    have hN : IsOpen N := (hO.inter hW').inter (((finite_range _).isClosed.union
      ((hclosed _ _ (by linarith [hρ.pos])).union (hclosed _ _ (by linarith [hρ.pos])))
        ).isOpen_compl)
    refine ⟨z, hz, N, hN.mem_nhds ⟨⟨hxU, hxW⟩, hxK⟩, fun y hy => ?_⟩
    have hzO : C.IsHolomorphicOn (z s) O := fun y hy => hzh s y (hUU hy)
    have hzOs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (z s) O :=
      hzs.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun y hy => hUU hy
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve)
        (fun y' => Φ y' * coordinateDifferential (z s) y' (Vv y')) y := by
      have hyP : y ∉ range P.point := fun h => hy.2 (Or.inl h)
      by_cases hd : ∃ i, y ∈ (P.coord i).symm '' closedBall 0 ρ
      · obtain ⟨i, w, hw, rfl⟩ := hd
        have hw2 : w ∈ closedBall (0 : ℂ) (2 * ρ) :=
          closedBall_subset_closedBall (by linarith [hρ.pos]) hw
        have hwt := hρ.subset_target i hw2
        have hw0 : w ≠ 0 := fun e => hyP ⟨i, by rw [e, coord_symm_zero]⟩
        have hwa : w ∈ ball (0 : ℂ) a := mem_ball_zero_iff.2
          ((mem_closedBall_zero_iff.1 hw).trans_lt (by simp only [a]; linarith [hρ.pos]))
        have hbig : (i = Sum.inl p ∨ i = Sum.inl q) → δ / 2 < ‖w‖ := fun hi => by
          refine lt_of_not_ge fun hle => hy.2 (Or.inr ?_)
          rcases hi with rfl | rfl
          exacts [Or.inl ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩,
            Or.inr ⟨w, mem_closedBall_zero_iff.2 hle, rfl⟩]
        set T : Set ℂ := (P.coord i).target ∩ (P.coord i).symm ⁻¹' O
        have hT : IsOpen T := (P.coord i).symm.isOpen_inter_preimage hO
        have hd : DifferentiableOn ℂ (fun u => z s ((c s).coordInv i u)) T := fun u hu =>
          (mdifferentiableAt_iff_differentiableAt.1 ((hzO _ hu.2).comp (I' := 𝓘(ℂ)) u
            (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1).contMDiffAt
              ((P.coord i).open_target.mem_nhds hu.1)).mdifferentiableAt (by simp))
            )).differentiableWithinAt
        have hwT : w ∈ T := ⟨hwt, hy.1.1⟩
        refine mdifferentiableAt_of_comp hρ i hw2 ((((hd.deriv hT).differentiableAt
          (hT.mem_nhds hwT)).mul (hG i w hwa hw0 hbig)).congr_of_eventuallyEq ?_)
        filter_upwards [hT.mem_nhds hwT] with u hu
        show Φ _ * coordinateDifferential (z s) _ _ = _
        erw [(c s).coordinateDifferential_eq_deriv_mul i
          (y := (P.coord i).symm u) ((P.coord i).map_target hu.1) (hzO _ hu.2)]

        rw [show (c s).coord i ((P.coord i).symm u) = u from (P.coord i).right_inv hu.1]
        show Φ ((c s).coordInv i u) * (deriv (fun u => z s ((c s).coordInv i u)) u * E i u) =
          deriv (fun u => z s ((c s).coordInv i u)) u * (Φ ((c s).coordInv i u) * E i u)
        ring
      · push Not at hd
        refine (mdifferentiableAt_of_bound (u := f') hR0 htR1 hyP
          (V := (⋃ i, (P.coord i).symm '' closedBall 0 ρ)ᶜ) ?_ (B := M) fun y' hy' k =>
          hfb k y' fun hmem => hy' ?_).mul
          (PointedCurve.eventually_mdifferentiableAt_coordinateDifferential (hVv.1 _ hyP) hO hzOs
            hzO hy.1.1).self_of_nhds
        · exact ((isClosed_iUnion_of_finite fun i => hclosed i ρ (by linarith [hρ.pos])
            ).isOpen_compl).mem_nhds (by simpa using hd)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
          exact mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩
    refine ((hhol y (hWW hy.1.2)).add h).congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds hy] with y' hy'
    exact hspeed z y' (hzO y' hy'.1.1)
  · -- the expansions at the other points
    intro i hip hiq
    obtain ⟨A, -, hA⟩ := hFb i
    filter_upwards [hV₀.2 i, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) ha),
      self_mem_nhdsWithin] with w h0 hw hw0
    have h := (hasSum_tsum_expansion (N := -(n : ℤ)) (cs := fun k => cs k i)
      (Fs := fun k => F k i) ha hR0 (fun k j hj => hcsn i hip hiq k j (by omega)) hA
      (fun k => hFs k i) htR1 hw hw0).2
    rw [hprod] at h
    rw [hread i w (ha2 hw)]
    refine (h0.add h).congr_fun fun j => ?_
    have hj := hlift.hasSum_liftSum htR1 hip hiq j
    have h' := (hj.sub (hasSum_ite_eq 0 ((ℓ 0 i).coeff j))).congr_fun
      (g := fun k => (t : ℂ) ^ k * (cs k i).coeff j) fun k => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [cs]
        · simp [cs, hk.ne']
    rw [h'.tsum_eq]
    ring
  · -- the band
    intro u hu
    have hu0 : 0 < ‖u‖ := lt_trans (div_pos ht hδ) hu.1
    have h2 : ‖(t : ℂ) / u‖ < δ := by
      rw [norm_div, htn, div_lt_iff₀ hu0]
      have := (div_lt_iff₀ hδ).1 hu.1
      linarith [mul_comm δ ‖u‖]
    exact (differentiableAt_id.mul (hband (norm_pos_iff.1 hu0) hu.2 h2).1).differentiableWithinAt
  · -- the first branch
    intro w hw
    obtain ⟨hw0, hw1, hw2⟩ := hcollar w hw
    have htot := (((Equiv.prodComm ℕ ℕ).hasSum_iff).2 (hband hw0 hw1 hw2).2).mul_left w
    refine hsum false w hw.1 (htot.prod_fiberwise fun k => ?_)
    have hinj : Function.Injective fun i : ℕ => (i : ℤ) - k + 1 := fun i j h => by simpa using h
    have h1 := ((hinj.hasSum_iff (f := fun j : ℤ => (ℓ k (br false)).coeff j * w ^ j) fun j hj => by
      rw [show (ℓ k (br false)).coeff j = 0 from hlift.left_below k j
        (lt_of_not_ge fun hle => hj ⟨(j + k - 1).toNat, by simp only; omega⟩), zero_mul]).2
      (hGs k false w hw.1 hw0)).mul_left ((t : ℂ) ^ k)
    refine h1.congr_fun fun i => ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, c₂, br, cond_false]
    rw [zpow_add₀ hw0, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, zpow_one, div_pow]
    field_simp
  · -- the second branch
    intro w hw
    obtain ⟨hw0, hw1, hw2⟩ := hcollar w hw
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    set u := (t : ℂ) / w with hu
    have huw : (t : ℂ) / u = w := by rw [hu]; field_simp
    have hu0 : u ≠ 0 := div_ne_zero ht0 hw0
    have htot := (hband hu0 hw2 (by rwa [huw])).2
    rw [huw] at htot
    let Z : ℕ → ℂ := fun i => (if i = 0 then r else 0) - (t : ℂ) ^ i * G i true w / w
    have hfib : HasSum Z (annulusSeries c₂ (t : ℂ) u) := by
      refine htot.prod_fiberwise fun i => ?_
      have hinj : Function.Injective fun k : ℕ => (k : ℤ) - i + 1 := fun i j h => by simpa using h
      have h1 := (((hinj.hasSum_iff (f := fun j : ℤ => (ℓ i (br true)).coeff j * w ^ j)
        fun j hj => by
        rw [show (ℓ i (br true)).coeff j = 0 from hlift.right_below i j
          (lt_of_not_ge fun hle => hj ⟨(j + i - 1).toNat, by simp only; omega⟩), zero_mul]).2
        (hGs i true w hw.1 hw0)).mul_left ((t : ℂ) ^ i)).div_const w
      refine ((hasSum_ite_eq 0 (if i = 0 then r else 0)).sub h1).congr_fun fun k => ?_
      have hm : c₂ i k = (if i = 0 ∧ k = 0 then r else 0) -
          (ℓ i (br true)).coeff ((k : ℤ) - i + 1) := by
        rw [← hlift.branches i k]
        simp [c₂, br]
      rw [hm, hu, Function.comp_apply, show w ^ ((k : ℤ) - i + 1) = w ^ k / w ^ i * w by
        rw [zpow_add₀ hw0, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, zpow_one]]
      exact sub_mul_div_pow_mul_pow r _ _ hw0 i k
    have hX' := (((hasSum_ite_eq 0 r).sub hfib).mul_left w).congr_fun
      (g := fun i => (t : ℂ) ^ i * G i true w) fun i => by
        simp only [Z]
        field_simp
        ring
    have h := hsum true w hw.1 hX'
    simp only [br, cond_true] at h
    rw [← h, hu]
    field_simp
    ring

end FarTopology.ConformalBlocks

end
