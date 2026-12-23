/-
One range of parameters for the motions of plumbed curves with common coordinates at the pair.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PlumbedMotions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Independence

/-!
# Plumbings of curves with common coordinates at the pair

The band of a plumbing sees of the curve only the coordinates at the two points, and that the
other points keep away.  So curves with the same points and the same two coordinates share band
data, and if their lifts of the sewing parameter have common bounds, they share the range of
parameters in which they are plumbed and in which the sums of their lifts are motions.

## Main results

* `FarTopology.ConformalBlocks.BandData.exists_congr`: band data for the same coordinates.
* `FarTopology.ConformalBlocks.exists_uniformPlumbedMotions`: one range of parameters.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

namespace PointedCurve

variable {c c' : PointedCurve S m} {i : PointIndex S m}

/-- Coordinates with one domain, values and target have one inverse on the target. -/
theorem coordInv_congr (hd : c'.coordDomain i = c.coordDomain i)
    (he : EqOn (c'.coord i) (c.coord i) (c'.coordDomain i))
    (ht : (c'.insertion.coord i).target = (c.insertion.coord i).target) {w : ℂ}
    (hw : w ∈ (c.insertion.coord i).target) : c'.coordInv i w = c.coordInv i w := by
  have hw' : w ∈ (c'.insertion.coord i).target := ht ▸ hw
  have hm : c'.coordInv i w ∈ c'.coordDomain i := (c'.insertion.coord i).map_target hw'
  have h : c.coord i (c'.coordInv i w) = w :=
    (he hm).symm.trans ((c'.insertion.coord i).right_inv hw')
  exact (c.coordInv_coord (hd ▸ hm)).symm.trans (congrArg (c.coordInv i) h)

/-- Discs are uniform for paths with the same coordinate. -/
theorem IsDiscFamily.congr {c c' : ℝ → PointedCurve S m} {I : Set ℝ}
    {V : Set S.surface.carrier} {R : ℝ} (h : IsDiscFamily c i I V R)
    (hd : ∀ s, (c' s).coordDomain i = (c s).coordDomain i)
    (he : ∀ s, EqOn ((c' s).coord i) ((c s).coord i) ((c' s).coordDomain i))
    (ht : ∀ s, ((c' s).insertion.coord i).target = ((c s).insertion.coord i).target) :
    IsDiscFamily c' i I V R where
  isOpen_times := h.isOpen_times
  isOpen_set := h.isOpen_set
  subset_domain s hs := (hd s).symm ▸ h.subset_domain s hs
  contMDiffOn := h.contMDiffOn.congr fun a ha =>
    he a.1 ((hd a.1).symm ▸ h.subset_domain a.1 ha.1 ha.2)
  radius_pos := h.radius_pos
  ball_subset s hs := (ht s).symm ▸ h.ball_subset s hs
  mapsTo s hs := (h.mapsTo s hs).congr fun _ hw =>
    (coordInv_congr (hd s) (he s) (ht s) (h.ball_subset s hs hw)).symm
  contMDiffOn_coordInv := h.contMDiffOn_coordInv.congr fun a ha =>
    coordInv_congr (hd a.1) (he a.1) (ht a.1) (h.ball_subset a.1 ha.1 ha.2)

/-- The differential in a frame depends on the coordinate near the centre. -/
theorem frameDifferential_congr {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hP : Continuous P) (hm : P 0 ∈ c'.coordDomain i)
    (he : EqOn (c'.coord i) (c.coord i) (c'.coordDomain i)) :
    c'.frameDifferential i P = c.frameDifferential i P := by
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [hP.continuousAt.preimage_mem_nhds
    ((c'.insertion.coord i).open_source.mem_nhds hm)] with x hx
  exact he hx

end PointedCurve

/-- **Band data serve every path with the same points and the same coordinates at the pair.** -/
theorem BandData.exists_congr {G : S.Glueing p q g S'} {c c' : ℝ → PointedCurve S m}
    (D : BandData G c) (hpt : ∀ s, (c' s).point = (c s).point)
    (hcoord : ∀ s (b : Bool), (c' s).coordDomain (Sum.inl (cond b q p)) =
        (c s).coordDomain (Sum.inl (cond b q p)) ∧
      EqOn ((c' s).coord (Sum.inl (cond b q p))) ((c s).coord (Sum.inl (cond b q p)))
        ((c' s).coordDomain (Sum.inl (cond b q p))) ∧
      ((c' s).insertion.coord (Sum.inl (cond b q p))).target =
        ((c s).insertion.coord (Sum.inl (cond b q p))).target) :
    ∃ D' : BandData G c', D'.times = D.times ∧ D'.δ = D.δ ∧ D'.κ = D.κ ∧
      ∀ s, frameScale (c' s) p q D'.P D'.Q = frameScale (c s) p q D.P D.Q := by
  have hcp : ∀ s, EqOn ((c' s).coord (Sum.inl p)) ((c s).coord (Sum.inl p))
      ((c' s).coordDomain (Sum.inl p)) := fun s => (hcoord s false).2.1
  have hcq : ∀ s, EqOn ((c' s).coord (Sum.inl q)) ((c s).coord (Sum.inl q))
      ((c' s).coordDomain (Sum.inl q)) := fun s => (hcoord s true).2.1
  have hmem : ∀ (s : ℝ) (x : S.points),
      (x : S.surface.carrier) ∈ (c' s).coordDomain (Sum.inl x) := fun s x =>
    (c' s).mem_coordDomain_self x
  have hfp : ∀ s, (c' s).frameDifferential (Sum.inl p) D.P =
      (c s).frameDifferential (Sum.inl p) D.P := fun s =>
    PointedCurve.frameDifferential_congr D.contMDiff_P.continuous
      (D.P_zero.symm ▸ hmem s p) (hcp s)
  have hfq : ∀ s, (c' s).frameDifferential (Sum.inl q) D.Q =
      (c s).frameDifferential (Sum.inl q) D.Q := fun s =>
    PointedCurve.frameDifferential_congr D.contMDiff_Q.continuous
      (D.Q_zero.symm ▸ hmem s q) (hcq s)
  have hsc : ∀ s, frameScale (c' s) p q D.P D.Q = frameScale (c s) p q D.P D.Q := fun s => by
    simp only [frameScale, hfp, hfq]
  have hdp := D.discp.congr (fun s => (hcoord s false).1) hcp
    fun s => (hcoord s false).2.2
  have hdq := D.discq.congr (fun s => (hcoord s true).1) hcq
    fun s => (hcoord s true).2.2
  refine ⟨{ D with
    four_κ_scale_le := fun s hs => by rw [hsc]; exact D.four_κ_scale_le s hs
    scale_pos := fun s hs => by rw [hsc]; exact D.scale_pos s hs
    discp := hdp
    discq := hdq
    point_notMem := fun s hs i hip hiq => by rw [hpt]; exact D.point_notMem s hs i hip hiq
    conj_eq := fun s hs θ => by rw [hsc, hfp, hfq]; exact D.conj_eq s hs θ
    specp := fun s hs => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := D.specp s hs
      refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
      rw [hfp, hcp s (hdp.subset_domain s hs (h5 x hx).1)]
      exact h5 x hx
    specq := fun s hs => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := D.specq s hs
      refine ⟨h1, h2, h3, h4, fun x hx => ?_⟩
      rw [hsc, hfq, hcq s (hdq.subset_domain s hs (h5 x hx).1)]
      exact h5 x hx }, rfl, rfl, rfl, hsc⟩

/-- **One range of parameters** for plumbed curves from curves with the same points and
coordinates at the pair, and for their motions by lifts with common bounds. -/
theorem exists_uniformPlumbedMotions {g : Module.RaySpace (TangentSpace (𝓡 2)
      (p : S.surface.carrier)) → Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') {X : Type} (k : X → PointedCurve S m)
    (ha : ∀ x, (k x).IsAdapted g) (hp : ∀ x, HasFurtherPoints (k x))
    (hpt : ∀ x y, (k x).point = (k y).point)
    (hcoord : ∀ x y (b : Bool), (k x).coordDomain (Sum.inl (cond b q p)) =
        (k y).coordDomain (Sum.inl (cond b q p)) ∧
      EqOn ((k x).coord (Sum.inl (cond b q p))) ((k y).coord (Sum.inl (cond b q p)))
        ((k x).coordDomain (Sum.inl (cond b q p))) ∧
      ((k x).insertion.coord (Sum.inl (cond b q p))).target =
        ((k y).insertion.coord (Sum.inl (cond b q p))).target)
    {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) (hρ1 : R⁻¹ ≤ ρ) (hρ2 : ρ ≤ R)
    (hrad : ∀ x, IsDiscRadius (k x).insertion ρ)
    (L : X → ℕ → PointIndex S m → LaurentSeries ℂ)
    (hL : ∀ x, IsSewingLift p q 1 (L x) n M R)
    (hdata : ∀ x, ∃ (Vv : ∀ y, TangentSpace (𝓡 2) y) (v : PointIndex S m → LaurentSeries ℂ)
        (f : ℕ → markedFunctions (k x).insertion),
      PointedCurve.IsMotion (fun _ => k x) 0 Vv v ∧
      (∀ t, ∃ V, PointedCurve.IsMotion (fun _ => k x) t V (L x 0)) ∧
      ∀ j, 1 ≤ j → L x j = expansionHom (k x).insertion (f j) * v ∧
        ∀ y ∈ discExterior (k x).insertion ρ, ‖(f j).1 y‖ ≤ M * R ^ j) :
    ∀ δ₁ > (0 : ℝ), ∃ (δ t₀ : ℝ) (C : X → ℝ → PointedCurve S' m),
      δ ∈ Ioc 0 δ₁ ∧ 0 < t₀ ∧ t₀ < δ ^ 2 ∧
      ∀ x, (∀ t ∈ Ioo 0 t₀, PointedCurve.IsPlumbed G (k x) t (C x t) ∧
          ∃ w, IsBandCurve G (k x) t δ w (C x t)) ∧
        ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₀) →
          PointedCurve.IsSmoothPath (fun r => C x (τ r)) ∧
          ∀ r, ∃ V, PointedCurve.IsMotion (fun u => C x (τ u)) r V fun i =>
            ((deriv τ r / τ r : ℝ) : ℂ) •
              liftSum (L x) n (τ r : ℂ) (glueingPointIndex G i) := by
  intro δ₁ hδ₁
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨δ₁, δ₁ ^ 2 / 2, fun x => isEmptyElim x, ⟨hδ₁, le_rfl⟩, by positivity,
      half_lt_self (by positivity), fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    obtain ⟨R', hR', hspeeds⟩ := exists_speeds_of_lift n hM hR
    have hρ : 0 < ρ := (hrad x₀).pos
    have hR'0 : 0 < R' := (zero_lt_one.trans_le hR).trans_le hR'
    obtain ⟨δ₀, hδ₀, hD⟩ := exists_bandData G (k x₀).isSmoothPath_const (fun _ => ha x₀) 0
    set δ := min (min δ₀ δ₁) ρ
    have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hρ
    obtain ⟨ε, hε, D₀, htimes, hDδ⟩ :=
      hD δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
    choose D hDt hDδ' hDκ hDs using fun x =>
      D₀.exists_congr (c' := fun _ => k x) (fun _ => hpt x x₀) fun _ => hcoord x x₀
    set b := logParameterBound D₀.κ (frameScale (k x₀) p q D₀.P D₀.Q)
    set t₀ := min (Real.exp b) (min (δ ^ 2 / R') (δ ^ 2 / 2))
    have ht₀ : 0 < t₀ := lt_min (Real.exp_pos b) (lt_min (by positivity) (by positivity))
    have h0 : ∀ x, (0 : ℝ) ∈ (D x).times := fun x => by
      rw [hDt, htimes]
      exact ⟨by linarith, by linarith⟩
    have hle : ∀ x ℓ, ℓ ≤ b →
        ℓ ≤ logParameterBound (D x).κ (frameScale (k x) p q (D x).P (D x).Q) := fun x ℓ hℓ => by
      rw [hDκ, hDs x 0]
      exact hℓ
    have hex : ∀ x t, ∃ C : PointedCurve S' m,
        t ∈ Ioo 0 t₀ → (D x).IsBandCurve (0, Real.log t) C := fun x t => by
      by_cases ht : t ∈ Ioo 0 t₀
      · obtain ⟨C, hC⟩ := (D x).exists_isBandCurve (a := (0, Real.log t)) (h0 x)
          (hle x _ ((Real.log_le_iff_le_exp ht.1).2 (ht.2.le.trans (min_le_left _ _)))) (hp x)
        exact ⟨C, fun _ => hC⟩
      · obtain ⟨C, -⟩ := (D x).exists_isBandCurve (a := (0, b)) (h0 x) (hle x _ le_rfl) (hp x)
        exact ⟨C, fun ht' => absurd ht' ht⟩
    choose C hC using hex
    refine ⟨δ, t₀, C, ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩, ht₀,
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (by positivity)),
      fun x => ⟨fun t ht => ?_, fun τ hτ hτt => ?_⟩⟩
    · have hb := (hC x t ht).isBandCurve
      have hpl := (hC x t ht).isPlumbed
      rw [Real.exp_log ht.1] at hb hpl
      rw [hDδ', hDδ] at hb
      exact ⟨hpl, _, hb⟩
    have hC' : ∀ u, (D x).IsBandCurve (0, Real.log (τ u)) (C x (τ u)) := fun u => hC x _ (hτt u)
    have hτ0 : ∀ u, 0 < τ u := fun u => (hτt u).1
    refine ⟨(D x).isSmoothPath_bandCurves contDiff_const hτ hτ0 hC'
      (k x).isSmoothPath_const, fun r => ?_⟩
    set t := τ r
    have ht0 : 0 < t := hτ0 r
    have htR : t * R' < δ ^ 2 := (lt_div_iff₀ hR'0).1
      ((hτt r).2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hhol : ∀ i, (k x).complexStructure.IsHolomorphicOn ((k x).coord i)
        ((k x).coordDomain i) := fun i y hy =>
      ((contMDiffOn_of_mem_maximalAtlas ((k x).insertion.2 i).1).mdifferentiableOn (by simp) _
        hy).mdifferentiableAt (((k x).insertion.coord i).open_source.mem_nhds hy)
    have hball : ∀ i, ball (0 : ℂ) δ ⊆ ((k x).insertion.coord i).target := fun i =>
      ((ball_subset_ball (min_le_right _ _)).trans (ball_subset_ball (by linarith))).trans
        (ball_subset_closedBall.trans ((hrad x).subset_target i))
    obtain ⟨Vv, v, f, hVv, hV0, hf⟩ := hdata x
    obtain ⟨V0, hV0⟩ := hV0 0
    obtain ⟨V, φ, hoff, hexp, hd, hpφ, hqφ⟩ := hspeeds (fun _ => k x) 0 (hrad x) hρ1 hρ2 (hL x)
      hV0 hVv hf δ t ht0 hδ (min_le_right _ _) htR fun β w hw =>
        PointedCurve.isCoordinateFamilyAt_const (k x)
          ((k x).insertion.coord (Sum.inl (cond β q p))).open_source
          ((k x).contMDiffOn_coord _) (hhol _)
          (((k x).insertion.coord _).map_target (hball _ hw))
          (bijective_coordinateDifferential_of_preservesAt ((k x).preservesAt_coord
            (((k x).insertion.coord _).map_target (hball _ hw)))) 0
    set a := deriv τ r / t
    have hsp : ∀ (z : S.surface.carrier → ℂ) (y : S.surface.carrier),
        PointedCurve.flowSpeed (fun _ => z) r (fun y => a • V y) y =
          (a : ℂ) * PointedCurve.flowSpeed (fun _ => z) 0 V y := fun z y => by
      rw [PointedCurve.flowSpeed_fun_const, PointedCurve.flowSpeed_fun_const, map_smul,
        Complex.real_smul]
    have hDx : (D x).δ = δ := (hDδ' x).trans hDδ
    refine (D x).exists_isMotion_bandCurves contDiff_const hτ hτ0 hC' (k x).isSmoothPath_const r
      (fun y => a • V y) (fun i => (a : ℂ) • liftSum (L x) n (t : ℂ) i)
      (fun w => (a : ℂ) * φ w) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rw [hDx] at hy
      obtain ⟨z, hz, -⟩ := hoff y hy
      obtain ⟨U, hU, hzs, hzh, hzb⟩ := id hz
      obtain ⟨U', hUU, hU'o, hyU⟩ := _root_.mem_nhds_iff.1 hU
      have hO : IsOpen {y' : S.surface.carrier | ((0 : ℝ), y') ∈ U'} :=
        hU'o.preimage (Continuous.prodMk_right 0)
      have hzs' := hzs.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun y' (hy' : y' ∈ {y' : S.surface.carrier | ((0 : ℝ), y') ∈ U'}) => hUU hy')
      have hzh' := fun y' (hy' : y' ∈ {y' : S.surface.carrier | ((0 : ℝ), y') ∈ U'}) =>
        hzh 0 y' (hUU hy')
      refine ⟨fun _ => z 0, PointedCurve.isCoordinateFamilyAt_const (k x) hO hzs' hzh' hyU hzb r,
        _,
        PointedCurve.eventually_mdifferentiableAt_coordinateDifferential (hoff y hy) hO hzs'
          hzh' hyU, fun y' hy' => ?_⟩
      refine (hy'.const_smul (a : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun y'' => ?_)
      exact (hsp (z 0) y'').trans
        (congrArg ((a : ℂ) * ·) (PointedCurve.flowSpeed_fun_const _ _ V y''))
    · intro i hip hiq
      refine ((hexp i hip hiq).smul_series (a : ℂ)).of_eventuallyEq ?_
      exact Eventually.of_forall fun w => (hsp ((k x).coord i) _).symm
    · rw [hDx]
      exact hd.const_mul _
    · intro w hw
      rw [hDx] at hw
      rw [hsp, hpφ w hw]
    · intro w hw
      rw [hDx] at hw
      rw [hsp, hqφ w hw]
      have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      rw [show ((deriv τ r : ℝ) : ℂ) = (a : ℂ) * (t : ℂ) by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ ht0.ne']]
      ring

end FarTopology.ConformalBlocks

end
