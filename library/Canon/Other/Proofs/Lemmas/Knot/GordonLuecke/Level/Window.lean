import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Exclusion
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.LevelTime
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Pairs
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelChart
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Windows of levels of a surgery pair

Over a level interval of a tube the levels of the height are straight in the tube, meet its core
and are crossed by it, so each is a sphere level. A window of a surgery pair is such an interval
for each of the two knots with, next to its bottom, low discs and, next to its top, high discs that
avoid each height of the other sphere by one margin.
A pair of levels in a window is good when it is regular for the two heights and no arc of
intersection is trivial on either level.

## Main definitions

* `Canon.GordonLuecke.IsLevelInterval`, `Canon.GordonLuecke.IsLevelInterval.level`
* `Canon.GordonLuecke.LevelWindow`, `Canon.GordonLuecke.LevelWindow.HasKnotArc`,
  `Canon.GordonLuecke.LevelWindow.HasDualArc`

## Main results

* `Canon.GordonLuecke.LevelWindow.nonempty_goodLevels`
-/

noncomputable section

open Set Filter Metric Topology Function Module
open scoped Manifold ContDiff
open Canon.Manifold.RadialCollar (direction coe_direction contMDiffOn_direction)

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The round collar -/

/-- The collar of the round sphere at logarithmic radius `c`. -/
def roundCollar (c : ℝ) (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : SphereThree :=
  toSphereThree (Real.exp (q.2 + c) • (q.1 : EuclideanSpace ℝ (Fin 3)))

theorem height_roundCollar (c : ℝ) (q : sphere (0 : E3) 1 × ℝ) :
    (roundCollar c q).1 3 = ThinPosition.levelHeight (q.2 + c) := by
  rw [roundCollar, ThinPosition.height_toSphereThree, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le, ThinPosition.levelHeight, ← Real.exp_nat_mul]
  norm_num

theorem injective_roundCollar (c : ℝ) : Injective (roundCollar c) := by
  intro p q h
  have h' := toSphereThree_injective h
  have hn : ∀ r : sphere (0 : E3) 1 × ℝ,
      ‖Real.exp (r.2 + c) • (r.1 : E3)‖ = Real.exp (r.2 + c) := fun r => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have ht : p.2 = q.2 := by
    have := congrArg (‖·‖) h'
    simp only [hn] at this
    linarith [Real.exp_injective this]
  refine Prod.ext (Subtype.ext ?_) ht
  rw [ht] at h'
  exact smul_right_injective E3 (Real.exp_pos _).ne' h'

theorem isLocalDiffeomorph_roundCollar (c : ℝ) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (roundCollar c) := fun q => by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine IsLocalDiffeomorphAt.comp (𝓡 3) _ (g := toSphereThree) (J := 𝓡 3)
    (f := fun p : sphere (0 : E3) 1 × ℝ => Real.exp (p.2 + c) • (p.1 : E3))
    ?_ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  refine ⟨
    { toFun := fun p => Real.exp (p.2 + c) • (p.1 : E3)
      invFun := fun y => (direction y, Real.log ‖y‖ - c)
      source := univ
      target := {0}ᶜ
      map_source' := fun p _ =>
        smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere p.1)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => by
        have hn : ‖Real.exp (p.2 + c) • (p.1 : E3)‖ = Real.exp (p.2 + c) := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Prod.ext (Subtype.ext ?_) (by simp only [hn, Real.log_exp, add_sub_cancel_right])
        rw [coe_direction (smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere p.1)), hn,
          inv_smul_smul₀ (Real.exp_pos _).ne']
      right_inv' := fun y (hy : y ≠ 0) => by
        rw [sub_add_cancel, Real.exp_log (norm_pos_iff.2 hy), coe_direction hy,
          smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
      open_source := isOpen_univ
      open_target := isOpen_compl_singleton
      contMDiffOn_toFun := ((Real.contDiff_exp.contMDiff.comp
        ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn
      contMDiffOn_invFun := contMDiffOn_direction.prodMk fun y (hy : y ≠ 0) =>
        (((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)).sub
          contDiffAt_const).contMDiffAt.contMDiffWithinAt }, mem_univ _, fun _ _ => rfl⟩

theorem isOpenEmbedding_roundCollar (c : ℝ) : IsOpenEmbedding (roundCollar c) :=
  (isLocalDiffeomorph_roundCollar c).isLocalHomeomorph.isOpenEmbedding_of_injective
    (injective_roundCollar c)

theorem eq_level_iff_mem_range {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (x : SphereThree) :
    x.1 3 = r ↔ x ∈ range fun y => roundCollar (logRadius r) (y, 0) := by
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ : x ∈ range toSphereThree := by
      rw [range_toSphereThree]
      exact fun h => hr.2.ne (hx.symm.trans ((SphereThree.eq_northPole_iff _).1 h))
    have hp : p ≠ 0 := by
      rintro rfl
      rw [ThinPosition.height_toSphereThree] at hx
      norm_num at hx
      linarith [hr.1]
    refine ⟨direction p, ?_⟩
    have hlog : Real.log ‖p‖ = logRadius r := by
      apply ThinPosition.strictMono_levelHeight.injective
      rw [levelHeight_logRadius hr, ← hx, ThinPosition.height_toSphereThree,
        ThinPosition.levelHeight, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.2 hp), sq]
    show toSphereThree _ = _
    rw [zero_add, ← hlog, Real.exp_log (norm_pos_iff.2 hp), coe_direction hp,
      smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]
  · rintro ⟨y, rfl⟩
    rw [height_roundCollar, zero_add, levelHeight_logRadius hr]

/-! ### Level intervals -/

/-- An interval of heights over which the levels are straight in the tube, meet its core and are
crossed by it. -/
structure IsLevelInterval (f : Circle × ℂ → SphereThree) (lo hi : ℝ) : Prop where
  lt : lo < hi
  subset : Icc lo hi ⊆ Ioo (-1 : ℝ) 1
  continuous_core : Continuous fun z => f (z, 0)
  straight : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → (f (z, w)).1 3 ∈ Icc lo hi ∨ (f (z, 0)).1 3 ∈ Icc lo hi →
    (f (z, w)).1 3 = (f (z, 0)).1 3
  crossing : ∀ z, (f (z, 0)).1 3 ∈ Icc lo hi →
    deriv (fun t => (f (z * Circle.exp t, 0)).1 3) 0 ≠ 0
  meets : ∀ r ∈ Icc lo hi, ∃ z, (f (z, 0)).1 3 = r

namespace IsLevelInterval

variable {f : Circle × ℂ → SphereThree} {lo hi : ℝ}

theorem finite_points (h : IsLevelInterval f lo hi) {r : ℝ} (hr : r ∈ Icc lo hi) :
    {z : Circle | (f (z, 0)).1 3 = r}.Finite := by
  have hc : Continuous fun z => (f (z, 0)).1 3 :=
    (PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp h.continuous_core)
  refine (isClosed_eq hc continuous_const).isCompact.finite (isDiscrete_iff_nhdsNE.2
    fun z (hz : (f (z, 0)).1 3 = r) => Filter.inf_principal_eq_bot.2 ?_)
  set g : ℝ → ℝ := fun t => (f (z * Circle.exp t, 0)).1 3 with hg
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ≠ r := by
    have hd := h.crossing z (hz ▸ hr)
    exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
  have hmap : Tendsto (fun y : Circle => Complex.arg ((z⁻¹ * y : Circle) : ℂ)) (𝓝[≠] z)
      (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Tendsto.mono_left ?_ nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun y hy h0 => hy ?_⟩
    · have hcont : ContinuousAt (fun y : Circle => Complex.arg ((z⁻¹ * y : Circle) : ℂ)) z := by
        have hy : Continuous fun y : Circle => ((z⁻¹ * y : Circle) : ℂ) := by
          simp only [Circle.coe_mul]
          exact continuous_const.mul continuous_induced_dom
        exact (Complex.continuousAt_arg (by simp [Complex.slitPlane])).comp hy.continuousAt
      simpa using hcont.tendsto
    · have := congrArg Circle.exp (show Complex.arg ((z⁻¹ * y : Circle) : ℂ) = 0 from h0)
      rw [Circle.exp_arg, Circle.exp_zero] at this
      exact (inv_mul_eq_one.1 this).symm
  filter_upwards [hmap.eventually hne] with y hy hyr
  refine hy ?_
  show (f (z * Circle.exp _, 0)).1 3 = r
  rw [Circle.exp_arg, mul_inv_cancel_left]
  exact hyr

/-- The level at a height of the interval. -/
def level (h : IsLevelInterval f lo hi) {r : ℝ} (hr : r ∈ Icc lo hi) : SphereLevel f where
  side x := x.1 3 - r
  collar := roundCollar (logRadius r)
  contMDiff_side :=
    PropertyR.SurgerySphere.contMDiff_sphereHeight.sub contMDiff_const
  collar_isOpenEmbedding := isOpenEmbedding_roundCollar _
  collar_isLocalDiffeomorph := isLocalDiffeomorph_roundCollar _
  side_eq_zero_iff x := sub_eq_zero.trans (eq_level_iff_mem_range (h.subset hr) x)
  side_collar_pos y t := by
    rw [height_roundCollar, sub_pos]
    conv_lhs => lhs; rw [← levelHeight_logRadius (h.subset hr)]
    rw [ThinPosition.strictMono_levelHeight.lt_iff_lt, lt_add_iff_pos_left]
  points := (h.finite_points hr).toFinset
  points_nonempty := (h.finite_points hr).toFinset_nonempty.2 (h.meets r hr)
  tube_mem_iff z w hw := by
    rw [sub_eq_zero, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun e => (h.straight z w hw (Or.inl (e ▸ hr))).symm.trans e,
      fun e => (h.straight z w hw (Or.inr (e ▸ hr))).trans e⟩
  crossing z hz := by
    rw [deriv_sub_const]
    exact h.crossing z ((Set.Finite.mem_toFinset _).1 hz ▸ hr)

theorem level_side (h : IsLevelInterval f lo hi) {r : ℝ} (hr : r ∈ Icc lo hi) (x : SphereThree) :
    (h.level hr).side x = x.1 3 - r := rfl

end IsLevelInterval

/-! ### Windows -/

/-- A window of levels: a level interval for each knot with low discs next to its bottom and high
discs next to its top that avoid each height of the other sphere by a margin. For a thin knot other
than the unknot no high kind is next to the bottom then and no low one next to the top, also after
small moves. -/
structure LevelWindow (S : SurgeryPair) where
  /-- The bottom of the interval of the knot. -/
  lo : ℝ
  /-- The top of the interval of the knot. -/
  hi : ℝ
  /-- The bottom of the interval of the dual knot. -/
  dualLo : ℝ
  /-- The top of the interval of the dual knot. -/
  dualHi : ℝ
  knot_interval : IsLevelInterval S.tube lo hi
  dual_interval : IsLevelInterval S.dualTube dualLo dualHi
  lowDiscs_at_lo : ∃ η > 0, ∀ᶠ a in 𝓝[>] lo, S.LowDiscsAvoid η a
  highDiscs_at_hi : ∃ η > 0, ∀ᶠ a in 𝓝[<] hi, S.HighDiscsAvoid η a
  lowDiscs_at_dualLo : ∃ η > 0, ∀ᶠ b in 𝓝[>] dualLo, S.symm.LowDiscsAvoid η b
  highDiscs_at_dualHi : ∃ η > 0, ∀ᶠ b in 𝓝[<] dualHi, S.symm.HighDiscsAvoid η b

namespace LevelWindow

variable {S : SurgeryPair} (W : LevelWindow S)

/-- The pairs of levels in the window. -/
def pairs : Set (ℝ × ℝ) := Ioo W.lo W.hi ×ˢ Ioo W.dualLo W.dualHi

/-- An arc of intersection is trivial on the level of the dual knot. -/
def HasKnotArc (p : ℝ × ℝ) : Prop :=
  ∃ (ha : p.1 ∈ Icc W.lo W.hi) (hb : p.2 ∈ Icc W.dualLo W.dualHi) (D : ℂ → SphereThree),
    (W.dual_interval.level hb).IsTrivialArc
      (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | (W.knot_interval.level ha).side x = 0})) D

/-- An arc of intersection is trivial on the level of the knot. -/
def HasDualArc (p : ℝ × ℝ) : Prop :=
  ∃ (ha : p.1 ∈ Icc W.lo W.hi) (hb : p.2 ∈ Icc W.dualLo W.dualHi) (D : ℂ → SphereThree),
    (W.knot_interval.level ha).IsTrivialArc
      ((coreCircle S.tube)ᶜ ∩ {x | (W.dual_interval.level hb).side (S.map x) = 0}) D

/-- A regular pair without trivial arcs gives good levels. -/
theorem nonempty_goodLevels {p : ℝ × ℝ} (hp : p ∈ W.pairs) (hR : S.IsRegularPair p)
    (hK : ¬W.HasKnotArc p) (hD : ¬W.HasDualArc p) : Nonempty S.GoodLevels := by
  have ha := Ioo_subset_Icc_self hp.1
  have hb := Ioo_subset_Icc_self hp.2
  refine ⟨{ level := W.knot_interval.level ha
            dualLevel := W.dual_interval.level hb
            transverse := fun x hx h₁ h₂ => ?_
            no_trivialArc := fun D h => hD ⟨ha, hb, D, h⟩
            no_dual_trivialArc := fun D h => hK ⟨ha, hb, D, h⟩ }⟩
  simp only [IsLevelInterval.level_side] at h₁ h₂ ⊢
  have hreg := hR x hx (Prod.ext (sub_eq_zero.1 h₁) (sub_eq_zero.1 h₂))
  have hd := ((SurgeryPair.contMDiffOn_heights.contMDiffAt
    ((isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl.mem_nhds hx)
    ).mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡 3) p x)
  rw [show (fun y : SphereThree => (y.1 3 - p.1, (S.map y).1 3 - p.2)) =
    S.heights - fun _ => p from rfl, hd.mfderiv]
  intro v
  obtain ⟨u, hu⟩ := hreg v
  exact ⟨u, (sub_zero _).trans hu⟩

end LevelWindow

end Canon.GordonLuecke

end
