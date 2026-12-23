import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.ArcTimes
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RoutePlan

/-!
# The band with the two layers of the motion

Where the motion of the model is one layer followed by another, the first avoiding the band round
the legs and the second the plan of the route, the band of a route with the moved lines has the
type of the first layer followed by the second carried along the loops of the bundle and of the
line beside the arm.

## Main results

* `Canon.Clasper.BandShape.sameType_band`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs ofSlab SameType IsArcs IsTracks carried concat)
open RouteData (leafPoint leafPoint_im_mem bandPlan)

namespace BandShape

variable {M : LeafModel} {D : RouteData M} {B : BandShape D} (c : Clock B)
  {g₁ g₂ : ℂ → ℝ → ℂ}

namespace Clock

/-- The height of a point of the other lines, in unit heights. -/
def level (z : ℝ) : ℝ := (c.r' z - D.Lo) / (D.Hi - D.Lo)

/-- The first of the two times of the layers, between the heights of the tree at `0` and by
quarters at `1`. -/
def firstTime (s z : ℝ) : ℝ :=
  (1 - s) * (2 * ((c.r' z - M.lo) / (M.hi - M.lo))) + s * (4 * z)

open Classical in
/-- The band by its clocks, with the motion run by the first time in part. -/
def layerArcs (g₁ g₂ : ℂ → ℝ → ℂ) (s : ℝ) (q : ℂ) (z : ℝ) : V :=
  if q ∈ D.bundle then ofSlab D.Lo D.Hi (B.arcs q (c.r z))
  else if q = leafPoint (M := M) then ofSlab D.Lo D.Hi (B.arcs q (c.r' z))
  else point (g₁ q (c.firstTime s z) + g₂ q (c.firstTime s z - (1 + s)) - q) (c.level z)

theorem arcs_leafPoint (u : ℝ) :
    ofSlab D.Lo D.Hi (B.arcs (leafPoint (M := M)) u) =
      point ⟨0, B.y u⟩ ((u - D.Lo) / (D.Hi - D.Lo)) := by
  rw [B.arcs_other D.leafPoint_notMem_bundle, if_pos rfl]
  ext i
  fin_cases i <;> simp [ofSlab, point]

theorem arcs_bundle_eq {a : ℝ} (ha : a ∈ D.route.I) (u : ℝ) :
    ofSlab D.Lo D.Hi (B.arcs ⟨a, D.route.L⟩ u) =
      point ⟨a + D.route.phi u, D.route.L * (1 - D.route.kappa u)⟩
        ((B.bandHeight a u - D.Lo) / (D.Hi - D.Lo)) := by
  rw [B.arcs_bundle ha]
  ext i
  fin_cases i <;> simp [ofSlab, point, LeafRoute.curve, bandHeight]

/-- The times of the layers are ordered as the times of the band slide. -/
theorem firstTime_sign {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    (z ≤ 1 / 2 → c.firstTime s z - (1 + s) ≤ 0) ∧ (1 / 2 ≤ z → 1 ≤ c.firstTime s z) ∧
      (3 / 4 ≤ z → 1 ≤ c.firstTime s z - (1 + s)) ∧ (z ≤ 0 → c.firstTime s z ≤ 0) := by
  have hw := sub_pos.2 M.lo_lt_hi
  set w := (c.r' z - M.lo) / (M.hi - M.lo)
  have hs1 := sub_nonneg.2 hs.2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [firstTime]
  · have hw' : w ≤ 1 / 2 := by
      rw [div_le_iff₀ hw]
      linarith [c.r'_half, c.strictMono_r'.monotone h]
    nlinarith [hs.1, mul_le_mul_of_nonneg_left hw' hs1]
  · have hw' : 1 / 2 ≤ w := by
      rw [le_div_iff₀ hw]
      linarith [c.r'_half, c.strictMono_r'.monotone h]
    nlinarith [hs.1, mul_le_mul_of_nonneg_left hw' hs1]
  · have hw' : 1 ≤ w := by
      rw [le_div_iff₀ hw]
      linarith [c.r'_three_quarters, c.strictMono_r'.monotone h]
    nlinarith [hs.1, mul_le_mul_of_nonneg_left hw' hs1]
  · have hw' : w ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hw.le
      rw [c.r'_outside z fun hm => (not_lt.2 h) hm.1]
      nlinarith [D.Lo_lt, Lo_lt_Hi (D := D)]
    nlinarith [hs.1, mul_nonpos_of_nonneg_of_nonpos hs1 hw']

end Clock

/-- What the two layers of the motion avoid and where they rest. -/
structure IsSplit (D : RouteData M) (g₁ g₂ : ℂ → ℝ → ℂ) : Prop where
  fixed : ∀ z, M.F.toFun z ⟨0, -11 / 4⟩ = ⟨0, -11 / 4⟩
  first : IsTracks M.C M.S g₁
  second : IsTracks M.C M.S g₂
  split : ∀ q ∈ M.S, ∀ z, M.F.tracks q z = concat (1 / 2) g₁ g₂ q z
  first_rest : ∀ q ∈ D.points \ M.S, ∀ z, g₁ q z = q
  second_rest : ∀ q ∈ D.points \ M.S, ∀ z, g₂ (D.carryEnd q) z = D.carryEnd q
  first_avoid : ∀ q ∈ M.S, ∀ z, g₁ q z ∉ bandPlan
  second_avoid : ∀ q ∈ M.S, ∀ z, g₂ q z ∉ D.routePlan

/-- The points of the tree are none of the points on loops. -/
theorem notMem_of_mem_S {q : ℂ} (hq : q ∈ M.S) : q ∉ D.bundle ∧ q ≠ leafPoint (M := M) := by
  refine ⟨fun ⟨a, ha, e⟩ => D.notMem_C q (by rw [← e]; simp)
    (interior_subset (M.subset_interior (.inl hq))), fun e => ?_⟩
  refine disjoint_left.1 M.others_outside hq (e ▸ .inr ⟨by norm_num [leafPoint], ?_⟩)
  exact (leafPoint_im_mem (M := M)).2

/-- A point beside the bundle is not over the tree. -/
theorem notMem_of_side {q : ℂ} (hq : q.re = D.side ∧ q.im ∈ Ioo (D.route.L - 3) (D.route.L - 2)) :
    q ∉ M.C ∧ q ∉ M.S :=
  have h := D.notMem_C q (by linarith [hq.2.2])
  ⟨h, fun hS => h (interior_subset (M.subset_interior (.inl hS)))⟩

namespace IsSplit

variable {c} (h : IsSplit D g₁ g₂)
include h

/-- The second layer misses the far end of the line beside the arm. -/
theorem second_ne {q : ℂ} (hq : q ∈ M.S) (t : ℝ) : g₂ q t ≠ ⟨0, -11 / 4⟩ := by
  have hne : q ≠ ⟨0, -11 / 4⟩ := fun e =>
    disjoint_left.1 M.others_outside hq (e ▸ .inr ⟨by norm_num, by norm_num⟩)
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · intro e
    have e' := h.split q hq ((1 + t) / 2)
    have hend := h.first.ends q hq ((1 + t) / 2 / (1 / 2))
      fun hm => by linarith [hm.2, ht.1]
    simp only [PlaneMotion.tracks, PlaneMotion.concat, hend] at e'
    rw [show ((1 + t) / 2 - 1 / 2) / (1 - 1 / 2) = t by ring, e, add_sub_cancel,
      ← h.fixed ((1 + t) / 2)] at e'
    exact hne (M.F.injective _ e')
  · rwa [h.second.ends q hq t ht]

/-- A moved point of the tree is where one layer has it, and misses the other plan. -/
theorem moved_avoid {q : ℂ} (hq : q ∈ M.S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    (z ≤ 1 / 2 →
        g₁ q (c.firstTime s z) + g₂ q (c.firstTime s z - (1 + s)) - q = g₁ q (c.firstTime s z)) ∧
      (1 / 2 ≤ z → g₁ q (c.firstTime s z) + g₂ q (c.firstTime s z - (1 + s)) - q =
        g₂ q (c.firstTime s z - (1 + s))) := by
  obtain ⟨h₁, h₂, -, -⟩ := c.firstTime_sign hs z
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rw [h.second.ends q hq _ fun hm => absurd hm.1 (not_lt.2 (h₁ hz))]
    ring
  · rw [h.first.ends q hq _ fun hm => absurd hm.2 (not_lt.2 (h₂ hz))]
    ring

/-- The moved point of a line beside the bundle stands. -/
theorem side_rest {q : ℂ} (hq : q ∈ D.points) (hb : q ∉ D.bundle) (hp : q ≠ leafPoint (M := M))
    (hS : q ∉ M.S) (t t' : ℝ) : g₁ q t + g₂ q t' - q = q := by
  have he : D.carryEnd q = q := by rw [RouteData.carryEnd, if_neg hb, if_neg hp]
  have := h.second_rest q ⟨hq, hS⟩ t'
  rw [he] at this
  rw [h.first_rest q ⟨hq, hS⟩, this]
  ring

/-- The band by its clocks with the moved lines consists of arcs. -/
theorem isArcs_layerArcs (c : Clock B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsArcs D.C' D.points (c.layerArcs g₁ g₂ s) := by
  classical
  have hL := Lo_lt_Hi (D := D)
  have hw := sub_pos.2 hL
  have hband := B.isArcs_band
  set ρ : ℂ → ℝ → ℝ := fun q z =>
    ((if q ∈ D.bundle then c.r z else c.r' z) - D.Lo) / (D.Hi - D.Lo)
  have hρ : ∀ q ∈ D.points, ContDiff ℝ ∞ (ρ q) := fun q _ => by
    by_cases hb : q ∈ D.bundle <;> simp only [ρ, hb, if_true, if_false] <;>
      first | exact (c.contDiff_r.sub contDiff_const).div_const _
            | exact (c.contDiff_r'.sub contDiff_const).div_const _
  have hρ' : ∀ q ∈ D.points, ∀ z, 0 < deriv (ρ q) z := fun q _ z => by
    by_cases hb : q ∈ D.bundle <;> simp only [ρ, hb, if_true, if_false]
    · rw [deriv_div_const, deriv_sub_const]
      exact div_pos (c.deriv_r_pos z) hw
    · rw [deriv_div_const, deriv_sub_const]
      exact div_pos (c.deriv_r'_pos z) hw
  have hρ0 : ∀ q ∈ D.points, ∀ z ∉ Ioo (0 : ℝ) 1, ρ q z = z := fun q _ z hz => by
    simp only [ρ, c.r_outside z hz, c.r'_outside z hz, ite_self, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hw.ne']
  have hR := hband.retime hρ hρ' hρ0
  have htim : ∀ u : ℝ, D.Lo + (D.Hi - D.Lo) * ((u - D.Lo) / (D.Hi - D.Lo)) = u := fun u => by
    rw [mul_div_cancel₀ _ hw.ne', add_sub_cancel]
  have eloop : ∀ q ∈ D.points, q ∈ D.bundle ∨ q = leafPoint (M := M) →
      c.layerArcs g₁ g₂ s q = fun z => chartArcs D.Lo D.Hi B.arcs q (ρ q z) := fun q _ hq => by
    funext z
    rcases hq with hb | rfl
    · simp only [Clock.layerArcs, chartArcs, ρ, if_pos hb, htim]
    · simp only [Clock.layerArcs, chartArcs, ρ, if_neg D.leafPoint_notMem_bundle, if_true, htim]
  set P : ℂ → ℝ → ℂ := fun q z =>
    g₁ q (c.firstTime s z) + g₂ q (c.firstTime s z - (1 + s)) - q
  have eline : ∀ q, q ∉ D.bundle → q ≠ leafPoint (M := M) →
      c.layerArcs g₁ g₂ s q = fun z => point (P q z) (c.level z) := fun q hb hp => by
    funext z
    simp only [Clock.layerArcs, if_neg hb, if_neg hp, P]
  have hlev : ContDiff ℝ ∞ c.level := (c.contDiff_r'.sub contDiff_const).div_const _
  have hlev' : ∀ z, 0 < deriv c.level z := fun z => by
    rw [show c.level = fun z => (c.r' z - D.Lo) / (D.Hi - D.Lo) from rfl, deriv_div_const,
      deriv_sub_const]
    exact div_pos (c.deriv_r'_pos z) hw
  have hlev0 : ∀ z ∉ Ioo (0 : ℝ) 1, c.level z = z := fun z hz => by
    simp only [Clock.level, c.r'_outside z hz, add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
  have hlevm : StrictMono c.level := strictMono_of_deriv_pos hlev'
  have hPsm : ∀ q ∈ D.points, q ∉ D.bundle → q ≠ leafPoint (M := M) →
      ContDiff ℝ ∞ (P q) := fun q hq hb hp => by
    by_cases hS : q ∈ M.S
    · have ha : ContDiff ℝ ∞ (c.firstTime s) :=
        (contDiff_const.mul (contDiff_const.mul ((c.contDiff_r'.sub contDiff_const).div_const
          _))).add (contDiff_const.mul (contDiff_const.mul contDiff_id))
      exact (((h.first.contDiff q hS).comp ha).add ((h.second.contDiff q hS).comp
        (ha.sub contDiff_const))).sub contDiff_const
    · rw [show P q = fun _ => q from funext fun z => h.side_rest hq hb hp hS _ _]
      exact contDiff_const
  have hPend : ∀ q ∈ D.points, q ∉ D.bundle → q ≠ leafPoint (M := M) →
      ∀ z, z ≤ 0 ∨ 3 / 4 ≤ z → P q z = q := fun q hq hb hp z hz => by
    by_cases hS : q ∈ M.S
    swap
    · exact h.side_rest hq hb hp hS _ _
    obtain ⟨h₁, h₂, h₃, h₄⟩ := c.firstTime_sign hs z
    simp only [P]
    rcases hz with hz | hz
    · rw [h.first.ends q hS _ fun hm => absurd hm.1 (not_lt.2 (h₄ hz)),
        h.second.ends q hS _ fun hm => absurd hm.1 (not_lt.2 (h₁ (by linarith)))]
      ring
    · rw [h.first.ends q hS _ fun hm => absurd hm.2 (not_lt.2 (h₂ (by linarith))),
        h.second.ends q hS _ fun hm => absurd hm.2 (not_lt.2 (h₃ hz))]
      ring
  have hPmem : ∀ q ∈ M.S, ∀ z, P q z ∈ M.C := fun q hS z => by
    obtain ⟨e₁, e₂⟩ := h.moved_avoid (c := c) hS hs z
    rcases le_total z (1 / 2) with hz | hz
    · simp only [P, e₁ hz]; exact h.first.mem q hS _
    · simp only [P, e₂ hz]; exact h.second.mem q hS _
  -- the moved points meet neither the bundle nor the line beside the arm
  have hclear : ∀ q ∈ D.points, q ∉ D.bundle → q ≠ leafPoint (M := M) → ∀ z, ∀ r ∈ D.points,
      r ∈ D.bundle ∨ r = leafPoint (M := M) → ∀ z',
        c.layerArcs g₁ g₂ s r z' ≠ c.layerArcs g₁ g₂ s q z := by
    intro q hq hb hp z r _ hr z' e
    rw [eline q hb hp] at e
    rcases hr with ⟨a, ha, rfl⟩ | rfl
    · simp only [Clock.layerArcs, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩),
        Clock.arcs_bundle_eq ha, PlaneMotion.point_inj, Clock.level] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [div_left_inj' hw.ne', sub_left_inj] at e₂
      obtain ⟨hx, hy, hclr⟩ := D.curve_plan_mem ha (c.r z')
      by_cases hS : q ∈ M.S
      swap
      · rw [show P q z = q from h.side_rest hq hb hp hS _ _] at e₁
        rcases D.points_cases hq with hh | ⟨-, hh | ⟨-, hh | ⟨-, him⟩⟩⟩
        exacts [hb hh, hp hh, hS hh, by rw [← e₁] at him; dsimp at him; linarith [hy.1, him.2]]
      have hout : z ∉ Ioo (0 : ℝ) (3 / 4) → False := fun hz => by
        rw [hPend q hq hb hp z ((not_and_or.1 hz).imp not_lt.1 not_lt.1)] at e₁
        exact disjoint_left.1 M.others_outside hS (e₁ ▸ hclr)
      obtain ⟨a₁, a₂⟩ := h.moved_avoid (c := c) hS hs z
      by_cases hzi : z ∈ Ioo (0 : ℝ) (3 / 4)
      swap
      · exact hout hzi
      rcases le_total z (1 / 2) with hz | hz
      · have hlow : B.bandHeight a (c.r z') ≤ M.hi := by
          linarith [c.r'_half, c.strictMono_r'.monotone hz, M.lo_lt_hi]
        rcases B.bandHeight_low ha hlow with hu | hu
        · refine D.notMem_C _ ?_ (e₁ ▸ hPmem q hS z)
          simp [D.route.kappa_eq_zero _ fun hm => not_lt.2 hm.1.le hu]
        · refine h.first_avoid q hS (c.firstTime s z) ?_
          rw [← a₁ hz]
          show P q z ∈ _
          rw [← e₁]
          exact hu
      · refine h.second_avoid q hS (c.firstTime s z - (1 + s)) ?_
        rw [← a₂ hz]
        show P q z ∈ _
        rw [← e₁]
        exact D.curve_mem_routePlan ha _
    · simp only [Clock.layerArcs, if_neg D.leafPoint_notMem_bundle, if_true,
        Clock.arcs_leafPoint, PlaneMotion.point_inj, Clock.level] at e
      obtain ⟨e₁, e₂⟩ := e
      rw [div_left_inj' hw.ne', sub_left_inj] at e₂
      obtain rfl : z' = z := c.strictMono_r'.injective e₂
      by_cases hS : q ∈ M.S
      swap
      · rw [show P q z' = q from h.side_rest hq hb hp hS _ _] at e₁
        rcases D.points_cases hq with hh | ⟨-, hh | ⟨-, hh | ⟨hre, -⟩⟩⟩
        exacts [hb hh, hp hh, hS hh, by
          rw [← e₁] at hre; dsimp at hre; linarith [(D.abscissa_mem D.side (mem_insert _ _)).2]]
      obtain ⟨a₁, a₂⟩ := h.moved_avoid (c := c) hS hs z'
      obtain ⟨y₁, y₂⟩ := B.y_mem (c.r' z')
      rcases le_total z' (1 / 2) with hz | hz
      · refine h.first_avoid q hS (c.firstTime s z') ?_
        rw [← a₁ hz]
        show P q z' ∈ _
        rw [← e₁]
        exact .inr ⟨rfl, y₁, y₂.trans (leafPoint_im_mem (M := M)).2⟩
      by_cases hz' : z' ≤ 3 / 4
      · rw [c.y_rest ⟨hz, hz'⟩] at e₁
        exact h.second_ne hS _ ((a₂ hz).symm.trans e₁.symm)
      · rw [hPend q hq hb hp z' (.inr (le_of_not_ge hz'))] at e₁
        exact disjoint_left.1 M.others_outside hS (e₁ ▸ .inr
          ⟨by norm_num, y₂.trans (leafPoint_im_mem (M := M)).2⟩)
  have hmap := PlaneMotion.mapsTo_unit hlevm (hlev0 0 (by simp)) (hlev0 1 (by simp))
  refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_, fun q hq z hz => ?_,
    fun q hq q' hq' z hz z' hz' e => ?_⟩
  · rcases D.points_cases hq with hb | ⟨hb, hp | ⟨hp, -⟩⟩
    · exact eloop q hq (.inl hb) ▸ hR.contDiff q hq
    · exact eloop q hq (.inr hp) ▸ hR.contDiff q hq
    · rw [eline q hb hp]
      exact PlaneMotion.contDiff_point.comp ((hPsm q hq hb hp).prodMk hlev)
  · rcases D.points_cases hq with hb | ⟨hb, hp | ⟨hp, -⟩⟩
    · rw [eloop q hq (.inl hb)]; exact hR.ends q hq z hz
    · rw [eloop q hq (.inr hp)]; exact hR.ends q hq z hz
    · rw [eline q hb hp]
      dsimp only
      rw [show P q z = q from hPend q hq hb hp z
        ((not_and_or.1 hz).imp not_lt.1 fun h' => by linarith [not_lt.1 h']), hlev0 z hz]
  · rcases D.points_cases hq with hb | ⟨hb, hp | ⟨hp, hcase⟩⟩
    · rw [eloop q hq (.inl hb)]; exact hR.mem q hq z hz
    · rw [eloop q hq (.inr hp)]; exact hR.mem q hq z hz
    · rw [eline q hb hp]
      refine ⟨?_, by simpa using hmap.1 hz⟩
      rw [PlaneMotion.shadow_point]
      rcases hcase with hS | hside
      · exact D.C_subset (hPmem q hS z)
      · rw [show P q z = q from h.side_rest hq hb hp (notMem_of_side hside).2 _ _]
        exact (c.loop_other hb hp z) ▸ c.isTracks_loop.mem q hq z
  · rcases D.points_cases hq with hb | ⟨hb, hp | ⟨hp, -⟩⟩
    · rw [eloop q hq (.inl hb)]; exact hR.deriv_ne_zero q hq z hz
    · rw [eloop q hq (.inr hp)]; exact hR.deriv_ne_zero q hq z hz
    · rw [eline q hb hp]
      intro h0
      have hd : ContDiff ℝ ∞ fun z => point (P q z) (c.level z) :=
        PlaneMotion.contDiff_point.comp ((hPsm q hq hb hp).prodMk hlev)
      have h2 := PlaneMotion.hasDerivAt_two (hd.differentiable (by simp) z).hasDerivAt
      rw [h0] at h2
      simp only [PlaneMotion.point_two] at h2
      exact (hlev' z).ne' h2.deriv
  · by_cases hl : q ∈ D.bundle ∨ q = leafPoint (M := M) <;>
      by_cases hl' : q' ∈ D.bundle ∨ q' = leafPoint (M := M)
    · rw [eloop q hq hl, eloop q' hq' hl'] at e
      exact hR.injective q hq q' hq' z hz z' hz' e
    · rw [not_or] at hl'
      exact absurd e (hclear q' hq' hl'.1 hl'.2 z' q hq hl z)
    · rw [not_or] at hl
      exact absurd e.symm (hclear q hq hl.1 hl.2 z q' hq' hl' z')
    · rw [not_or] at hl hl'
      rw [eline q hl.1 hl.2, eline q' hl'.1 hl'.2] at e
      obtain ⟨e₁, e₂⟩ := PlaneMotion.point_inj.1 e
      obtain rfl := hlevm.injective e₂
      refine ⟨?_, rfl⟩
      by_cases hS : q ∈ M.S <;> by_cases hS' : q' ∈ M.S
      · obtain ⟨a₁, a₂⟩ := h.moved_avoid (c := c) hS hs z
        obtain ⟨b₁, b₂⟩ := h.moved_avoid (c := c) hS' hs z
        rcases le_total z (1 / 2) with hzz | hzz
        · exact h.first.injective q hS q' hS' _ ((a₁ hzz).symm.trans (e₁.trans (b₁ hzz)))
        · exact h.second.injective q hS q' hS' _ ((a₂ hzz).symm.trans (e₁.trans (b₂ hzz)))
      · rw [show P q' z = q' from h.side_rest hq' hl'.1 hl'.2 hS' _ _] at e₁
        rcases D.points_cases hq' with hh | ⟨-, hh | ⟨-, hh | hside⟩⟩
        exacts [absurd hh hl'.1, absurd hh hl'.2, absurd hh hS',
          absurd (e₁ ▸ hPmem q hS z) (notMem_of_side hside).1]
      · rw [show P q z = q from h.side_rest hq hl.1 hl.2 hS _ _] at e₁
        rcases D.points_cases hq with hh | ⟨-, hh | ⟨-, hh | hside⟩⟩
        exacts [absurd hh hl.1, absurd hh hl.2, absurd hh hS,
          absurd (e₁.symm ▸ hPmem q' hS' z) (notMem_of_side hside).1]
      · rwa [show P q z = q from h.side_rest hq hl.1 hl.2 hS _ _,
          show P q' z = q' from h.side_rest hq' hl'.1 hl'.2 hS' _ _] at e₁

/-- The first layer gives tracks of all the points. -/
theorem first_all (c : Clock B) : IsTracks D.C' D.points g₁ := by
  have hrest := fun q (hq : q ∈ D.points) (hS : q ∉ M.S) => funext (h.first_rest q ⟨hq, hS⟩)
  have key : ∀ q ∈ M.S, ∀ r ∈ D.points, r ∉ M.S → ∀ z, g₁ q z ≠ r := by
    intro q hq r hr hrS z e
    rcases D.points_cases hr with ⟨a, -, rfl⟩ | ⟨-, rfl | ⟨-, hh | hside⟩⟩
    · exact D.notMem_C _ (by simp) (e ▸ h.first.mem q hq z)
    · exact h.first_avoid q hq z (e ▸ .inr ⟨rfl, by
        linarith [(leafPoint_im_mem (M := M)).1], (leafPoint_im_mem (M := M)).2⟩)
    · exact hrS hh
    · exact (notMem_of_side hside).1 (e ▸ h.first.mem q hq z)
  refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
  · by_cases hS : q ∈ M.S
    · exact h.first.contDiff q hS
    · exact hrest q hq hS ▸ contDiff_const
  · by_cases hS : q ∈ M.S
    · exact h.first.ends q hS z hz
    · rw [hrest q hq hS]
  · by_cases hS : q ∈ M.S
    · exact D.C_subset (h.first.mem q hS z)
    · rw [hrest q hq hS, ← c.isTracks_loop.ends q hq 0 (by simp)]
      exact c.isTracks_loop.mem q hq 0
  · by_cases hS : q ∈ M.S <;> by_cases hS' : q' ∈ M.S
    · exact h.first.injective q hS q' hS' z e
    · exact absurd (e.trans (by rw [hrest q' hq' hS'])) (key q hS q' hq' hS' z)
    · exact absurd (e.symm.trans (by rw [hrest q hq hS])) (key q' hS' q hq hS z)
    · rwa [hrest q hq hS, hrest q' hq' hS'] at e

/-- The second layer gives tracks of all the points at the far ends of the loops. -/
theorem second_all (c : Clock B) :
    IsTracks D.C' ((fun q => c.loop q (1 / 2)) '' D.points) g₂ := by
  have hend : ∀ q ∈ D.points, c.loop q (1 / 2) = D.carryEnd q := fun q hq =>
    c.loop_wait hq (by norm_num)
  have hfix : ∀ q ∈ M.S, D.carryEnd q = q := fun q hq => by
    rw [RouteData.carryEnd, if_neg (notMem_of_mem_S (D := D) hq).1,
      if_neg (notMem_of_mem_S (D := D) hq).2]
  have hrest := fun q (hq : q ∈ D.points) (hS : q ∉ M.S) => funext (h.second_rest q ⟨hq, hS⟩)
  have key : ∀ q ∈ M.S, ∀ r ∈ D.points, r ∉ M.S → ∀ z, g₂ q z ≠ D.carryEnd r := by
    intro q hq r hr hrS z e
    rcases D.points_cases hr with ⟨a, ha, rfl⟩ | ⟨hb, rfl | ⟨hp, hh | hside⟩⟩
    · refine h.second_avoid q hq z (e ▸ ?_)
      rw [D.carryEnd_bundle ha]
      exact .inr ⟨rfl, by dsimp; linarith [(D.end_mem ha).1], (D.end_mem ha).2⟩
    · rw [RouteData.carryEnd, if_neg hb, if_pos rfl] at e
      exact h.second_ne hq z e
    · exact hrS hh
    · rw [RouteData.carryEnd, if_neg hb, if_neg hp] at e
      exact (notMem_of_side hside).1 (e ▸ h.second.mem q hq z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    by_cases hS : q ∈ M.S
    · simpa only [hend q hq, hfix q hS] using h.second.contDiff q hS
    · simp only [hend q hq, hrest q hq hS]
      exact contDiff_const
  · rintro _ ⟨q, hq, rfl⟩ z hz
    by_cases hS : q ∈ M.S
    · simpa only [hend q hq, hfix q hS] using h.second.ends q hS z hz
    · simp only [hend q hq, hrest q hq hS]
  · rintro _ ⟨q, hq, rfl⟩ z
    by_cases hS : q ∈ M.S
    · simpa only [hend q hq, hfix q hS] using D.C_subset (h.second.mem q hS z)
    · simp only [hend q hq, hrest q hq hS]
      exact hend q hq ▸ c.isTracks_loop.mem q hq _
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ z e
    simp only [hend q hq, hend q' hq'] at e ⊢
    by_cases hS : q ∈ M.S <;> by_cases hS' : q' ∈ M.S
    · rw [hfix q hS, hfix q' hS'] at e ⊢
      exact h.second.injective q hS q' hS' z e
    · rw [hfix q hS, hrest q' hq' hS'] at e
      exact absurd e (key q hS q' hq' hS' z)
    · rw [hrest q hq hS, hfix q' hS'] at e
      exact absurd e.symm (key q' hS' q hq hS z)
    · rwa [hrest q hq hS, hrest q' hq' hS'] at e

end IsSplit

variable (B)

/-- The band with the moved lines gives the first layer followed by the second carried along the
loops. -/
theorem sameType_band (hfin : M.S.Finite) (h : IsSplit D g₁ g₂) :
    ∃ (σ : ℂ → ℝ → ℂ) (_ : IsTracks D.C' D.points σ)
      (_ : ∀ q ∈ D.points, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), σ q z = σ q (1 / 2))
      (_ : IsTracks D.C' D.points g₁)
      (_ : IsTracks D.C' ((fun q => σ q (1 / 2)) '' D.points) g₂),
      D.IsBandLoop σ ∧
      SameType D.C' D.points id id (chartArcs D.Lo D.Hi (M.moved B.arcs))
        fun q z => point (concat (1 / 4) g₁ (carried σ g₂) q z) z := by
  classical
  obtain ⟨c⟩ := B.exists_clock
  obtain ⟨ε, hε⟩ := B.exists_isMargin
  have hL := Lo_lt_Hi (D := D)
  have hw := sub_pos.2 hL
  have hwait : ∀ q ∈ D.points, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), c.loop q z = c.loop q (1 / 2) :=
    fun q hq z hz => by rw [c.loop_wait hq hz, c.loop_wait hq (by norm_num)]
  have hg₁ := h.first_all c
  have hg₂ := h.second_all c
  have hmoved := (B.sameType_insert hfin h.fixed).right
  have htim : ∀ u : ℝ, D.Lo + (D.Hi - D.Lo) * ((u - D.Lo) / (D.Hi - D.Lo)) = u := fun u => by
    rw [mul_div_cancel₀ _ hw.ne', add_sub_cancel]
  refine ⟨c.loop, c.isTracks_loop, hwait, hg₁, hg₂, c.isBandLoop, hmoved,
    (hg₁.concat (c.isTracks_loop.carried hwait hg₂) (a := 1 / 4) (by norm_num)).isArcs,
    fun K hK => ?_⟩
  have hτ := hg₁.concat (c.isTracks_loop.carried hwait hg₂) (a := 1 / 4) (by norm_num)
  refine ⟨hK.replace hmoved, hK.replace hτ.isArcs, rfl, rfl, ?_⟩
  -- the same arcs by the clocks
  set ρ : ℂ → ℝ → ℝ := fun q z =>
    ((if q ∈ D.bundle then c.r z else c.r' z) - D.Lo) / (D.Hi - D.Lo)
  have hρ : ∀ q ∈ D.points, ContDiff ℝ ∞ (ρ q) := fun q _ => by
    by_cases hb : q ∈ D.bundle <;> simp only [ρ, hb, if_true, if_false] <;>
      first | exact (c.contDiff_r.sub contDiff_const).div_const _
            | exact (c.contDiff_r'.sub contDiff_const).div_const _
  have hρ' : ∀ q ∈ D.points, ∀ z, 0 < deriv (ρ q) z := fun q _ z => by
    by_cases hb : q ∈ D.bundle <;> simp only [ρ, hb, if_true, if_false] <;>
      rw [deriv_div_const, deriv_sub_const]
    exacts [div_pos (c.deriv_r_pos z) hw, div_pos (c.deriv_r'_pos z) hw]
  have hρ0 : ∀ q ∈ D.points, ∀ z ∉ Ioo (0 : ℝ) 1, ρ q z = z := fun q _ z hz => by
    simp only [ρ, c.r_outside z hz, c.r'_outside z hz, ite_self, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hw.ne']
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e₀ : ∀ q ∈ D.points, ∀ z ∈ Icc (0 : ℝ) 1,
      chartArcs D.Lo D.Hi (M.moved B.arcs) q (ρ q z) = c.layerArcs g₁ g₂ 0 q z := by
    intro q hq z _
    simp only [chartArcs, ρ, htim]
    rw [← B.straightArcs_zero ε]
    by_cases hl : q ∈ D.bundle ∨ q = leafPoint (M := M)
    · rw [moved_straightArcs hε h.fixed h0 hl, straightArcs_zero]
      rcases hl with hb | rfl
      · simp only [Clock.layerArcs, if_pos hb]
      · simp only [Clock.layerArcs, if_neg D.leafPoint_notMem_bundle, if_true]
    rw [not_or] at hl
    simp only [moved_straightArcs_other (B := B) hq hl.1 hl.2, Clock.layerArcs, if_neg hl.1,
      if_neg hl.2, Clock.level]
    have e : ofSlab D.Lo D.Hi (point (M.F.toFun ((c.r' z - M.lo) / (M.hi - M.lo)) q) (c.r' z)) =
        point (M.F.toFun ((c.r' z - M.lo) / (M.hi - M.lo)) q)
          ((c.r' z - D.Lo) / (D.Hi - D.Lo)) := by
      ext i
      fin_cases i <;> simp [ofSlab, point]
    rw [e]
    congr 1
    by_cases hS : q ∈ M.S
    · rw [show M.F.toFun _ q = M.F.tracks q _ from rfl, h.split q hS]
      simp only [PlaneMotion.concat, Clock.firstTime]
      ring_nf
    · rw [h.side_rest hq hl.1 hl.2 hS]
      rcases D.points_cases hq with hh | ⟨-, hh | ⟨-, hh | hside⟩⟩
      exacts [absurd hh hl.1, absurd hh hl.2, absurd hh hS,
        M.supportedIn _ q fun hn => (notMem_of_side hside).1 hn.1]
  have hsm : ∀ q ∈ D.points,
      ContDiff ℝ ∞ fun x : ℝ × ℝ => c.layerArcs g₁ g₂ x.1 q x.2 := fun q hq => by
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (c.layerArcs g₁ g₂ s q) := fun s hs =>
      (h.isArcs_layerArcs c hs).contDiff q hq
    by_cases hl : q ∈ D.bundle ∨ q = leafPoint (M := M)
    · rw [show (fun x : ℝ × ℝ => c.layerArcs g₁ g₂ x.1 q x.2) =
          fun x : ℝ × ℝ => c.layerArcs g₁ g₂ 0 q x.2 from funext fun x => ?_]
      · exact (hzero 0 h0).comp contDiff_snd
      rcases hl with hb | rfl
      · simp only [Clock.layerArcs, if_pos hb]
      · simp only [Clock.layerArcs, if_neg D.leafPoint_notMem_bundle, if_true]
    rw [not_or] at hl
    by_cases hS : q ∈ M.S
    · simp only [Clock.layerArcs, if_neg hl.1, if_neg hl.2]
      have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => c.firstTime x.1 x.2 :=
        ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
          (((c.contDiff_r'.comp contDiff_snd).sub contDiff_const).div_const _))).add
          (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
      exact PlaneMotion.contDiff_point.comp (((((h.first.contDiff q hS).comp ha).add
        ((h.second.contDiff q hS).comp (ha.sub (contDiff_const.add contDiff_fst)))).sub
          contDiff_const).prodMk
        (((c.contDiff_r'.comp contDiff_snd).sub contDiff_const).div_const _))
    · simp only [Clock.layerArcs, if_neg hl.1, if_neg hl.2, h.side_rest hq hl.1 hl.2 hS]
      exact PlaneMotion.contDiff_point.comp (contDiff_const.prodMk
        (((c.contDiff_r'.comp contDiff_snd).sub contDiff_const).div_const _))
  have hA₀ := hmoved.retime hρ hρ' hρ0
  refine ((hK.isotopicNear_replace_retime hmoved hρ hρ' hρ0).trans
    (.of_curve_eq (hK.replace_congr hA₀ (h.isArcs_layerArcs c h0) e₀))).trans
    ((hK.isotopicNear_replace_family (A := c.layerArcs g₁ g₂) hsm
      fun s hs => h.isArcs_layerArcs c hs).trans ?_)
  -- the band slide
  set Mv : Set ℂ := D.bundle ∪ {leafPoint (M := M)}
  have hz4 : ∀ z : ℝ, 1 / 4 + 3 / 4 * ((z - 1 / 4) / (3 / 4)) = z := fun z => by ring
  have hmono : StrictMonoOn c.level (Icc 0 1) := fun u _ v _ huv =>
    div_lt_div_of_pos_right (by linarith [c.strictMono_r' huv]) hw
  have hmem : ∀ q ∈ D.points ∩ Mv, q ∉ M.S := fun q hq hS => by
    rcases hq.2 with hb | hp
    exacts [(notMem_of_mem_S (D := D) hS).1 hb,
      (notMem_of_mem_S (D := D) hS).2 (mem_singleton_iff.1 hp)]
  have hstat : ∀ q ∈ D.points \ Mv, q ∉ D.bundle ∧ q ≠ leafPoint (M := M) := fun q hq =>
    not_or.1 hq.2
  have hbund : ∀ {a : ℝ}, a ∈ D.route.I → ∀ z, c.layerArcs g₁ g₂ 1 ⟨a, D.route.L⟩ z =
      point ⟨a + D.route.phi (c.r z), D.route.L * (1 - D.route.kappa (c.r z))⟩
        ((B.bandHeight a (c.r z) - D.Lo) / (D.Hi - D.Lo)) := fun {a} ha z => by
    simp only [Clock.layerArcs, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩),
      Clock.arcs_bundle_eq ha]
  have hleaf : ∀ z, c.layerArcs g₁ g₂ 1 (leafPoint (M := M)) z =
      point ⟨0, B.y (c.r' z)⟩ (c.level z) := fun z => by
    simp only [Clock.layerArcs, if_neg D.leafPoint_notMem_bundle, if_true, Clock.arcs_leafPoint,
      Clock.level]
  have hline : ∀ q ∈ D.points \ Mv, ∀ z, c.layerArcs g₁ g₂ 1 q z =
      point (g₁ q (4 * z) + g₂ q (4 * z - 2) - q) (c.level z) := fun q hq z => by
    simp only [Clock.layerArcs, if_neg (hstat q hq).1, if_neg (hstat q hq).2, Clock.firstTime]
    ring_nf
  have hfix₂ : ∀ q ∈ D.points ∩ Mv, ∀ z, g₂ (c.loop q (1 / 2)) z = c.loop q (1 / 2) :=
    fun q hq z => by
      rw [c.loop_wait hq.1 (by norm_num)]
      exact h.second_rest q ⟨hq.1, hmem q hq⟩ z
  have hplan : ∀ q ∈ D.points, ∀ z,
      shadow (c.layerArcs g₁ g₂ 1 q z) = concat (1 / 4) g₁ (carried c.loop g₂) q z := by
    intro q hq z
    have hu : (z - 1 / 4) / (1 - 1 / 4) = (z - 1 / 4) / (3 / 4 : ℝ) := by norm_num
    by_cases hm : q ∈ Mv
    · simp only [PlaneMotion.concat, PlaneMotion.carried, h.first_rest q ⟨hq, hmem q ⟨hq, hm⟩⟩,
        hfix₂ q ⟨hq, hm⟩, sub_self, add_zero, add_sub_cancel, hu]
      rcases hm with ⟨a, ha, rfl⟩ | hm
      · rw [hbund ha, c.loop_bundle ha, PlaneMotion.shadow_point, hz4]
      · obtain rfl := mem_singleton_iff.1 hm
        rw [hleaf, c.loop_leafPoint, PlaneMotion.shadow_point, hz4]
    · rw [hline q ⟨hq, hm⟩, PlaneMotion.shadow_point]
      simp only [PlaneMotion.concat, PlaneMotion.carried,
        c.loop_other (hstat q ⟨hq, hm⟩).1 (hstat q ⟨hq, hm⟩).2]
      ring_nf
  refine hK.isotopicNear_replace_band (h.isArcs_layerArcs c h1)
    (M := Mv) (P₁ := bandPlan) (P₂ := D.routePlan) (φ := c.level) c.isTracks_loop
    hwait (fun q hq => c.loop_other (hstat q hq).1 (hstat q hq).2) hg₁
    (fun q hq z => h.first_rest q ⟨hq.1, hmem q hq⟩ z) hg₂ hfix₂ ?_ ?_ ?_ ?_ hmono ?_ ?_ ?_ ?_ ?_
  · intro q hq z
    obtain ⟨hb, hp⟩ := hstat q hq
    by_cases hS : q ∈ M.S
    · exact h.first_avoid q hS z
    rw [h.first_rest q ⟨hq.1, hS⟩]
    rcases D.points_cases hq.1 with hh | ⟨-, hh | ⟨-, hh | ⟨hre, him⟩⟩⟩
    exacts [absurd hh hb, absurd hh hp, absurd hh hS, fun hm => by
      rcases hm with ⟨h', -⟩ | ⟨h', -⟩
      · linarith [him.2, D.L_lt]
      · linarith [(D.abscissa_mem D.side (mem_insert _ _)).2]]
  · intro q hq z
    obtain ⟨hb, hp⟩ := hstat q hq
    by_cases hS : q ∈ M.S
    · exact h.second_avoid q hS z
    have he : D.carryEnd q = q := by rw [RouteData.carryEnd, if_neg hb, if_neg hp]
    have := h.second_rest q ⟨hq.1, hS⟩ z
    rw [he] at this
    rw [this]
    rcases D.points_cases hq.1 with hh | ⟨-, hh | ⟨-, hh | ⟨-, him⟩⟩⟩
    exacts [absurd hh hb, absurd hh hp, absurd hh hS, fun hm => by
      rcases hm with ⟨-, h'⟩ | ⟨h', -⟩
      · linarith [him.2, h'.1]
      · linarith [him.2, D.L_lt]]
  · exact fun q hq z _ => by rw [hplan q hq z]
  · intro q hq z _ h0
    by_cases hb : q ∈ D.bundle
    swap
    · have e : (fun w => c.layerArcs g₁ g₂ 1 q w 2) = c.level := funext fun w => by
        by_cases hp : q = leafPoint (M := M)
        · subst hp; simp [hleaf]
        · simp [hline q ⟨hq, fun hm => hm.elim hb hp⟩]
      rw [e, show c.level = fun w => (c.r' w - D.Lo) / (D.Hi - D.Lo) from rfl, deriv_div_const,
        deriv_sub_const]
      exact div_pos (c.deriv_r'_pos z) hw
    obtain ⟨a, ha, rfl⟩ := hb
    have hr := (c.contDiff_r.differentiable (by simp) z).hasDerivAt
    have hre : HasDerivAt (fun w => a + D.route.phi (c.r w))
        (deriv D.route.phi (c.r z) * deriv c.r z) z :=
      (((D.route.contDiff_phi.differentiable (by simp) _).hasDerivAt).comp z hr).const_add a
    have hτd := ((hτ.contDiff _ hq).differentiable (by simp) z).hasDerivAt
    rw [h0] at hτd
    have hre0 : HasDerivAt (fun w => a + D.route.phi (c.r w)) 0 z := by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hτd).congr_of_eventuallyEq
        (.of_forall fun w => ?_) |>.congr_deriv (map_zero _)
      show a + D.route.phi (c.r w) = (concat (1 / 4) g₁ (carried c.loop g₂) ⟨a, D.route.L⟩ w).re
      rw [← hplan _ hq, hbund ha]
      simp
    have hφ0 : deriv D.route.phi (c.r z) = 0 :=
      (mul_eq_zero.1 (hre.unique hre0)).resolve_right (c.deriv_r_pos z).ne'
    have hH : HasDerivAt (fun w => B.bandHeight a (c.r w)) (deriv c.r z) z := by
      rcases LeafRoute.eventually_bump B.isLift ha (c.r z) with ⟨hu, -⟩ | e
      · exact absurd hφ0 (D.route.deriv_phi_pos _ (Ioo_subset_Icc_self hu)).ne'
      · refine hr.congr_of_eventuallyEq ?_
        filter_upwards [c.contDiff_r.continuous.continuousAt.eventually e] with w hw'
        simp [bandHeight, hw']
    simp only [hbund ha, PlaneMotion.point_two]
    rw [((hH.sub_const D.Lo).div_const (D.Hi - D.Lo)).deriv]
    exact div_pos (c.deriv_r_pos z) hw
  · exact fun q hq z _ => by rw [hline q hq, PlaneMotion.point_two]
  · rintro q ⟨-, hqM⟩ q' ⟨-, hqM'⟩ z - z' - hlt e
    rcases hqM with ⟨a, ha, rfl⟩ | hqM <;> rcases hqM' with ⟨a', ha', rfl⟩ | hqM'
    · rw [c.loop_bundle ha, c.loop_bundle ha', hz4, hz4, Complex.mk.injEq] at e
      simp only [hbund ha, hbund ha', PlaneMotion.point_two]
      exact div_lt_div_of_pos_right
        (by linarith [B.bandHeight_lt ha (c.strictMono_r hlt) e.1]) hw
    · obtain rfl := mem_singleton_iff.1 hqM'
      rw [c.loop_bundle ha, c.loop_leafPoint, hz4, hz4] at e
      simp only [hbund ha, hleaf, PlaneMotion.point_two, Clock.level]
      rcases c.cross ha e with ⟨-, hc⟩ | ⟨hc, -⟩
      · exact div_lt_div_of_pos_right (by linarith) hw
      · exact absurd hlt (not_lt.2 hc.le)
    · obtain rfl := mem_singleton_iff.1 hqM
      rw [c.loop_bundle ha', c.loop_leafPoint, hz4, hz4] at e
      simp only [hbund ha', hleaf, PlaneMotion.point_two, Clock.level]
      rcases c.cross ha' e.symm with ⟨hc, -⟩ | ⟨-, hc⟩
      · exact absurd hlt (not_lt.2 hc.le)
      · exact div_lt_div_of_pos_right (by linarith) hw
    · obtain rfl := mem_singleton_iff.1 hqM
      obtain rfl := mem_singleton_iff.1 hqM'
      simp only [hleaf, PlaneMotion.point_two, Clock.level]
      exact div_lt_div_of_pos_right (by linarith [c.strictMono_r' hlt]) hw
  · rintro q ⟨-, hqM⟩ z hz hle
    rcases hqM with ⟨a, ha, rfl⟩ | hqM
    · simp only [hbund ha, PlaneMotion.point_two, Clock.level, div_le_div_iff_of_pos_right hw,
        sub_le_sub_iff_right] at hle
      rw [c.loop_bundle ha, hz4]
      have : B.bandHeight a (c.r z) ≤ M.hi := by
        linarith [c.r'_three_quarters, c.strictMono_r'.monotone (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)]
      refine (B.bandHeight_low ha this).resolve_left fun hu => ?_
      linarith [(c.r_quarter ⟨a, ha⟩).1, c.strictMono_r hz.1]
    · obtain rfl := mem_singleton_iff.1 hqM
      rw [c.loop_leafPoint]
      obtain ⟨h₁, h₂⟩ := B.y_mem (c.r' (1 / 4 + 3 / 4 * ((z - 1 / 4) / (3 / 4))))
      exact .inr ⟨rfl, h₁, h₂.trans (leafPoint_im_mem (M := M)).2⟩
  · rintro q ⟨-, hqM⟩ z hz hle
    rcases hqM with ⟨a, ha, rfl⟩ | hqM
    · rw [c.loop_bundle ha]
      exact D.curve_mem_routePlan ha _
    · obtain rfl := mem_singleton_iff.1 hqM
      rw [hleaf, PlaneMotion.point_two] at hle
      exact absurd (hmono ⟨hz.1, by linarith [hz.2]⟩ ⟨by norm_num, by norm_num⟩ hz.2) (not_lt.2 hle)
  · rintro q ⟨-, hqM⟩ z hz hle
    rcases hqM with ⟨a, ha, rfl⟩ | hqM
    · rw [c.loop_bundle ha]
      exact D.curve_mem_routePlan ha _
    · obtain rfl := mem_singleton_iff.1 hqM
      rw [hleaf, PlaneMotion.point_two] at hle
      exact absurd (hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hz.1], hz.2⟩ hz.1) (not_lt.2 hle)

end BandShape

end Canon.Clasper
