/-
Arches over the way round a polygon.
-/
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Canon.Lemmas.Tangle.PlanarResolve
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Arches in polygons

The points of a polygon are given by a place on the way round the polygon, with one unit for each
side, and by the height over it, from zero on the sides to infinity at the centre. The arch between
two places has at each place between them the product of the distances from its ends as its height.
So arches between places that do not separate each other are disjoint.

## Main definitions

* `Links5.overPolygon`: the point over a place at a height.
* `Links5.arch`: arches.

## Main results

* `Links5.continuous_overPolygon`: the points move continuously.
* `Links5.eq_of_overPolygon_eq`: they are told by their places.
* `Links5.height_ne_of_unlinked`: arches that do not meet.
-/

open Set Topology Filter
open scoped NNReal

namespace Links5

section

variable {X : Type*} {n : ℕ} {s : Fin (n + 1) → Equiv.Perm X} {T : Type*} [TopologicalSpace T]

/-- Points that move on to simplices that share the cells at the limit move continuously. -/
theorem FlagSpace.continuousAt_point [Finite X] {φ : T → X} {z : T → stdSimplex ℝ (Fin (n + 1))}
    {t₀ : T} (hz : ContinuousAt z t₀)
    (hφ : ∀ᶠ t in 𝓝 t₀, SharesCells s (z t₀).1 (φ t₀) (φ t)) :
    ContinuousAt (fun t => FlagSpace.point s (φ t) (z t)) t₀ := by
  intro U hU
  have h : ∀ᶠ t in 𝓝 t₀, ∀ x, SharesCells s (z t₀).1 (φ t₀) x → .point s x (z t) ∈ U :=
    eventually_all.2 fun x => by
      by_cases hx : SharesCells s (z t₀).1 (φ t₀) x
      · have hU : U ∈ 𝓝 (FlagSpace.point s (φ t₀) (z t₀)) := hU
        rw [FlagSpace.point_eq_point_iff.2 ⟨rfl, hx⟩] at hU
        exact mem_of_superset ((FlagSpace.continuous_point x).continuousAt.comp hz hU)
          fun _ h _ => h
      · simp [hx]
  show ∀ᶠ t in 𝓝 t₀, _ ∈ U
  filter_upwards [hφ, h] with t ht ht' using ht' _ ht

end

variable {X : Type*} (s : Fin 3 → Equiv.Perm X)

/-- The flags on the way round a polygon, two for each side. The side number `0` is that of `x`, run
through towards `x`. -/
def walkFlag (x : X) (m : ℤ) : X :=
  if Even m then s 0 (((s 0 * s 1) ^ (m / 2)) x) else ((s 0 * s 1) ^ (m / 2)) x

/-- The next flag on the way is at the next vertex or has the next side. -/
theorem walkFlag_add_one (hs : ∀ x, s 0 (s 0 x) = x) (x : X) (m : ℤ) :
    walkFlag s x (m + 1) = s (if Even m then 0 else 1) (walkFlag s x m) := by
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h : ¬ Even (2 * k + 1) := by simp [parity_simps]
    rw [walkFlag, if_neg h, walkFlag, if_pos (even_two_mul k), if_pos (even_two_mul k), hs,
      show (2 * k + 1) / 2 = 2 * k / 2 by omega]
  · have h : ¬ Even (2 * k + 1) := by simp [parity_simps]
    have h' : Even (2 * k + 1 + 1) := by simp [parity_simps]
    rw [walkFlag, if_pos h', walkFlag, if_neg h, if_neg h,
      show (2 * k + 1 + 1) / 2 = 1 + (2 * k + 1) / 2 by omega, zpow_add, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs]

/-- The distance from the nearest integer. -/
theorem norm_coe_eq_min (y : ℝ) :
    ‖(y : UnitAddCircle)‖ = min (Int.fract y) (1 - Int.fract y) := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]

/-- The coordinates of the points over the place `y` on the way round a polygon, at the height `h`.
The corners are at the integers, and the centre is infinitely high. -/
noncomputable def overRim (y : ℝ) (h : ℝ≥0) : stdSimplex ℝ (Fin 3) :=
  have hy : ‖(y : UnitAddCircle)‖ ≤ 1 / 2 := by
    simpa using AddCircle.norm_le_half_period (x := (y : UnitAddCircle)) 1 one_ne_zero
  ⟨![(1 - 2 * ‖(y : UnitAddCircle)‖) / (1 + h), 2 * ‖(y : UnitAddCircle)‖ / (1 + h), h / (1 + h)],
    fun i => by
      fin_cases i
      · exact div_nonneg (by linarith) (by positivity)
      · show 0 ≤ 2 * ‖(y : UnitAddCircle)‖ / (1 + h)
        positivity
      · show (0 : ℝ) ≤ h / (1 + h)
        positivity, by
    simp only [Fin.sum_univ_three]
    show (1 - 2 * ‖(y : UnitAddCircle)‖) / (1 + h) + 2 * ‖(y : UnitAddCircle)‖ / (1 + h) +
      (h : ℝ) / (1 + h) = 1
    have : (1 : ℝ) + h ≠ 0 := by positivity
    field_simp
    ring⟩

/-- The coordinates depend only on the distance from the nearest corner. -/
theorem overRim_congr {y y' : ℝ} (h : ‖(y : UnitAddCircle)‖ = ‖(y' : UnitAddCircle)‖) (r : ℝ≥0) :
    overRim y r = overRim y' r := by
  simp only [overRim, h]

/-- The coordinates depend continuously on the place and the height. -/
theorem continuous_overRim : Continuous fun p : ℝ × ℝ≥0 => overRim p.1 p.2 := by
  have hn : Continuous fun p : ℝ × ℝ≥0 => ‖(p.1 : UnitAddCircle)‖ :=
    continuous_norm.comp ((AddCircle.continuous_mk' 1).comp continuous_fst)
  have hh : Continuous fun p : ℝ × ℝ≥0 => (p.2 : ℝ) := NNReal.continuous_coe.comp continuous_snd
  have h0 : ∀ p : ℝ × ℝ≥0, (1 : ℝ) + p.2 ≠ 0 := fun p => by positivity
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact (continuous_const.sub (continuous_const.mul hn)).div (continuous_const.add hh) h0
  · exact (continuous_const.mul hn).div (continuous_const.add hh) h0
  · exact hh.div (continuous_const.add hh) h0

/-- The integral part near a number. -/
theorem eventually_floor (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ ∨ x = ⌊x⌋ ∧ ⌊x⌋ = ⌊y⌋ + 1 := by
  filter_upwards [Ioo_mem_nhds (show (⌈x⌉ - 1 : ℝ) < x by linarith [Int.ceil_lt_add_one x])
    (Int.lt_floor_add_one x)] with y hy
  have h1 : ⌊y⌋ < ⌊x⌋ + 1 := Int.floor_lt.2 (by exact_mod_cast hy.2)
  have h2 : ⌈x⌉ - 1 ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast hy.1.le)
  rcases (Int.floor_le_ceil x).eq_or_lt with h | h
  · have e : x = ⌊x⌋ := le_antisymm (h ▸ Int.le_ceil x) (Int.floor_le x)
    exact (show ⌊y⌋ = ⌊x⌋ ∨ ⌊x⌋ = ⌊y⌋ + 1 by omega).imp_right fun h => ⟨e, h⟩
  · exact .inl (by omega)

/-- The point over the place `y` on the way round a polygon, at the height `h`. -/
noncomputable def overPolygon (x : X) (y : ℝ) (h : ℝ≥0) : FlagSpace s :=
  .point s (walkFlag s x ⌊2 * y⌋) (overRim y h)

variable {s}

/-- The point depends continuously on the place and the height. -/
theorem continuous_overPolygon [Finite X] (hs : ∀ x, s 0 (s 0 x) = x) (x : X) :
    Continuous fun p : ℝ × ℝ≥0 => overPolygon s x p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => FlagSpace.continuousAt_point
    continuous_overRim.continuousAt ?_
  have h2 : Continuous fun p : ℝ × ℝ≥0 => 2 * p.1 := by fun_prop
  filter_upwards [h2.continuousAt.eventually (eventually_floor (2 * p.1))] with q hq
  rcases hq with e | ⟨e, e'⟩
  · rw [e]
    exact .refl _
  · rw [e', walkFlag_add_one s hs]
    refine (SharesCells.step ?_ _).symm
    rcases Int.even_or_odd' ⌊2 * q.1⌋ with ⟨k, hk | hk⟩
    · have hp : p.1 = k + 1 / 2 := by
        rw [e', hk] at e
        push_cast at e
        linarith
      rw [if_pos (hk ▸ even_two_mul k)]
      show (1 - 2 * ‖(p.1 : UnitAddCircle)‖) / (1 + p.2) = 0
      rw [hp, norm_coe_eq_min, Int.fract_intCast_add]
      norm_num
    · have hp : p.1 = (k + 1 : ℤ) := by
        rw [e', hk] at e
        push_cast at e ⊢
        linarith
      rw [if_neg (by rw [hk]; simp [parity_simps])]
      show 2 * ‖(p.1 : UnitAddCircle)‖ / (1 + p.2) = 0
      rw [hp, norm_coe_eq_min, Int.fract_intCast]
      simp

/-- The flag over a place on the way round a polygon. -/
theorem walkFlag_floor (x : X) (y : ℝ) : walkFlag s x ⌊2 * y⌋ =
    if Int.fract y < 1 / 2 then s 0 (((s 0 * s 1) ^ ⌊y⌋) x) else ((s 0 * s 1) ^ ⌊y⌋) x := by
  have hy := Int.floor_add_fract y
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  split_ifs with h
  · rw [show ⌊2 * y⌋ = 2 * ⌊y⌋ from Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith),
      walkFlag, if_pos (even_two_mul _), Int.mul_ediv_cancel_left _ two_ne_zero]
  · rw [show ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 from
      Int.floor_eq_iff.2 (by push_cast; constructor <;> linarith), walkFlag,
      if_neg (by simp [parity_simps]), show (2 * ⌊y⌋ + 1) / 2 = ⌊y⌋ by omega]

/-- Coordinates over the way round a polygon tell the height and the distance from the nearest
corner. -/
theorem overRim_inj {y y' : ℝ} {h h' : ℝ≥0} : overRim y h = overRim y' h' ↔
    h = h' ∧ ‖(y : UnitAddCircle)‖ = ‖(y' : UnitAddCircle)‖ := by
  refine ⟨fun e => ?_, fun ⟨e, e'⟩ => e ▸ overRim_congr e' h⟩
  have e2 : (h : ℝ) / (1 + h) = h' / (1 + h') := congrFun (congrArg Subtype.val e) 2
  have hpos : (0 : ℝ) < 1 + h := by positivity
  have hpos' : (0 : ℝ) < 1 + h' := by positivity
  obtain rfl : h = h' := NNReal.coe_injective <| by
    rw [div_eq_div_iff hpos.ne' hpos'.ne'] at e2
    linarith
  have e1 : 2 * ‖(y : UnitAddCircle)‖ / (1 + h) = 2 * ‖(y' : UnitAddCircle)‖ / (1 + h) :=
    congrFun (congrArg Subtype.val e) 1
  rw [div_left_inj' hpos.ne', mul_right_inj' two_ne_zero] at e1
  exact ⟨rfl, e1⟩

/-- Points over the ways round polygons on one side, above the rims, are told by their places. -/
theorem eq_of_overPolygon_eq [Finite X] {σ : X → Bool} (h0 : ∀ x, s 0 (s 0 x) = x)
    (h1 : ∀ x, s 1 (s 1 x) = x) (hσ0 : ∀ x, σ (s 0 x) = !σ x) (hσ1 : ∀ x, σ (s 1 x) = !σ x)
    {x x' : X} (hx : σ x = σ x') {y y' : ℝ} {h h' : ℝ≥0} (hh : h ≠ 0)
    (e : overPolygon s x y h = overPolygon s x' y' h') :
    Int.fract y = Int.fract y' ∧ ((s 0 * s 1) ^ ⌊y⌋) x = ((s 0 * s 1) ^ ⌊y'⌋) x' := by
  obtain ⟨ez, hs⟩ := FlagSpace.point_eq_point_iff.1 e
  obtain ⟨rfl, e1⟩ := overRim_inj.1 ez
  have hpos : (0 : ℝ) < 1 + h := by positivity
  have hw : ∀ x, σ ((s 0 * s 1) x) = σ x := fun x => by simp [hσ0, hσ1]
  have hp := (Equiv.Perm.SameCycle.apply_eq_of_invariant hw ⟨⌊y⌋, rfl⟩ : σ x = _).symm
  have hp' := (Equiv.Perm.SameCycle.apply_eq_of_invariant hw ⟨⌊y'⌋, rfl⟩ : σ x' = _).symm
  have hz : (overRim y h).1 2 ≠ 0 := (div_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hh)) hpos).ne'
  have hz0 : (overRim y h).1 0 = 0 → min (Int.fract y) (1 - Int.fract y) = 1 / 2 := fun e => by
    have e : (1 - 2 * ‖(y : UnitAddCircle)‖) / (1 + h) = 0 := e
    rw [div_eq_zero_iff, or_iff_left hpos.ne', norm_coe_eq_min] at e
    linarith
  have hz1 : (overRim y h).1 1 = 0 → min (Int.fract y) (1 - Int.fract y) = 0 := fun e => by
    have e : 2 * ‖(y : UnitAddCircle)‖ / (1 + h) = 0 := e
    rw [div_eq_zero_iff, or_iff_left hpos.ne', norm_coe_eq_min] at e
    linarith
  rw [walkFlag_floor, walkFlag_floor] at hs
  rw [norm_coe_eq_min, norm_coe_eq_min] at e1
  generalize ((s 0 * s 1) ^ ⌊y⌋) x = p at *
  generalize ((s 0 * s 1) ^ ⌊y'⌋) x' = p' at *
  have hu := Int.fract_lt_one y
  have hu' := Int.fract_lt_one y'
  generalize Int.fract y = u at *
  generalize Int.fract y' = u' at *
  -- the side of the flags
  have hflag : ∀ (u : ℝ) p, σ p = σ x → σ (if u < 1 / 2 then s 0 p else p) =
      if u < 1 / 2 then !σ x else σ x := fun u p hp => by split_ifs <;> simp [hσ0, hp]
  have hF := hflag u p hp
  have hF' := hflag u' p' (hp'.trans hx.symm)
  by_cases huu : u = u'
  · subst huu
    refine ⟨rfl, ?_⟩
    have key : (if u < 1 / 2 then s 0 p' else p') = if u < 1 / 2 then s 0 p else p := by
      by_cases h00 : (overRim y h).1 0 = 0
      · refine (hs.eq_or_eq_of_forall_ne (i := 0) h0 fun j hj => ?_).resolve_right fun e => ?_
        · fin_cases j
          exacts [absurd rfl hj, fun e => by linarith [hz0 h00, hz1 e], hz]
        · have := congrArg σ e
          rw [hF', hσ0, hF] at this
          simp at this
      · refine (hs.eq_or_eq_of_forall_ne (i := 1) h1 fun j hj => ?_).resolve_right fun e => ?_
        · fin_cases j
          exacts [h00, absurd rfl hj, hz]
        · have := congrArg σ e
          rw [hF', hσ1, hF] at this
          simp at this
    split_ifs at key
    exacts [((s 0).injective key).symm, key.symm]
  · have hone : u' = 1 - u := by grind
    have e := hs.eq_of_forall_ne fun j => by
      fin_cases j
      · exact fun e => huu (by have := hz0 e; grind)
      · exact fun e => huu (by have := hz1 e; grind)
      · exact hz
    rw [e, hF'] at hF
    split_ifs at hF
    · exact absurd (by linarith) huu
    · simp at hF
    · simp at hF
    · exact absurd (by linarith) huu

/-- The point over the place `y` of the arch over the way round a polygon between the places `a` and
`b`. -/
noncomputable def arch (s : Fin 3 → Equiv.Perm X) (x : X) (a b y : ℝ) : FlagSpace s :=
  overPolygon s x y (Real.toNNReal ((y - a) * (b - y)))

/-- An arch has two ends. -/
theorem arch_comm (x : X) (a b y : ℝ) : arch s x a b y = arch s x b a y :=
  congrArg (fun h => overPolygon s x y (Real.toNNReal h)) (by ring)

/-- Arches over nested or disjoint parts of the way round a polygon do not meet. -/
theorem height_ne_of_unlinked {a b c d y : ℝ} (hy : y ∈ uIcc a b) (hy' : y ∈ uIcc c d)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (h : c ∈ uIoo a b ↔ d ∈ uIoo a b) :
    (y - a) * (b - y) ≠ (y - c) * (d - y) := by
  have e : ∀ a b : ℝ, (y - a) * (b - y) = (y - b) * (a - y) := fun a b => by ring
  wlog hab : a ≤ b generalizing a b
  · rw [e a]
    exact this (uIcc_comm a b ▸ hy) hcb hca hdb hda (uIoo_comm a b ▸ h) (le_of_not_ge hab)
  wlog hcd : c ≤ d generalizing c d
  · rw [e c]
    exact this (uIcc_comm c d ▸ hy') hda hdb hca hcb h.symm (le_of_not_ge hcd)
  rw [uIcc_of_le hab] at hy
  rw [uIcc_of_le hcd] at hy'
  rw [uIoo_of_le hab] at h
  -- the product of the distances from the ends is greater over the larger part
  have key : ∀ {a b c d : ℝ}, c ≤ y → y ≤ d → a < c → d < b →
      (y - c) * (d - y) < (y - a) * (b - y) := fun h₁ h₂ h₃ h₄ =>
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases hc : c ∈ Ioo a b
  · exact (key hy'.1 hy'.2 hc.1 (h.1 hc).2).ne'
  · have hd := mt h.2 hc
    refine (key hy.1 hy.2 (hca.lt_of_le (not_lt.1 fun h => hc ⟨h, ?_⟩))
      (hdb.symm.lt_of_le (not_lt.1 fun h => hd ⟨?_, h⟩))).ne
    · exact hcb.lt_of_le (hy'.1.trans hy.2)
    · exact hda.symm.lt_of_le (hy.1.trans hy'.2)

end Links5
