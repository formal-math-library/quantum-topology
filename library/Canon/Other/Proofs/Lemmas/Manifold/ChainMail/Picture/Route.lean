import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Arch
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Leg

/-!
# The routes of the legs

A leg that ends on the left of its pair rises to a tilted disc below the arch; one that ends on
the right rises, goes over the arch and comes down to the same disc from above. Two routes meet
only in the disc of their pair.

## Main definitions

* `Canon.ChainMail.routePoint`: the point of a route, from `s = 1` at the block to `s = 2` in the
  disc of the pair.

## Main results

* `Canon.ChainMail.routePoint_two`, `Canon.ChainMail.routePoint_inj`.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The height of the centres of the discs in which the pairs are joined. -/
def joinHeight : ℝ := stepStart L'.length + 1

/-- The height of the centres of the arches. -/
def archHeight : ℝ := stepStart L'.length + 16

/-- The horizontal place of the centre of the arch over the leg that ends at the place `p`. -/
def archCentre (p : ℕ) : ℝ := 16 * (2 * (p / 2 : ℕ) + 1 / 2)

/-- The radius of the arch over a point with the disc coordinate `u` at the place `p`. -/
def archRadius (p : ℕ) (u : ℝ) : ℝ := if p % 2 = 0 then 8 - u else 8 + u

/-- The parameter of the arch on a route over the arch. -/
def routeParameter (x : β) (s u v : ℝ) : ℝ :=
  (2 - s) * ((archHeight L' - legHeight (holeOf L x) 1 u) / archRadius (L'.idxOf x) u) +
    (s - 1) * (-(archHeight L' - joinHeight L' - v / 4) / archRadius (L'.idxOf x) u)

/-- The point of the route of a leg at the share `s - 1` of the way, with the disc coordinates
`(u, v)`. -/
def routePoint (x : β) (s u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if L'.idxOf x % 2 = 0 then
    legPoint L L' x ((2 - s) * legHeight (holeOf L x) 1 u + (s - 1) * (joinHeight L' + v / 4)) u v
  else if 1 ≤ routeParameter L L' x s u v then
    legPoint L L' x (archHeight L' - archRadius (L'.idxOf x) u * routeParameter L L' x s u v) u v
  else
    archPoint (archCentre (L'.idxOf x)) (archHeight L') (archRadius (L'.idxOf x) u) v
      (routeParameter L L' x s u v)

variable {L L'}

theorem legHeight_one_mem (k : Fin 4) {u : ℝ} (hu : |u| ≤ 1 / 8) :
    legHeight k 1 u ∈ Icc (3 / 2 : ℝ) (9 / 2) := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hu
  fin_cases k <;> simp [legHeight] <;> constructor <;> linarith

theorem archRadius_mem (p : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 8) :
    archRadius p u ∈ Icc (63 / 8 : ℝ) (65 / 8) := by
  obtain ⟨h₀, h₁⟩ := abs_le.1 hu
  unfold archRadius
  split_ifs <;> constructor <;> linarith

omit [DecidableEq β] in
theorem twentyFive_le_stepStart (k : ℕ) : 25 ≤ stepStart k := by
  simp [stepStart]

variable (hp : L.Perm L')
include hp

/-- Above the last step a leg is a straight line at its last place. -/
theorem legPoint_final (x : β) {h : ℝ} (hh : stepStart L'.length ≤ h) (u v : ℝ) :
    legPoint L L' x h u v = !₂[16 * (L'.idxOf x : ℝ) + u, h, v] := by
  have h25 := twentyFive_le_stepStart L'.length
  obtain ⟨m, h₀, h₁⟩ : ∃ m : ℕ, stepStart m ≤ h ∧ h < stepStart m + 1 :=
    ⟨⌊h - 25⌋₊, by simp only [stepStart]; linarith [Nat.floor_le (show 0 ≤ h - 25 by linarith)],
      by simp only [stepStart]; linarith [Nat.lt_floor_add_one (h - 25)]⟩
  have hm : L'.length ≤ m := by
    have : (L'.length : ℝ) < m + 1 := by simp only [stepStart] at *; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have eX : legCentre L L' x h = 16 * (L'.idxOf x : ℝ) := by
    rw [legCentre_of_mem_step hp x h₀ h₁, slot_of_length_le hp hm,
      slot_of_length_le hp (by omega : L'.length ≤ m + 1)]
    ring
  have eZ : legLift L L' x h = 0 := by
    rw [legLift_of_mem_step x h₀ h₁, if_neg]
    rintro ⟨hlt, -⟩
    omega
  have ew : legScale L x h = 1 := by
    rw [legScale, uprightShare, smoothTransition.one_of_one_le (by linarith)]
    ring
  simp [legPoint, eX, eZ, ew]

omit hp [DecidableEq β] in
theorem idxOf_eq_centre (p : ℕ) (u : ℝ) :
    16 * (p : ℝ) + u = archCentre p + (if p % 2 = 0 then -1 else 1) * archRadius p u := by
  have h : (p : ℝ) = 2 * (p / 2 : ℕ) + (p % 2 : ℕ) := by
    exact_mod_cast (Nat.div_add_mod p 2).symm
  rw [archCentre, archRadius, h]
  rcases Nat.mod_two_eq_zero_or_one p with e | e <;> rw [e] <;> norm_num <;> ring

/-- A point high up on a leg on the left of its pair is a point of the left branch of the arch. -/
theorem legPoint_eq_archPoint_left {x : β} (hx : L'.idxOf x % 2 = 0) {h u v : ℝ}
    (hu : |u| ≤ 1 / 8) (h₀ : stepStart L'.length ≤ h)
    (h₁ : h ≤ archHeight L' - archRadius (L'.idxOf x) u) :
    legPoint L L' x h u v = archPoint (archCentre (L'.idxOf x)) (archHeight L')
      (archRadius (L'.idxOf x) u) v (-((archHeight L' - h) / archRadius (L'.idxOf x) u)) := by
  set r := archRadius (L'.idxOf x) u with hr
  have hr0 : 0 < r := by linarith [(archRadius_mem (L'.idxOf x) hu).1]
  have ht : -((archHeight L' - h) / r) ≤ -1 := neg_le_neg ((one_le_div hr0).2 (by linarith))
  rw [legPoint_final hp x h₀, archPoint, archTurn_of_le_neg_one ht, archRise_of_le_neg_one ht,
    idxOf_eq_centre, if_pos hx, ← hr]
  ext i
  fin_cases i <;> simp
  field_simp
  ring

/-- A point high up on a leg on the right of its pair is a point of the right branch. -/
theorem legPoint_eq_archPoint_right {x : β} (hx : L'.idxOf x % 2 ≠ 0) {t u v : ℝ} (ht : 1 ≤ t)
    (h₀ : stepStart L'.length ≤ archHeight L' - archRadius (L'.idxOf x) u * t) :
    legPoint L L' x (archHeight L' - archRadius (L'.idxOf x) u * t) u v =
      archPoint (archCentre (L'.idxOf x)) (archHeight L') (archRadius (L'.idxOf x) u) v t := by
  rw [legPoint_final hp x h₀, archPoint, archTurn_of_one_le ht, archRise_of_one_le ht,
    idxOf_eq_centre, if_neg hx]
  ext i
  fin_cases i <;> simp
  ring

omit hp in
/-- At its end a route is in the disc of its pair. -/
theorem routePoint_two_left {x : β} (hx : L'.idxOf x % 2 = 0) (u v : ℝ) :
    routePoint L L' x 2 u v = legPoint L L' x (joinHeight L' + v / 4) u v := by
  rw [routePoint, if_pos hx]
  norm_num

/-- The two routes of a pair end in one point where the disc coordinates are mirrored. -/
theorem routePoint_two {x y : β} (hx : L'.idxOf x % 2 = 0)
    (hy : L'.idxOf y = L'.idxOf x + 1) {u v : ℝ} (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    routePoint L L' y 2 (-u) v = routePoint L L' x 2 u v := by
  have hu' : |-u| ≤ 1 / 8 := by rwa [abs_neg]
  have hy2 : L'.idxOf y % 2 ≠ 0 := by omega
  have ec : archCentre (L'.idxOf y) = archCentre (L'.idxOf x) := by
    simp only [archCentre, show L'.idxOf y / 2 = L'.idxOf x / 2 by omega]
  have er : archRadius (L'.idxOf y) (-u) = archRadius (L'.idxOf x) u := by
    simp [archRadius, hy2, hx, sub_eq_add_neg]
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hu
  obtain ⟨v0, v1⟩ := abs_le.1 hv
  have et : routeParameter L L' y 2 (-u) v =
      -((archHeight L' - (joinHeight L' + v / 4)) / archRadius (L'.idxOf x) u) := by
    rw [routeParameter, er]
    ring
  have hneg : routeParameter L L' y 2 (-u) v < 1 := by
    rw [et]
    have : 0 < (archHeight L' - (joinHeight L' + v / 4)) / archRadius (L'.idxOf x) u :=
      div_pos (by simp only [archHeight, joinHeight]; linarith) (by linarith)
    linarith
  rw [routePoint_two_left hx, routePoint, if_neg hy2, if_neg (not_le.2 hneg), ec, er, et]
  exact (legPoint_eq_archPoint_left hp hx hu (by simp only [joinHeight]; linarith)
    (by simp only [archHeight, joinHeight]; linarith)).symm

omit hp [DecidableEq β] in
/-- A point of an arch lies within its radius of the middle. -/
theorem abs_archPoint_sub_le (c H : ℝ) {r : ℝ} (hr : 0 ≤ r) (v t : ℝ) :
    |archPoint c H r v t 0 - c| ≤ r := by
  simp only [archPoint, Matrix.cons_val_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr (abs_archTurn_le t)

omit hp in
/-- A point of a route is a point of a leg between its start and its last height, or lies on the
arch of a right route, above the join and before the right branch. -/
theorem routePoint_cases {x : β} {s u v : ℝ} (hs : s ∈ Icc (1 : ℝ) 2)
    (hu : |u| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) :
    (∃ h, legHeight (holeOf L x) 1 u ≤ h ∧
        routePoint L L' x s u v = legPoint L L' x h u v ∧
        (L'.idxOf x % 2 = 0 → h ≤ joinHeight L' + v / 4 ∧
          h = (2 - s) * legHeight (holeOf L x) 1 u + (s - 1) * (joinHeight L' + v / 4)) ∧
        (L'.idxOf x % 2 ≠ 0 → 1 ≤ routeParameter L L' x s u v ∧
          h = archHeight L' - archRadius (L'.idxOf x) u * routeParameter L L' x s u v)) ∨
      (L'.idxOf x % 2 ≠ 0 ∧ routeParameter L L' x s u v < 1 ∧
        -((archHeight L' - (joinHeight L' + v / 4)) / archRadius (L'.idxOf x) u) ≤
          routeParameter L L' x s u v ∧
        stepStart L'.length ≤ routePoint L L' x s u v 1 ∧
        routePoint L L' x s u v = archPoint (archCentre (L'.idxOf x)) (archHeight L')
          (archRadius (L'.idxOf x) u) v (routeParameter L L' x s u v)) := by
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨l0, l1⟩ := legHeight_one_mem (holeOf L x) hu
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hu
  obtain ⟨v0, v1⟩ := abs_le.1 hv
  have h25 := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  by_cases hx : L'.idxOf x % 2 = 0
  · refine .inl ⟨_, ?_, by rw [routePoint, if_pos hx], fun _ => ⟨?_, rfl⟩, fun h => absurd hx h⟩
    · nlinarith
    · nlinarith
  set r := archRadius (L'.idxOf x) u with hr
  set a := (archHeight L' - legHeight (holeOf L x) 1 u) / r with ha
  set b := (archHeight L' - (joinHeight L' + v / 4)) / r with hb
  have et : routeParameter L L' x s u v = (2 - s) * a - (s - 1) * b := by
    rw [routeParameter, ← hr, ha, hb]
    ring
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hr0.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hr0.le
  by_cases ht : 1 ≤ routeParameter L L' x s u v
  · refine .inl ⟨_, ?_, by rw [routePoint, if_neg hx, if_pos ht], fun h => absurd h hx,
      fun _ => ⟨ht, rfl⟩⟩
    have hle : routeParameter L L' x s u v ≤ a := by rw [et]; nlinarith
    have : r * a = archHeight L' - legHeight (holeOf L x) 1 u := mul_div_cancel₀ _ hr0.ne'
    nlinarith
  have hge : -b ≤ routeParameter L L' x s u v := by rw [et]; nlinarith
  refine .inr ⟨hx, not_le.1 ht, hge, ?_, by rw [routePoint, if_neg hx, if_neg ht]⟩
  rw [routePoint, if_neg hx, if_neg ht]
  set t := routeParameter L L' x s u v
  have key : stepStart L'.length ≤ archHeight L' + r * archRise t := by
    rcases le_or_gt t (-1) with h | h
    · rw [archRise_of_le_neg_one h]
      have : r * b = archHeight L' - (joinHeight L' + v / 4) := mul_div_cancel₀ _ hr0.ne'
      nlinarith
    · have : -1 ≤ archRise t := by
        have hg := abs_le.1 (abs_archTurn_le t)
        rw [archRise]
        nlinarith [mul_le_mul_of_nonneg_left (show |t| ≤ 1 from abs_le.2 ⟨h.le, (not_le.1 ht).le⟩)
          (abs_nonneg (archTurn t)), abs_mul (archTurn t) t, le_abs_self (archTurn t * t),
          abs_archTurn_le t]
      nlinarith
  simpa [archPoint] using key

/-- A leg point and a point on an arch. -/
private theorem legPoint_routePoint_inj {x y : β}
    {s s' u u' v v' h : ℝ} (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) (hv : |v| ≤ 1 / 8)
    (hv' : |v'| ≤ 1 / 8) (e₁ : routePoint L L' x s u v = legPoint L L' x h u v)
    (ev : L'.idxOf x % 2 = 0 → h ≤ joinHeight L' + v / 4 ∧
      h = (2 - s) * legHeight (holeOf L x) 1 u + (s - 1) * (joinHeight L' + v / 4))
    (od : L'.idxOf x % 2 ≠ 0 → 1 ≤ routeParameter L L' x s u v ∧
      h = archHeight L' - archRadius (L'.idxOf x) u * routeParameter L L' x s u v)
    (hy2 : L'.idxOf y % 2 ≠ 0) (ht' : routeParameter L L' y s' u' v' < 1)
    (hb' : -((archHeight L' - (joinHeight L' + v' / 4)) / archRadius (L'.idxOf y) u') ≤
      routeParameter L L' y s' u' v')
    (hg' : stepStart L'.length ≤ routePoint L L' y s' u' v' 1)
    (e₁' : routePoint L L' y s' u' v' = archPoint (archCentre (L'.idxOf y)) (archHeight L')
      (archRadius (L'.idxOf y) u') v' (routeParameter L L' y s' u' v'))
    (e : routePoint L L' x s u v = routePoint L L' y s' u' v') :
    (x = y ∧ s = s' ∧ u = u' ∧ v = v') ∨
      (L'.idxOf x / 2 = L'.idxOf y / 2 ∧ x ≠ y ∧ s = 2 ∧ s' = 2 ∧ u' = -u ∧ v' = v) := by
  have hh : stepStart L'.length ≤ h := by
    rw [← e, e₁] at hg'
    simpa [legPoint] using hg'
  rw [e₁, e₁'] at e
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf y) hu'
  have a := abs_le.1 (abs_archPoint_sub_le (archCentre (L'.idxOf y)) (archHeight L')
    (r := archRadius (L'.idxOf y) u') (by linarith) v' (routeParameter L L' y s' u' v'))
  rw [← e, legPoint_final hp x hh, archCentre] at a
  simp only [Matrix.cons_val_zero] at a
  obtain ⟨u0, u1⟩ := abs_le.1 hu
  have hpq : L'.idxOf x / 2 = L'.idxOf y / 2 := by
    by_contra hne
    have hx' : (L'.idxOf x : ℝ) = 2 * (L'.idxOf x / 2 : ℕ) + (L'.idxOf x % 2 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (L'.idxOf x) 2).symm
    have : ((L'.idxOf x % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
    have : (0 : ℝ) ≤ (L'.idxOf x % 2 : ℕ) := Nat.cast_nonneg _
    rcases lt_or_gt_of_ne hne with h | h
    · have : ((L'.idxOf x / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf y / 2 : ℕ) := by exact_mod_cast h
      linarith
    · have : ((L'.idxOf y / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf x / 2 : ℕ) := by exact_mod_cast h
      linarith
  have ec : archCentre (L'.idxOf x) = archCentre (L'.idxOf y) := by
    simp only [archCentre, hpq]
  obtain ⟨q0, q1⟩ := archRadius_mem (L'.idxOf x) hu
  obtain ⟨v0, v1⟩ := abs_le.1 hv
  by_cases hx2 : L'.idxOf x % 2 = 0
  · obtain ⟨hle, hform⟩ := ev hx2
    rw [legPoint_eq_archPoint_left hp hx2 hu hh (by
      simp only [archHeight, joinHeight] at *; linarith), ec] at e
    obtain ⟨er, evv, et⟩ := archPoint_inj (by linarith) (by linarith) e
    subst evv
    simp only [archRadius, hx2, hy2, if_true, if_false] at er
    have eu : u' = -u := by linarith
    subst eu
    have hr : archRadius (L'.idxOf y) (-u) = archRadius (L'.idxOf x) u := by
      simp [archRadius, hy2, hx2, sub_eq_add_neg]
    rw [← et, hr, neg_le_neg_iff, div_le_div_iff_of_pos_right (by linarith)] at hb'
    have heq : h = joinHeight L' + v / 4 := by linarith
    refine .inr ⟨hpq, fun exy => hy2 (exy ▸ hx2), ?_, ?_, rfl, rfl⟩
    · obtain ⟨-, l1⟩ := legHeight_one_mem (holeOf L x) hu
      have : joinHeight L' = stepStart L'.length + 1 := rfl
      nlinarith [twentyFive_le_stepStart L'.length]
    · have l1 := (legHeight_one_mem (holeOf L y) hu').2
      rw [heq, routeParameter, hr] at et
      field_simp at et
      simp only [archHeight, joinHeight] at et
      nlinarith [twentyFive_le_stepStart L'.length]
  · obtain ⟨h1, hform⟩ := od hx2
    rw [hform, legPoint_eq_archPoint_right hp hx2 h1 (hform ▸ hh), ec] at e
    obtain ⟨-, -, et⟩ := archPoint_inj (by linarith) (by linarith) e
    linarith

variable (hn : L'.Nodup)
include hn

/-- Equal points of two routes agree, or are the two ends in the disc of one pair. -/
theorem routePoint_inj {x y : β} (hx : x ∈ L) (hy : y ∈ L) {s s' u u' v v' : ℝ}
    (hs : s ∈ Icc (1 : ℝ) 2) (hs' : s' ∈ Icc (1 : ℝ) 2) (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8)
    (hv : |v| ≤ 1 / 8) (hv' : |v'| ≤ 1 / 8)
    (e : routePoint L L' x s u v = routePoint L L' y s' u' v') :
    (x = y ∧ s = s' ∧ u = u' ∧ v = v') ∨
      (L'.idxOf x / 2 = L'.idxOf y / 2 ∧ x ≠ y ∧ s = 2 ∧ s' = 2 ∧ u' = -u ∧ v' = v) := by
  have h25 := twentyFive_le_stepStart L'.length
  have hJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have final : ∀ {x y : β}, x ∈ L → L'.idxOf x = L'.idxOf y → x = y := fun hx e =>
    (List.idxOf_inj (hp.mem_iff.1 hx)).1 e
  have param : ∀ {x : β} {s s' u v : ℝ}, |u| ≤ 1 / 8 → |v| ≤ 1 / 8 →
      routeParameter L L' x s u v = routeParameter L L' x s' u v → s = s' := by
    intro x s s' u v hu hv e
    obtain ⟨r0, -⟩ := archRadius_mem (L'.idxOf x) hu
    obtain ⟨-, l1⟩ := legHeight_one_mem (holeOf L x) hu
    obtain ⟨v0, v1⟩ := abs_le.1 hv
    simp only [routeParameter] at e
    field_simp at e
    nlinarith
  rcases routePoint_cases (L := L) (L' := L') (x := x) hs hu hv with
    ⟨h, hh, e₁, ev, od⟩ | ⟨hx2, ht, hb, hg, e₁⟩ <;>
    rcases routePoint_cases (L := L) (L' := L') (x := y) hs' hu' hv' with
      ⟨h', hh', e₁', ev', od'⟩ | ⟨hy2, ht', hb', hg', e₁'⟩
  · rw [e₁, e₁'] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := legPoint_inj hp hn hx hy
      ((legHeight_one_mem _ hu).1.trans hh) hu hu' hv hv' e
    refine .inl ⟨rfl, ?_, rfl, rfl⟩
    obtain ⟨-, l1⟩ := legHeight_one_mem (holeOf L x) hu
    obtain ⟨v0, v1⟩ := abs_le.1 hv
    by_cases hx2 : L'.idxOf x % 2 = 0
    · have := (ev hx2).2.symm.trans (ev' hx2).2
      nlinarith
    · refine param (x := x) hu hv ?_
      have := (od hx2).2.symm.trans (od' hx2).2
      nlinarith [(archRadius_mem (L'.idxOf x) hu).1]
  · exact legPoint_routePoint_inj hp hu hu' hv hv' e₁ ev od hy2 ht' hb' hg' e₁' e
  · exact (legPoint_routePoint_inj hp hu' hu hv' hv e₁' ev' od' hx2 ht hb hg e₁ e.symm).imp
      (fun ⟨a, b, c, d⟩ => ⟨a.symm, b.symm, c.symm, d.symm⟩)
      fun ⟨a, b, c, d, f, g⟩ => ⟨a.symm, b.symm, d, c, by linarith, g.symm⟩
  · rw [e₁, e₁'] at e
    have a := abs_le.1 (abs_archPoint_sub_le (archCentre (L'.idxOf x)) (archHeight L')
      (r := archRadius (L'.idxOf x) u) (by linarith [(archRadius_mem (L'.idxOf x) hu).1]) v
      (routeParameter L L' x s u v))
    have b := abs_le.1 (abs_archPoint_sub_le (archCentre (L'.idxOf y)) (archHeight L')
      (r := archRadius (L'.idxOf y) u') (by linarith [(archRadius_mem (L'.idxOf y) hu').1]) v'
      (routeParameter L L' y s' u' v'))
    rw [e] at a
    have hpq : L'.idxOf x / 2 = L'.idxOf y / 2 := by
      have := (archRadius_mem (L'.idxOf x) hu).2
      have := (archRadius_mem (L'.idxOf y) hu').2
      by_contra hne
      simp only [archCentre] at a b
      rcases lt_or_gt_of_ne hne with h | h
      · have : ((L'.idxOf x / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf y / 2 : ℕ) := by exact_mod_cast h
        linarith
      · have : ((L'.idxOf y / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf x / 2 : ℕ) := by exact_mod_cast h
        linarith
    obtain rfl : x = y := final hx (by omega)
    obtain ⟨er, ev, et⟩ := archPoint_inj (by linarith [(archRadius_mem (L'.idxOf x) hu).1])
      (by linarith [(archRadius_mem (L'.idxOf x) hu').1]) e
    obtain rfl : u = u' := by
      simp only [archRadius, hx2, if_false] at er
      linarith
    subst ev
    exact .inl ⟨rfl, param (x := x) hu hv et, rfl, rfl⟩

end Canon.ChainMail

end
