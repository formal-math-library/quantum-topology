/-
The loop of a word followed by a motion of a pair, seen from the axis.
-/
import Canon.Lemmas.SkeinStructure.TorusLoops.Switch.Shapes
import Canon.Lemmas.SkeinStructure.TorusLoops.Switch.Slots

/-!
# A word followed by a pair path, seen from the axis

The axis is the slot `0`.  In the last unit of depth it rests at the origin, so that the other
points are seen from it in their logarithmic polar coordinates.

## Main definitions

* `SkeinStructure.TorusLoops.Switch.pairCoord`: the height and direction of a moving point.
* `SkeinStructure.TorusLoops.Switch.windowAngle`: the angle at the coordinate `θ` of the window.

## Main results

* `SkeinStructure.TorusLoops.Switch.rel_eq_of_pair`: the point seen in the last unit of depth.
* `SkeinStructure.TorusLoops.Switch.isTorusWidth_pairLoop`: a width which fits the picture.
-/

open Braid Set
open SkeinStructure.CrossingWindow (radius six_le_radius)

noncomputable section

namespace SkeinStructure.TorusLoops.Switch

variable {n : ℕ} {o : Fin n} {i : Fin (n - 1)} {π : Equiv.Perm (Fin n)}
  {v : List (Fin (n - 1) × Bool)} {X V : ℝ → ℝ} {τ : ℝ}

/-- The height and the direction of a point of a pair path. -/
def pairCoord (i : Fin (n - 1)) (X V : ℝ → ℝ) (k : Fin n) (s : ℝ) : ℝ × ℝ :=
  if k.val = i.val + 1 then (midLog i + V s, X s)
  else if k.val = i.val then (midLog i - V s, -X s)
  else (Real.log k.val, 0)

/-- The upper slot. -/
theorem pairCoord_upper {k : Fin n} (hk : k.val = i.val + 1) (X V : ℝ → ℝ) (s : ℝ) :
    pairCoord i X V k s = (midLog i + V s, X s) :=
  if_pos hk

/-- The lower slot. -/
theorem pairCoord_lower {k : Fin n} (hk : k.val = i.val) (X V : ℝ → ℝ) (s : ℝ) :
    pairCoord i X V k s = (midLog i - V s, -X s) := by
  rw [pairCoord, if_neg (by omega), if_pos hk]

/-- The other slots. -/
theorem pairCoord_other {k : Fin n} (hk : k.val ≠ i.val) (hk' : k.val ≠ i.val + 1) (X V : ℝ → ℝ)
    (s : ℝ) : pairCoord i X V k s = (Real.log k.val, 0) := by
  rw [pairCoord, if_neg hk', if_neg hk]

/-- A point other than the origin from its coordinates. -/
theorem conj_pairPath {k : Fin n} (hk : k.val ≠ 0) (s : ℝ) :
    (starRingEnd ℂ) (pairPath i X V k s) = (Real.exp (pairCoord i X V k s).1 : ℂ) *
      (Circle.exp (pairCoord i X V k s).2 : ℂ) := by
  have hp : ∀ h x : ℝ, (starRingEnd ℂ) (pairPoint h x) =
      (Real.exp h : ℂ) * (Circle.exp x : ℂ) := fun h x => by
    rw [pairPoint, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.exp_neg, inv_inv]
  by_cases h1 : k.val = i.val + 1
  · rw [pairPath_upper h1, pairCoord_upper h1, hp]
  by_cases h2 : k.val = i.val
  · rw [pairPath_lower h2, pairCoord_lower h2, hp]
  rw [pairPath_other h2 h1, pairCoord_other h2 h1, Complex.conj_natCast,
    Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero hk)]
  simp

/-- The depth at an angle. -/
def depth (v : List (Fin (n - 1) × Bool)) (φ : ℝ) : ℝ :=
  (v.length + 1) * (φ / (2 * Real.pi))

/-- The angle of the middle of the window. -/
def centreAngle (v : List (Fin (n - 1) × Bool)) : ℝ :=
  2 * Real.pi * (v.length + 1 / 2) / (v.length + 1)

/-- The angle taken by a unit of the coordinate of the window. -/
def angleScale (v : List (Fin (n - 1) × Bool)) : ℝ :=
  2 * Real.pi * windowScale / (v.length + 1)

/-- The angle at the coordinate `θ` of the window. -/
def windowAngle (v : List (Fin (n - 1) × Bool)) (θ : ℝ) : ℝ :=
  centreAngle v + angleScale v * θ

/-- The scale of the angles is positive. -/
theorem angleScale_pos (v : List (Fin (n - 1) × Bool)) : 0 < angleScale v := by
  have := windowScale_pos.1
  unfold angleScale
  positivity

/-- The depth at the coordinate `θ`. -/
theorem depth_windowAngle (v : List (Fin (n - 1) × Bool)) (θ : ℝ) :
    depth v (windowAngle v θ) = v.length + (1 / 2 + windowScale * θ) := by
  rw [depth, windowAngle, centreAngle, angleScale]
  field_simp
  ring

/-- The coordinate at an angle. -/
theorem windowTime_depth_sub (v : List (Fin (n - 1) × Bool)) (φ : ℝ) :
    windowTime (depth v φ - v.length) = (φ - centreAngle v) / angleScale v := by
  have := windowScale_pos.1
  rw [windowTime, depth, centreAngle, angleScale]
  field_simp
  ring

/-- The angles of a window lie in the first turn. -/
theorem windowAngle_mem (v : List (Fin (n - 1) × Bool)) {θ : ℝ} (hθ : |θ| ≤ radius + 1) :
    windowAngle v θ ∈ Icc 0 (2 * Real.pi) ∧ (v.length : ℝ) ≤ depth v (windowAngle v θ) := by
  obtain ⟨h1, h2⟩ := depth_mem hθ
  have hd := depth_windowAngle v θ
  have hpos : (0 : ℝ) < v.length + 1 := by positivity
  have he : windowAngle v θ = depth v (windowAngle v θ) * (2 * Real.pi) / (v.length + 1) := by
    rw [depth]
    field_simp
  refine ⟨⟨?_, ?_⟩, by rw [hd]; linarith⟩
  · rw [he, hd]
    exact div_nonneg (mul_nonneg (by linarith [(Nat.cast_nonneg v.length : (0 : ℝ) ≤ v.length)])
      Real.two_pi_pos.le) hpos.le
  · rw [he, hd, div_le_iff₀ hpos]
    nlinarith [Real.two_pi_pos]

/-- A window takes less than a turn. -/
theorem two_mul_angleScale_mul_lt (v : List (Fin (n - 1) × Bool)) :
    2 * (angleScale v * (radius + 1)) < 2 * Real.pi := by
  have := six_le_radius
  have hpos : (1 : ℝ) ≤ v.length + 1 := by simp
  have h : angleScale v * (radius + 1) = 2 * Real.pi / (6 * (v.length + 1)) := by
    rw [angleScale, windowScale]
    field_simp
  rw [h, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [Real.two_pi_pos]

/-- A loop along paths seen from the axis on the first turn. -/
theorem rel_pathLoop {p : Fin n → ℝ → ℂ} {Λ : ℝ} (hp : IsBraidPath π p Λ) (a : Fin n) {φ : ℝ}
    (hφ : φ ∈ Icc 0 (2 * Real.pi)) :
    rel o (pathLoopR π p Λ) (pathLoopZ π p Λ) a φ =
      (starRingEnd ℂ) (p a (Λ * (φ / (2 * Real.pi))) - p o (Λ * (φ / (2 * Real.pi)))) := by
  apply Complex.ext <;>
    simp [rel, pathLoopR_of_mem_Icc hp _ hφ, pathLoopZ_of_mem_Icc hp _ hφ]

/-- The axis rests at the origin after a word which fixes it. -/
theorem pairPath_axis (hi : 0 < i.val) (ho : o.val = 0) (s : ℝ) : pairPath i X V o s = 0 := by
  rw [pairPath_other (by omega) (by omega), ho, Nat.cast_zero]

/-- The slot of a point other than the axis is not the origin. -/
theorem strandPerm_val_ne_zero (hv : strandPerm v o = o) (ho : o.val = 0) {a : Fin n}
    (ha : a ≠ o) : (strandPerm v a).val ≠ 0 := fun h =>
  ha ((strandPerm v).injective ((Fin.ext (h.trans ho.symm) : strandPerm v a = o).trans hv.symm))

/-- **The last unit of depth seen from the axis.**  There a point is seen at the height and in
the direction of its coordinates. -/
theorem rel_eq_of_pair (hq : IsBraidPath π (wordPath v i X V) (v.length + 1)) (hi : 0 < i.val)
    (ho : o.val = 0) (hv : strandPerm v o = o) {a : Fin n} (ha : a ≠ o) {φ : ℝ}
    (hφ : φ ∈ Icc 0 (2 * Real.pi)) (hd : (v.length : ℝ) ≤ depth v φ) :
    rel o (pathLoopR π (wordPath v i X V) (v.length + 1))
        (pathLoopZ π (wordPath v i X V) (v.length + 1)) a φ =
      (Real.exp (pairCoord i X V (strandPerm v a) (depth v φ - v.length)).1 : ℂ) *
        (Circle.exp (pairCoord i X V (strandPerm v a) (depth v φ - v.length)).2 : ℂ) := by
  rw [rel_pathLoop hq a hφ, ← depth, wordPath_of_ge a hd, wordPath_of_ge o hd, hv,
    pairPath_axis hi ho, sub_zero, conj_pairPath (strandPerm_val_ne_zero hv ho ha)]

/-- Before the last unit the loop is seen as that of the word. -/
theorem rel_eq_of_word (hq : IsBraidPath π (wordPath v i X V) (v.length + 1)) (hi : 0 < i.val)
    (h : IsPairShape i X V τ) (a : Fin n) {φ : ℝ} (hφ : φ ∈ Icc 0 (2 * Real.pi))
    (hd : depth v φ ≤ v.length) :
    rel o (pathLoopR π (wordPath v i X V) (v.length + 1))
        (pathLoopZ π (wordPath v i X V) (v.length + 1)) a φ =
      rel o (pathLoopR (strandPerm v) (strand v) (v.length + 1))
        (pathLoopZ (strandPerm v) (strand v) (v.length + 1)) a φ := by
  rw [rel_pathLoop hq a hφ, rel_pathLoop (isBraidPath_strand v (by linarith)) a hφ, ← depth,
    wordPath_of_le hi h a hd, wordPath_of_le hi h o hd]

/-- The point at the position `t` across a band in the last unit of depth. -/
theorem slotPoint_of_pair (hq : IsBraidPath π (wordPath v i X V) (v.length + 1)) (hi : 0 < i.val)
    (ho : o.val = 0) (hv : strandPerm v o = o) {a : Fin n} (ha : a ≠ o) {φ : ℝ}
    (hφ : φ ∈ Icc 0 (2 * Real.pi)) (hd : (v.length : ℝ) ≤ depth v φ) (ε t : ℝ) :
    slotPoint o (pathLoopR π (wordPath v i X V) (v.length + 1))
        (pathLoopZ π (wordPath v i X V) (v.length + 1)) ε a φ t =
      ((Circle.exp ((pairCoord i X V (strandPerm v a) (depth v φ - v.length)).2 + ε * t),
        Circle.exp φ), (pairCoord i X V (strandPerm v a) (depth v φ - v.length)).1) := by
  have hne : ∀ h x : ℝ, (Real.exp h : ℂ) * (Circle.exp x : ℂ) ≠ 0 := fun h x =>
    mul_ne_zero (by exact_mod_cast (Real.exp_pos h).ne') (Circle.coe_ne_zero _)
  have hnorm : ∀ h x : ℝ, ‖(Real.exp h : ℂ) * (Circle.exp x : ℂ)‖ = Real.exp h := fun h x => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos h)]
  have hdir : ∀ h x : ℝ, direction ((Real.exp h : ℂ) * (Circle.exp x : ℂ)) = Circle.exp x :=
    fun h x => Subtype.ext (by
      rw [coe_direction (hne h x), hnorm, mul_div_cancel_left₀ _
        (by exact_mod_cast (Real.exp_pos h).ne')])
  rw [slotPoint, rel_eq_of_pair hq hi ho hv ha hφ hd, hdir, hnorm, Real.log_exp, Circle.exp_add]

/-- A slot outside the pair is not at a height of the pair. -/
theorem ne_height_of_ne {k : Fin n} (hi : 0 < i.val) (hk0 : k.val ≠ 0) (hk : k.val ≠ i.val)
    (hk' : k.val ≠ i.val + 1) {h : ℝ} (hh : |h - midLog i| ≤ halfGap i) :
    h ≠ Real.log k.val := by
  rintro rfl
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have hI : (0 : ℝ) < i.val := by exact_mod_cast hi
  have hK : (0 : ℝ) < k.val := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have e1 : (i.val : ℝ) ≤ k.val :=
    (Real.log_le_log_iff hI hK).1 (by linarith [midLog_sub_halfGap i])
  have e2 : (k.val : ℝ) ≤ (i.val + 1 : ℕ) :=
    (Real.log_le_log_iff hK (by positivity)).1 (by
      push_cast
      linarith [midLog_add_halfGap i])
  have := Nat.cast_le.1 e1
  have := Nat.cast_le.1 e2
  omega

/-- The height of a point of the pair. -/
theorem abs_pairCoord_sub_le {k : Fin n}
    (hk : k.val = i.val ∨ k.val = i.val + 1) {s : ℝ} (hb : InBox i X V s) :
    |(pairCoord i X V k s).1 - midLog i| ≤ halfGap i := by
  rcases hk with hk | hk
  · rw [pairCoord_lower hk, sub_sub_cancel_left, abs_neg]
    exact hb.2
  · rw [pairCoord_upper hk, add_sub_cancel_left]
    exact hb.2

/-- The directions of the pair path are small. -/
theorem abs_pairCoord_snd_le {s : ℝ} (hb : InBox i X V s) (k : Fin n) :
    |(pairCoord i X V k s).2| ≤ 1 / n := by
  rw [pairCoord]
  split_ifs
  · exact hb.1
  · rw [abs_neg]; exact hb.1
  · rw [abs_zero]; positivity

/-- The loop of a word and a pair path which keeps the two points apart. -/
theorem isConfLoop_pairLoop (hq : IsBraidPath π (wordPath v i X V) (v.length + 1))
    (hi : 0 < i.val) (h : IsPairShape i X V τ) {a : ℝ} (ha : 0 < a)
    (hnd : ∀ s, V s = 0 → a ≤ |X s|) :
    IsConfLoop π (pathLoopR π (wordPath v i X V) (v.length + 1))
      (pathLoopZ π (wordPath v i X V) (v.length + 1)) := by
  refine isConfLoop_pathLoop hq fun t => SameOrderPattern.injective
    (sameOrderPattern_wordPath hi h h (fun s _ => ?_) t)
  rcases eq_or_ne (V s) 0 with h0 | h0
  · exact Or.inl (mul_self_pos.2 fun hx => absurd (hnd s h0) (by rw [hx, abs_zero]; linarith))
  · exact Or.inr (mul_self_pos.2 h0)

/-- **The width.**  Half the scale is a good width if it is one for the word. -/
theorem isTorusWidth_pairLoop (hq : IsBraidPath π (wordPath v i X V) (v.length + 1))
    (hi : 0 < i.val) (ho : o.val = 0) (hv : strandPerm v o = o) (hπ : π o = o)
    (h : IsPairShape i X V τ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hnd : ∀ s, V s = 0 → a ≤ |X s|) {ε₀ : ℝ}
    (hε₀ : IsTorusWidth o (pathLoopR (strandPerm v) (strand v) (v.length + 1))
      (pathLoopZ (strandPerm v) (strand v) (v.length + 1)) ε₀) (haε : a ≤ 2 * ε₀) :
    IsTorusWidth o (pathLoopR π (wordPath v i X V) (v.length + 1))
      (pathLoopZ π (wordPath v i X V) (v.length + 1)) (a / 2) := by
  refine ⟨by linarith, by linarith, fun θ p q x hp hq' hx he => ?_⟩
  have hc := isConfLoop_pairLoop hq hi h ha hnd
  obtain ⟨l, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [rel_add_turns hc hπ, rel_add_turns hc hπ] at he
  have hfix : ∀ {c : Fin n}, c ≠ o → (π ^ l) c ≠ o := fun hc' h' => hc' ((π ^ l).injective
    (h'.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hπ l).symm))
  apply (π ^ l).injective
  set p' := (π ^ l) p
  set q' := (π ^ l) q
  have hp' : p' ≠ o := hfix hp
  have hq'' : q' ≠ o := hfix hq'
  have hI : θ₀ ∈ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self hθ₀
  rw [show 2 * (a / 2) = a by ring] at hx
  rcases le_or_gt (depth v θ₀) v.length with hd | hd
  · rw [rel_eq_of_word hq hi h p' hI hd, rel_eq_of_word hq hi h q' hI hd] at he
    exact hε₀.2.2 θ₀ p' q' x hp' hq'' (hx.trans haε) he
  rw [rel_eq_of_pair hq hi ho hv hp' hI hd.le, rel_eq_of_pair hq hi ho hv hq'' hI hd.le,
    mul_assoc, ← Circle.coe_mul, ← Circle.exp_add] at he
  set s := depth v θ₀ - v.length
  set k := strandPerm v p' with hk
  set k' := strandPerm v q' with hk'
  apply (strandPerm v).injective
  show k = k'
  have hn : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hH : (pairCoord i X V k' s).1 = (pairCoord i X V k s).1 := by
    have := congrArg norm he
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)] at this
    exact Real.exp_injective this
  rw [hH] at he
  have hD : (pairCoord i X V k' s).2 - (pairCoord i X V k s).2 = x := by
    have he' := Subtype.ext (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') he)
    obtain ⟨e, he''⟩ := Circle.exp_eq_exp.1 he'
    have hb1 := abs_le.1 (abs_pairCoord_snd_le (h.inBox s) k)
    have hb2 := abs_le.1 (abs_pairCoord_snd_le (h.inBox s) k')
    have hx' := abs_le.1 hx
    have hn1 : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have hlt : |(e : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
      have := Real.two_le_pi
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have he0 : e = 0 := by
      have h1 := lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le
      rwa [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    rw [he0, Int.cast_zero, zero_mul, add_zero] at he''
    linarith
  by_cases hk1 : k.val = i.val ∨ k.val = i.val + 1 <;>
    by_cases hk2 : k'.val = i.val ∨ k'.val = i.val + 1
  · by_contra hne
    have hpair : V s = 0 ∧ |x| = 2 * |X s| := by
      rcases hk1 with hk1 | hk1 <;> rcases hk2 with hk2 | hk2
      · exact absurd (Fin.ext (hk1.trans hk2.symm)) hne
      · rw [pairCoord_lower hk1, pairCoord_upper hk2] at hH hD
        simp only at hH hD
        refine ⟨by linarith, ?_⟩
        rw [← hD, show X s - -X s = 2 * X s by ring, abs_mul, abs_two]
      · rw [pairCoord_upper hk1, pairCoord_lower hk2] at hH hD
        simp only at hH hD
        refine ⟨by linarith, ?_⟩
        rw [← hD, show -X s - X s = -(2 * X s) by ring, abs_neg, abs_mul, abs_two]
      · exact absurd (Fin.ext (hk1.trans hk2.symm)) hne
    have := hnd s hpair.1
    linarith [hpair.2]
  · obtain ⟨h1, h2⟩ := not_or.1 hk2
    refine absurd ?_ (ne_height_of_ne hi (strandPerm_val_ne_zero hv ho hq'') h1 h2
      (abs_pairCoord_sub_le hk1 (h.inBox s)))
    rw [← hH, pairCoord_other h1 h2]
  · obtain ⟨h1, h2⟩ := not_or.1 hk1
    refine absurd ?_ (ne_height_of_ne hi (strandPerm_val_ne_zero hv ho hp') h1 h2
      (abs_pairCoord_sub_le hk2 (h.inBox s)))
    rw [hH, pairCoord_other h1 h2]
  · obtain ⟨h1, h2⟩ := not_or.1 hk1
    obtain ⟨h3, h4⟩ := not_or.1 hk2
    rw [pairCoord_other h1 h2, pairCoord_other h3 h4] at hH
    have e1 : (0 : ℝ) < k.val := by
      exact_mod_cast Nat.pos_of_ne_zero (strandPerm_val_ne_zero hv ho hp')
    have e2 : (0 : ℝ) < k'.val := by
      exact_mod_cast Nat.pos_of_ne_zero (strandPerm_val_ne_zero hv ho hq'')
    exact Fin.ext (Nat.cast_injective (R := ℝ) (Real.log_injOn_pos e1 e2 hH.symm))

end SkeinStructure.TorusLoops.Switch
