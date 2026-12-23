/-
Tangles of one arc whose first coordinate is monotone along the arc: such an arc, if it joins the
two faces of its box, is isotopic with free ends to a vertical strand.
-/
import Canon.Tangle.Elementary
import Canon.Lemmas.Tangle.Family
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Arcs with a monotone first coordinate are strands

A tangle of one arc which runs from the bottom face of its box to the top face, or back, and
whose first coordinate never decreases along the arc (or never increases), is isotopic with free
ends to a vertical strand: `TangleB.freeEndIsotopic_strands_of_monotone`.  No condition is put on
the height, which may go up and down, so that the statement applies to the zigzags made of a
cap, a cup and two strands.

After a rescaling to the unit box the isotopy is the straight-line homotopy to the strand over the
middle of the bottom line, corrected by a tilt of the first coordinate that vanishes at both ends
of the homotopy (`TangleB.Curve.tiltHomotopy`): strictly inside the homotopy the first coordinate is
strictly monotone along the curve, which makes the curve regular and injective.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-! ### The straight-line homotopy with a tilt -/

/-- The path of curves from a curve `c` in the unit box, at `u = 0`, to the vertical strand over
the middle of the bottom line, at `u = 1`: the straight-line homotopy, corrected by a tilt of the
first coordinate in the direction `e` that vanishes at both ends of the path. -/
noncomputable def tiltHomotopy (e : ℝ) (down : Bool) (c : ℝ → ℝ × ℝ × ℝ) (u t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - u) * (c t).1 + u * (1 / 2) + e * (u * (1 - u) * (t - 1 / 2) / 2), (1 - u) * (c t).2.1,
    (1 - u) * (c t).2.2 + u * (strand (1 / 2) 1 down t).2.2)

/-- The path of curves starts at the given curve. -/
theorem tiltHomotopy_zero (e : ℝ) (down : Bool) (c : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    tiltHomotopy e down c 0 t = c t := by
  simp [tiltHomotopy]

/-- The path of curves ends at the vertical strand. -/
theorem tiltHomotopy_one (e : ℝ) (down : Bool) (c : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    tiltHomotopy e down c 1 t = strand (1 / 2) 1 down t := by
  simp [tiltHomotopy, strand]

/-- The path of curves is smooth in both variables. -/
theorem contDiff_tiltHomotopy (e : ℝ) (down : Bool) {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => tiltHomotopy e down c p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.2).1 := (hc.comp contDiff_snd).fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.2).2.1 := (hc.comp contDiff_snd).snd.fst
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.2).2.2 := (hc.comp contDiff_snd).snd.snd
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (strand (1 / 2) 1 down p.2).2.2 :=
    ((contDiff_strand _ _ _).comp contDiff_snd).snd.snd
  unfold tiltHomotopy
  fun_prop

/-- The velocity of a member of the path of curves. -/
theorem hasDerivAt_tiltHomotopy (e : ℝ) (down : Bool) {c : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c v t) (u : ℝ) :
    HasDerivAt (tiltHomotopy e down c u)
      ((1 - u) * v.1 + e * (u * (1 - u) / 2), (1 - u) * v.2.1,
        (1 - u) * v.2.2 + u * (if down then -1 else 1)) t := by
  have h1 : HasDerivAt (fun t => (c t).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc
  have h2 : HasDerivAt (fun t => (c t).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc
  have h21 : HasDerivAt (fun t => (c t).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h22 : HasDerivAt (fun t => (c t).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have hs : HasDerivAt (fun t => (strand (1 / 2) 1 down t).2.2) (if down then -1 else 1) t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_strand (1 / 2) 1 down t))
    exact h
  have ht : HasDerivAt (fun t : ℝ => e * (u * (1 - u) * (t - 1 / 2) / 2))
      (e * (u * (1 - u) / 2)) t := by
    have h := ((((hasDerivAt_id t).sub_const (1 / 2)).const_mul (u * (1 - u))).div_const
      2).const_mul e
    simpa using h
  exact (((h1.const_mul (1 - u)).add_const (u * (1 / 2))).add ht).prodMk
    ((h21.const_mul (1 - u)).prodMk ((h22.const_mul (1 - u)).add (hs.const_mul u)))

/-- The velocity of a member of the path of curves, multiplied by the direction of the tilt, has
a positive first coordinate strictly inside the path, if the first coordinate of the given curve
does not move against the tilt. -/
theorem tiltHomotopy_deriv_fst_pos {e : ℝ} (he : e = 1 ∨ e = -1) {v : ℝ × ℝ × ℝ}
    (hx : 0 ≤ e * v.1) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    0 < e * ((1 - u) * v.1 + e * (u * (1 - u) / 2)) := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have key : e * ((1 - u) * v.1 + e * (u * (1 - u) / 2)) =
      (1 - u) * (e * v.1) + e * e * (u * (1 - u) / 2) := by ring
  rw [key, hee]
  have := mul_nonneg (sub_nonneg.2 h1.le) hx
  have := mul_pos h0 (sub_pos.2 h1)
  linarith

/-- The members of the path of curves from a curve of non-zero velocity whose first coordinate
does not move against the tilt have non-zero velocity. -/
theorem deriv_tiltHomotopy_ne_zero {e : ℝ} (he : e = 1 ∨ e = -1) (down : Bool)
    {c : ℝ → ℝ × ℝ × ℝ} (hc : Differentiable ℝ c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (hx : 0 ≤ e * (deriv c t).1) (hd : deriv c t ≠ 0) : deriv (tiltHomotopy e down c u) t ≠ 0 := by
  rw [(hasDerivAt_tiltHomotopy e down (hc t).hasDerivAt u).deriv]
  intro h
  have e1 := congrArg Prod.fst h
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [Prod.fst_zero, Prod.snd_zero] at e1 e3
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    apply hd
    simpa using h
  rcases hu.2.eq_or_lt with h1 | h1
  · subst h1
    cases down <;> simp at e3
  · have := tiltHomotopy_deriv_fst_pos he hx h0 h1
    rw [e1, mul_zero] at this
    exact lt_irrefl _ this

/-- The members of the path of curves from a curve that is injective on the unit interval and
whose first coordinate does not move against the tilt are injective on the unit interval. -/
theorem tiltHomotopy_injOn {e : ℝ} (he : e = 1 ∨ e = -1) (down : Bool) {c : ℝ → ℝ × ℝ × ℝ}
    (hc : Differentiable ℝ c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * (deriv c t).1) (hinj : InjOn c (Icc (0 : ℝ) 1)) :
    InjOn (tiltHomotopy e down c u) (Icc (0 : ℝ) 1) := by
  rcases hu.1.eq_or_lt with h0 | h0
  · subst h0
    intro t ht t' ht' hEq
    rw [tiltHomotopy_zero, tiltHomotopy_zero] at hEq
    exact hinj ht ht' hEq
  rcases hu.2.eq_or_lt with h1 | h1
  · subst h1
    intro t ht t' ht' hEq
    rw [tiltHomotopy_one, tiltHomotopy_one] at hEq
    have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hEq
    cases down <;> simp [strand] at h3 <;> linarith
  · have hd : ∀ t, HasDerivAt (fun t => e * (tiltHomotopy e down c u t).1)
        (e * ((1 - u) * (deriv c t).1 + e * (u * (1 - u) / 2))) t := fun t =>
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_tiltHomotopy e down (hc t).hasDerivAt u)).const_mul e
    have hmono : StrictMonoOn (fun t => e * (tiltHomotopy e down c u t).1) (Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [(hd t).deriv]
      exact tiltHomotopy_deriv_fst_pos he (hx t (interior_subset ht)) h0 h1
    intro t ht t' ht' hEq
    exact hmono.injOn ht ht' (by simp only [hEq])

/-- The first coordinate of a member of the path of curves lies strictly between `0` and `1`
wherever that of the given curve does. -/
theorem tiltHomotopy_fst_mem_Ioo {e : ℝ} (he : e = 1 ∨ e = -1) (down : Bool)
    {c : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : (c t).1 ∈ Ioo (0 : ℝ) 1) : (tiltHomotopy e down c u t).1 ∈ Ioo (0 : ℝ) 1 := by
  have hm : 1 / 2 + e * ((1 - u) * (t - 1 / 2) / 2) ∈ Ioo (0 : ℝ) 1 := by
    have h1 := mul_nonneg (sub_nonneg.2 hu.2) ht.1
    have h2 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ht.2)
    rcases he with rfl | rfl <;> constructor <;> nlinarith [hu.1, hu.2]
  have h := (convex_Ioo (0 : ℝ) 1) hc hm (sub_nonneg.2 hu.2) hu.1 (by ring)
  have e' : (tiltHomotopy e down c u t).1 =
      (1 - u) • (c t).1 + u • (1 / 2 + e * ((1 - u) * (t - 1 / 2) / 2)) := by
    simp only [tiltHomotopy, smul_eq_mul]
    ring
  rw [e']
  exact h

/-- The members of the path of curves stay in the open unit box wherever the given curve does,
for parameters strictly between `0` and `1`. -/
theorem tiltHomotopy_mem_openBox {e : ℝ} (he : e = 1 ∨ e = -1) (down : Bool)
    {c : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hc : c t ∈ openBox 1 1) : tiltHomotopy e down c u t ∈ openBox 1 1 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  have hX := tiltHomotopy_fst_mem_Ioo he down hu (Ioo_subset_Icc_self ht) (c := c) ⟨c1, c2⟩
  have hY := (convex_Ioo (-1 : ℝ) 1) (x := (c t).2.1) (y := 0) ⟨c3, c4⟩ (by norm_num)
    (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hs : (strand (1 / 2) 1 down t).2.2 ∈ Ioo (0 : ℝ) 1 := by
    cases down <;> simp [strand, ht.1, ht.2]
  have hZ := (convex_Ioo (0 : ℝ) 1) (x := (c t).2.2) ⟨c5, c6⟩ hs (sub_nonneg.2 hu.2) hu.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hY hZ
  exact ⟨hX.1, hX.2, hY.1, hY.2, hZ.1, hZ.2⟩

/-- The members of the path of curves have an end point on the end lines of the unit box where
the given curve has one at the height of the end point of the strand. -/
theorem tiltHomotopy_mem_endLines {e : ℝ} (he : e = 1 ∨ e = -1) (down : Bool)
    {c : ℝ → ℝ × ℝ × ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : c t ∈ endLines 1 1) (hz : (c t).2.2 = (strand (1 / 2) 1 down t).2.2) :
    tiltHomotopy e down c u t ∈ endLines 1 1 := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hX := tiltHomotopy_fst_mem_Ioo he down hu ht (c := c) ⟨c1, c2⟩
  refine ⟨hX.1, hX.2, ?_, ?_⟩
  · show (1 - u) * (c t).2.1 = 0
    rw [c3, mul_zero]
  · have e' : (tiltHomotopy e down c u t).2.2 = (c t).2.2 := by
      show (1 - u) * (c t).2.2 + u * (strand (1 / 2) 1 down t).2.2 = (c t).2.2
      rw [← hz]
      ring
    rw [e']
    exact c4

end Curve

/-! ### Arcs with a monotone first coordinate -/

/-- A tangle of one arc in the unit box, running from one face to the other, whose first
coordinate is monotone along the arc, can be deformed into a vertical strand through a smooth
family of tangles. -/
theorem exists_family_strands_of_monotone (T : TangleB 1 0) (hw : T.width = 1)
    (hh : T.height = 1) (down : Bool) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * (deriv (T.arc 0) t).1)
    (h0 : (T.arc 0 0).2.2 = if down then 1 else 0)
    (h1 : (T.arc 0 1).2.2 = if down then 0 else 1) :
    ∃ F : ℝ → TangleB 1 0, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧
      (F 1).IsReparam (strands [down]) := by
  have hu : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hc : ContDiff ℝ ∞ (T.arc 0) := T.arc_contDiff 0
  have hcd : Differentiable ℝ (T.arc 0) := hc.differentiable (by simp)
  have hinj : InjOn (T.arc 0) (Icc (0 : ℝ) 1) := fun t ht t' ht' h =>
    (T.arc_injective 0 0 t ht t' ht' h).2
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Curve.tiltHomotopy e down (T.arc 0) (Real.smoothTransition p.1) p.2 :=
    (Curve.contDiff_tiltHomotopy e down hc).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  let F : ℝ → TangleB 1 0 := fun s =>
    { width := 1
      height := 1
      width_pos := one_pos
      height_pos := one_pos
      arc := fun _ => Curve.tiltHomotopy e down (T.arc 0) (Real.smoothTransition s)
      circle := fun j => j.elim0
      arc_contDiff := fun _ => hG.comp (contDiff_const.prodMk contDiff_id)
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := fun _ t ht =>
        Curve.deriv_tiltHomotopy_ne_zero he down hcd (hu s) (hx t ht) (T.arc_deriv_ne_zero 0 t ht)
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := fun _ _ t ht t' ht' h =>
        ⟨Subsingleton.elim _ _, Curve.tiltHomotopy_injOn he down hcd (hu s) hx hinj ht ht' h⟩
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := fun _ t ht =>
        Curve.tiltHomotopy_mem_openBox he down (hu s) ht (by
          have := T.arc_mem_openBox 0 t ht
          rwa [hw, hh] at this)
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun _ =>
        Curve.tiltHomotopy_mem_endLines he down (hu s) (left_mem_Icc.2 zero_le_one) (by
          have := T.arc_zero_mem 0
          rwa [hw, hh] at this) (by rw [h0, Curve.strand_zero])
      arc_one_mem := fun _ =>
        Curve.tiltHomotopy_mem_endLines he down (hu s) (right_mem_Icc.2 zero_le_one) (by
          have := T.arc_one_mem 0
          rwa [hw, hh] at this) (by rw [h1, Curve.strand_one]) }
  refine ⟨F, IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun _ => hG)
    (fun j => j.elim0), ?_, ?_⟩
  · refine isReparam_of_eqOn hw hh (fun i t _ => ?_) (fun j => j.elim0)
    show Curve.tiltHomotopy e down (T.arc 0) (Real.smoothTransition 0) t = T.arc i t
    rw [Real.smoothTransition.zero, Curve.tiltHomotopy_zero, Subsingleton.elim i 0]
  · refine isReparam_of_eqOn ?_ rfl (fun i t _ => ?_) (fun j => j.elim0)
    · show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
      simp
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      show Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 down t =
        Curve.tiltHomotopy e down (T.arc 0) (Real.smoothTransition 1) t
      rw [Real.smoothTransition.one, Curve.tiltHomotopy_one, Nat.cast_zero, add_zero]

/-- **An arc with a monotone first coordinate is a strand.**  A tangle of one arc that runs from
one face of its box to the other, and whose first coordinate is monotone along the arc
(increasing for `e = 1`, decreasing for `e = -1`, not necessarily strictly), is isotopic with
free ends to the vertical strand with the same direction. -/
theorem freeEndIsotopic_strands_of_monotone (T : TangleB 1 0) (down : Bool) {e : ℝ}
    (he : e = 1 ∨ e = -1) (hx : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * (deriv (T.arc 0) t).1)
    (h0 : (T.arc 0 0).2.2 = if down then T.height else 0)
    (h1 : (T.arc 0 1).2.2 = if down then 0 else T.height) :
    T.FreeEndIsotopic (strands [down]) := by
  have hmul : ∀ r : ℝ, 0 < r → IsIncrDiffeo fun x : ℝ => r * x := fun r hr =>
    ⟨contDiff_const.mul contDiff_id, fun t => by simpa using hr, fun y => ⟨y / r, by field_simp⟩⟩
  have hW := inv_pos.2 T.width_pos
  have hH := inv_pos.2 T.height_pos
  have hc : Differentiable ℝ (T.arc 0) := (T.arc_contDiff 0).differentiable (by simp)
  refine ⟨T.rescale _ _ (hmul _ hW) (hmul _ hH) (mul_zero _) (mul_zero _),
    ⟨_, _, isRescalingVia_rescale _ _ _ _ _⟩, ?_⟩
  refine exists_family_strands_of_monotone _ (inv_mul_cancel₀ T.width_pos.ne')
    (inv_mul_cancel₀ T.height_pos.ne') down he (fun t ht => ?_) ?_ ?_
  · have hd := hasDerivAt_scale (f := fun x : ℝ => T.width⁻¹ * x)
      (g := fun z : ℝ => T.height⁻¹ * z) (f' := T.width⁻¹) (g' := T.height⁻¹)
      (by simpa using (hasDerivAt_id _).const_mul T.width⁻¹)
      (by simpa using (hasDerivAt_id _).const_mul T.height⁻¹) (hc t).hasDerivAt
    show 0 ≤ e * (deriv (fun t => (T.width⁻¹ * (T.arc 0 t).1, (T.arc 0 t).2.1,
      T.height⁻¹ * (T.arc 0 t).2.2)) t).1
    rw [hd.deriv]
    have := mul_nonneg hW.le (hx t ht)
    show 0 ≤ e * (T.width⁻¹ * (deriv (T.arc 0) t).1)
    linarith [mul_left_comm e T.width⁻¹ (deriv (T.arc 0) t).1]
  · show T.height⁻¹ * (T.arc 0 0).2.2 = _
    rw [h0]
    cases down <;> simp [T.height_pos.ne']
  · show T.height⁻¹ * (T.arc 0 1).2.2 = _
    rw [h1]
    cases down <;> simp [T.height_pos.ne']

end TangleB
