import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# A window of twisting in a closed braid

A closed word is followed by two units of rest. Near the middle half-plane of that rest a chart of
space straightens the first strands into vertical lines through a horizontal disc, and the twist in
the cylinder over the disc turns them as the track of a full turn does.

## Main definitions

* `Canon.BraidWord.windowChart`: the chart.
* `Canon.BraidWord.TwistWindow`: the size and place of a cylinder in the chart.
* `Canon.BraidWord.TwistWindow.closure`: the closed word followed by the turns.

## Main results

* `Canon.BraidWord.TwistWindow.fullTwist_straightened`: the twist turns the strands.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace StrandSystem

/-- A turn keeps the distance from the middle of the first `m` points. -/
lemma turned_sub_sq_add_sq {n : ℕ} (m : ℕ) (φ : ℝ) (q : Fin n) :
    ((turned m φ q).1 - ((m : ℝ) + 1) / 2) ^ 2 + (turned m φ q).2 ^ 2 =
      ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) ^ 2 := by
  by_cases hq : (q : ℕ) < m
  · simp only [turned, hq, if_true]
    linear_combination ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) ^ 2 * sin_sq_add_cos_sq φ
  · simp [turned, hq, base]

end StrandSystem

namespace BraidWord

open StrandSystem Skein

variable {n m : ℕ} (w : BraidWord n)

/-- Coordinates near the middle half-plane of two units of rest after the word: the first two are
scaled by `r` about the middle of the first `m` positions, the third measures time. -/
def windowChart (m : ℕ) (r h δ : ℝ) (x : V) : V :=
  sweep (((w.length : ℝ) + (1 + Torus.squash (h + δ * x 2) / 8)) / (w.length + 2))
    (((m : ℝ) + 1) / 2 + r * x 0, r * x 1)

lemma windowChart_eq_comp (m : ℕ) (r h δ : ℝ) (x : V) :
    w.windowChart m r h δ x = w.windowChart m 1 0 1 !₂[r * x 0, r * x 1, h + δ * x 2] := by
  simp [windowChart]

lemma contDiff_windowChart (m : ℕ) (r h δ : ℝ) : ContDiff ℝ ∞ (w.windowChart m r h δ) := by
  have := Torus.contDiff_squash
  exact contDiff_sweep (by fun_prop) (by fun_prop)

private lemma windowAngle_mem (s : ℝ) :
    ((w.length : ℝ) + (1 + Torus.squash s / 8)) / (w.length + 2) ∈ Ioo (0 : ℝ) 1 := by
  have h := abs_lt.1 (Torus.squash_abs_lt s)
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  constructor
  · exact div_pos (by linarith [h.1]) (by linarith)
  · rw [div_lt_one (by linarith)]; linarith [h.2]

lemma windowChart_injective {r h δ : ℝ} (hr : r ≠ 0) (hδ : δ ≠ 0) :
    Injective (w.windowChart m r h δ) := by
  intro x y e
  obtain ⟨hv, k, hk⟩ := sweep_eq_sweep e
  simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hr, or_false] at hv
  have hx := w.windowAngle_mem (h + δ * x 2)
  have hy := w.windowAngle_mem (h + δ * y 2)
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hx.1, hy.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hx.2, hy.1]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  rw [hk0, Int.cast_zero, add_zero, div_left_inj' (by positivity), add_right_inj, add_right_inj,
    div_left_inj' (by norm_num), Torus.squash_injective.eq_iff, add_right_inj,
    mul_right_inj' hδ] at hk
  ext i
  fin_cases i
  exacts [hv.1, hv.2, hk.symm]

lemma isPositiveEmbedding_windowChart {r δ : ℝ} (hr : 0 < r) (h : ℝ) (hδ : 0 < δ) :
    IsPositiveEmbedding (standardOrientation 3) (w.windowChart m r h δ) := by
  have hs := w.contDiff_windowChart m r h δ
  refine IsPositiveEmbedding.comp_of_det_pos (φ := id) (g := w.windowChart m r h δ)
    ⟨Topology.IsOpenEmbedding.id, contDiff_id.contMDiff, finrank_euclideanSpace_fin,
      Closure.isPositiveFrame_id _⟩ hs (w.windowChart_injective hr.ne' hδ.ne') fun q => ?_
  set M := (w.length : ℝ) + 2
  set θ := ((w.length : ℝ) + (1 + Torus.squash (h + δ * q 2) / 8)) / M with hθ
  set R := exp (-(((m : ℝ) + 1) / 2 + r * q 0)) with hR
  set B := 2 * π * (deriv Torus.squash (h + δ * q 2) * δ / 8 / M) with hB
  have key : ∀ v : V, fderiv ℝ (w.windowChart m r h δ) q v =
      !₂[-(r * v 0) * R * cos (2 * π * θ) - R * sin (2 * π * θ) * (B * v 2),
        -(r * v 0) * R * sin (2 * π * θ) + R * cos (2 * π * θ) * (B * v 2), r * v 1] := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have hd := ((hs.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    have hco : ∀ i, HasDerivAt (fun s : ℝ => (q + s • v) i) (v i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have hE := (((hco 0).const_mul r).const_add (((m : ℝ) + 1) / 2)).fun_neg.exp
    have hT := (((((Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ)
      (((hco 2).const_mul δ).const_add h) rfl).div_const 8).const_add 1).const_add
        (w.length : ℝ)).div_const M |>.const_mul (2 * π)
    ext i
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd).unique ?_
    fin_cases i
    · refine ((hE.mul hT.cos).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [θ, R, B]; ring
      · simp [windowChart, sweep, M]
    · refine ((hE.mul hT.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp [θ, R, B]; ring
      · simp [windowChart, sweep, M]
    · refine (((hco 1).const_mul r).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp
      · simp [windowChart, sweep]
  have hB0 : 0 < B := by
    have := Torus.deriv_squash_pos (h + δ * q 2)
    positivity
  have hR0 : 0 < R := exp_pos _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, key]
  simp
  nlinarith [sin_sq_add_cos_sq (2 * π * θ), mul_pos (mul_pos hB0 (mul_pos hr hr)) (mul_pos hR0 hR0)]

/-- The closed word followed by two units of time in which the first `m` strands turn through
the angles `φ`. -/
def turnedClosure (m : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ t ≤ 0, φ t = 0)
    (h₁ : ∀ t, 2 ≤ t → ∀ q : Fin n, turned m (φ t) q = base q) : StrandSystem n :=
  ((track w).appendAt (Track.turning m 1 zero_le_two hφ h₀ h₁) w.length le_rfl).close
    (w.length + 2) le_rfl (by positivity)

/-- The closed word followed by two units of rest. -/
def restClosure (m : ℕ) : StrandSystem n :=
  w.turnedClosure m (φ := fun _ => 0) contDiff_const (fun _ _ => rfl) fun _ _ q => turned_zero m q

section

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ t ≤ 0, φ t = 0)
  (h₁ : ∀ t, 2 ≤ t → ∀ q : Fin n, turned m (φ t) q = base q)

lemma turnedClosure_point_of_le (p : Fin n) {θ : ℝ}
    (h : Int.fract θ * (w.length + 2) ≤ w.length) :
    (w.turnedClosure m hφ h₀ h₁).point p θ =
      (track w).point (((1 * (track w).perm : Equiv.Perm (Fin n)) ^ ⌊θ⌋) p)
        (Int.fract θ * (w.length + 2)) :=
  Track.appendAt_point_of_le _ _ le_rfl h _

lemma turnedClosure_point_of_ge (p : Fin n) {θ : ℝ}
    (h : (w.length : ℝ) ≤ Int.fract θ * (w.length + 2)) :
    (w.turnedClosure m hφ h₀ h₁).point p θ =
      turned m (φ (Int.fract θ * (w.length + 2) - w.length))
        ((track w).perm (((1 * (track w).perm : Equiv.Perm (Fin n)) ^ ⌊θ⌋) p)) :=
  Track.appendAt_point_of_ge _ _ le_rfl h _

/-- During the window the strands are the turned points. -/
lemma turnedClosure_point_window (p : Fin n) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 2) (j : ℤ) :
    (w.turnedClosure m hφ h₀ h₁).point p (((w.length : ℝ) + t) / (w.length + 2) + j) =
      turned m (φ t) ((track w).perm (((1 * (track w).perm : Equiv.Perm (Fin n)) ^ j) p)) := by
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  set a := ((w.length : ℝ) + t) / (w.length + 2) with ha
  have ha0 : 0 ≤ a := div_nonneg (by linarith [ht.1]) (by linarith)
  have ha1 : a < 1 := (div_lt_one (by linarith)).2 (by linarith [ht.2])
  have hf : Int.fract (a + j) * (w.length + 2) = w.length + t := by
    rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨ha0, ha1⟩, ha, div_mul_cancel₀]
    positivity
  rw [turnedClosure_point_of_ge _ _ _ _ _ (by rw [hf]; linarith [ht.1]), hf,
    show ⌊a + j⌋ = j by rw [Int.floor_add_intCast, Int.floor_eq_zero_iff.2 ⟨ha0, ha1⟩, zero_add],
    add_sub_cancel_left]

end

/-- A cylinder in the window round the first `m` strands. -/
structure TwistWindow (m : ℕ) where
  /-- The radius of the cylinder. -/
  radius : ℝ
  /-- The time of its middle, from `-1/2` to `1/2`. -/
  height : ℝ
  /-- Half its duration. -/
  thickness : ℝ
  radius_pos : 0 < radius
  lt_radius : ((m : ℝ) - 1) / 2 < radius
  radius_lt : radius < ((m : ℝ) + 1) / 2
  abs_height_le : |height| ≤ 1 / 2
  thickness_pos : 0 < thickness
  thickness_le : thickness ≤ 1 / 4

namespace TwistWindow

variable (W : TwistWindow m)

/-- The coordinates of the cylinder. -/
def chart : V → V := w.windowChart m W.radius W.height W.thickness

lemma isPositiveEmbedding_chart :
    IsPositiveEmbedding (standardOrientation 3) (W.chart w) :=
  w.isPositiveEmbedding_windowChart W.radius_pos _ W.thickness_pos

/-- The time in the window of a third coordinate. -/
def time (z : ℝ) : ℝ := 1 + (W.height + W.thickness * z) / 8

/-- The angle of `k` turns made while crossing the cylinder. -/
def angle (k : ℤ) (t : ℝ) : ℝ :=
  2 * π * k * smoothTransition ((8 * (t - 1) - W.height + W.thickness) / (2 * W.thickness))

lemma angle_time (k : ℤ) (z : ℝ) : W.angle k (W.time z) = 2 * π * k * smoothTransition
    ((z + 1) / 2) := by
  have := W.thickness_pos.ne'
  rw [angle, time]
  congr 2
  field_simp
  ring

lemma contDiff_angle (k : ℤ) : ContDiff ℝ ∞ (W.angle k) :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

lemma angle_eq_zero (k : ℤ) {t : ℝ} (ht : t ≤ 1 / 2) : W.angle k t = 0 := by
  have := abs_le.1 W.abs_height_le
  rw [angle, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith [W.thickness_le]) (by linarith [W.thickness_pos])), mul_zero]

lemma turned_angle_of_two_le (k : ℤ) {t : ℝ} (ht : 2 ≤ t) (q : Fin n) :
    turned m (W.angle k t) q = base q := by
  have := abs_le.1 W.abs_height_le
  rw [angle, smoothTransition.one_of_one_le ((one_le_div (by linarith [W.thickness_pos])).2
    (by linarith [W.thickness_le])), mul_one, turned_two_pi_mul_int]

/-- The closed word followed by `k` turns of the first `m` strands inside the cylinder. -/
def closure (k : ℤ) : StrandSystem n :=
  w.turnedClosure m (W.contDiff_angle k) (fun _ ht => W.angle_eq_zero k (ht.trans (by norm_num)))
    fun _ ht q => W.turned_angle_of_two_le k ht q

lemma time_mem {z : ℝ} (hz : |z| ≤ 2) : W.time z ∈ Ico (0 : ℝ) 2 := by
  have h1 := abs_le.1 W.abs_height_le
  have h2 := abs_le.1 hz
  have h3 := W.thickness_pos
  have h4 := W.thickness_le
  constructor <;> simp only [time] <;> nlinarith

lemma chart_of_abs_le {x : V} (hx : |x 2| ≤ 2) :
    W.chart w x = sweep (((w.length : ℝ) + W.time (x 2)) / (w.length + 2))
      (((m : ℝ) + 1) / 2 + W.radius * x 0, W.radius * x 1) := by
  rw [chart, windowChart, Torus.squash_eq_self]
  · rfl
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos W.thickness_pos]
    nlinarith [W.abs_height_le, W.thickness_le, W.thickness_pos, abs_nonneg (x 2)]

/-- No position is at the distance of the cylinder from the middle. -/
lemma sq_ne_radius_sq (q : Fin n) :
    ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) ^ 2 ≠ W.radius ^ 2 := by
  intro e
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  rcases lt_or_ge (q : ℕ) m with h | h
  · have h' : (q : ℝ) + 1 ≤ m := by exact_mod_cast h
    nlinarith [W.lt_radius, W.radius_pos]
  · have h' : (m : ℝ) ≤ q := by exact_mod_cast h
    nlinarith [W.radius_lt, W.radius_pos]

/-- A point of a turned word on the chart is a turned position. -/
lemma exists_of_sweep_eq_chart {x : V} (hx : |x 2| ≤ 2) {p : Fin n} {θ : ℝ} {v : ℝ × ℝ}
    (he : sweep θ v = W.chart w x) :
    v = (((m : ℝ) + 1) / 2 + W.radius * x 0, W.radius * x 1) ∧
      ∃ q : Fin n, ∀ {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ t ≤ 0, φ t = 0)
        (h₁ : ∀ t, 2 ≤ t → ∀ q : Fin n, turned m (φ t) q = base q),
          (w.turnedClosure m hφ h₀ h₁).point p θ = turned m (φ (W.time (x 2))) q := by
  rw [W.chart_of_abs_le w hx] at he
  obtain ⟨hv, j, hj⟩ := sweep_eq_sweep he.symm
  exact ⟨hv.symm, _, fun hφ h₀ h₁ => hj ▸
    w.turnedClosure_point_window hφ h₀ h₁ p (W.time_mem hx) j⟩

/-- The turned strands stay off the wall of the cylinder. -/
lemma sq_add_sq_ne_one (k : ℤ) {x : V} (hx : |x 2| ≤ 2) {p : Fin n} {θ : ℝ}
    (he : sweep θ ((W.closure w k).point p θ) = W.chart w x) : x 0 ^ 2 + x 1 ^ 2 ≠ 1 := by
  obtain ⟨hv, q, hq⟩ := W.exists_of_sweep_eq_chart w hx (p := p) he
  intro e
  apply W.sq_ne_radius_sq q
  rw [← turned_sub_sq_add_sq m (W.angle k (W.time (x 2))) q,
    ← hq (W.contDiff_angle k) (fun _ ht => W.angle_eq_zero k (ht.trans (by norm_num)))
      (fun _ ht q => W.turned_angle_of_two_le k ht q), ← closure, hv]
  simp only [add_sub_cancel_left]
  linear_combination W.radius ^ 2 * e

/-- The straightened twist in the cylinder turns the strands. -/
theorem fullTwist_straightened {ψ : V → V} (hψ : Injective ψ)
    (hid : ∀ x : V, x 0 ^ 2 + x 1 ^ 2 ≤ 4 → |x 2| ≤ 2 → ψ (W.chart w x) = x) (k : ℤ)
    (p : Fin n) (θ : ℝ) :
    fullTwist k (ψ (sweep θ ((w.restClosure m).point p θ))) =
      ψ (sweep θ ((W.closure w k).point p θ)) := by
  by_cases hx : ∃ x : V, x 0 ^ 2 + x 1 ^ 2 < 1 ∧ |x 2| < 1 ∧
      W.chart w x = sweep θ ((w.restClosure m).point p θ)
  · obtain ⟨x, hr, hz, hxe⟩ := hx
    have hz2 : |x 2| ≤ 2 := by linarith
    obtain ⟨hv, q, hq⟩ := W.exists_of_sweep_eq_chart w hz2 (p := p) hxe.symm
    have hb : base q = (((m : ℝ) + 1) / 2 + W.radius * x 0, W.radius * x 1) := by
      rw [← hv, restClosure, hq, turned_zero]
    simp only [base, Prod.mk.injEq, zero_eq_mul, W.radius_pos.ne', false_or] at hb
    have hqm : (q : ℕ) < m := by
      have h1 : |x 0| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; nlinarith
      have h2 : (q : ℝ) < m := by
        nlinarith [(abs_lt.1 h1).2, W.radius_pos, W.radius_lt]
      exact_mod_cast h2
    rw [← hxe, hid x (by linarith) hz2]
    set φ := 2 * π * (k : ℝ) * smoothTransition ((x 2 + 1) / 2) with hφ
    have htw : fullTwist k x = rotateVertical φ x := if_pos hr
    rw [closure, hq, W.angle_time, ← hφ]
    have hy : sweep θ (turned m φ q) = W.chart w (fullTwist k x) := by
      have h' := W.chart_of_abs_le w hz2
      rw [hxe, hv] at h'
      obtain ⟨-, j, hj⟩ := sweep_eq_sweep h'.symm
      rw [W.chart_of_abs_le w (by rwa [fullTwist_apply_two]), fullTwist_apply_two, hj,
        sweep_add_int, htw, rotateVertical_apply_zero, rotateVertical_apply_one, turned,
        if_pos hqm, hb.2]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp only <;> rw [hb.1] <;> ring
    rw [hy, hid _ (by rw [fullTwist_radius]; linarith) (by rwa [fullTwist_apply_two])]
  simp only [not_exists, not_and] at hx
  set s := sweep θ ((w.restClosure m).point p θ) with hs
  have htw : fullTwist k (ψ s) = ψ s := by
    rcases le_or_gt 1 (ψ s 0 ^ 2 + ψ s 1 ^ 2) with h | h
    · exact fullTwist_of_one_le_radius k h
    rcases le_or_gt 1 |ψ s 2| with h' | h'
    · exact fullTwist_of_one_le_abs k h'
    exact absurd (hψ (hid _ (by linarith) (by linarith))) (hx _ h h')
  rw [htw, hs]
  congr 2
  rcases le_or_gt (Int.fract θ * (w.length + 2)) w.length with h | h
  · rw [restClosure, closure, turnedClosure_point_of_le _ _ _ _ _ h,
      turnedClosure_point_of_le _ _ _ _ _ h]
  set τ := Int.fract θ * (w.length + 2) - w.length with hτ
  set q := (track w).perm (((1 * (track w).perm : Equiv.Perm (Fin n)) ^ ⌊θ⌋) p)
  rw [restClosure, closure, turnedClosure_point_of_ge _ _ _ _ _ h.le,
    turnedClosure_point_of_ge _ _ _ _ _ h.le, ← hτ, turned_zero]
  have hδ := W.thickness_pos
  set z := (8 * (τ - 1) - W.height) / W.thickness with hzdef
  have hzt : W.time z = τ := by rw [time, hzdef]; field_simp; ring
  rw [← hzt, W.angle_time]
  rcases le_or_gt z (-1) with hz | hz
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, turned_zero]
  rcases le_or_gt 1 z with hz' | hz'
  · rw [smoothTransition.one_of_one_le (by linarith), mul_one, turned_two_pi_mul_int]
  rw [turned]
  split_ifs with hqm
  swap
  · rfl
  exfalso
  have hza : |z| < 1 := abs_lt.2 ⟨hz, hz'⟩
  set x : V := !₂[((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) / W.radius, 0, z] with hxdef
  refine hx x ?_ (by simpa [hxdef] using hza) ?_
  · have h1 : (q : ℝ) + 1 ≤ m := by exact_mod_cast hqm
    have h2 : |(q : ℝ) + 1 - ((m : ℝ) + 1) / 2| < W.radius := abs_lt.2
      ⟨by linarith [W.lt_radius, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)], by linarith [W.lt_radius]⟩
    simp only [hxdef]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, zero_pow two_ne_zero, add_zero, div_lt_one (by nlinarith [W.radius_pos])]
    exact sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  · rw [W.chart_of_abs_le w (by simpa [hxdef] using hza.le.trans one_le_two), hs, restClosure,
      turnedClosure_point_of_ge _ _ _ _ _ h.le, turned_zero]
    simp only [hxdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hzt]
    rw [hτ, add_sub_cancel, mul_div_cancel_right₀ _ (by positivity : (w.length : ℝ) + 2 ≠ 0),
      mul_div_cancel₀ _ W.radius_pos.ne', mul_zero, add_sub_cancel,
      ← sweep_add_int (Int.fract θ) ⌊θ⌋, Int.fract_add_floor]
    rfl

end TwistWindow

end BraidWord

end Canon
