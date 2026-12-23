/-
The path from the knot after a pass to the knot banded to a parallel.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.IsPass
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassProfile
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassTube

/-!
# The path from a pass to a band sum

The arc of a pass, its coordinates in turn, depth and angle at the time `u`, and the knot which
is the arc of the time `u` on `[a, b]` and the knot before the pass elsewhere.  At the time `0` it
is the knot after the pass, at the time `1` it is banded to a parallel.

## Main definitions

* `SkeinStructure.NullType.PassArc κ K K'`: the data of a pass.
* `SkeinStructure.NullType.PassArc.knot`: the knot at a time.

## Main statements

* `SkeinStructure.NullType.IsPass.nonempty_passArc`: a pass has such data.
* `SkeinStructure.NullType.PassArc.isotopicOff`: the knots at the times `0` and `1` are isotopic
  off the cores.
-/

open Real Metric Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

/-- Space of dimension four. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere in it. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {ι : Type*} {κ : ι → ℝ × ℂ → S3} {K K' : Knot.Link (𝓡 3) S3 1}

/-- The data of a pass of `K` to `K'` (`IsPass`), with framed solid tori. -/
structure PassArc (κ : ι → ℝ × ℂ → S3) (K K' : Knot.Link (𝓡 3) S3 1) where
  /-- The solid tori are framed. -/
  framed : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ
  /-- The solid torus. -/
  tube : ι
  /-- The angle along its core. -/
  angle : ℝ
  /-- The first direction in the meridian disc. -/
  dir : ℝ
  /-- The signed angle of the arc. -/
  len : ℝ
  /-- The radius. -/
  radius : ℝ
  /-- The first parameter. -/
  start : ℝ
  /-- The last parameter. -/
  stop : ℝ
  /-- The sense of the turn. -/
  sign : ℝ
  /-- The sense is `1` or `-1`. -/
  sign_eq : sign = 1 ∨ sign = -1
  /-- The arc is no point. -/
  len_ne : len ≠ 0
  /-- The arc is short of a half circle. -/
  abs_len : |len| < π
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The radius is below one. -/
  radius_lt : radius < 1
  /-- The interval is not empty. -/
  start_lt : start < stop
  /-- The interval is shorter than the period. -/
  stop_lt : stop < start + 2 * π
  /-- On the interval the knot runs along the meridian. -/
  on_arc : ∀ t ∈ Icc start stop,
    K 0 t = κ tube (angle, (radius : ℂ) * Circle.exp (dir + len * ((t - start) / (stop - start))))
  /-- The knot after the pass runs meanwhile once along the parallel. -/
  on_arc' : ∀ t ∈ Icc start stop,
    K' 0 t = κ tube (angle + sign * (2 * π) * smoothTransition ((t - start) / (stop - start)),
      (radius : ℂ) * Circle.exp (dir + len * ((t - start) / (stop - start))))
  /-- Elsewhere the knots agree. -/
  eq_off : ∀ t ∈ Ioo stop (start + 2 * π), K' 0 t = K 0 t
  /-- Elsewhere the knot is in none of the closed solid tori of that radius. -/
  off_tubes : ∀ t ∈ Ioo stop (start + 2 * π), ∀ y,
    K 0 t ∉ κ y '' (univ ×ˢ closedBall (0 : ℂ) radius)

/-- A pass has its data. -/
theorem IsPass.nonempty_passArc
    (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (h : IsPass κ K K') :
    Nonempty (PassArc κ K K') := by
  obtain ⟨x, θ, φ, l, r, a, b, ε, hε, hl, hl', hr, hr', hab, hb, h1, h2⟩ := h
  exact ⟨⟨hk, x, θ, φ, l, r, a, b, ε, hε, hl, hl', hr, hr', hab, hb, fun t ht => (h1 t ht).1,
    fun t ht => (h1 t ht).2, fun t ht => (h2 t ht).1, fun t ht => (h2 t ht).2⟩⟩

/-- The turns at the time `u`. -/
def passTurnAt (u v : ℝ) : ℝ := (1 - u) * smoothTransition v + u * passTurn (2 * v - 1 / 2)

/-- The angle at the time `u`, from `0` to `1`. -/
def passAngleAt (u v : ℝ) : ℝ := (1 - u) * v + u * (1 / 4 + passAngle (2 * v - 1 / 2) / 2)

/-- Nothing has turned before the interval. -/
theorem passTurnAt_of_le {v : ℝ} (u : ℝ) (h : v ≤ 0) : passTurnAt u v = 0 := by
  rw [passTurnAt, smoothTransition.zero_of_nonpos h, passTurn_eq_zero (by linarith)]
  ring

/-- One full turn is made after the interval. -/
theorem passTurnAt_of_ge {v : ℝ} (u : ℝ) (h : 1 ≤ v) : passTurnAt u v = 1 := by
  rw [passTurnAt, smoothTransition.one_of_one_le h, passTurn_eq_one (by linarith)]
  ring

/-- In the outer quarters the angle is the parameter. -/
theorem passAngleAt_of_outer {v : ℝ} (u : ℝ) (h : v ≤ 1 / 4 ∨ 3 / 4 ≤ v) :
    passAngleAt u v = v := by
  rw [passAngleAt, passAngle_eq_of_depth_zero (h.imp (fun h => by linarith) fun h => by linarith)]
  ring

/-- In the outer quarters the depth is zero. -/
theorem passDepth_outer {v : ℝ} (h : v ≤ 1 / 4 ∨ 3 / 4 ≤ v) : passDepth (2 * v - 1 / 2) = 0 :=
  passDepth_eq_zero_iff.2 (h.imp (fun h => by linarith) fun h => by linarith)

/-- The angle does not fall. -/
theorem monotone_passAngleAt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Monotone (passAngleAt u) :=
  fun v w h => add_le_add (mul_le_mul_of_nonneg_left h (by linarith [hu.2]))
    (mul_le_mul_of_nonneg_left
      (by linarith [monotone_passAngle (show 2 * v - 1 / 2 ≤ 2 * w - 1 / 2 by linarith)]) hu.1)

/-- The angle stays in the unit interval. -/
theorem passAngleAt_mem {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    passAngleAt u v ∈ Icc (0 : ℝ) 1 := by
  have h0 := passAngleAt_of_outer u (v := 0) (Or.inl (by norm_num))
  have h1 := passAngleAt_of_outer u (v := 1) (Or.inr (by norm_num))
  exact ⟨h0.ge.trans (monotone_passAngleAt hu hv.1), (monotone_passAngleAt hu hv.2).trans_eq h1⟩

namespace PassArc

variable (A : PassArc κ K K')

/-- The place of a parameter in the interval, from `0` to `1`. -/
def param (t : ℝ) : ℝ := (t - A.start) / (A.stop - A.start)

/-- The coordinates at the time `u`. -/
def coord (u v : ℝ) : ℝ × ℝ × ℝ :=
  (A.angle + A.sign * (2 * π) * passTurnAt u v, u * passDepth (2 * v - 1 / 2),
    A.dir + A.len * passAngleAt u v)

/-- The arc at the time `u`. -/
def arcAt (u t : ℝ) : S3 := passTube κ A.tube A.radius (A.coord u (A.param t))

/-- The meridian arc, prolonged. -/
def meridian (t : ℝ) : S3 :=
  passTube κ A.tube A.radius (A.angle, 0, A.dir + A.len * A.param t)

/-- The curve at the time `u`. -/
def curve (u t : ℝ) : S3 :=
  if toIcoMod two_pi_pos A.start t ≤ A.stop then A.arcAt u (toIcoMod two_pi_pos A.start t)
  else K 0 t

/-- The interval is not a point. -/
theorem width_pos : 0 < A.stop - A.start := sub_pos.2 A.start_lt

/-- The parameters of the interval fill the unit interval. -/
theorem param_mem {t : ℝ} (h : t ∈ Icc A.start A.stop) : A.param t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [h.1]) A.width_pos.le, (div_le_one A.width_pos).2 (by linarith [h.2])⟩

/-- A turned multiple of the period is a multiple of the period. -/
theorem sign_mul_int (k : ℤ) : ∃ j : ℤ, A.sign * (2 * π) * k = j * (2 * π) := by
  rcases A.sign_eq with h | h <;> rw [h]
  exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩]

/-- On the interval the knot runs along the meridian. -/
theorem meridian_eq {t : ℝ} (h : t ∈ Icc A.start A.stop) : A.meridian t = K 0 t := by
  rw [A.on_arc t h, meridian, passTube, passMap]
  simp only [passPoint, passRadius_zero, param]

/-- At the time `0` the arc is the knot after the pass. -/
theorem arcAt_zero {t : ℝ} (h : t ∈ Icc A.start A.stop) : A.arcAt 0 t = K' 0 t := by
  rw [A.on_arc' t h, arcAt, passTube, passMap]
  simp [coord, passTurnAt, passAngleAt, passPoint, passRadius_zero, param]

/-- The arc is the meridian near the ends, up to the turn. -/
theorem arcAt_eq_meridian {u t : ℝ}
    (h : A.param t ≤ 0 ∨ 1 ≤ A.param t ∨
      (u = 1 ∧ (A.param t ≤ 1 / 4 ∨ 3 / 4 ≤ A.param t))) :
    A.arcAt u t = A.meridian t := by
  have ho : A.param t ≤ 1 / 4 ∨ 3 / 4 ≤ A.param t := by
    rcases h with h | h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith), h.2]
  have ht : ∃ k : ℤ, passTurnAt u (A.param t) = k := by
    rcases h with h | h | ⟨rfl, h | h⟩
    · exact ⟨0, by simp [passTurnAt_of_le u h]⟩
    · exact ⟨1, by simp [passTurnAt_of_ge u h]⟩
    · exact ⟨0, by
        rw [passTurnAt, passTurn_eq_zero (show 2 * A.param t - 1 / 2 ≤ 0 by linarith)]
        simp⟩
    · exact ⟨1, by
        rw [passTurnAt, passTurn_eq_one (show 1 ≤ 2 * A.param t - 1 / 2 by linarith)]
        simp⟩
  rw [arcAt, meridian, coord, passTube_eq_iff A.framed _ A.radius_pos A.radius_lt]
  obtain ⟨k, hk⟩ := ht
  obtain ⟨j, hj⟩ := A.sign_mul_int k
  exact ⟨⟨j, by rw [hk, ← hj]; ring⟩, by rw [passDepth_outer ho, mul_zero], ⟨0, by
    rw [passAngleAt_of_outer u ho]; simp⟩⟩

/-- In the interval the curve is the arc. -/
theorem curve_of_mem {u t : ℝ} (h : toIcoMod two_pi_pos A.start t ≤ A.stop) :
    A.curve u t = A.arcAt u (toIcoMod two_pi_pos A.start t) := if_pos h

/-- Outside the interval the curve is the knot. -/
theorem curve_of_notMem {u t : ℝ} (h : A.stop < toIcoMod two_pi_pos A.start t) :
    A.curve u t = K 0 t := if_neg (not_le.2 h)

/-- A knot is read modulo the period. -/
theorem apply_toIcoMod (L : Knot.Link (𝓡 3) S3 1) (c t : ℝ) :
    L 0 (toIcoMod two_pi_pos c t) = L 0 t := by
  rw [toIcoMod, (L.periodic 0).sub_zsmul_eq]

/-- At the time `0` the curve is the knot after the pass. -/
theorem curve_zero (t : ℝ) : A.curve 0 t = K' 0 t := by
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with h | h
  · rw [A.curve_of_mem h, A.arcAt_zero ⟨hm.1, h⟩, apply_toIcoMod]
  · rw [A.curve_of_notMem h, ← apply_toIcoMod K A.start, ← A.eq_off _ ⟨h, hm.2⟩, apply_toIcoMod]

/-- The difference of the arc at the time `u` from the meridian in `ℝ⁴`. -/
def diff (u t : ℝ) : E4 := (A.arcAt u t : E4) - A.meridian t

/-- The arc leaves the meridian only inside the interval. -/
theorem diff_eq_zero {u t : ℝ} (h : t ≤ A.start ∨ A.stop ≤ t) : A.diff u t = 0 := by
  rw [diff, A.arcAt_eq_meridian, sub_self]
  rcases h with h | h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) A.width_pos.le)
  · exact Or.inr (Or.inl ((one_le_div A.width_pos).2 (by linarith)))

/-- The place in the interval is smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ A.param := (contDiff_id.sub contDiff_const).div_const _

/-- The coordinates are smooth in time and parameter. -/
theorem contDiff_coord : ContDiff ℝ ∞ fun p : ℝ × ℝ => A.coord p.1 p.2 := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 - 1 / 2 :=
    (contDiff_const.mul contDiff_snd).sub contDiff_const
  refine (contDiff_const.add (contDiff_const.mul ?_)).prodMk
    ((contDiff_fst.mul (contDiff_passDepth.comp hw)).prodMk
      (contDiff_const.add (contDiff_const.mul ?_)))
  · exact ((contDiff_const.sub contDiff_fst).mul
      (smoothTransition.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_passTurn.comp hw))
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (contDiff_const.add ((contDiff_passAngle.comp hw).div_const 2)))

/-- The arc is smooth in time and parameter. -/
theorem contDiff_coe_arcAt : ContDiff ℝ ∞ fun p : ℝ × ℝ => (A.arcAt p.1 p.2 : E4) :=
  (contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).comp
    (A.contDiff_coord.comp (contDiff_fst.prodMk (A.contDiff_param.comp contDiff_snd)))

/-- The meridian is smooth. -/
theorem contDiff_coe_meridian : ContDiff ℝ ∞ fun t => (A.meridian t : E4) :=
  (contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).comp
    (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.add (contDiff_const.mul A.contDiff_param))))

/-- The difference from the meridian is smooth in time and parameter. -/
theorem contDiff_diff : ContDiff ℝ ∞ fun p : ℝ × ℝ => A.diff p.1 p.2 :=
  A.contDiff_coe_arcAt.sub (A.contDiff_coe_meridian.comp contDiff_snd)

/-- The difference from the meridian is smooth at each time. -/
theorem contDiff_diff_apply (u : ℝ) : ContDiff ℝ ∞ (A.diff u) :=
  A.contDiff_diff.comp (f := fun t : ℝ => ((u, t) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_id)

/-- The coordinates are smooth at each time. -/
theorem contDiff_coord_apply (u : ℝ) : ContDiff ℝ ∞ (A.coord u) :=
  A.contDiff_coord.comp (f := fun v : ℝ => ((u, v) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_id)

/-- The curve is the knot plus the periodic difference. -/
theorem coe_curve (u t : ℝ) :
    (A.curve u t : E4) = K 0 t + A.diff u (toIcoMod two_pi_pos A.start t) := by
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with h | h
  · rw [A.curve_of_mem h, diff, A.meridian_eq ⟨hm.1, h⟩, apply_toIcoMod, add_sub_cancel]
  · rw [A.curve_of_notMem h, A.diff_eq_zero (Or.inr h.le), add_zero]

/-- Near a parameter the periodic difference is a shifted difference. -/
theorem eventually_diff_eq (u₀ t₀ : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), A.diff p.1 (toIcoMod two_pi_pos A.start p.2) =
      A.diff p.1 (p.2 - toIcoDiv two_pi_pos A.start t₀ • (2 * π)) := by
  set k := toIcoDiv two_pi_pos A.start t₀
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t₀
  have hopen : IsOpen {p : ℝ × ℝ | p.2 - k • (2 * π) ∈
      Ioo (A.stop - 2 * π) (A.start + 2 * π)} :=
    isOpen_Ioo.preimage (continuous_snd.sub continuous_const)
  have hlo : A.stop - 2 * π < A.start := by linarith [A.stop_lt]
  filter_upwards [hopen.mem_nhds (show (u₀, t₀) ∈ _ from ⟨hlo.trans_le hm.1, hm.2⟩)] with p hp
  rcases le_or_gt A.start (p.2 - k • (2 * π)) with h | h
  · rw [(toIcoMod_eq_iff two_pi_pos).2 ⟨⟨h, hp.2⟩, k, (sub_add_cancel _ _).symm⟩]
  · have e : toIcoMod two_pi_pos A.start p.2 = p.2 - k • (2 * π) + 2 * π := by
      refine (toIcoMod_eq_iff two_pi_pos).2 ⟨⟨?_, by linarith⟩, k - 1, ?_⟩
      · linarith [hp.1, A.stop_lt, A.start_lt]
      · rw [sub_smul, one_smul]
        ring
    rw [e, A.diff_eq_zero (Or.inl h.le), A.diff_eq_zero (Or.inr (by linarith [hp.1]))]

/-- The curve is smooth in `ℝ⁴`. -/
theorem contDiff_coe_curve : ContDiff ℝ ∞ fun p : ℝ × ℝ => (A.curve p.1 p.2 : E4) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hK : ContDiff ℝ ∞ fun t => (K 0 t : E4) :=
    contMDiff_iff_contDiff.1
      ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp (K.contMDiff 0))
  rw [funext fun p : ℝ × ℝ => A.coe_curve p.1 p.2]
  refine (hK.comp contDiff_snd).add (contDiff_iff_contDiffAt.2 fun p => ?_)
  exact ContDiffAt.congr_of_eventuallyEq
    (A.contDiff_diff.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt
    (A.eventually_diff_eq p.1 p.2)

/-- The curve is smooth in time and parameter. -/
theorem contMDiff_curve :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => A.curve p.1 p.2 := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Manifold.contMDiff_sphere_prod_of_contDiff A.contDiff_coe_curve fun p => (A.curve _ _).2

/-- The curve is smooth at each time. -/
theorem contMDiff_curve_apply (u : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (A.curve u) :=
  A.contMDiff_curve.comp (contMDiff_const.prodMk contMDiff_id)

/-- The curve has period `2π`. -/
theorem periodic_curve (u : ℝ) : Function.Periodic (A.curve u) (2 * π) := fun t => by
  simp only [curve, toIcoMod_add_right, K.periodic 0 t]

/-- Outside the interval, and for the time `1` near its ends, the velocity is that of the
knot. -/
theorem deriv_diff_eq_zero {u t : ℝ}
    (h : t ≤ A.start ∨ A.stop ≤ t ∨ (u = 1 ∧ (A.param t ≤ 1 / 4 ∨ 3 / 4 ≤ A.param t))) :
    deriv (A.diff u) t = 0 := by
  have hc : Continuous (deriv (A.diff u)) :=
    (A.contDiff_diff_apply u).continuous_deriv (by simp)
  have key : ∀ S : Set ℝ, IsOpen S → (∀ s ∈ S, A.diff u s = 0) → t ∈ closure S →
      deriv (A.diff u) t = 0 := fun S hS hz ht => by
    refine (isClosed_eq hc continuous_const).closure_subset_iff.2 (fun s hs => ?_) ht
    change deriv (A.diff u) s = 0
    have he : A.diff u =ᶠ[𝓝 s] fun _ => 0 := Filter.eventually_of_mem (hS.mem_nhds hs) hz
    rw [he.deriv_eq, deriv_const]
  have hwidth := A.width_pos
  rcases h with h | h | ⟨rfl, h | h⟩
  · exact key (Iio A.start) isOpen_Iio (fun s hs => A.diff_eq_zero (Or.inl (le_of_lt hs)))
      (by rwa [closure_Iio, mem_Iic])
  · exact key (Ioi A.stop) isOpen_Ioi (fun s hs => A.diff_eq_zero (Or.inr (le_of_lt hs)))
      (by rwa [closure_Ioi, mem_Ici])
  · refine key (Iio (A.start + (A.stop - A.start) / 4)) isOpen_Iio (fun s hs => ?_) ?_
    · rw [diff, A.arcAt_eq_meridian (Or.inr (Or.inr ⟨rfl, Or.inl ?_⟩)), sub_self]
      rw [param, div_le_iff₀ hwidth]
      linarith [mem_Iio.1 hs]
    · rw [closure_Iio, mem_Iic]
      rw [param, div_le_iff₀ hwidth] at h
      linarith
  · refine key (Ioi (A.start + 3 * (A.stop - A.start) / 4)) isOpen_Ioi (fun s hs => ?_) ?_
    · rw [diff, A.arcAt_eq_meridian (Or.inr (Or.inr ⟨rfl, Or.inr ?_⟩)), sub_self]
      rw [param, le_div_iff₀ hwidth]
      linarith [mem_Ioi.1 hs]
    · rw [closure_Ioi, mem_Ici]
      rw [param, le_div_iff₀ hwidth] at h
      linarith

/-- Where the difference stands still the curve has the velocity of the knot. -/
theorem deriv_coe_curve_eq {u t : ℝ}
    (h : deriv (A.diff u) (toIcoMod two_pi_pos A.start t) = 0) :
    deriv (fun s => (A.curve u s : E4)) t = deriv (fun s => (K 0 s : E4)) t := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hK : ContDiff ℝ ∞ fun t => (K 0 t : E4) :=
    contMDiff_iff_contDiff.1
      ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp (K.contMDiff 0))
  set k := toIcoDiv two_pi_pos A.start t
  have hev : (fun s => (A.curve u s : E4)) =ᶠ[𝓝 t]
      fun s => (K 0 s : E4) + A.diff u (s - k • (2 * π)) := by
    have hcont : Tendsto (fun s : ℝ => ((u, s) : ℝ × ℝ)) (𝓝 t) (𝓝 (u, t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hcont.eventually (A.eventually_diff_eq u t)] with s hs
    rw [A.coe_curve, hs]
  have hD : HasDerivAt (fun s => A.diff u (s - k • (2 * π))) (0 : E4) t := by
    have h1 : HasDerivAt (A.diff u) (0 : E4) (t - k • (2 * π)) :=
      h ▸ ((A.contDiff_diff_apply u).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s - k • (2 * π)) 1 t := (hasDerivAt_id' t).sub_const _
    simpa [Function.comp_def] using h1.scomp t h2
  have hKd := (hK.differentiable (by simp) t).hasDerivAt
  rw [hev.deriv_eq]
  exact (hKd.add hD).deriv.trans (add_zero _)

/-- Inside the interval the curve is the arc. -/
theorem eventually_curve_eq {u t : ℝ}
    (h : toIcoMod two_pi_pos A.start t ∈ Ioo A.start A.stop) :
    A.curve u =ᶠ[𝓝 t] fun s =>
      A.arcAt u (s - toIcoDiv two_pi_pos A.start t • (2 * π)) := by
  set k := toIcoDiv two_pi_pos A.start t
  filter_upwards [(isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
    (show t ∈ (fun s : ℝ => s - k • (2 * π)) ⁻¹' Ioo A.start A.stop from h)] with s hs
  have e : toIcoMod two_pi_pos A.start s = s - k • (2 * π) :=
    (toIcoMod_eq_iff two_pi_pos).2
      ⟨⟨hs.1.le, hs.2.trans A.stop_lt⟩, k, (sub_add_cancel _ _).symm⟩
  rw [A.curve_of_mem (e ▸ hs.2.le), e]

/-- The place in the interval grows at a constant rate. -/
theorem deriv_param (t : ℝ) : HasDerivAt A.param (1 / (A.stop - A.start)) t :=
  ((hasDerivAt_id t).sub_const _).div_const _

/-- The velocity of the coordinates never vanishes in the interval. -/
theorem deriv_coord_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    deriv (fun v => A.coord u v) v ≠ 0 := by
  set w := 2 * v - 1 / 2 with hw
  have hwd : HasDerivAt (fun v : ℝ => 2 * v - 1 / 2) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const (1 / 2)
  have hA : HasDerivAt (fun v => A.dir + A.len * passAngleAt u v)
      (A.len * ((1 - u) * 1 + u * (deriv passAngle w * 2 / 2))) v :=
    ((((hasDerivAt_id' v).const_mul (1 - u)).add
      ((((((contDiff_passAngle.differentiable (by simp) w).hasDerivAt).comp v hwd).div_const
        2).const_add (1 / 4)).const_mul u)).const_mul A.len).const_add A.dir
  intro h0
  have hd : HasDerivAt (A.coord u) (0 : ℝ × ℝ × ℝ) v :=
    h0 ▸ ((A.contDiff_coord_apply u).differentiable (by simp) v).hasDerivAt
  have hd3 : HasDerivAt (fun v => (A.coord u v).2.2) 0 v :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt v hd)
  have h3 := hd3.unique hA
  have hang := deriv_passAngle_nonneg w
  have hz : (1 - u) * 1 + u * (deriv passAngle w * 2 / 2) = 0 :=
    (mul_eq_zero.1 h3.symm).resolve_left A.len_ne
  have hu1 : u = 1 := by nlinarith [mul_nonneg hu.1 hang.1, hu.2]
  subst hu1
  have hmid := hang.2 (by linarith)
  have hT : HasDerivAt (fun v => A.angle + A.sign * (2 * π) * passTurnAt 1 v)
      (A.sign * (2 * π) * (deriv passTurn w * 2)) v := by
    have := (((contDiff_passTurn.differentiable (by simp) w).hasDerivAt.comp v hwd).const_mul
      (A.sign * (2 * π))).const_add A.angle
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [passTurnAt])
  have hd1 : HasDerivAt (fun v => (A.coord 1 v).1) 0 v :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt v hd)
  have h1 := hd1.unique hT
  rw [deriv_passTurn_of_depth.2 hmid] at h1
  rcases A.sign_eq with e | e <;> simp [e, pi_ne_zero] at h1

/-- The velocity of the curve never vanishes. -/
theorem mfderiv_curve_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (A.curve u) t ≠ 0 := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
    ((A.contMDiff_curve_apply u).mdifferentiableAt (by simp)) ?_
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  by_cases h : toIcoMod two_pi_pos A.start t ∈ Ioo A.start A.stop
  · set k := toIcoDiv two_pi_pos A.start t
    have he : (fun s => (A.curve u s : E4)) =ᶠ[𝓝 t]
        fun s => (passTube κ A.tube A.radius (A.coord u (A.param (s - k • (2 * π)))) : E4) :=
      (A.eventually_curve_eq h).fun_comp Subtype.val
    rw [he.deriv_eq]
    have hp : HasDerivAt (fun s => A.param (s - k • (2 * π))) (1 / (A.stop - A.start)) t := by
      have h2 := (A.deriv_param (t - k • (2 * π))).comp t
        ((hasDerivAt_id' t).sub_const (k • (2 * π)))
      exact h2.congr_deriv (mul_one _)
    have hc := ((A.contDiff_coord_apply u).differentiable
      (by simp) (A.param (t - k • (2 * π)))).hasDerivAt.scomp t hp
    have hF := ((contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).differentiable
      (by simp) (A.coord u (A.param (t - k • (2 * π))))).hasFDerivAt.comp_hasDerivAt t hc
    intro h0
    have h1 := fderiv_coe_passTube_injective A.framed A.tube A.radius_pos A.radius_lt _
      ((hF.deriv.symm.trans h0).trans (map_zero _).symm)
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact (one_div_ne_zero A.width_pos.ne') h2
    · exact A.deriv_coord_ne_zero hu _ h2
  · rw [A.deriv_coe_curve_eq (A.deriv_diff_eq_zero ?_)]
    · exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((K.contMDiff 0).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero 0 t)
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      exact h.imp id Or.inl

/-- The arc lies in the closed solid torus. -/
theorem arcAt_mem_image {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    A.arcAt u t ∈ κ A.tube '' (univ ×ˢ closedBall (0 : ℂ) A.radius) :=
  passTube_mem_image κ A.tube A.radius_pos A.radius_lt (mul_nonneg hu (passDepth_mem _).1)

/-- The arc does not meet itself. -/
theorem injective_arcAt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (hs : s ∈ Icc A.start A.stop) (ht : t ∈ Icc A.start A.stop) (h : A.arcAt u s = A.arcAt u t) :
    s = t := by
  suffices hv : A.param s = A.param t by
    rw [param, param, div_left_inj' A.width_pos.ne'] at hv
    linarith
  obtain ⟨⟨j, hj⟩, -, k, hk⟩ :=
    (passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 h
  have hw := A.param_mem hs
  have hw' := A.param_mem ht
  have hk0 : k = 0 := by
    have h1 := passAngleAt_mem hu hw
    have h2 := passAngleAt_mem hu hw'
    have hlt : |(k : ℝ) * (2 * π)| < 1 * (2 * π) := by
      rw [← hk, show A.dir + A.len * passAngleAt u (A.param s) -
          (A.dir + A.len * passAngleAt u (A.param t)) =
          A.len * (passAngleAt u (A.param s) - passAngleAt u (A.param t)) by ring, abs_mul]
      have : |passAngleAt u (A.param s) - passAngleAt u (A.param t)| ≤ 1 :=
        abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      calc |A.len| * _ ≤ |A.len| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ < _ := by linarith [A.abs_len, pi_pos]
    rw [abs_mul, abs_of_pos two_pi_pos] at hlt
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right hlt two_pi_pos.le)
  subst hk0
  have hA : passAngleAt u (A.param s) = passAngleAt u (A.param t) := by
    have : A.len * (passAngleAt u (A.param s) - passAngleAt u (A.param t)) = 0 := by
      push_cast at hk
      linear_combination hk
    linarith [(mul_eq_zero.1 this).resolve_left A.len_ne]
  by_contra hne
  wlog hlt : A.param s < A.param t generalizing s t j
  · exact this (j := -j) ht hs h.symm (by push_cast; linarith) hw' hw
      (by push_cast at hk ⊢; linarith) hA.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set p := 2 * A.param s - 1 / 2
  set q := 2 * A.param t - 1 / 2
  have hpq : p < q := by linarith
  have hmono := monotone_passAngle hpq.le
  have hu1 : u = 1 := by
    rw [passAngleAt, passAngleAt] at hA
    nlinarith [mul_le_mul_of_nonneg_left hmono hu.1, hu.2]
  subst hu1
  rw [passAngleAt, passAngleAt] at hA
  obtain ⟨hp, hq⟩ := eq_of_passAngle_eq hpq (show passAngle p = passAngle q by linarith)
  simp only [passTurnAt] at hj
  rw [passTurn_of_mem hp, passTurn_of_mem hq] at hj
  have hlt' : |(j : ℝ) * (2 * π)| < 1 * (2 * π) := by
    rw [← hj]
    rcases A.sign_eq with e | e <;> rw [e, abs_lt] <;> constructor <;>
      nlinarith [hp.1, hp.2, hq.1, hq.2, pi_pos]
  rw [abs_mul, abs_of_pos two_pi_pos] at hlt'
  have hj0 : j = 0 :=
    Int.abs_lt_one_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right hlt' two_pi_pos.le)
  rw [hj0] at hj
  rcases A.sign_eq with e | e <;> rw [e] at hj <;> push_cast at hj <;> nlinarith [pi_pos]

/-- The curve does not meet itself within a period. -/
theorem injective_curve {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : A.curve u s = A.curve u t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hs := toIcoMod_mem_Ico two_pi_pos A.start s
  have ht := toIcoMod_mem_Ico two_pi_pos A.start t
  rcases le_or_gt (toIcoMod two_pi_pos A.start s) A.stop with h1 | h1 <;>
    rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with h2 | h2
  · rw [A.curve_of_mem h1, A.curve_of_mem h2] at h
    have e := A.injective_arcAt hu ⟨hs.1, h1⟩ ⟨ht.1, h2⟩ h
    refine ⟨toIcoDiv two_pi_pos A.start s - toIcoDiv two_pi_pos A.start t, ?_⟩
    simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at e
    push_cast
    linarith
  · rw [A.curve_of_mem h1, A.curve_of_notMem h2, ← apply_toIcoMod K A.start] at h
    exact absurd (h ▸ A.arcAt_mem_image hu.1 _) (A.off_tubes _ ⟨h2, ht.2⟩ _)
  · rw [A.curve_of_notMem h1, A.curve_of_mem h2, ← apply_toIcoMod K A.start] at h
    exact absurd (h.symm ▸ A.arcAt_mem_image hu.1 _) (A.off_tubes _ ⟨h1, hs.2⟩ _)
  · rw [A.curve_of_notMem h1, A.curve_of_notMem h2] at h
    exact (K.injective h).2

/-- The knot at the time `u`. -/
def knot (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : Knot.Link (𝓡 3) S3 1 where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun _ := A.curve u
  contMDiff' _ := A.contMDiff_curve_apply u
  periodic' _ := A.periodic_curve u
  mfderiv_ne_zero' _ := A.mfderiv_curve_ne_zero hu
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, A.injective_curve hu h⟩

/-- The banded knot. -/
def banded : Knot.Link (𝓡 3) S3 1 := A.knot 1 ⟨zero_le_one, le_rfl⟩

/-- The curve misses the cores. -/
theorem curve_notMem_tubeCores (u t : ℝ) :
    A.curve u t ∉ Clasper.GraphClasper.tubeCores κ := by
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with h | h
  · rw [A.curve_of_mem h, arcAt]
    exact passTube_notMem_tubeCores A.framed _ A.radius_pos A.radius_lt _
  · rw [A.curve_of_notMem h, ← apply_toIcoMod K A.start]
    intro hmem
    obtain ⟨y, s, hs⟩ := mem_iUnion.1 hmem
    exact A.off_tubes _ ⟨h, hm.2⟩ y ⟨(s, 0), ⟨mem_univ _, mem_closedBall_self A.radius_pos.le⟩, hs⟩

/-- The knot after the pass is isotopic off the cores to the banded knot. -/
theorem isotopicOff : IsotopicOff κ K' A.banded := by
  refine ⟨fun u => A.knot (smoothTransition u)
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩, ?_, ?_, ?_,
    fun u t => A.curve_notMem_tubeCores _ t⟩
  · exact A.contMDiff_curve.comp
      (((smoothTransition.contDiff.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd)
  · refine Knot.Link.ext fun i t => ?_
    rw [Fin.fin_one_eq_zero i, ← A.curve_zero t]
    exact congrArg (fun u => A.curve u t) smoothTransition.zero
  · exact Knot.Link.ext fun i t => congrArg (fun u => A.curve u t) smoothTransition.one

end PassArc

end SkeinStructure.NullType

end
