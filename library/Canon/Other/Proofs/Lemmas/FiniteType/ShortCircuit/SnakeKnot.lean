import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.SnakeCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A knot through the strands of a pure braid in turn

The snake curve is put into space in the plane `y = 0`, and in the slab its passes at
`x = 1, …, 2k + 1` are replaced by the strands of a pure braid word. So the knot runs down the
strand in position `0`, up the next one, and so on, and meets the box in the geometric braid.

## Main results

* `Canon.BraidWord.Snake.knot`: the knot of a pure word on `2k + 1` strands.
* `Canon.BraidWord.Snake.range_inter_box`: it meets the box in the geometric braid.
-/

noncomputable section

open Set Filter Function Real Topology
open scoped ContDiff

namespace Canon

/-- A smooth map that agrees near a point with its shift by a length continues with that period,
and near every time the continuation is the map itself. -/
theorem eventually_fract_eq {E : Type*} {F : ℝ → E} {a M : ℝ}
    (hF : ∀ᶠ u in 𝓝 a, F (u + M) = F u) (t : ℝ) :
    ∀ᶠ s in 𝓝 t, F (a + M * Int.fract s) = F (a + M * (s - ⌊t⌋)) := by
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  rcases hl.eq_or_lt with he | hlt
  · have hc : ContinuousAt (fun s : ℝ => a + M * (s - ⌊t⌋)) t := by fun_prop
    have hc' : ∀ᶠ s in 𝓝 t, F (a + M * (s - ⌊t⌋) + M) = F (a + M * (s - ⌊t⌋)) := by
      have := hc.eventually (p := fun u => F (u + M) = F u)
        (by
          show ∀ᶠ y in 𝓝 (a + M * (t - ⌊t⌋)), _
          rw [show t - ↑⌊t⌋ = 0 by linarith, mul_zero, add_zero]
          exact hF)
      exact this
    filter_upwards [hc', Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)]
      with s hs hmem
    rcases lt_or_ge s t with hst | hst
    · have hfl : ⌊s⌋ = ⌊t⌋ - 1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [hmem.1], by push_cast; linarith⟩
      rw [Int.fract, hfl, ← hs]
      push_cast
      ring_nf
    · have hfl : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hmem.2]⟩
      rw [Int.fract, hfl]
  · filter_upwards [Ioo_mem_nhds hlt hu] with s hs
    rw [Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

namespace BraidWord.Snake

open BraidGroup (toPerm)
open SnakeCurve (x z)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} (w : BraidWord (2 * k + 1)) {T : ℝ}

/-- The deviation from the straight pass at a time. -/
def lateral (T : ℝ) : ℝ × ℝ :=
  if h : ⌊T⌋₊ < 2 * k + 1 then
    (strandX w ⟨_, h⟩ (w.length * (1 - z k T)) - ((⌊T⌋₊ : ℝ) + 1),
      strandY w ⟨_, h⟩ (w.length * (1 - z k T)))
  else 0

/-- The point at a time. -/
def point (T : ℝ) : V := !₂[x k T + (lateral w T).1, (lateral w T).2, z k T]

/-- The time within the first period. -/
def time (k : ℕ) (t : ℝ) : ℝ := -3 / 10 + (2 * k + 2) * Int.fract t

/-- The closed curve, of period one. -/
def loop (t : ℝ) : V := point w (time k t)

theorem point_two (T : ℝ) : point w T 2 = z k T := by simp [point]

theorem time_mem (k : ℕ) (t : ℝ) : time k t ∈ Ico (-3 / 10 : ℝ) (2 * k + 2 - 3 / 10) := by
  have h₀ := Int.fract_nonneg t
  have h₁ := Int.fract_lt_one t
  constructor <;> simp only [time] <;> nlinarith

theorem lateral_pass {p : Fin (2 * k + 1)} (h : |T - ((p : ℕ) + 1 / 2)| ≤ 1 / 4) :
    lateral w T = (strandX w p (w.length * (1 - z k T)) - (((p : ℕ) : ℝ) + 1),
      strandY w p (w.length * (1 - z k T))) := by
  rw [abs_le] at h
  have hT : (0 : ℝ) ≤ T := by linarith [(Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)]
  have hfl : ⌊T⌋₊ = (p : ℕ) := (Nat.floor_eq_iff hT).2 ⟨by linarith, by linarith⟩
  rw [lateral, dif_pos (by omega)]
  simp only [hfl, Fin.eta]

theorem point_pass {p : Fin (2 * k + 1)} (h : |T - ((p : ℕ) + 1 / 2)| ≤ 1 / 4) :
    point w T = strand w p (z k T) := by
  have h' := abs_le.1 h
  rw [point, lateral_pass w h, SnakeCurve.x_pass (j := (p : ℕ)) (by omega) (by linarith)
    (Or.inl (by linarith))]
  simp [strand]

variable (hw : toPerm (BraidGroup.ofWord w) = 1)
include hw

theorem lateral_of_notMem (h : z k T ∉ Ioo (0 : ℝ) 1) : lateral w T = 0 := by
  unfold lateral
  split_ifs with hT
  · have hs := strand_eq_nil w hw ⟨_, hT⟩ h
    have h0 := congrArg (fun v : V => v 0) hs
    have h1 := congrArg (fun v : V => v 1) hs
    simp [strand] at h0 h1
    simp [h0, h1, strandX, strandY]
  · rfl

/-- The curve is in a strand of the box or at a point of the plane outside the box. -/
theorem point_cases (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    (∃ p : Fin (2 * k + 1), |T - ((p : ℕ) + 1 / 2)| < 1 / 4 ∧ z k T ∈ Icc (0 : ℝ) 1 ∧
      point w T = strand w p (z k T)) ∨
    (point w T = !₂[x k T, 0, z k T] ∧ point w T ∉ box (2 * k + 1) ∧ lateral w T = 0) := by
  by_cases hz : z k T ∈ Icc (0 : ℝ) 1
  · obtain ⟨j, hj, hT⟩ := SnakeCurve.mem_pass_of_z_mem h₀ h₁ hz
    rcases lt_or_ge j (2 * k + 1) with hlt | hge
    · exact Or.inl ⟨⟨j, hlt⟩, hT, hz, point_pass w (p := ⟨j, hlt⟩) hT.le⟩
    · obtain rfl : j = 2 * k + 1 := le_antisymm hj hge
      rw [abs_lt] at hT
      push_cast at hT
      have hfl : 2 * k + 1 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      have hl : lateral w T = 0 := dif_neg (by omega)
      have hx : x k T = -1 := SnakeCurve.x_right (by linarith)
      refine Or.inr ⟨by simp [point, hl], fun hb => ?_, hl⟩
      have := hb.1.1
      simp [point, hl, hx] at this
      linarith
  · have hl : lateral w T = 0 := lateral_of_notMem w hw fun h => hz (Ioo_subset_Icc_self h)
    exact Or.inr ⟨by simp [point, hl], fun hb => hz (by simpa [point] using hb.2.2), hl⟩

theorem eventually_lateral_eq_zero (h : z k T ∉ Icc (0 : ℝ) 1) :
    ∀ᶠ S in 𝓝 T, lateral w S = 0 := by
  filter_upwards [(SnakeCurve.contDiff_z.continuous.continuousAt).eventually_mem
    (isClosed_Icc.isOpen_compl.mem_nhds h)] with S hS
  exact lateral_of_notMem w hw fun h' => hS (Ioo_subset_Icc_self h')

theorem contDiff_point : ContDiff ℝ ∞ (point w) := by
  have hX : ∀ p, ContDiff ℝ ∞ (fun S => strandX w p (w.length * (1 - z k S))) ∧
      ContDiff ℝ ∞ (fun S => strandY w p (w.length * (1 - z k S))) := fun p => by
    have h := contDiff_euclidean.1 ((contDiff_strand w p).comp (SnakeCurve.contDiff_z (k := k)))
    exact ⟨by simpa [strand, comp_def] using h 0, by simpa [strand, comp_def] using h 1⟩
  have hl : ContDiff ℝ ∞ (lateral w) := by
    refine contDiff_iff_contDiffAt.2 fun T => ?_
    by_cases hz : z k T ∈ Icc (0 : ℝ) 1
    · -- not at an integer, so the strand is constant nearby
      have hint : ∀ j : ℕ, T ≠ (j : ℝ) := fun j e =>
        SnakeCurve.z_notMem (T := T) (j := j) (by simp [e]) hz
      rcases lt_or_ge T 0 with hneg | hpos
      · have hev : lateral w =ᶠ[𝓝 T] fun S =>
            (strandX w ⟨0, by omega⟩ (w.length * (1 - z k S)) - ((0 : ℕ) + 1 : ℝ),
              strandY w ⟨0, by omega⟩ (w.length * (1 - z k S))) := by
          filter_upwards [Iio_mem_nhds hneg] with S hS
          have h0 : ⌊S⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt hS)
          rw [lateral, dif_pos (by omega)]
          simp only [h0]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact (((hX _).1.sub contDiff_const).prodMk (hX _).2).contDiffAt
      · have hlt : (⌊T⌋₊ : ℝ) < T := lt_of_le_of_ne (Nat.floor_le hpos) (fun e => hint _ e.symm)
        rcases lt_or_ge ⌊T⌋₊ (2 * k + 1) with hp | hp
        · have hev : lateral w =ᶠ[𝓝 T] fun S =>
              (strandX w ⟨_, hp⟩ (w.length * (1 - z k S)) - ((⌊T⌋₊ : ℝ) + 1),
                strandY w ⟨_, hp⟩ (w.length * (1 - z k S))) := by
            filter_upwards [Ioo_mem_nhds hlt (Nat.lt_floor_add_one T)] with S hS
            have hfl : ⌊S⌋₊ = ⌊T⌋₊ := (Nat.floor_eq_iff
              (le_trans (Nat.cast_nonneg _) hS.1.le)).2 ⟨hS.1.le, hS.2⟩
            rw [lateral, dif_pos (by omega)]
            simp only [hfl]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          exact (((hX _).1.sub contDiff_const).prodMk (hX _).2).contDiffAt
        · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hlt (Nat.lt_floor_add_one T)] with S hS
          have : ⌊T⌋₊ ≤ ⌊S⌋₊ := Nat.le_floor hS.1.le
          exact dif_neg (by omega)
    · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
        (eventually_lateral_eq_zero w hw hz)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · simpa [point] using SnakeCurve.contDiff_x.add hl.fst
  · simpa [point] using hl.snd
  · simpa [point] using SnakeCurve.contDiff_z

theorem eventually_point_add_period :
    ∀ᶠ u in 𝓝 (-3 / 10 : ℝ), point w (u + (2 * k + 2)) = point w u := by
  filter_upwards [Ioo_mem_nhds (show (-1 / 3 : ℝ) < -3 / 10 by norm_num)
    (show (-3 / 10 : ℝ) < -1 / 4 by norm_num)] with u hu
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hz : z k (u + (2 * k + 2)) = z k u := by
    rw [z, z, SnakeCurve.deep_eq_zero (Or.inr (by linarith [hu.1])),
      SnakeCurve.deep_eq_zero (Or.inl (by linarith [hu.2])),
      show π * (u + (2 * (k : ℝ) + 2)) = π * u + ((k + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      cos_add_nat_mul_two_pi]
  have hout : z k u ∉ Ioo (0 : ℝ) 1 := fun hm => by
    have hzu : z k u = 1 / 2 + 2 * cos (π * u) := by
      rw [z, SnakeCurve.deep_eq_zero (Or.inl (by linarith [hu.2]))]; ring
    have hc : cos (π / 3) ≤ cos (π * u) := by
      rw [← cos_neg (π * u)]
      exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos, hu.2]) (by linarith [pi_pos])
        (by nlinarith [pi_pos, hu.1])
    rw [cos_pi_div_three] at hc
    linarith [hm.2]
  simp only [point, lateral_of_notMem w hw hout,
    lateral_of_notMem w hw (show z k (u + (2 * k + 2)) ∉ _ from hz ▸ hout), hz,
    SnakeCurve.x_left hu.2.le, SnakeCurve.x_right (show 2 * k + 9 / 8 ≤ u + (2 * (k : ℝ) + 2) by
      linarith [hu.1])]

/-- Near every time the loop is the point at an affine time. -/
theorem loop_eventually (t : ℝ) :
    loop w =ᶠ[𝓝 t] fun s => point w (-3 / 10 + (2 * k + 2) * (s - ⌊t⌋)) :=
  eventually_fract_eq (eventually_point_add_period w hw) t

theorem contDiff_loop : ContDiff ℝ ∞ (loop w) :=
  contDiff_iff_contDiffAt.2 fun t =>
    ((contDiff_point w hw).comp (by fun_prop)).contDiffAt.congr_of_eventuallyEq
      (loop_eventually w hw t)

theorem deriv_loop (t : ℝ) :
    deriv (loop w) t = (2 * k + 2 : ℝ) • deriv (point w) (time k t) := by
  rw [(loop_eventually w hw t).deriv_eq]
  have h := ((contDiff_point w hw).differentiable (by simp) (time k t)).hasDerivAt.scomp_of_eq t
    (((((hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)).const_mul (2 * (k : ℝ) + 2))).const_add
      (-3 / 10)) rfl
  simpa [Function.comp_def] using h.deriv

theorem hasDerivAt_point (T : ℝ) (j : Fin 3) :
    HasDerivAt (fun S => point w S j) (deriv (point w) T j) T :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt T
    ((contDiff_point w hw).differentiable (by simp) T).hasDerivAt

theorem deriv_point_two (T : ℝ) : deriv (point w) T 2 = deriv (z k) T :=
  ((hasDerivAt_point w hw T 2).congr_of_eventuallyEq
    (Eventually.of_forall fun S => (point_two w S).symm)).deriv.symm

omit hw in
/-- The height is changing on the passes. -/
theorem deriv_z_ne_zero_of_pass {p : Fin (2 * k + 1)} (h : |T - ((p : ℕ) + 1 / 2)| ≤ 1 / 4) :
    deriv (z k) T ≠ 0 := by
  rw [abs_le] at h
  refine SnakeCurve.deriv_z_ne_zero (p : ℕ) (by omega) ?_ ?_
  · rw [if_neg (by omega)]; linarith
  · split_ifs with e
    · have : ((p : ℕ) : ℝ) = 2 * k := by rw [e]; push_cast; rfl
      linarith
    · linarith

/-- Seen from the front the curve is immersed. -/
theorem deriv_point_zero_or_two (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    deriv (point w) T 0 ≠ 0 ∨ deriv (point w) T 2 ≠ 0 := by
  rw [or_iff_not_imp_right, not_not, deriv_point_two w hw]
  intro hz
  rcases SnakeCurve.deriv_x_ne_zero_or h₀ h₁ with hx | hz'
  swap
  · exact absurd hz hz'
  have hnot : z k T ∉ Icc (0 : ℝ) 1 := fun hm => by
    obtain ⟨j, hj, hT⟩ := SnakeCurve.mem_pass_of_z_mem h₀ h₁ hm
    rcases lt_or_ge j (2 * k + 1) with hlt | hge
    · exact deriv_z_ne_zero_of_pass (p := ⟨j, hlt⟩) hT.le hz
    · obtain rfl : j = 2 * k + 1 := le_antisymm hj hge
      rw [abs_lt] at hT
      push_cast at hT
      exact SnakeCurve.deriv_z_ne_zero (2 * k + 1) le_rfl (by rw [if_pos rfl]; linarith)
        (by rw [if_neg (by omega)]; push_cast; linarith) hz
  have h0 := (hasDerivAt_point w hw T 0).congr_of_eventuallyEq (f₁ := x k) (by
    filter_upwards [eventually_lateral_eq_zero w hw hnot] with S hS
    simp [point, hS])
  rwa [← h0.deriv]

theorem deriv_point_ne_zero (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    deriv (point w) T ≠ 0 := fun h => by
  rcases deriv_point_zero_or_two w hw h₀ h₁ with h' | h' <;> exact h' (by rw [h]; rfl)

theorem deriv_loop_ne_zero (t : ℝ) : deriv (loop w) t ≠ 0 := by
  rw [deriv_loop w hw]
  exact smul_ne_zero (by positivity) (deriv_point_ne_zero w hw (time_mem k t).1 (time_mem k t).2)

omit hw in
theorem periodic_loop : Periodic (loop w) 1 := fun t => by simp [loop, time]

omit hw in
/-- A pass meets every height once. -/
theorem eq_of_pass {p : Fin (2 * k + 1)} {s t : ℝ} (hs : |s - ((p : ℕ) + 1 / 2)| ≤ 1 / 4)
    (ht : |t - ((p : ℕ) + 1 / 2)| ≤ 1 / 4) (h : z k s = z k t) : s = t := by
  rw [abs_le] at hs ht
  rcases lt_trichotomy s t with hlt | hlt | hlt
  · exact absurd h fun e => (SnakeCurve.z_lt_z_pass (k := k) (j := (p : ℕ)) (by omega)
      (by linarith) hlt (Or.inl (by linarith))).ne (by rw [e])
  · exact hlt
  · exact absurd h fun e => (SnakeCurve.z_lt_z_pass (k := k) (j := (p : ℕ)) (by omega)
      (by linarith) hlt (Or.inl (by linarith))).ne (by rw [e])

theorem point_injOn : InjOn (point w) (Ico (-3 / 10) (2 * k + 2 - 3 / 10)) := by
  intro s hs t ht h
  have hz : z k s = z k t := by rw [← point_two w, ← point_two w, h]
  rcases point_cases w hw hs.1 hs.2 with ⟨p, hp, hzs, es⟩ | ⟨es, ns, -⟩ <;>
    rcases point_cases w hw ht.1 ht.2 with ⟨q, hq, hzt, et⟩ | ⟨et, nt, -⟩
  · obtain rfl := (strand_injective w (es.symm.trans (h.trans et))).1
    exact eq_of_pass hp.le hq.le hz
  · exact absurd (h ▸ es ▸ strand_mem w p hzs) nt
  · exact absurd (h.symm ▸ et ▸ strand_mem w q hzt) ns
  · have hx : x k s = x k t := by
      have := congrArg (fun v : V => v 0) (es.symm.trans (h.trans et))
      simpa using this
    exact SnakeCurve.eq_of_eq hs.1 hs.2 ht.1 ht.2 hx hz

theorem coe_eq_of_loop_eq (s t : ℝ) (h : loop w s = loop w t) : (s : UnitAddCircle) = t := by
  have he := point_injOn w hw (time_mem k s) (time_mem k t) h
  simp only [time, add_right_inj, mul_eq_mul_left_iff] at he
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (he.resolve_right (by positivity))
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩)
  simp
  linarith

/-- The knot through the strands of a pure word. -/
def knot : Knot :=
  Knot.ofCurve (loop w) (contDiff_loop w hw) (periodic_loop w) (deriv_loop_ne_zero w hw)
    (coe_eq_of_loop_eq w hw)

omit hw in
/-- The time at which a pass is at a height of the slab. -/
def passTime (p : Fin (2 * k + 1)) (h : ℝ) : ℝ :=
  (p : ℕ) + 1 / 2 + (-1) ^ (p : ℕ) * arcsin ((1 / 2 - h) / 2) / π

omit hw in
theorem abs_passTime_sub_lt (p : Fin (2 * k + 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    |passTime p h - ((p : ℕ) + 1 / 2)| < 1 / 4 := by
  have e : |(-1 : ℝ) ^ (p : ℕ)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [passTime, add_sub_cancel_left, abs_div, abs_mul, e, one_mul, abs_of_pos pi_pos,
    div_lt_iff₀ pi_pos]
  have hlt : (1 / 4 : ℝ) < sin (π / 4) := by
    rw [sin_pi_div_four]; nlinarith [one_lt_sqrt_two]
  have hmem : π / 4 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [abs_lt]
  have hmem' : -(π / 4) ∈ Ico (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  constructor
  · rw [show -((1 : ℝ) / 4 * π) = -(π / 4) by ring, lt_arcsin_iff_sin_lt' hmem', sin_neg]
    linarith [hh.2]
  · rw [show (1 : ℝ) / 4 * π = π / 4 by ring,
      arcsin_lt_iff_lt_sin' (x := (1 / 2 - h) / 2) ⟨by linarith [pi_pos], hmem.2⟩]
    linarith [hh.1]

omit hw in
theorem z_passTime (p : Fin (2 * k + 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    z k (passTime p h) = h := by
  have hb := abs_passTime_sub_lt p hh
  rw [show passTime p h = (p : ℕ) + 1 / 2 + (passTime p h - ((p : ℕ) + 1 / 2)) by ring,
    SnakeCurve.z_pass hb.le]
  have hpe : π * (passTime p h - ((p : ℕ) + 1 / 2)) =
      (-1) ^ (p : ℕ) * arcsin ((1 / 2 - h) / 2) := by
    rw [passTime, add_sub_cancel_left, mul_div_cancel₀ _ pi_ne_zero]
  rw [hpe]
  have hs : sin (arcsin ((1 / 2 - h) / 2)) = (1 / 2 - h) / 2 :=
    sin_arcsin (by linarith [hh.2]) (by linarith [hh.1])
  rcases neg_one_pow_eq_or ℝ (p : ℕ) with e | e <;> rw [e] <;>
    simp only [one_mul, neg_one_mul, mul_neg, sin_neg, hs] <;> ring

omit hw in
theorem passTime_mem (p : Fin (2 * k + 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    passTime p h ∈ Ico (-3 / 10 : ℝ) (2 * k + 2 - 3 / 10) := by
  have hb := abs_lt.1 (abs_passTime_sub_lt p hh)
  have hp : ((p : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast Nat.lt_succ_iff.1 p.2
  have := (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ _)
  constructor <;> linarith

omit hw in
theorem exists_time_eq {T : ℝ} (hT : T ∈ Ico (-3 / 10 : ℝ) (2 * k + 2 - 3 / 10)) :
    time k ((T + 3 / 10) / (2 * k + 2)) = T := by
  have hpos : (0 : ℝ) < 2 * k + 2 := by positivity
  have hmem : (T + 3 / 10) / (2 * k + 2) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hT.1]) hpos.le, (div_lt_one hpos).2 (by linarith [hT.2])⟩
  rw [time, Int.fract_eq_self.2 hmem, mul_div_cancel₀ _ hpos.ne']
  ring

/-- The knot meets the box in the geometric braid. -/
theorem range_inter_box :
    range (loop w) ∩ box (2 * k + 1) = geometricBraid w := by
  ext v
  constructor
  · rintro ⟨⟨t, rfl⟩, hb⟩
    rcases point_cases w hw (time_mem k t).1 (time_mem k t).2 with ⟨p, -, hz, e⟩ | ⟨-, hn, -⟩
    · exact mem_iUnion.2 ⟨p, _, hz, e.symm⟩
    · exact absurd hb hn
  · intro hv
    refine ⟨?_, geometricBraid_subset_box w hv⟩
    obtain ⟨p, h, hh, rfl⟩ := mem_iUnion.1 hv
    refine ⟨(passTime p h + 3 / 10) / (2 * k + 2), ?_⟩
    rw [loop, exists_time_eq (passTime_mem p hh), point_pass w (abs_passTime_sub_lt p hh).le,
      z_passTime p hh]

end BraidWord.Snake

end Canon
