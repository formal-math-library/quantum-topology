import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPointFamily

/-!
# Small moves of families of points on the surface of a gluing pattern

Near a family, a point which is on a cocore has its position near the bottom of the lower leg or
near the bottom of the upper one, in which case it jumps. Every other point keeps its position
nearly. The jumps of two successive small moves add up, and two positions change their order in a
small move only if one was straight above the other.

## Main definitions

* `Canon.GluingPattern.landing`: where a point lands after a jump, or stays.
* `Canon.GluingPattern.IsRadius`: a distance within which moves are small.
* `Canon.GluingPattern.moveNhd`, `Canon.GluingPattern.jumps`: the small moves and their jumps.

## Main results

* `Canon.GluingPattern.moveNhd_mem_nhds`: small moves form a neighbourhood.
* `Canon.GluingPattern.jumps_trans`: jumps of successive small moves add.
* `Canon.re_eq_of_lexKey_reversed`: only positions straight above one another change their order.
-/

open Set Topology Filter Complex

noncomputable section

namespace Canon

/-- Two positions whose real parts, and whose imaginary parts, differ by at least `2 * δ` when
different change their order in a move shorter than `δ` only if they have the same real part. -/
theorem re_eq_of_lexKey_reversed {δ : ℝ} {z w z' w' : ℂ} (hre : z.re ≠ w.re → 2 * δ ≤ |z.re - w.re|)
    (him : z.im ≠ w.im → 2 * δ ≤ |z.im - w.im|) (hz : dist z' z < δ) (hw : dist w' w < δ)
    (h : lexKey z < lexKey w) (h' : lexKey w' < lexKey z') :
    z.re = w.re ∧ z.im < w.im ∧ z'.im < w'.im ∧ w'.re < z'.re := by
  have hzr := (abs_re_le_norm (z' - z)).trans_lt (dist_eq_norm z' z ▸ hz)
  have hzi := (abs_im_le_norm (z' - z)).trans_lt (dist_eq_norm z' z ▸ hz)
  have hwr := (abs_re_le_norm (w' - w)).trans_lt (dist_eq_norm w' w ▸ hw)
  have hwi := (abs_im_le_norm (w' - w)).trans_lt (dist_eq_norm w' w ▸ hw)
  simp only [sub_re, sub_im, abs_lt] at hzr hzi hwr hwi
  rw [lexKey_lt_lexKey] at h h'
  rcases h with h | ⟨h₁, h₂⟩
  · have := hre h.ne
    rw [abs_of_neg (sub_neg.2 h)] at this
    rcases h' with h' | ⟨h', -⟩ <;> linarith
  · have := him h₂.ne
    rw [abs_of_neg (sub_neg.2 h₂)] at this
    refine ⟨h₁, h₂, by linarith, ?_⟩
    rcases h' with h' | ⟨-, h'⟩
    · exact h'
    · linarith

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The place on the upper leg of a band across from a place at the bottom of the lower one. -/
def across (p : Fin n) (z : ℂ) : ℂ := P.upperEnd p (P.lowerEnd p z)

theorem across_re (p : Fin n) (z : ℂ) :
    (P.across p z).re = 2 * (P.fst p : ℕ) + 2 * (P.snd p : ℕ) + 1 - z.re := by
  simp [across, upperEnd, lowerEnd]
  ring

theorem across_im (p : Fin n) (z : ℂ) : (P.across p z).im = -z.im - 4 := by
  simp [across, upperEnd, lowerEnd]
  ring

theorem continuous_across (p : Fin n) : Continuous (P.across p) :=
  (P.continuous_upperEnd p).comp (P.continuous_lowerEnd p)

theorem dist_across (p : Fin n) (z w : ℂ) : dist (P.across p z) (P.across p w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_neg (z - w)]
  simp [across, upperEnd, lowerEnd]
  ring_nf

/-- A point of a cocore is at the bottom of the lower leg of its band. -/
theorem position_of_mem_cocore {x : P.Surface} {p : Fin n} (h : x ∈ P.cocore p) :
    (P.position x).im = -2 ∧ 2 * ((P.fst p : ℕ) : ℝ) < (P.position x).re ∧
      (P.position x).re < 2 * (P.fst p : ℕ) + 1 := by
  obtain ⟨w, hw : (w : ℂ).im = 0, rfl⟩ := h
  rw [position_bandMap, P.bandPosition_of_nonpos hw.le]
  have := w.2.1.1
  have := w.2.1.2
  simp [lowerEnd, hw]
  constructor <;> linarith

/-- Only the points of cocores are as low as height `-2`. -/
theorem exists_mem_cocore_of_im_position {x : P.Surface} (h : (P.position x).im = -2) :
    ∃ p, x ∈ P.cocore p := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rw [position_discMap] at h
    linarith [neg_one_lt_im_of_mem_gluingDisc z.2]
  · rw [position_bandMap] at h
    rcases le_or_gt (w : ℂ).im 0 with hw | hw
    · rw [P.bandPosition_of_nonpos hw] at h
      simp [lowerEnd] at h
      exact ⟨i, w, h, rfl⟩
    · rw [P.bandPosition_of_pos hw] at h
      simp [upperEnd] at h
      linarith

theorem eq_of_abs_re_sub_lt {p q : Fin n × Bool} {s t : ℝ} (hs : 2 * (P.place p : ℕ) < s)
    (hs' : s < 2 * (P.place p : ℕ) + 1) (ht : 2 * (P.place q : ℕ) < t)
    (ht' : t < 2 * (P.place q : ℕ) + 1) (h : |s - t| < 1) : p = q := by
  refine P.place.injective (Fin.ext ?_)
  rw [abs_lt] at h
  have h₁ : ((P.place p : ℕ) : ℝ) < (P.place q : ℕ) + 1 := by linarith
  have h₂ : ((P.place q : ℕ) : ℝ) < (P.place p : ℕ) + 1 := by linarith
  norm_cast at h₁ h₂
  omega

/-- Where a point lands: at its position, or across the band at whose cocore it is. -/
def landing (c : P.PointFamily r) (i : Fin r) : Option (Fin n) → ℂ
  | none => P.position (c.point i)
  | some p => P.across p (P.position (c.point i))

/-- The jumps which can be made: of points on cocores, across their bands. -/
def CanLand (c : P.PointFamily r) (i : Fin r) : Option (Fin n) → Prop
  | none => True
  | some p => c.point i ∈ P.cocore p

theorem neg_two_le_im_landing (c : P.PointFamily r) (i : Fin r) {o : Option (Fin n)}
    (h : P.CanLand c i o) : -2 ≤ (P.landing c i o).im := by
  cases o with
  | none => exact P.neg_two_le_im_position _
  | some p =>
    simp only [landing, across_im]
    linarith [(P.position_of_mem_cocore h).1]

theorem landing_some_bounds {c : P.PointFamily r} {i : Fin r} {p : Fin n}
    (h : P.CanLand c i (some p)) :
    (P.landing c i (some p)).im = -2 ∧ 2 * ((P.snd p : ℕ) : ℝ) < (P.landing c i (some p)).re ∧
      (P.landing c i (some p)).re < 2 * (P.snd p : ℕ) + 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := P.position_of_mem_cocore h
  simp only [landing, across_re, across_im]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A point has one landing near a place. -/
theorem canLand_unique {c : P.PointFamily r} {i : Fin r} {o o' : Option (Fin n)}
    (h : P.CanLand c i o) (h' : P.CanLand c i o')
    (hd : dist (P.landing c i o) (P.landing c i o') < 1) : o = o' := by
  have hre := (abs_re_le_norm _).trans_lt (dist_eq_norm (P.landing c i o) _ ▸ hd)
  rw [sub_re] at hre
  rcases o with - | p <;> rcases o' with - | q
  · rfl
  · obtain ⟨-, a, b⟩ := P.position_of_mem_cocore h'
    obtain ⟨-, a', b'⟩ := P.landing_some_bounds h'
    have := P.eq_of_abs_re_sub_lt (p := (q, false)) (q := (q, true)) a b a' b' hre
    simp at this
  · obtain ⟨-, a, b⟩ := P.position_of_mem_cocore h
    obtain ⟨-, a', b'⟩ := P.landing_some_bounds h
    have := P.eq_of_abs_re_sub_lt (p := (p, true)) (q := (p, false)) a' b' a b hre
    simp at this
  · obtain ⟨-, a, b⟩ := P.position_of_mem_cocore h
    obtain ⟨-, a', b'⟩ := P.position_of_mem_cocore h'
    exact congrArg some (congrArg Prod.fst
      (P.eq_of_abs_re_sub_lt (p := (p, false)) (q := (q, false)) a b a' b' (by simp)))

/-- Points land at different places. -/
theorem injective_landing {c : P.PointFamily r} {o : Fin r → Option (Fin n)}
    (ho : ∀ i, P.CanLand c i (o i)) : Function.Injective fun i => P.landing c i (o i) := by
  intro i j h
  dsimp only at h
  have hi := ho i
  have hj := ho j
  rcases ei : o i with - | p <;> rcases ej : o j with - | q <;> rw [ei, ej] at h <;>
    rw [ei] at hi <;> rw [ej] at hj
  · exact c.2.1 (P.injective_position h)
  · obtain ⟨e, a, b⟩ := P.landing_some_bounds hj
    rw [← h] at e a b
    obtain ⟨s, hs⟩ := P.exists_mem_cocore_of_im_position e
    obtain ⟨-, a', b'⟩ := P.position_of_mem_cocore hs
    have := P.eq_of_abs_re_sub_lt (p := (s, false)) (q := (q, true)) a' b' a b (by simp [landing])
    simp at this
  · obtain ⟨e, a, b⟩ := P.landing_some_bounds hi
    rw [h] at e a b
    obtain ⟨s, hs⟩ := P.exists_mem_cocore_of_im_position e
    obtain ⟨-, a', b'⟩ := P.position_of_mem_cocore hs
    have := P.eq_of_abs_re_sub_lt (p := (p, true)) (q := (s, false)) a b a' b' (by simp [landing])
    simp at this
  · obtain ⟨-, a, b⟩ := P.landing_some_bounds hi
    obtain ⟨-, a', b'⟩ := P.landing_some_bounds hj
    obtain rfl : p = q := congrArg Prod.fst
      (P.eq_of_abs_re_sub_lt (p := (p, true)) (q := (q, true)) a b a' b' (by simp [h]))
    have h' := congrArg (fun z => P.lowerEnd p (z - ((2 * (P.snd p : ℕ) : ℝ) - 2 * I))) h
    simp only [landing, across, upperEnd, one_mul, add_sub_cancel_right, lowerEnd_lowerEnd] at h'
    exact c.2.1 (P.injective_position h')

/-- A distance within which a move from the family is small: it is at most a quarter and at most
half of the gaps between the real parts and between the imaginary parts of the landings, and of
their gaps to height `-2`. -/
structure IsRadius (c : P.PointFamily r) (δ : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < δ
  /-- It is at most a quarter. -/
  le_quarter : δ ≤ 1 / 4
  /-- Different real parts are far apart. -/
  re_gap : ∀ i j o o', (P.landing c i o).re ≠ (P.landing c j o').re →
    2 * δ ≤ |(P.landing c i o).re - (P.landing c j o').re|
  /-- Different imaginary parts are far apart. -/
  im_gap : ∀ i j o o', (P.landing c i o).im ≠ (P.landing c j o').im →
    2 * δ ≤ |(P.landing c i o).im - (P.landing c j o').im|
  /-- A point which is not on a cocore is well above height `-2`. -/
  bottom_gap : ∀ i, (P.position (c.point i)).im ≠ -2 → 2 * δ ≤ |(P.position (c.point i)).im + 2|

theorem exists_isRadius (c : P.PointFamily r) : ∃ δ, P.IsRadius c δ := by
  have key : ∀ {ι : Type} [Finite ι] (f : ι → ℝ),
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a, f a ≠ 0 → 2 * δ ≤ |f a| := fun {ι} _ f =>
    eventually_all.2 fun a => by
      by_cases ha : f a = 0
      · exact Eventually.of_forall fun _ h => absurd ha h
      · have : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous fun δ : ℝ => 2 * δ := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (this.eventually (eventually_le_nhds (abs_pos.2 ha))).mono fun _ h _ => h
  obtain ⟨δ, h₁, h₂, h₃, hpos, hq⟩ :=
    ((key fun a : (Fin r × Option (Fin n)) × (Fin r × Option (Fin n)) =>
        (P.landing c a.1.1 a.1.2).re - (P.landing c a.2.1 a.2.2).re).and
      ((key fun a : (Fin r × Option (Fin n)) × (Fin r × Option (Fin n)) =>
        (P.landing c a.1.1 a.1.2).im - (P.landing c a.2.1 a.2.2).im).and
      ((key fun i => (P.position (c.point i)).im + 2).and
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))))).exists
  exact ⟨δ, hpos, hq, fun i j o o' h => h₁ ((i, o), j, o') (sub_ne_zero.2 h),
    fun i j o o' h => h₂ ((i, o), j, o') (sub_ne_zero.2 h),
    fun i h => h₃ i fun e => h (eq_neg_of_add_eq_zero_left e)⟩

/-- The chosen radius of small moves from a family. -/
def radius (c : P.PointFamily r) : ℝ := (P.exists_isRadius c).choose

theorem isRadius_radius (c : P.PointFamily r) : P.IsRadius c (P.radius c) :=
  (P.exists_isRadius c).choose_spec

/-- The small moves from a family: every point stays within the radius of one of its landings, and
every framing turns by less than a right angle. -/
def moveNhd (c : P.PointFamily r) : Set (P.PointFamily r) :=
  {y | ∀ i, (∃ o, P.CanLand c i o ∧
      dist (P.position (y.point i)) (P.landing c i o) < P.radius c) ∧
    ‖y.framing i - c.framing i‖ < ‖c.framing i‖ / 4}

/-- Near a family every point keeps near one of its landings. -/
theorem eventually_dist_landing (c : P.PointFamily r) (i : Fin r) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 c, ∃ o, P.CanLand c i o ∧
      dist (P.position (y.point i)) (P.landing c i o) < δ := by
  by_cases h : ∃ p, c.point i ∈ P.cocore p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨w, hw : (w : ℂ).im = 0, hwx⟩ := hp
    have hl : P.lowerEnd p w = P.position (c.point i) := by
      rw [← hwx, position_bandMap, P.bandPosition_of_nonpos hw.le]
    have hu : P.upperEnd p w = P.landing c i (some p) := by
      rw [landing, across, ← hl, lowerEnd_lowerEnd]
    have := P.eventually_position_mem_union p w (Metric.ball_mem_nhds _ hδ)
      (Metric.ball_mem_nhds _ hδ)
    rw [show P.bandMap (p, w) = c.point i from hwx, hl, hu] at this
    exact ((PointFamily.continuous_point i).tendsto c |>.eventually this).mono fun y hy =>
      hy.elim (fun h => ⟨none, trivial, h⟩) fun h => ⟨some p, ⟨w, hw, hwx⟩, h⟩
  · have := ContinuousAt.comp (g := P.position) (x := c)
      (P.continuousAt_position (not_exists.1 h)) (PointFamily.continuous_point i).continuousAt
    exact (this.eventually_mem (Metric.ball_mem_nhds _ hδ)).mono fun y hy => ⟨none, trivial, hy⟩

/-- The small moves form a neighbourhood. -/
theorem moveNhd_mem_nhds (c : P.PointFamily r) : P.moveNhd c ∈ 𝓝 c := by
  change ∀ᶠ y in 𝓝 c, y ∈ P.moveNhd c
  simp only [moveNhd, mem_ofPred_eq]
  refine eventually_all.2 fun i => Eventually.and ?_ ?_
  · exact P.eventually_dist_landing c i (P.isRadius_radius c).pos
  · have : Tendsto (fun y : P.PointFamily r => ‖y.framing i - c.framing i‖) (𝓝 c) (𝓝 0) := by
      simpa using (((PointFamily.continuous_framing i).sub
        (continuous_const (y := c.framing i))).norm.tendsto c)
    exact this.eventually (eventually_lt_nhds (by simpa using c.2.2 i))

open scoped Classical in
/-- The jumps of a small move. -/
def jumps (c y : P.PointFamily r) (i : Fin r) : Option (Fin n) :=
  if h : ∃ o, P.CanLand c i o ∧ dist (P.position (y.point i)) (P.landing c i o) < P.radius c then
    h.choose
  else none

variable {P}

theorem canLand_jumps {c y : P.PointFamily r} (h : y ∈ P.moveNhd c) (i : Fin r) :
    P.CanLand c i (P.jumps c y i) ∧
      dist (P.position (y.point i)) (P.landing c i (P.jumps c y i)) < P.radius c := by
  rw [jumps, dif_pos (h i).1]
  exact (h i).1.choose_spec

theorem jumps_eq {c y : P.PointFamily r} (h : y ∈ P.moveNhd c) {i : Fin r} {o : Option (Fin n)}
    (ho : P.CanLand c i o)
    (hd : dist (P.position (y.point i)) (P.landing c i o) < 1 - P.radius c) :
    P.jumps c y i = o := by
  obtain ⟨h₁, h₂⟩ := canLand_jumps h i
  refine P.canLand_unique h₁ ho ?_
  have := dist_triangle_left (P.landing c i (P.jumps c y i)) (P.landing c i o)
    (P.position (y.point i))
  linarith

/-- A point which does not jump in a second small move has jumped in the move to the last family as
in the first one; one which jumps has not jumped before, was on the cocore of the same band, and
jumps across it. -/
theorem jumps_trans {c y z : P.PointFamily r} (hy : y ∈ P.moveNhd c) (hz : z ∈ P.moveNhd y)
    (hz' : z ∈ P.moveNhd c) (i : Fin r) :
    (P.jumps y z i = none → P.jumps c z i = P.jumps c y i) ∧
      ∀ p, P.jumps y z i = some p →
        P.jumps c y i = none ∧ c.point i ∈ P.cocore p ∧ P.jumps c z i = some p := by
  obtain ⟨h₁, d₁⟩ := canLand_jumps hy i
  obtain ⟨h₂, d₂⟩ := canLand_jumps hz i
  have q₁ := (P.isRadius_radius c).le_quarter
  have q₂ := (P.isRadius_radius y).le_quarter
  refine ⟨fun e => ?_, fun p e => ?_⟩
  · rw [e] at d₂
    refine jumps_eq hz' h₁ ?_
    have := dist_triangle (P.position (z.point i)) (P.position (y.point i))
      (P.landing c i (P.jumps c y i))
    simp only [landing] at d₂
    linarith
  · rw [e] at d₂ h₂
    obtain ⟨hb, a, b⟩ := P.position_of_mem_cocore h₂
    have hd := dist_eq_norm (P.position (y.point i)) _ ▸ d₁
    have hre := (abs_re_le_norm _).trans_lt hd
    have him := (abs_im_le_norm _).trans_lt hd
    rw [sub_re] at hre
    rw [sub_im] at him
    rcases ej : P.jumps c y i with - | q <;> rw [ej] at h₁ hre him d₁
    · have him0 : (P.position (c.point i)).im = -2 := by
        by_contra hne
        have := (P.isRadius_radius c).bottom_gap i hne
        simp only [landing, hb] at him
        rw [show |(P.position (c.point i)).im + 2| = |-2 - (P.position (c.point i)).im| by
          rw [← abs_neg]; ring_nf] at this
        have := (P.isRadius_radius c).pos
        linarith
      obtain ⟨s, hs⟩ := P.exists_mem_cocore_of_im_position him0
      obtain ⟨-, a', b'⟩ := P.position_of_mem_cocore hs
      obtain rfl : s = p := congrArg Prod.fst (P.eq_of_abs_re_sub_lt (p := (s, false))
        (q := (p, false)) a' b' a b (by
          simp only [landing] at hre
          rw [abs_sub_comm]
          linarith))
      refine ⟨rfl, hs, jumps_eq hz' (o := some s) hs ?_⟩
      have := dist_triangle (P.position (z.point i)) (P.landing y i (some s))
        (P.landing c i (some s))
      simp only [landing, P.dist_across] at this d₁ d₂ ⊢
      linarith
    · obtain ⟨-, a', b'⟩ := P.landing_some_bounds h₁
      have := P.eq_of_abs_re_sub_lt (p := (q, true)) (q := (p, false)) a' b' a b (by
        rw [abs_sub_comm]
        linarith)
      simp at this

end GluingPattern

end Canon

end
