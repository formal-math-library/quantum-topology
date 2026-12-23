import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ContinuousPushOff
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PolygonRounding

/-!
# Spokes at the vertices of a polygon, with their quarter turns

A spoke is a vector at a vertex. Its quarter turns count how far it is turned, in the normal
planes of the two edges at the vertex, from the blackboard direction towards the vertical. When
neighbouring spokes differ by at most one quarter turn, linear interpolation gives a field along
the polygon that is nowhere tangent to it, also after rounding the corners, and that winds as
often as the quarter turns add up to.

## Main definitions

* `Canon.Polygon.IsTurnedSpokes`

## Main results

* `Canon.Polygon.coord_pos_of_even`, `Canon.Polygon.coord_pos_of_vertical`: how the condition on
  a spoke is checked.
* `Canon.Polygon.IsTurnedSpokes.exists_margin`
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology Real

namespace Canon.Polygon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The velocity at vertex `j` at the share `a` of the turn from the incoming edge to the
outgoing one. -/
def cornerVelocity (m : ℕ) (p : ℕ → Space) (j : ℕ) (a : ℝ) : Space :=
  velocity m p (uniformTime m) (j + (m - 1)) + a • bend m p (uniformTime m) j

/-- The spokes `W` at the vertices of the polygon `p` make `q` quarter turns from the blackboard
direction towards the vertical, in steps of at most one, and `k` whole turns in all. An odd
number of quarter turns means a vertical spoke. -/
structure IsTurnedSpokes (m : ℕ) (p W : ℕ → Space) (q : ℕ → ℤ) (k : ℤ) : Prop where
  spoke_last : W m = W 0
  turn_last : q m = q 0 + 4 * k
  turn_step : ∀ j < m, |q (j + 1) - q j| ≤ 1
  coord_pos : ∀ j < m, ∀ a ∈ Icc (0 : ℝ) 1,
    0 < (shadowNormalCoord (cornerVelocity m p j a) (W j) * (-I) ^ q j).re
  vertical : ∀ j < m, Odd (q j) → W j 0 = 0 ∧ W j 1 = 0

variable {m : ℕ} {p W : ℕ → Space} {q : ℕ → ℤ} {k : ℤ}

lemma im_neg_I_zpow_of_even {n : ℤ} (hn : Even n) : ((-I) ^ n).im = 0 := by
  obtain ⟨i, rfl⟩ := hn
  rw [← two_mul, zpow_mul, show (-I) ^ (2 : ℤ) = ((-1 : ℝ) : ℂ) by simp, ← ofReal_zpow, ofReal_im]

lemma re_neg_I_zpow_of_odd {n : ℤ} (hn : Odd n) : ((-I) ^ n).re = 0 := by
  obtain ⟨i, rfl⟩ := hn
  rw [zpow_add_one₀ (by simp), mul_re, im_neg_I_zpow_of_even (even_two_mul i)]
  simp

/-- The condition on a spoke with an even number of quarter turns reads off the two sides of the
edges on which its shadow lies. -/
lemma coord_pos_of_even {j : ℕ} (hq : Even (q j))
    (h₀ : 0 < (shadowNormalCoord (cornerVelocity m p j 0) (W j)).re * ((-I) ^ q j).re)
    (h₁ : 0 < (shadowNormalCoord (cornerVelocity m p j 1) (W j)).re * ((-I) ^ q j).re)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < (shadowNormalCoord (cornerVelocity m p j a) (W j) * (-I) ^ q j).re := by
  rw [mul_re, im_neg_I_zpow_of_even hq, mul_zero, sub_zero]
  have e : (shadowNormalCoord (cornerVelocity m p j a) (W j)).re =
      (1 - a) * (shadowNormalCoord (cornerVelocity m p j 0) (W j)).re +
        a * (shadowNormalCoord (cornerVelocity m p j 1) (W j)).re := by
    simp [cornerVelocity]
    ring
  rw [e, add_mul, mul_assoc, mul_assoc]
  rcases ha.1.eq_or_lt with rfl | ha0
  · simpa using h₀
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ha.2]) h₀.le) (mul_pos ha0 h₁)

/-- The condition on a vertical spoke: it points to the side its quarter turns say, and the shadows
of the two edges make an acute angle. -/
lemma coord_pos_of_vertical {j : ℕ} (hq : Odd (q j)) (h0 : W j 0 = 0) (h1 : W j 1 = 0)
    (hside : ((-I) ^ q j).im * W j 2 < 0)
    (hdot : 0 < cornerVelocity m p j 0 0 * cornerVelocity m p j 1 0 +
      cornerVelocity m p j 0 1 * cornerVelocity m p j 1 1)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < (shadowNormalCoord (cornerVelocity m p j a) (W j) * (-I) ^ q j).re := by
  set A := cornerVelocity m p j 0
  set B := cornerVelocity m p j 1
  have e : ∀ l, cornerVelocity m p j a l = (1 - a) * A l + a * B l := fun l => by
    simp [A, B, cornerVelocity]
    ring
  have hA : 0 < A 0 ^ 2 + A 1 ^ 2 := by
    nlinarith [mul_pos hdot hdot, sq_nonneg (A 0 * B 1 - A 1 * B 0), sq_nonneg (B 0),
      sq_nonneg (B 1), sq_nonneg (A 0), sq_nonneg (A 1)]
  have hB : 0 < B 0 ^ 2 + B 1 ^ 2 := by
    nlinarith [mul_pos hdot hdot, sq_nonneg (A 0 * B 1 - A 1 * B 0), sq_nonneg (B 0),
      sq_nonneg (B 1), sq_nonneg (A 0), sq_nonneg (A 1)]
  have hpos : 0 < cornerVelocity m p j a 0 ^ 2 + cornerVelocity m p j a 1 ^ 2 := by
    rw [e, e]
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using hA
    nlinarith [mul_nonneg (mul_nonneg ha0.le (sub_nonneg.2 ha.2)) hdot.le,
      mul_pos (pow_pos ha0 2) hB, mul_nonneg (sq_nonneg (1 - a)) hA.le]
  rw [mul_re, shadowNormalCoord_re, shadowNormalCoord_im, re_neg_I_zpow_of_odd hq, h0, h1]
  nlinarith [mul_neg_of_neg_of_pos hside hpos]

/-- The field that interpolates the spokes linearly. -/
def spokeField (m : ℕ) (W : ℕ → Space) : ℝ → Space :=
  curve m W (uniformTime m) (max · 0)

/-- The angle that interpolates the quarter turns linearly and grows by `k` turns in a period. -/
def turnAngle (m : ℕ) (q : ℕ → ℤ) (k : ℤ) (t : ℝ) : ℝ :=
  π / 2 * (curve m (fun j => (q j : ℝ) - 4 * k * j / m) (uniformTime m) (max · 0) t + 4 * k * t)

/-- The normal coordinate of the field against the velocity `v`, turned back by the angle. -/
def spokeCoord (m : ℕ) (W : ℕ → Space) (q : ℕ → ℤ) (k : ℤ) (v : Space) (t : ℝ) : ℂ :=
  shadowNormalCoord v (spokeField m W t) * exp (-(turnAngle m q k t) * I)

/-- A polygon with plain hinges moves continuously. -/
lemma IsTimed.continuous_curve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {p : ℕ → E} {τ : ℕ → ℝ} (h : IsTimed m p τ) :
    Continuous (curve m p τ (max · 0)) :=
  (continuous_curve_max (U := ℝ) (P := fun _ => p) (T := fun _ => τ) (fun _ => continuous_const)
    (fun _ => continuous_const) fun _ => h).comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

namespace IsTurnedSpokes

variable (h : IsTurnedSpokes m p W q k) (hm : 0 < m)
include h hm

lemma isTimed_spoke : IsTimed m W (uniformTime m) := isTimed_uniformTime hm h.spoke_last

lemma isTimed_turn : IsTimed m (fun j => (q j : ℝ) - 4 * k * j / m) (uniformTime m) := by
  have hW := h.isTimed_spoke hm
  refine ⟨hm, ?_, hW.time_zero, hW.time_last, hW.time_lt⟩
  show (q m : ℝ) - 4 * k * m / m = _
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [h.turn_last]
  push_cast
  field_simp
  simp [mul_comm]

lemma continuous_spokeField : Continuous (spokeField m W) := (h.isTimed_spoke hm).continuous_curve

lemma continuous_turnAngle : Continuous (turnAngle m q k) :=
  continuous_const.mul (((h.isTimed_turn hm).continuous_curve).add (by fun_prop))

lemma continuous_spokeCoord : Continuous fun z : Space × ℝ => spokeCoord m W q k z.1 z.2 :=
  (continuous_shadowNormalCoord.comp (continuous_fst.prodMk
    ((h.continuous_spokeField hm).comp continuous_snd))).mul
    (continuous_exp.comp (((continuous_ofReal.comp
      ((h.continuous_turnAngle hm).comp continuous_snd)).neg).mul continuous_const))

omit h hm in
lemma spokeCoord_add_int (v : Space) (t : ℝ) (n : ℤ) :
    spokeCoord m W q k v (t + n) = spokeCoord m W q k v t := by
  have hper : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (p : ℕ → E),
      curve m p (uniformTime m) (max · 0) (t + n) = curve m p (uniformTime m) (max · 0) t :=
    fun p => by simp [curve]
  simp only [spokeCoord, spokeField, turnAngle, hper]
  congr 1
  rw [show (-((π / 2 * (curve m (fun j => (q j : ℝ) - 4 * k * j / m) (uniformTime m) (max · 0) t +
      4 * k * (t + n)) : ℝ) : ℂ) * I) =
    -((π / 2 * (curve m (fun j => (q j : ℝ) - 4 * k * j / m) (uniformTime m) (max · 0) t +
      4 * k * t) : ℝ) : ℂ) * I + ((-(k * n) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- The coordinate at the share `a` of the edge that leaves vertex `j`. -/
lemma spokeCoord_edge {j : ℕ} (hj : j < m) (v : Space) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    spokeCoord m W q k v ((j + a) / m) =
      ((1 - a : ℝ) * shadowNormalCoord v (W j) + a * shadowNormalCoord v (W (j + 1))) *
        (-I) ^ q j * exp (-(π / 2 * (a * (q (j + 1) - q j)) : ℝ) * I) := by
  have hjm : (((j : ℤ) % (m : ℤ)).toNat) = j := by
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj), Int.toNat_natCast]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hw := curve_max_uniformTime (h.isTimed_spoke hm) j ha
  rw [hjm, Int.cast_natCast] at hw
  have hψ : turnAngle m q k ((j + a) / m) = π / 2 * q j + π / 2 * (a * (q (j + 1) - q j)) := by
    have hr : ∀ (r : ℕ → ℝ), IsTimed m r (uniformTime m) →
        curve m r (uniformTime m) (max · 0) ((j + a) / m) = (1 - a) * r j + a * r (j + 1) :=
      fun r hr => by
      have ha0 : a < 1 ∨ a = 1 := ha.2.lt_or_eq
      rcases ha0 with h1 | rfl
      · have := hr.curve_max_eq hj (x := a / m) (div_nonneg ha.1 (by positivity))
          (by simp only [uniformTime]; push_cast; rw [← sub_div, add_sub_cancel_left]; gcongr) 0
        rw [Int.cast_zero, zero_add, show uniformTime m j + a / m = ((j : ℝ) + a) / m by
          simp only [uniformTime]; ring] at this
        rw [this, velocity_of_lt hj]
        simp only [uniformTime, smul_eq_mul]
        push_cast
        field_simp
        ring
      · rcases Nat.lt_or_ge (j + 1) m with h2 | h2
        · have := hr.curve_max_eq h2 (x := 0) le_rfl (sub_pos.2 (hr.time_lt _ h2)) 0
          simp [uniformTime] at this
          simp [this]
        · obtain rfl : m = j + 1 := by omega
          have := hr.curve_max_eq hm (x := 0) le_rfl (sub_pos.2 (hr.time_lt _ hm)) 1
          simp [uniformTime] at this
          simp [show ((j : ℝ) + 1) / (j + 1) = 1 from div_self (by positivity), this, hr.closed]
    rw [turnAngle, hr _ (h.isTimed_turn hm)]
    push_cast
    field_simp
    ring
  rw [spokeCoord, spokeField, hw, shadowNormalCoord_add, shadowNormalCoord_smul,
    shadowNormalCoord_smul, hψ, mul_assoc]
  congr 1
  rw [show (-((π / 2 * q j + π / 2 * (a * (q (j + 1) - q j)) : ℝ) : ℂ) * I) =
    (q j : ℂ) * (-(π / 2) * I) + -((π / 2 * (a * (q (j + 1) - q j)) : ℝ) : ℂ) * I by
      push_cast; ring, exp_add, exp_int_mul]
  congr 2
  rw [show (-(π / 2 : ℂ) * I) = -(((π / 2 : ℝ) : ℂ) * I) by push_cast; ring, exp_neg, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- On each edge the field keeps within a right angle of its angle. -/
lemma spokeCoord_mem_slitPlane_edge {j : ℕ} (hj : j < m) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    spokeCoord m W q k (velocity m p (uniformTime m) j) ((j + a) / m) ∈ slitPlane := by
  set v := velocity m p (uniformTime m) j
  set d := q (j + 1) - q j with hd
  set Z := (-I) ^ q j with hZ
  set G₀ := shadowNormalCoord v (W j) * Z
  set G₁ := shadowNormalCoord v (W (j + 1)) * Z
  have h₀ : 0 < G₀.re := by
    have := h.coord_pos j hj 1 (right_mem_Icc.2 zero_le_one)
    rwa [show cornerVelocity m p j 1 = v by simp [cornerVelocity, bend, v]] at this
  obtain ⟨j', hj', hW', hq', hv'⟩ : ∃ j' < m, W j' = W (j + 1) ∧
      (-I) ^ q j' = (-I) ^ q (j + 1) ∧ cornerVelocity m p j' 0 = v ∧
        (Odd (q (j + 1)) → Odd (q j')) := by
    rcases Nat.lt_or_ge (j + 1) m with h2 | h2
    · exact ⟨j + 1, h2, rfl, rfl, by simp [cornerVelocity, v, show j + 1 + (m - 1) = j + m by omega,
        velocity_add_self], id⟩
    · obtain rfl : m = j + 1 := by omega
      refine ⟨0, hm, h.spoke_last.symm, ?_, by simp [cornerVelocity, v], fun ho => ?_⟩
      · rw [h.turn_last, zpow_add₀ (by simp), zpow_mul,
          show (-I) ^ (4 : ℤ) = 1 by rw [zpow_ofNat]; linear_combination I_pow_four, one_zpow, mul_one]
      · rw [h.turn_last] at ho
        exact (Int.odd_add.1 ho).2 ⟨2 * k, by ring⟩
  obtain ⟨hv', hodd⟩ := hv'
  have h₁ : 0 < (G₁ * (-I) ^ d).re := by
    have := h.coord_pos j' hj' 0 (left_mem_Icc.2 zero_le_one)
    rw [hv', hW', hq'] at this
    simp only [G₁, Z, d, mul_assoc]
    rwa [← zpow_add₀ (by simp), add_sub_cancel]
  set θ : ℝ := π / 2 * (a * d) with hθ
  set E := ((1 - a : ℝ) * G₀ + a * G₁) * exp (-θ * I)
  have hE : spokeCoord m W q k v ((j + a) / m) = E := by
    rw [h.spokeCoord_edge hm hj v ha]
    simp only [E, G₀, G₁, Z, θ, d]
    push_cast
    ring
  rw [hE, mem_slitPlane_iff]
  by_contra hcon
  simp only [not_or, not_lt, not_not] at hcon
  obtain ⟨hre, him⟩ := hcon
  have hG : ((1 - a : ℝ) : ℂ) * G₀ + a * G₁ = E * exp (θ * I) := by
    simp only [E, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
  have eR : (1 - a) * G₀.re + a * G₁.re = E.re * Real.cos θ := by
    simpa [him, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] using congrArg Complex.re hG
  have eI : (1 - a) * G₀.im + a * G₁.im = E.re * Real.sin θ := by
    simpa [him, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] using congrArg Complex.im hG
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 (h.turn_step j hj)
  rw [← hd] at hd₁ hd₂
  have hπ := Real.pi_pos
  rcases eq_or_ne d 0 with h0 | h0
  · simp [h0] at h₁
    simp [θ, h0] at eR
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp at eR; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) h₀.le, mul_pos ha0 h₁]
  have hd1 : d = 1 ∨ d = -1 := by omega
  rcases Int.even_or_odd (q j) with he | ho
  · have ho' : Odd (q j') := hodd (by
      rw [show q (j + 1) = q j + d by omega]
      exact he.add_odd (by rcases hd1 with e | e <;> simp [e]))
    obtain ⟨e0, e1⟩ := h.vertical j' hj' ho'
    have g1 : G₁.re = 0 := by
      simp only [G₁, mul_re, im_neg_I_zpow_of_even he, Z, mul_zero, sub_zero,
        shadowNormalCoord_re, ← hW', e0, e1, zero_mul]
    rcases ha.2.lt_or_eq with ha1 | rfl
    · have hc : 0 ≤ Real.cos θ := by
        refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
          rcases hd1 with e | e <;> simp only [θ, e] <;> push_cast <;> nlinarith [ha.1, ha.2]
      rw [g1] at eR
      nlinarith [mul_pos (sub_pos.2 ha1) h₀]
    · rcases hd1 with e | e <;> simp [θ, e] at eI h₁ ⊢ <;> linarith
  · obtain ⟨e0, e1⟩ := h.vertical j hj ho
    have g0 : G₀.im = 0 := by
      simp only [G₀, mul_im, shadowNormalCoord_re, re_neg_I_zpow_of_odd ho, Z, e0, e1]
      ring
    rw [g0] at eI
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp [θ] at eR
      linarith
    rcases hd1 with e | e
    · have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
        (by simp only [θ, e]; push_cast; nlinarith) (by simp only [θ, e]; push_cast; nlinarith [ha.2])
      simp [e] at h₁
      nlinarith [mul_pos ha0 h₁]
    · have hs : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (by simp only [θ, e]; push_cast; nlinarith)
        (by simp only [θ, e]; push_cast; nlinarith [ha.2])
      simp [e] at h₁
      nlinarith [mul_neg_of_pos_of_neg ha0 h₁]

/-- A margin around the vertices within which every velocity of the turn there keeps the field
within a right angle of its angle. Outside it the velocity of the edge does. -/
theorem exists_margin : ∃ ρ > 0, 2 * ρ < 1 / (m : ℝ) ∧ ∀ j < m, ∀ (n : ℤ) (x a : ℝ),
    |x| ≤ 1 / m → a ∈ Icc (0 : ℝ) 1 → (ρ ≤ x → a = 1) → (x ≤ -ρ → a = 0) →
      spokeCoord m W q k (cornerVelocity m p j a) (n + (uniformTime m j + x)) ∈ slitPlane := by
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ j ∈ Finset.range m, ∀ a ∈ Icc (0 : ℝ) 1,
      spokeCoord m W q k (cornerVelocity m p j a) (uniformTime m j + x) ∈ slitPlane := by
    refine (Finset.eventually_all _).2 fun j hj => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hc : Continuous fun z : ℝ × ℝ =>
        spokeCoord m W q k (cornerVelocity m p j z.2) (uniformTime m j + z.1) :=
      (h.continuous_spokeCoord hm).comp
        ((continuous_const.add (continuous_snd.smul continuous_const)).prodMk (by fun_prop))
    refine hc.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    have hjm := Finset.mem_range.1 hj
    rw [show uniformTime m j + (0 : ℝ) = ((j : ℝ) + 0) / m by simp [uniformTime],
      h.spokeCoord_edge hm hjm _ (left_mem_Icc.2 zero_le_one)]
    exact Or.inl (by simpa using h.coord_pos j hjm a ha)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨min ρ (1 / m) / 4, by positivity, by
    have := min_le_right ρ (1 / (m : ℝ)); have : 0 < 1 / (m : ℝ) := by positivity
    linarith, fun j hj n x a hx ha hhi hlo => ?_⟩
  rw [add_comm (n : ℝ), spokeCoord_add_int]
  rcases lt_or_ge |x| ρ with hlt | hge
  · exact hball x (by simpa [Real.dist_eq] using hlt) j (Finset.mem_range.2 hj) a ha
  have hρ4 : min ρ (1 / (m : ℝ)) / 4 ≤ |x| := by
    have := min_le_left ρ (1 / (m : ℝ))
    linarith
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx hρ4
    rw [hhi hρ4, show cornerVelocity m p j 1 = velocity m p (uniformTime m) j by
      simp [cornerVelocity, bend], show uniformTime m j + x = ((j : ℝ) + m * x) / m by
      simp only [uniformTime]; field_simp]
    exact h.spokeCoord_mem_slitPlane_edge hm hj
      ⟨by positivity, by rw [← le_div_iff₀' hm']; exact hx⟩
  · rw [abs_of_neg hx0] at hx hρ4
    rw [hlo (by linarith), show cornerVelocity m p j 0 =
      velocity m p (uniformTime m) (j + (m - 1)) by simp [cornerVelocity]]
    have hb : (1 : ℝ) + m * x ∈ Icc (0 : ℝ) 1 := by
      have := mul_le_mul_of_nonneg_left hx hm'.le
      rw [mul_one_div_cancel hm'.ne'] at this
      exact ⟨by linarith, by nlinarith⟩
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · have := h.spokeCoord_mem_slitPlane_edge hm (Nat.sub_lt hm one_pos) hb
      rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by simp [Nat.cast_sub hm],
        show ((m : ℝ) - 1 + (1 + m * x)) / m = uniformTime m 0 + x + (1 : ℤ) by
          simp [uniformTime]; field_simp; ring, spokeCoord_add_int] at this
      simpa using this
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := h.spokeCoord_mem_slitPlane_edge hm (j := i) (by omega) hb
      rw [show ((i : ℝ) + (1 + m * x)) / m = uniformTime m (i + 1) + x by
        simp [uniformTime]; field_simp; ring] at this
      rwa [show i + 1 + (m - 1) = i + m by omega, velocity_add_self]

end IsTurnedSpokes

/-- Moving every vertex along its spoke moves the whole curve along the interpolated field. -/
lemma curve_add_smul_spoke (r : ℝ → ℝ) (s t : ℝ) :
    curve m (fun j => p j + s • W j) (uniformTime m) r t =
      curve m p (uniformTime m) r t + s • curve m W (uniformTime m) r t := by
  have hv : ∀ j, velocity m (fun j => p j + s • W j) (uniformTime m) j =
      velocity m p (uniformTime m) j + s • velocity m W (uniformTime m) j := fun j => by
    simp only [velocity]
    module
  have hb : ∀ j, bend m (fun j => p j + s • W j) (uniformTime m) j =
      bend m p (uniformTime m) j + s • bend m W (uniformTime m) j := fun j => by
    simp only [bend, hv]
    module
  simp only [curve, hinged, hb, hv, smul_add, smul_comm _ s, Finset.smul_sum,
    Finset.sum_add_distrib]
  module

end Canon.Polygon
