import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity.Finset

/-!
# The disc with holes cut open

Above each hole of the disc with holes a slot is cut out, bounded by two straight walls from the
sides of the hole up to the outer circle, which lean slightly away from each other. What is left
lies between the lower half circle and the graph of a continuous function, so it is a disc; each
slot is a rectangle.

## Main definitions

* `HandlebodyModel.slot`: the parametrised slot over a hole;
* `HandlebodyModel.body`: what is left of the disc.

## Main results

* `HandlebodyModel.discWithHoles_eq`: the disc with holes is the body with the slots;
* `HandlebodyModel.slot_mem_body_iff`: they meet along the walls.
-/

noncomputable section

open Set Metric Real

namespace Canon.HandlebodyModel

variable {g : ℕ}

/-- The radius of the disc with `g` holes. -/
def radius (g : ℕ) : ℝ := 3 * g + 2

/-- The lean of the walls. -/
def lean (g : ℕ) : ℝ := 1 / (4 * radius g)

/-- The centre of a hole, on the real axis. -/
def centre (j : Fin g) : ℝ := 3 * ((j : ℝ) + 1)

theorem radius_pos : 0 < radius g := by unfold radius; positivity

theorem lean_pos : 0 < lean g := by
  have := radius_pos (g := g)
  unfold lean; positivity

theorem lean_mul_radius : lean g * radius g = 1 / 4 := by
  unfold lean; field_simp [radius_pos (g := g) |>.ne']

theorem centre_bounds (j : Fin g) : 3 ≤ centre j ∧ centre j ≤ radius g - 2 := by
  have h : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have := Nat.cast_nonneg (α := ℝ) (j : ℕ)
  unfold centre radius
  constructor <;> linarith

theorem three_le_abs_centre_sub {i j : Fin g} (h : i ≠ j) : 3 ≤ |centre i - centre j| := by
  unfold centre
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
    exact le_trans (by linarith) (neg_le_abs _)
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
    exact le_trans (by linarith) (le_abs_self _)

theorem mem_discWithHoles_iff {z : ℂ} : z ∈ discWithHoles g ↔
    z.re ^ 2 + z.im ^ 2 ≤ radius g ^ 2 ∧ ∀ j : Fin g, 1 ≤ (z.re - centre j) ^ 2 + z.im ^ 2 := by
  have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ∀ j : Fin g, 3 * ((j : ℂ) + 1) = (centre j : ℂ) := fun j => by simp [centre]
  simp only [discWithHoles, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball,
    dist_eq_norm, sub_zero, not_exists, not_lt, h2]
  rw [show (3 * (g : ℝ) + 2) = radius g from rfl]
  refine and_congr (by rw [← h1, sq_le_sq₀ (norm_nonneg _) radius_pos.le]) 
    (forall_congr' fun j => ?_)
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), h1]
  simp

/-- Where a quadratic with positive slope at the larger root changes sign. -/
theorem quadratic_nonneg_iff {a b c y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hD : 0 ≤ b ^ 2 - a * c)
    (hpos : 0 < b + √(b ^ 2 - a * c)) :
    (0 ≤ a * y ^ 2 + 2 * b * y + c ↔ (-b + √(b ^ 2 - a * c)) / a ≤ y) ∧
      (a * y ^ 2 + 2 * b * y + c ≤ 0 ↔ y ≤ (-b + √(b ^ 2 - a * c)) / a) := by
  have e : a * (a * y ^ 2 + 2 * b * y + c) =
      (a * y + b - √(b ^ 2 - a * c)) * (a * y + b + √(b ^ 2 - a * c)) := by
    linear_combination mul_self_sqrt hD
  have hs : 0 < a * y + b + √(b ^ 2 - a * c) := by nlinarith [mul_nonneg ha.le hy]
  rw [div_le_iff₀ ha, le_div_iff₀ ha]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' := mul_nonneg ha.le h
    rw [e, mul_nonneg_iff_of_pos_right hs] at h'
    linarith
  · refine (mul_nonneg_iff_of_pos_left ha).1 (e ▸ mul_nonneg ?_ hs.le)
    linarith
  · by_contra h'
    have := e ▸ mul_pos (show 0 < a * y + b - √(b ^ 2 - a * c) by linarith) hs
    nlinarith
  · have h' : a * (a * y ^ 2 + 2 * b * y + c) ≤ 0 :=
      e ▸ mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    nlinarith

/-- The height where the line of parameter `s` over a hole leaves it. -/
def lowEnd (g : ℕ) (s : ℝ) : ℝ :=
  (-(lean g * s ^ 2) + √((lean g * s ^ 2) ^ 2 - (1 + lean g ^ 2 * s ^ 2) * (s ^ 2 - 1))) /
    (1 + lean g ^ 2 * s ^ 2)

/-- The height where the line of parameter `s` over a hole leaves the disc. -/
def highEnd (j : Fin g) (s : ℝ) : ℝ :=
  (-(lean g * s * (centre j + s)) + √((lean g * s * (centre j + s)) ^ 2 -
    (1 + lean g ^ 2 * s ^ 2) * ((centre j + s) ^ 2 - radius g ^ 2))) / (1 + lean g ^ 2 * s ^ 2)

/-- The first coordinate at the height `y` on the line of parameter `s` over a hole. -/
def lineX (j : Fin g) (s y : ℝ) : ℝ := centre j + s * (1 + lean g * y)

theorem lowEnd_iff {s y : ℝ} (hs : |s| ≤ 1) (hy : 0 ≤ y) :
    1 ≤ (s * (1 + lean g * y)) ^ 2 + y ^ 2 ↔ lowEnd g s ≤ y := by
  have hε := lean_pos (g := g)
  have hs2 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  have ha : 0 < 1 + lean g ^ 2 * s ^ 2 := by positivity
  have hD : 0 < (lean g * s ^ 2) ^ 2 - (1 + lean g ^ 2 * s ^ 2) * (s ^ 2 - 1) := by
    have e : (lean g * s ^ 2) ^ 2 - (1 + lean g ^ 2 * s ^ 2) * (s ^ 2 - 1) =
        (1 - s ^ 2) + lean g ^ 2 * s ^ 2 := by ring
    rw [e]
    rcases hs2.eq_or_lt with h | h
    · rw [h]; nlinarith
    · nlinarith
  rw [lowEnd, ← (quadratic_nonneg_iff ha hy hD.le
    (add_pos_of_nonneg_of_pos (by positivity) (sqrt_pos.2 hD))).1, ← sub_nonneg]
  ring_nf

theorem highEnd_iff (j : Fin g) {s y : ℝ} (hs : |s| ≤ 1) (hy : 0 ≤ y) :
    lineX j s y ^ 2 + y ^ 2 ≤ radius g ^ 2 ↔ y ≤ highEnd j s := by
  obtain ⟨h3, hR⟩ := centre_bounds j
  have hs' := abs_le.1 hs
  have ha : 0 < 1 + lean g ^ 2 * s ^ 2 := by positivity
  set b := lean g * s * (centre j + s)
  set a := 1 + lean g ^ 2 * s ^ 2
  have hc : (centre j + s) ^ 2 - radius g ^ 2 < 0 := by nlinarith
  have hD : b ^ 2 < b ^ 2 - a * ((centre j + s) ^ 2 - radius g ^ 2) := by nlinarith
  have hpos : 0 < b + √(b ^ 2 - a * ((centre j + s) ^ 2 - radius g ^ 2)) := by
    have : |b| < √(b ^ 2 - a * ((centre j + s) ^ 2 - radius g ^ 2)) := by
      rw [lt_sqrt (abs_nonneg b), sq_abs]; exact hD
    linarith [neg_le_abs b]
  rw [highEnd, ← (quadratic_nonneg_iff ha hy ((sq_nonneg b).trans hD.le) hpos).2, ← sub_nonpos]
  simp only [a, b, lineX]
  ring_nf

theorem lowEnd_nonneg {s : ℝ} (hs : |s| ≤ 1) : 0 ≤ lowEnd g s := by
  have hs2 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  refine div_nonneg ?_ (by positivity)
  have : lean g * s ^ 2 ≤
      √((lean g * s ^ 2) ^ 2 - (1 + lean g ^ 2 * s ^ 2) * (s ^ 2 - 1)) := by
    refine le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 + lean g ^ 2 * s ^ 2 by positivity)
      (sub_nonneg.2 hs2)]
  linarith

/-- At the sides of a hole the walls start on the axis. -/
theorem lowEnd_of_abs_eq {s : ℝ} (hs : |s| = 1) : lowEnd g s = 0 := by
  have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
  simp [lowEnd, hs2, sqrt_sq lean_pos.le]

theorem lowEnd_le_one {s : ℝ} (hs : |s| ≤ 1) : lowEnd g s ≤ 1 :=
  (lowEnd_iff hs zero_le_one).1 (by nlinarith [sq_nonneg (s * (1 + lean g * 1))])

theorem three_halves_le_highEnd (j : Fin g) {s : ℝ} (hs : |s| ≤ 1) : 3 / 2 ≤ highEnd j s := by
  obtain ⟨h3, hR⟩ := centre_bounds j
  have he : lean g * (3 / 2) ≤ 1 / 8 := by
    have := lean_mul_radius (g := g)
    nlinarith [lean_pos (g := g)]
  have hu : |s * (1 + lean g * (3 / 2))| ≤ 3 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith [lean_pos (g := g)] : 0 < 1 + lean g * (3 / 2))]
    nlinarith [abs_nonneg s, lean_pos (g := g)]
  refine (highEnd_iff j hs (by norm_num)).1 ?_
  rw [lineX]
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  nlinarith

theorem highEnd_le_radius (j : Fin g) {s : ℝ} (hs : |s| ≤ 1) : highEnd j s ≤ radius g := by
  have h0 : 0 ≤ highEnd j s := le_trans (by norm_num) (three_halves_le_highEnd j hs)
  have h := (highEnd_iff j hs h0).2 le_rfl
  nlinarith [sq_nonneg (lineX j s (highEnd j s)), radius_pos (g := g)]

theorem lowEnd_lt_highEnd (j : Fin g) {s : ℝ} (hs : |s| ≤ 1) : lowEnd g s < highEnd j s := by
  linarith [lowEnd_le_one (g := g) hs, three_halves_le_highEnd j hs]

/-- Within a slot the lines lean at most a quarter. -/
theorem lean_mul_le {y : ℝ} (hy : y ≤ radius g) : lean g * y ≤ 1 / 4 := by
  rw [← lean_mul_radius (g := g)]
  gcongr
  exact lean_pos.le

/-- The height at the place `τ` of the line of parameter `s` over a hole. -/
def slotHeight (j : Fin g) (s τ : ℝ) : ℝ :=
  lowEnd g s + (τ + 1) / 2 * (highEnd j s - lowEnd g s)

/-- The slot over a hole, by the parameter of the line and the place along it. -/
def slot (j : Fin g) (s τ : ℝ) : ℂ := ⟨lineX j s (slotHeight j s τ), slotHeight j s τ⟩

theorem continuous_slot (j : Fin g) : Continuous fun q : ℝ × ℝ => slot j q.1 q.2 := by
  have hd : ∀ s : ℝ, 1 + lean g ^ 2 * s ^ 2 ≠ 0 := fun s => (by positivity : (0 : ℝ) < _).ne'
  have hl : Continuous (lowEnd g) := by
    unfold lowEnd
    exact Continuous.div (by fun_prop) (by fun_prop) hd
  have hh : Continuous (highEnd j) := by
    unfold highEnd
    exact Continuous.div (by fun_prop) (by fun_prop) hd
  have hy : Continuous fun q : ℝ × ℝ => slotHeight j q.1 q.2 := by unfold slotHeight; fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) hy)

theorem slotHeight_mem (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) :
    lowEnd g s ≤ slotHeight j s τ ∧ slotHeight j s τ ≤ highEnd j s ∧ 0 ≤ slotHeight j s τ := by
  have h := lowEnd_lt_highEnd j hs
  have h0 := lowEnd_nonneg (g := g) hs
  obtain ⟨h1, h2⟩ := abs_le.1 hτ
  refine ⟨?_, ?_, ?_⟩ <;> simp only [slotHeight] <;> nlinarith

/-- The bound on the offset of a point of a slot from the centre of its hole. -/
theorem abs_offset_le (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) :
    |(slot j s τ).re - centre j| ≤ 5 / 4 := by
  obtain ⟨-, h2, h0⟩ := slotHeight_mem j hs hτ
  have he := lean_mul_le (h2.trans (highEnd_le_radius j hs))
  have := mul_nonneg (lean_pos (g := g)).le h0
  simp only [slot, lineX, add_sub_cancel_left, abs_mul]
  calc |s| * |1 + lean g * slotHeight j s τ| ≤ 1 * (5 / 4) := by
        gcongr
        rw [abs_of_nonneg] <;> linarith
    _ = 5 / 4 := one_mul _

/-- The upper limit of the body over the hole `j`. -/
def wall (j : Fin g) (x : ℝ) : ℝ :=
  if |x - centre j| ≤ 1 then -√(1 - (x - centre j) ^ 2) else (|x - centre j| - 1) / lean g

/-- The disc with holes without the open slots. -/
def body (g : ℕ) : Set ℂ :=
  {z | z.re ^ 2 + z.im ^ 2 ≤ radius g ^ 2 ∧ ∀ j : Fin g, z.im ≤ wall j z.re}

theorem continuous_wall (j : Fin g) : Continuous (wall j) := by
  refine continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) fun x hx => ?_
  have : (x - centre j) ^ 2 = 1 := by rw [← sq_abs, hx, one_pow]
  simp [hx, this]

theorem isClosed_body : IsClosed (body g) := by
  simp only [body, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_iInter fun j =>
    isClosed_le Complex.continuous_im ((continuous_wall j).comp Complex.continuous_re))

theorem body_subset : body g ⊆ discWithHoles g := by
  refine fun z hz => mem_discWithHoles_iff.2 ⟨hz.1, fun j => ?_⟩
  have h := hz.2 j
  unfold wall at h
  split_ifs at h with hu
  · have h1 : (z.re - centre j) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hu
    have h2 := sq_sqrt (sub_nonneg.2 h1)
    nlinarith [sqrt_nonneg (1 - (z.re - centre j) ^ 2)]
  · nlinarith [sq_abs (z.re - centre j), not_le.1 hu]

theorem slot_mem (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) :
    slot j s τ ∈ discWithHoles g := by
  obtain ⟨h1, h2, h0⟩ := slotHeight_mem j hs hτ
  refine mem_discWithHoles_iff.2 ⟨(highEnd_iff j hs h0).2 h2, fun i => ?_⟩
  rcases eq_or_ne i j with rfl | hne
  · simpa [slot, lineX] using (lowEnd_iff hs h0).2 h1
  · have h3 := three_le_abs_centre_sub hne.symm
    have h4 := abs_offset_le j hs hτ
    have : 1 ≤ |(slot j s τ).re - centre i| := by
      linarith [abs_sub_le (centre j) (slot j s τ).re (centre i),
        abs_sub_comm (centre j) (slot j s τ).re]
    nlinarith [sq_abs ((slot j s τ).re - centre i), sq_nonneg (slot j s τ).im]

/-- A point of the disc with holes above a wall lies strictly inside that slot. -/
theorem exists_slot_eq {z : ℂ} (hz : z ∈ discWithHoles g) {j : Fin g}
    (h : wall j z.re < z.im) : ∃ s τ, |s| < 1 ∧ |τ| ≤ 1 ∧ slot j s τ = z := by
  obtain ⟨hR, hout⟩ := mem_discWithHoles_iff.1 hz
  have hout := hout j
  set u := z.re - centre j with hu
  have key : 0 ≤ z.im ∧ |u| < 1 + lean g * z.im := by
    simp only [wall, ← hu] at h
    split_ifs at h with h1
    · have hu2 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h1
      have h2 := sq_sqrt (sub_nonneg.2 hu2)
      have h0 : 0 ≤ z.im := by
        by_contra hneg
        nlinarith [sqrt_nonneg (1 - u ^ 2)]
      refine ⟨h0, ?_⟩
      rcases h1.lt_or_eq with h4 | h4
      · nlinarith [mul_nonneg (lean_pos (g := g)).le h0]
      · have h5 : √(1 - u ^ 2) = 0 := by simp [← sq_abs, h4]
        rw [h5, neg_zero] at h
        nlinarith [mul_pos (lean_pos (g := g)) h]
    · rw [div_lt_iff₀ lean_pos] at h
      exact ⟨by nlinarith [not_le.1 h1, lean_pos (g := g)], by linarith⟩
  obtain ⟨h0, hlt⟩ := key
  set d := 1 + lean g * z.im
  have hd : 0 < d := by linarith [abs_nonneg u]
  have hs : |u / d| < 1 := by rwa [abs_div, abs_of_pos hd, div_lt_one hd]
  set s := u / d with hsdef
  have hsd : s * d = u := div_mul_cancel₀ _ hd.ne'
  have hlow : lowEnd g s ≤ z.im := (lowEnd_iff hs.le h0).1 (by
    rw [show s * (1 + lean g * z.im) = u from hsd]; exact hout)
  have hhigh : z.im ≤ highEnd j s := (highEnd_iff j hs.le h0).1 (by
    rw [lineX, show s * (1 + lean g * z.im) = u from hsd, hu, add_sub_cancel]; exact hR)
  have hlh := lowEnd_lt_highEnd j hs.le
  refine ⟨s, 2 * (z.im - lowEnd g s) / (highEnd j s - lowEnd g s) - 1, hs, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · linarith [div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hlow)) (sub_nonneg.2 hlh.le)]
    · rw [sub_le_iff_le_add, div_le_iff₀ (sub_pos.2 hlh)]
      linarith
  · have hy : slotHeight j s (2 * (z.im - lowEnd g s) / (highEnd j s - lowEnd g s) - 1) = z.im := by
      rw [slotHeight]; field_simp [(sub_pos.2 hlh).ne']; ring
    rw [slot, hy, lineX, show s * (1 + lean g * z.im) = u from hsd, hu, add_sub_cancel,
      Complex.eta]

/-- The disc with holes is the body with the slots. -/
theorem discWithHoles_eq :
    discWithHoles g = body g ∪
      ⋃ j : Fin g, (fun q : ℝ × ℝ => slot j q.1 q.2) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  refine Subset.antisymm (fun z hz => ?_) (union_subset body_subset (iUnion_subset fun j => ?_))
  · by_cases h : ∀ j : Fin g, z.im ≤ wall j z.re
    · exact .inl ⟨(mem_discWithHoles_iff.1 hz).1, h⟩
    · obtain ⟨j, hj⟩ := not_forall.1 h
      obtain ⟨s, τ, hs, hτ, e⟩ := exists_slot_eq hz (not_le.1 hj)
      exact .inr (mem_iUnion.2 ⟨j, (s, τ), ⟨abs_le.1 hs.le, abs_le.1 hτ⟩, e⟩)
  · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    exact slot_mem j (abs_le.2 h1) (abs_le.2 h2)

/-- A point of a slot is above no other wall and, on the walls, exactly at its own. -/
theorem im_slot_le_wall (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) {i : Fin g}
    (hi : i ≠ j ∨ |s| = 1) : (slot j s τ).im ≤ wall i (slot j s τ).re := by
  obtain ⟨-, h2, h0⟩ := slotHeight_mem j hs hτ
  have hR := h2.trans (highEnd_le_radius j hs)
  have hε := lean_pos (g := g)
  rcases eq_or_ne i j with rfl | hne
  · have hs1 : |s| = 1 := hi.resolve_left fun h => h rfl
    have hu : |(slot i s τ).re - centre i| = 1 + lean g * slotHeight i s τ := by
      simp only [slot, lineX, add_sub_cancel_left, abs_mul, hs1, one_mul]
      exact abs_of_nonneg (by positivity)
    have hu2 := sq_abs ((slot i s τ).re - centre i)
    rw [hu] at hu2
    unfold wall
    split_ifs with h
    · rw [hu] at h
      have : slotHeight i s τ = 0 := by nlinarith
      rw [← hu2, show (slot i s τ).im = slotHeight i s τ from rfl, this]
      simp
    · rw [hu, show (slot i s τ).im = slotHeight i s τ from rfl, le_div_iff₀ hε]
      linarith
  · have h3 := three_le_abs_centre_sub hne.symm
    have h4 := abs_offset_le j hs hτ
    have h5 : 7 / 4 ≤ |(slot j s τ).re - centre i| := by
      linarith [abs_sub_le (centre j) (slot j s τ).re (centre i),
        abs_sub_comm (centre j) (slot j s τ).re]
    rw [wall, if_neg (by linarith), show (slot j s τ).im = slotHeight j s τ from rfl,
      le_div_iff₀ hε]
    nlinarith [lean_mul_le hR]

/-- A slot meets the body exactly in its two walls. -/
theorem slot_mem_body_iff (j : Fin g) {s τ : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1) :
    slot j s τ ∈ body g ↔ |s| = 1 := by
  obtain ⟨h1, h2, h0⟩ := slotHeight_mem j hs hτ
  refine ⟨fun h => ?_, fun h => ⟨(mem_discWithHoles_iff.1 (slot_mem j hs hτ)).1,
    fun i => im_slot_le_wall j hs hτ (.inr h)⟩⟩
  by_contra hne
  have hlt : |s| < 1 := lt_of_le_of_ne hs hne
  have hw := h.2 j
  set y := slotHeight j s τ with hy
  have hu : (slot j s τ).re - centre j = s * (1 + lean g * y) := add_sub_cancel_left _ _
  have hd : 0 < 1 + lean g * y := by linarith [mul_nonneg (lean_pos (g := g)).le h0]
  rw [show (slot j s τ).im = y from rfl, wall, hu, abs_mul, abs_of_pos hd] at hw
  split_ifs at hw with hin
  · have : 0 ≤ √(1 - (s * (1 + lean g * y)) ^ 2) := sqrt_nonneg _
    have hy0 : y = 0 := by linarith
    rw [hy0, mul_zero, add_zero, mul_one, neg_nonneg] at hw
    have := (lowEnd_iff (g := g) hs le_rfl).2 (h1.trans_eq hy0)
    simp only [mul_zero, add_zero, mul_one] at this
    nlinarith [sq_abs s, abs_nonneg s]
  · rw [le_div_iff₀ lean_pos] at hw
    nlinarith

/-- Slots of different holes are disjoint and each is injective. -/
theorem slot_injective {i j : Fin g} {s τ s' τ' : ℝ} (hs : |s| ≤ 1) (hτ : |τ| ≤ 1)
    (hs' : |s'| ≤ 1) (hτ' : |τ'| ≤ 1) (h : slot i s τ = slot j s' τ') :
    i = j ∧ s = s' ∧ τ = τ' := by
  obtain rfl : i = j := by
    by_contra hne
    have := three_le_abs_centre_sub hne
    have h1 := abs_offset_le i hs hτ
    have h2 := abs_offset_le j hs' hτ'
    rw [h] at h1
    linarith [abs_sub_le (centre i) (slot j s' τ').re (centre j),
      abs_sub_comm (centre i) (slot j s' τ').re]
  have hy : slotHeight i s τ = slotHeight i s' τ' := congrArg Complex.im h
  have hx : lineX i s (slotHeight i s τ) = lineX i s' (slotHeight i s' τ') := congrArg Complex.re h
  have hd : 1 + lean g * slotHeight i s τ ≠ 0 := by
    linarith [mul_nonneg (lean_pos (g := g)).le (slotHeight_mem i hs hτ).2.2]
  simp only [lineX, ← hy, add_right_inj] at hx
  obtain rfl := mul_right_cancel₀ hd hx
  refine ⟨rfl, rfl, ?_⟩
  have := lowEnd_lt_highEnd i hs
  simp only [slotHeight, add_right_inj] at hy
  linarith [mul_right_cancel₀ (sub_pos.2 this).ne' hy]

end Canon.HandlebodyModel
