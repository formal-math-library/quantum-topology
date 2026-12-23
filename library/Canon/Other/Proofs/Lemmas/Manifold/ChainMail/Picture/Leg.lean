import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Shear
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Slots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The centres of the legs above their blocks

The legs leave their blocks slanted, turn upright at equal spacing, and are then sorted one place
at a time, those that are passed being lifted towards the eye meanwhile. At every height two of
them keep apart, to the side or in depth.

## Main definitions

* `Canon.ChainMail.legCentre`, `Canon.ChainMail.legLift`, `Canon.ChainMail.legScale`;
* `Canon.ChainMail.legPoint`: the point of a leg with given height and disc coordinates.

## Main results

* `Canon.ChainMail.leg_separated`, `Canon.ChainMail.legPoint_inj`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The hole of a block that puts out an entry of the row of all blocks. -/
def holeOf (x : β) : Fin 4 := ⟨L.idxOf x % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The middle of the block of an entry. -/
def blockMiddle (x : β) : ℝ := 16 * (4 * (L.idxOf x / 4 : ℕ) + 3 / 2)

/-- How far the legs have turned upright. -/
def uprightShare (h : ℝ) : ℝ := smoothTransition ((h - 17) / 8)

/-- The height at which the step `k` of the sorting begins. -/
def stepStart (k : ℕ) : ℝ := 25 + k

/-- The share of the move in step `k` that is done at height `h`. -/
def slideShare (k : ℕ) (h : ℝ) : ℝ := smoothTransition (2 * (h - stepStart k) - 1 / 2)

/-- The share of the lift in step `k` at height `h`. -/
def liftShare (k : ℕ) (h : ℝ) : ℝ :=
  smoothTransition (4 * (h - stepStart k)) * smoothTransition (4 * (stepStart k + 1 - h))

/-- The horizontal place of the centre of a leg at height `h`. -/
def legCentre (x : β) (h : ℝ) : ℝ :=
  (1 - uprightShare h) * (blockMiddle L x + legSlope (holeOf L x) * h) +
    uprightShare h * (16 * (L.idxOf x : ℝ)) +
      16 * ∑ k ∈ Finset.range L'.length,
        ((slot L L' (k + 1) x : ℝ) - slot L L' k x) * slideShare k h

open Classical in
/-- The depth of the centre of a leg at height `h`. -/
def legLift (x : β) (h : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range L'.length, if IsPassed L L' k x then liftShare k h else 0

/-- The horizontal width of a leg at height `h`. -/
def legScale (x : β) (h : ℝ) : ℝ :=
  (1 - uprightShare h) * legWidth (holeOf L x) + uprightShare h

/-- The point of a leg at height `h` with the disc coordinates `(u, v)`. -/
def legPoint (x : β) (h u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[legCentre L L' x h + legScale L x h * u, h, legLift L L' x h + v]

variable {L L'}

theorem uprightShare_mem (h : ℝ) : uprightShare h ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem legScale_mem (x : β) (h : ℝ) : legScale L x h ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := uprightShare_mem h
  have : ∀ k, legWidth k ∈ Icc (1 / 2 : ℝ) 1 := by
    intro k
    fin_cases k <;> norm_num [legWidth]
  obtain ⟨w0, w1⟩ := this (holeOf L x)
  constructor <;> simp only [legScale] <;> nlinarith

theorem slideShare_eq_one {k : ℕ} {h : ℝ} (hk : stepStart k + 3 / 4 ≤ h) : slideShare k h = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem slideShare_eq_zero {k : ℕ} {h : ℝ} (hk : h ≤ stepStart k + 1 / 4) : slideShare k h = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem liftShare_eq_zero {k : ℕ} {h : ℝ} (hk : h ≤ stepStart k ∨ stepStart k + 1 ≤ h) :
    liftShare k h = 0 := by
  rcases hk with hk | hk
  · rw [liftShare, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [liftShare, smoothTransition.zero_of_nonpos (x := 4 * (stepStart k + 1 - h)) (by linarith),
      mul_zero]

theorem liftShare_eq_one {k : ℕ} {h : ℝ} (h₀ : stepStart k + 1 / 4 ≤ h)
    (h₁ : h ≤ stepStart k + 3 / 4) : liftShare k h = 1 := by
  rw [liftShare, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Below the first step a leg keeps to the plane. -/
theorem legLift_eq_zero (x : β) {h : ℝ} (hh : h ≤ 25) : legLift L L' x h = 0 := by
  rw [legLift, Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [liftShare_eq_zero (.inl (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [stepStart]; linarith)), ite_self]

/-- Before the legs turn upright they are straight. -/
theorem legCentre_eq_slanted (x : β) {h : ℝ} (hh : h ≤ 17) :
    legCentre L L' x h = blockMiddle L x + legSlope (holeOf L x) * h ∧
      legScale L x h = legWidth (holeOf L x) := by
  have e : uprightShare h = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have : ∀ k : ℕ, slideShare k h = 0 := fun k => slideShare_eq_zero (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [stepStart]; linarith)
  simp [legCentre, legScale, e, this]

/-- The turn of a straight leg is a leg point. -/
theorem translate_upturn_axisPoint (x : β) {s u : ℝ} (h : 1 / 2 + |u| ≤ s)
    (hh : legHeight (holeOf L x) s u ≤ 17) (v : ℝ) :
    !₂[blockMiddle L x, 0, 0] + upturn (axisPoint (holeOf L x) s u v) =
      legPoint L L' x (legHeight (holeOf L x) s u) u v := by
  obtain ⟨e₁, e₂⟩ := legCentre_eq_slanted (L' := L') x hh
  ext i
  rw [upturn_axisPoint _ h, legPoint, e₁, e₂, legLift_eq_zero x (by linarith)]
  fin_cases i <;> simp
  ring

variable (hp : L.Perm L') (hn : L'.Nodup)
include hp hn

omit hn in
/-- The moves of the steps before the step `m` add up. -/
theorem sum_slide {x : β} {m : ℕ} {h : ℝ} (h₀ : stepStart m ≤ h) (h₁ : h < stepStart m + 1) :
    ∑ k ∈ Finset.range L'.length, ((slot L L' (k + 1) x : ℝ) - slot L L' k x) * slideShare k h =
      ((slot L L' m x : ℝ) - L.idxOf x) +
        ((slot L L' (m + 1) x : ℝ) - slot L L' m x) * slideShare m h := by
  set f : ℕ → ℝ := fun k => slot L L' k x
  have he : ∀ k ∈ Finset.range L'.length, (f (k + 1) - f k) * slideShare k h =
      (if k < m then f (k + 1) - f k else 0) +
        (if k = m then (f (m + 1) - f m) * slideShare m h else 0) := by
    intro k _
    rcases lt_trichotomy k m with hk | rfl | hk
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      rw [if_pos hk, if_neg hk.ne, slideShare_eq_one (by simp only [stepStart] at *; linarith)]
      ring
    · simp
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      rw [if_neg (not_lt.2 hk.le), if_neg hk.ne', slideShare_eq_zero (by
        simp only [stepStart] at *; linarith)]
      ring
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hf : ∀ k, L'.length ≤ k → f k = f L'.length := fun k hk => by
    simp only [f, slot_of_length_le hp hk, slot_of_length_le hp le_rfl]
  have h0 : f 0 = L.idxOf x := by simp [f, slot_zero]
  have hflt : (Finset.range L'.length).filter (· < m) = Finset.range (min L'.length m) := by
    ext k
    simp
  rw [hflt, Finset.sum_range_sub, h0]
  rcases lt_or_ge m L'.length with hm | hm
  · rw [Finset.sum_ite_eq' (Finset.range L'.length) m, if_pos (Finset.mem_range.2 hm),
      min_eq_right hm.le]
  · rw [Finset.sum_ite_eq' (Finset.range L'.length) m, if_neg (by simp; omega),
      min_eq_left hm, ← hf m hm, show (slot L L' (m + 1) x : ℝ) = f (m + 1) from rfl,
      hf (m + 1) (by omega), ← hf m hm]
    ring

omit hn in
/-- In the step `m` a leg moves between two places. -/
theorem legCentre_of_mem_step (x : β) {m : ℕ} {h : ℝ} (h₀ : stepStart m ≤ h)
    (h₁ : h < stepStart m + 1) :
    legCentre L L' x h = 16 * ((slot L L' m x : ℝ) +
      ((slot L L' (m + 1) x : ℝ) - slot L L' m x) * slideShare m h) := by
  have : uprightShare h = 1 := smoothTransition.one_of_one_le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [stepStart] at h₀; linarith)
  rw [legCentre, sum_slide hp h₀ h₁, this]
  ring

omit hp hn in
open Classical in
/-- In the step `m` only the passed legs are lifted. -/
theorem legLift_of_mem_step (x : β) {m : ℕ} {h : ℝ} (h₀ : stepStart m ≤ h)
    (h₁ : h < stepStart m + 1) :
    legLift L L' x h = if IsPassed L L' m x then 2 * liftShare m h else 0 := by
  rw [legLift, Finset.sum_eq_single m]
  · split_ifs <;> simp
  · intro k _ hk
    rw [liftShare_eq_zero, ite_self]
    rcases lt_or_gt_of_ne hk with hk | hk
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      exact .inr (by simp only [stepStart] at *; linarith)
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
      exact .inl (by simp only [stepStart] at *; linarith)
  · intro hm
    rw [if_neg]
    rintro ⟨hlt, -⟩
    exact hm (Finset.mem_range.2 hlt)

omit hp hn in
/-- Two places that stay apart by one in their order give centres apart. -/
theorem abs_sub_of_add_one_le {a b : ℝ} (h : a + 1 ≤ b ∨ b + 1 ≤ a) :
    1 / 4 < |16 * a - 16 * b| := by
  rw [lt_abs]
  rcases h with h | h
  · exact .inr (by linarith)
  · exact .inl (by linarith)

/-- From the height `3/2` on two legs are apart to the side or in depth. -/
theorem leg_separated {x y : β} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) {h : ℝ}
    (hh : 3 / 2 ≤ h) :
    1 / 4 < |legCentre L L' x h - legCentre L L' y h| ∨
      1 / 4 < |legLift L L' x h - legLift L L' y h| := by
  rcases lt_or_ge h 25 with hlow | hhigh
  · left
    have hs : ∀ k, slideShare k h = 0 := fun k => slideShare_eq_zero (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp only [stepStart]; linarith)
    obtain ⟨b0, b1⟩ := uprightShare_mem h
    suffices key : ∀ x y : β, L.idxOf x < L.idxOf y →
        1 / 4 < legCentre L L' y h - legCentre L L' x h by
      rcases lt_trichotomy (L.idxOf x) (L.idxOf y) with e | e | e
      · exact lt_abs.2 (.inr (by linarith [key x y e]))
      · exact absurd ((List.idxOf_inj hx).1 e) hxy
      · exact lt_abs.2 (.inl (by linarith [key y x e]))
    intro x y e
    simp only [legCentre, hs, mul_zero, Finset.sum_const_zero, add_zero]
    have slope : ∀ k, -(1 / 2 : ℝ) ≤ legSlope k ∧ legSlope k ≤ 1 / 2 := by
      intro k; fin_cases k <;> norm_num [legSlope]
    have gap : 3 / 8 ≤ (blockMiddle L y + legSlope (holeOf L y) * h) -
        (blockMiddle L x + legSlope (holeOf L x) * h) := by
      simp only [blockMiddle]
      rcases (Nat.div_le_div_right (c := 4) e.le).eq_or_lt with q | q
      · have r : (holeOf L x : ℕ) < holeOf L y := by
          simp only [holeOf]
          omega
        have : ∀ i j : Fin 4, i < j → legSlope i + 1 / 4 ≤ legSlope j := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> first | (simp at hij; done) | norm_num [legSlope]
        rw [q]
        nlinarith [this _ _ (Fin.lt_def.2 r)]
      · have : ((L.idxOf x / 4 : ℕ) : ℝ) + 1 ≤ (L.idxOf y / 4 : ℕ) := by exact_mod_cast q
        nlinarith [slope (holeOf L x), slope (holeOf L y)]
    have : (L.idxOf x : ℝ) + 1 ≤ L.idxOf y := by exact_mod_cast e
    nlinarith
  · obtain ⟨m, h₀, h₁⟩ : ∃ m : ℕ, stepStart m ≤ h ∧ h < stepStart m + 1 :=
      ⟨⌊h - 25⌋₊, by simp only [stepStart]; linarith [Nat.floor_le (show 0 ≤ h - 25 by linarith)],
        by simp only [stepStart]; linarith [Nat.lt_floor_add_one (h - 25)]⟩
    rw [legCentre_of_mem_step hp x h₀ h₁, legCentre_of_mem_step hp y h₀ h₁,
      legLift_of_mem_step x h₀ h₁, legLift_of_mem_step y h₀ h₁]
    have hne : slot L L' m x ≠ slot L L' m y := fun e => hxy (slot_inj hp hn hx m e)
    have hne' : slot L L' (m + 1) x ≠ slot L L' (m + 1) y :=
      fun e => hxy (slot_inj hp hn hx _ e)
    have cast : ∀ {a b : ℕ}, a ≠ b → (a : ℝ) + 1 ≤ b ∨ (b : ℝ) + 1 ≤ a := fun {a b} e =>
      (lt_or_gt_of_ne e).imp (fun e => by exact_mod_cast e) fun e => by exact_mod_cast e
    rcases le_or_gt h (stepStart m + 1 / 4) with hq | hq
    · left
      rw [slideShare_eq_zero hq]
      simpa using abs_sub_of_add_one_le (cast hne)
    rcases le_or_gt (stepStart m + 3 / 4) h with hr | hr
    · left
      rw [slideShare_eq_one hr]
      simpa using abs_sub_of_add_one_le (cast hne')
    rw [liftShare_eq_one hq.le hr.le]
    rcases lt_or_ge m L'.length with hm | hm
    swap
    · left
      rw [slot_of_length_le hp hm, slot_of_length_le hp hm,
        slot_of_length_le hp (by omega : L'.length ≤ m + 1),
        slot_of_length_le hp (by omega : L'.length ≤ m + 1)]
      rw [slot_of_length_le hp hm, slot_of_length_le hp hm] at hne
      simpa using abs_sub_of_add_one_le (cast hne)
    by_cases px : IsPassed L L' m x <;> by_cases py : IsPassed L L' m y
    · left
      rw [((slot_succ hp hn hm hx).2.1 px), ((slot_succ hp hn hm hy).2.1 py)]
      refine abs_sub_of_add_one_le ?_
      push_cast
      rcases cast hne with e | e
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · right; norm_num [px, py]
    · right; norm_num [px, py]
    · left
      refine abs_sub_of_add_one_le ?_
      have hs : slideShare m h ∈ Icc (0 : ℝ) 1 :=
        ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have wanted : ∀ {z w : β}, z ∈ L → w ∈ L → z = L'[m] → w ≠ L'[m] → ¬IsPassed L L' m w →
          (slot L L' m w : ℝ) + 1 ≤ (slot L L' m z : ℝ) +
              ((slot L L' (m + 1) z : ℝ) - slot L L' m z) * slideShare m h ∧
              slot L L' (m + 1) w = slot L L' m w ∨
            (slot L L' m z : ℝ) + ((slot L L' (m + 1) z : ℝ) - slot L L' m z) * slideShare m h + 1
              ≤ slot L L' m w ∧ slot L L' (m + 1) w = slot L L' m w := by
        intro z w hz hw ez ew pw
        obtain ⟨i0, i1, -⟩ := (slot_succ hp hn hm hz).1 ez
        obtain ⟨w0, w1⟩ := (slot_succ hp hn hm hw).2.2 ew pw
        rw [← ez] at w1
        have a0 : (m : ℝ) ≤ slot L L' m z := by exact_mod_cast i0
        rcases w1 with w1 | w1
        · have : (slot L L' m w : ℝ) + 1 ≤ m := by exact_mod_cast w1
          exact .inl ⟨by rw [i1]; nlinarith [hs.1, hs.2], w0⟩
        · have : (slot L L' m z : ℝ) + 1 ≤ slot L L' m w := by exact_mod_cast w1
          exact .inr ⟨by rw [i1]; nlinarith [hs.1, hs.2], w0⟩
      rcases eq_or_ne x L'[m] with ex | ex
      · have ey : y ≠ L'[m] := fun e => hxy (ex.trans e.symm)
        rcases wanted hx hy ex ey py with ⟨e, f⟩ | ⟨e, f⟩
        · exact .inr (by rw [f]; simpa using e)
        · exact .inl (by rw [f]; simpa using e)
      rcases eq_or_ne y L'[m] with ey | ey
      · rcases wanted hy hx ey ex px with ⟨e, f⟩ | ⟨e, f⟩
        · exact .inl (by rw [f]; simpa using e)
        · exact .inr (by rw [f]; simpa using e)
      rw [((slot_succ hp hn hm hx).2.2 ex px).1, ((slot_succ hp hn hm hy).2.2 ey py).1]
      simpa using cast hne

/-- Legs meet only in one leg, where they have one height and one place in the disc. -/
theorem legPoint_inj {x y : β} (hx : x ∈ L) (hy : y ∈ L) {h h' u u' v v' : ℝ} (hh : 3 / 2 ≤ h)
    (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) (hv : |v| ≤ 1 / 8) (hv' : |v'| ≤ 1 / 8)
    (e : legPoint L L' x h u v = legPoint L L' y h' u' v') :
    x = y ∧ h = h' ∧ u = u' ∧ v = v' := by
  have ec := fun i => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p i) e
  have e₀ := ec 0
  have e₁ := ec 1
  have e₂ := ec 2
  simp [legPoint] at e₀ e₁ e₂
  subst e₁
  have bound : ∀ z {c : ℝ}, |c| ≤ 1 / 8 → |legScale L z h * c| ≤ 1 / 8 := fun z {c} hc => by
    rw [abs_mul, abs_of_nonneg (by linarith [(legScale_mem (L := L) z h).1])]
    nlinarith [(legScale_mem (L := L) z h).2, abs_nonneg c]
  obtain rfl : x = y := by
    by_contra hne
    rcases leg_separated hp hn hx hy hne hh with s | s
    · have a := abs_le.1 (bound x hu)
      have b := abs_le.1 (bound y hu')
      rcases lt_abs.1 s with s | s <;> linarith
    · have a := abs_le.1 hv
      have b := abs_le.1 hv'
      rcases lt_abs.1 s with s | s <;> linarith
  have hw : 0 < legScale L x h := by linarith [(legScale_mem (L := L) x h).1]
  exact ⟨rfl, rfl, mul_left_cancel₀ hw.ne' (by linarith), by linarith⟩

end Canon.ChainMail

end
