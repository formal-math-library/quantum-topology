import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Twist
import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation

/-!
# A clasp is a twist

The motion of a clasp takes the point under one slot once round a small disc that holds the point
under the next slot and no other. Its tracks are homotopic to those of two layers with the same
crossing, in which the two strands turn about their middle.
-/

noncomputable section

open Set Complex
open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.PlaneMotion

open BraidWord (Layer layerBump)
open BraidWord.Layer

/-- The middle between two neighbouring slots. -/
def middle (i : ℕ) : ℂ := ⟨(i : ℝ) + 3 / 2, 0⟩

/-- The clasp of the slot `i` round the next one, counterclockwise going up. -/
def claspMotion (i : ℕ) : PlaneMotion :=
  twist (middle i + ((1 / 4 : ℝ) : ℂ)) (1 / 8) (1 / 2) (5 / 8) (9 / 10) 1

variable {m : ℕ}

lemma sq_norm_slot_sub (i p : ℕ) :
    ‖slotPoint p - (middle i + ((1 / 4 : ℝ) : ℂ))‖ ^ 2 = ((p : ℝ) - i - 3 / 4) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [slotPoint, middle]
  ring

lemma slot_cases (i p : ℕ) : p = i ∨ p = i + 1 ∨ (9 / 10 : ℝ) ≤ ((p : ℝ) - i - 3 / 4) ^ 2 := by
  rcases lt_trichotomy p i with h | h | h
  · have : (p : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inl h
  · rcases (Nat.succ_le_iff.2 h).eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h'.symm)
    · have : (i : ℝ) + 2 ≤ p := by exact_mod_cast h'
      exact Or.inr (Or.inr (by nlinarith))

/-- The other slots do not move. -/
lemma claspMotion_toFun_of_ne {i p : ℕ} (hp : p ≠ i) (z : ℝ) :
    (claspMotion i).toFun z (slotPoint p) = slotPoint p := by
  refine twist_toFun_eq_self (by norm_num) (by norm_num) ?_ 1 z
  rw [sq_norm_slot_sub]
  rcases (slot_cases i p).resolve_left hp with rfl | h
  · left; push_cast; norm_num
  · exact Or.inr h

/-- The slot `i` goes round. -/
lemma claspMotion_toFun_self (i : ℕ) (z : ℝ) :
    (claspMotion i).toFun z (slotPoint i) = middle i + ((1 / 4 : ℝ) : ℂ) -
      ((3 / 4 : ℝ) : ℂ) * exp (↑(2 * π * smoothTransition z) * I) := by
  rw [claspMotion, twist_toFun_of_mem_band (by norm_num) (by norm_num)
    (by rw [sq_norm_slot_sub]; norm_num)]
  rw [show slotPoint i - (middle i + ((1 / 4 : ℝ) : ℂ)) = -((3 / 4 : ℝ) : ℂ) by
    apply Complex.ext <;> simp [slotPoint, middle]; ring]
  push_cast
  ring_nf

/-- At time `1` every slot is back. -/
lemma claspMotion_toFun_one (i p : ℕ) : (claspMotion i).toFun 1 (slotPoint p) = slotPoint p := by
  refine twist_toFun_one (by norm_num) (by norm_num) ?_ 1
  rw [sq_norm_slot_sub]
  rcases slot_cases i p with rfl | rfl | h
  · exact Or.inr (Or.inr (by norm_num))
  · left; push_cast; norm_num
  · exact Or.inr (Or.inl h)

/-- The clasp is supported in the rectangle. -/
lemma supportedIn_claspMotion {i : ℕ} (h : i + 2 ≤ m) : (claspMotion i).SupportedIn (rect m) :=
  supportedIn_twist (by norm_num) 1 fun v hv => by
    rw [Complex.sq_norm, normSq_apply] at hv
    simp [middle] at hv
    have hm : (i : ℝ) + 2 ≤ m := by exact_mod_cast h
    have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ _)
    have hx := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 1)
      (show (v.re - ((i : ℝ) + 3 / 2 + 4⁻¹)) ^ 2 < 1 ^ 2 by nlinarith [mul_self_nonneg v.im])
      zero_le_one)
    have hy := abs_lt.1 (abs_lt_of_sq_lt_sq (b := 1)
      (show v.im ^ 2 < 1 ^ 2 by nlinarith [mul_self_nonneg (v.re - ((i : ℝ) + 3 / 2 + 4⁻¹))])
      zero_le_one)
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1.le, hy.2.le⟩

open Classical in
/-- The tracks in which the slot `i` and the next move by `A` and `B` about their middle. -/
def pairTracks (i : ℕ) (A B : ℝ → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  if q = slotPoint i then middle i + A z else if q = slotPoint (i + 1) then middle i + B z else q

lemma pairTracks_left (i : ℕ) (A B : ℝ → ℂ) (z : ℝ) :
    pairTracks i A B (slotPoint i) z = middle i + A z := if_pos rfl

lemma pairTracks_right (i : ℕ) (A B : ℝ → ℂ) (z : ℝ) :
    pairTracks i A B (slotPoint (i + 1)) z = middle i + B z := by
  rw [pairTracks, if_neg fun h => by simpa using slotPoint_injective h, if_pos rfl]

lemma pairTracks_other {i p : ℕ} (h : p ≠ i) (h' : p ≠ i + 1) (A B : ℝ → ℂ) :
    pairTracks i A B (slotPoint p) = fun _ => slotPoint p := by
  funext z
  rw [pairTracks, if_neg (slotPoint_injective.ne h), if_neg (slotPoint_injective.ne h')]

/-- Two points that move within distance `1` of their middle and never meet give tracks. -/
theorem isTracks_pairTracks {i : ℕ} (h : i + 2 ≤ m) {A B : ℝ → ℂ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B)
    (hends : ∀ z ∉ Ioo (0 : ℝ) 1, A z = -((1 / 2 : ℝ) : ℂ) ∧ B z = ((1 / 2 : ℝ) : ℂ))
    (hb : ∀ z, (|(A z).re| ≤ 1 ∧ |(A z).im| ≤ 1) ∧ |(B z).re| ≤ 1 ∧ |(B z).im| ≤ 1)
    (hne : ∀ z, A z ≠ B z) : IsTracks (rect m) (slots m) (pairTracks i A B) where
  contDiff := by
    classical
    intro q _
    unfold pairTracks
    split_ifs
    exacts [contDiff_const.add hA, contDiff_const.add hB, contDiff_const]
  ends := by
    rintro _ ⟨p, rfl⟩ z hz
    beta_reduce
    obtain ⟨hA', hB'⟩ := hends z hz
    rcases eq_or_ne (p : ℕ) i with hp | hp
    · rw [hp, pairTracks_left, hA']
      apply Complex.ext <;> simp [slotPoint, middle]; ring
    rcases eq_or_ne (p : ℕ) (i + 1) with hp' | hp'
    · rw [hp', pairTracks_right, hB']
      apply Complex.ext <;> simp [slotPoint, middle]; ring
    · rw [pairTracks_other hp hp']
  mem := by
    rintro q hq z
    classical
    have hm : (i : ℝ) + 2 ≤ m := by exact_mod_cast h
    have hi := (Nat.cast_nonneg i : (0 : ℝ) ≤ _)
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hb z
    rw [abs_le] at a₁ a₂ b₁ b₂
    unfold pairTracks
    split_ifs
    · simp only [rect, mem_ofPred_eq, mem_Icc, add_re, add_im, middle, zero_add]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · simp only [rect, mem_ofPred_eq, mem_Icc, add_re, add_im, middle, zero_add]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact slots_subset hq
  injective := by
    have near : ∀ {p : ℕ} {w : ℂ}, p ≠ i → p ≠ i + 1 → |w.re| ≤ 1 → slotPoint p ≠ middle i + w := by
      intro p w hp hp' hw e
      have := congrArg Complex.re e
      simp [slotPoint, middle] at this
      rw [abs_le] at hw
      rcases lt_or_gt_of_ne hp with h | h
      · have : (p : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
      · have : (i : ℝ) + 2 ≤ p := by exact_mod_cast (by omega : i + 2 ≤ p)
        linarith
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ z e
    beta_reduce at e ⊢
    obtain ⟨⟨a₁, -⟩, b₁, -⟩ := hb z
    by_contra hpq
    replace hpq : (p : ℕ) ≠ q := fun h => hpq (congrArg slotPoint h)
    rcases eq_or_ne (p : ℕ) i with hp | hp
    · rcases eq_or_ne (q : ℕ) (i + 1) with hq | hq
      · rw [hp, hq, pairTracks_left, pairTracks_right] at e
        exact hne z (add_left_cancel e)
      · rw [hp, pairTracks_left, pairTracks_other (hp ▸ hpq.symm) hq] at e
        exact near (hp ▸ hpq.symm) hq a₁ e.symm
    rcases eq_or_ne (p : ℕ) (i + 1) with hp' | hp'
    · rcases eq_or_ne (q : ℕ) i with hq | hq
      · rw [hp', hq, pairTracks_left, pairTracks_right] at e
        exact hne z (add_left_cancel e).symm
      · rw [hp', pairTracks_right, pairTracks_other hq (hp' ▸ hpq.symm)] at e
        exact near hq (hp' ▸ hpq.symm) b₁ e.symm
    rw [pairTracks_other hp hp'] at e
    beta_reduce at e
    rcases eq_or_ne (q : ℕ) i with hq | hq
    · rw [hq, pairTracks_left] at e
      exact near hp hp' a₁ e
    rcases eq_or_ne (q : ℕ) (i + 1) with hq' | hq'
    · rw [hq', pairTracks_right] at e
      exact near hp hp' b₁ e
    · rw [pairTracks_other hq hq'] at e
      exact hpq (slotPoint_injective e)

/-- The difference of two strands of a clasp, at a height. -/
def claspDiff (z : ℝ) : ℂ :=
  ⟨-1 + 2 * (smoothTransition (2 * (1 - z)) - smoothTransition (2 * (1 - z) - 1)),
    layerBump (2 * (1 - z)) - layerBump (2 * (1 - z) - 1)⟩

/-- The difference of the point that goes round and the point in the middle of its circle. -/
def twistDiff (z : ℝ) : ℂ :=
  -((1 / 4 : ℝ) : ℂ) - ((3 / 4 : ℝ) : ℂ) * exp (↑(2 * π * smoothTransition z) * I)

lemma contDiff_claspDiff : ContDiff ℝ ∞ claspDiff := by
  have h₀ : ContDiff ℝ ∞ fun z : ℝ => 2 * (1 - z) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  have h₁ := h₀.sub (contDiff_const (c := (1 : ℝ)))
  have e : claspDiff = fun z : ℝ =>
      ((-1 + 2 * (smoothTransition (2 * (1 - z)) - smoothTransition (2 * (1 - z) - 1)) : ℝ) : ℂ) +
        ((layerBump (2 * (1 - z)) - layerBump (2 * (1 - z) - 1) : ℝ) : ℂ) * I := by
    funext z
    apply Complex.ext <;> simp [claspDiff]
  rw [e]
  exact (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
    ((smoothTransition.contDiff.comp h₀).sub (smoothTransition.contDiff.comp h₁))))).add
    ((ofRealCLM.contDiff.comp ((contDiff_layerBump.comp h₀).sub
      (contDiff_layerBump.comp h₁))).mul contDiff_const)

lemma contDiff_twistDiff : ContDiff ℝ ∞ twistDiff :=
  contDiff_const.sub (contDiff_const.mul ((ofRealCLM.contDiff.comp
    (contDiff_const.mul smoothTransition.contDiff)).mul contDiff_const).cexp)

lemma twistDiff_re (z : ℝ) :
    (twistDiff z).re = -(1 / 4) - 3 / 4 * Real.cos (2 * π * smoothTransition z) := by
  simp only [twistDiff, sub_re, neg_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re]
  ring

lemma twistDiff_im (z : ℝ) :
    (twistDiff z).im = -(3 / 4 * Real.sin (2 * π * smoothTransition z)) := by
  simp only [twistDiff, sub_im, neg_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im]
  ring

lemma twistDiff_bounds (z : ℝ) :
    (-1 ≤ (twistDiff z).re ∧ (twistDiff z).re ≤ 1 / 2) ∧ |(twistDiff z).im| ≤ 3 / 4 := by
  rw [twistDiff_re, twistDiff_im, abs_le]
  have := Real.neg_one_le_cos (2 * π * smoothTransition z)
  have := Real.cos_le_one (2 * π * smoothTransition z)
  have := Real.neg_one_le_sin (2 * π * smoothTransition z)
  have := Real.sin_le_one (2 * π * smoothTransition z)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma claspDiff_bounds (z : ℝ) : |(claspDiff z).re| ≤ 1 ∧ |(claspDiff z).im| ≤ 1 := by
  set u := 2 * (1 - z) with hu
  have h₁ := smoothTransition.nonneg u
  have h₂ := smoothTransition.le_one u
  have h₃ := smoothTransition.nonneg (u - 1)
  have h₄ := smoothTransition.le_one (u - 1)
  have h₅ : smoothTransition (u - 1) ≤ smoothTransition u := by
    rcases le_or_gt u 1 with h | h
    · rw [smoothTransition.zero_of_nonpos (by linarith)]; exact h₁
    · rw [smoothTransition.one_of_one_le h.le]; exact h₄
  have hB := BraidWord.layerBump_mem u
  have hB' := BraidWord.layerBump_mem (u - 1)
  simp only [claspDiff, ← hu, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith [hB.1, hB'.2], by linarith [hB.2, hB'.1]⟩

lemma diff_ends {z : ℝ} (hz : z ∉ Ioo (0 : ℝ) 1) : claspDiff z = -1 ∧ twistDiff z = -1 := by
  rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
  · have h₁ : 1 ≤ 2 * (1 - z) - 1 := by linarith
    have h₂ : 1 ≤ 2 * (1 - z) := by linarith
    constructor
    · apply Complex.ext <;> simp [claspDiff, smoothTransition.one_of_one_le h₁,
        smoothTransition.one_of_one_le h₂, BraidWord.layerBump_outside (Or.inr h₁),
        BraidWord.layerBump_outside (Or.inr h₂)]
    · rw [twistDiff, smoothTransition.zero_of_nonpos h]
      simp
      norm_num
  · have h₁ : 2 * (1 - z) - 1 ≤ 0 := by linarith
    have h₂ : 2 * (1 - z) ≤ 0 := by linarith
    constructor
    · apply Complex.ext <;> simp [claspDiff, smoothTransition.zero_of_nonpos h₁,
        smoothTransition.zero_of_nonpos h₂, BraidWord.layerBump_outside (Or.inl h₁),
        BraidWord.layerBump_outside (Or.inl h₂)]
    · rw [twistDiff, smoothTransition.one_of_one_le h, mul_one]
      apply Complex.ext <;> simp
      norm_num

/-- The two differences never point in opposite directions. -/
lemma diff_ne_zero (z : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s : ℝ) • claspDiff z + s • twistDiff z ≠ 0 := by
  have key : ∀ x y : ℝ, (x < 0 ∧ y < 0) ∨ (0 < x ∧ 0 < y) → (1 - s) * x + s * y ≠ 0 := by
    rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩) e <;>
      rcases eq_or_lt_of_le hs.1 with h | h <;> nlinarith [hs.2]
  intro e
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, zero_re, zero_im] at er ei
  by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · rcases lt_trichotomy z (1 / 2) with h | h | h
    · have hσ : smoothTransition z < 1 / 2 := smoothTransition_lt_half h
      have hσ0 := smoothTransition.pos_of_pos hz.1
      refine key _ _ (Or.inl ⟨?_, ?_⟩) ei
      · simp only [claspDiff]
        rw [BraidWord.layerBump_outside (u := 2 * (1 - z)) (Or.inr (by linarith))]
        linarith [BraidWord.layerBump_pos (u := 2 * (1 - z) - 1) (by linarith) (by linarith [hz.1])]
      · rw [twistDiff_im]
        have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * smoothTransition z) (by positivity)
          (by nlinarith [Real.pi_pos])
        linarith
    · subst h
      refine key _ _ (Or.inr ⟨?_, ?_⟩) er
      · norm_num [claspDiff, smoothTransition.one, smoothTransition.zero]
      · have hσ : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
          have := smoothTransition_one_sub (1 / 2 : ℝ)
          norm_num at this ⊢
          linarith
        rw [twistDiff_re, hσ, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
        norm_num
    · have hσ : 1 / 2 < smoothTransition z := by
        have := smoothTransition_lt_half (x := 1 - z) (by linarith)
        rw [smoothTransition_one_sub] at this
        linarith
      have hσ1 : smoothTransition z < 1 := by
        have := smoothTransition.pos_of_pos (x := 1 - z) (by linarith [hz.2])
        rw [smoothTransition_one_sub] at this
        linarith
      refine key _ _ (Or.inr ⟨?_, ?_⟩) ei
      · simp only [claspDiff]
        rw [BraidWord.layerBump_outside (u := 2 * (1 - z) - 1) (Or.inl (by linarith))]
        linarith [BraidWord.layerBump_pos (u := 2 * (1 - z)) (by linarith [hz.2]) (by linarith)]
      · rw [twistDiff_im]
        have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * smoothTransition z - π)
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [Real.sin_sub_pi] at this
        linarith
  · obtain ⟨h₁, h₂⟩ := diff_ends hz
    rw [h₁, h₂] at er
    simp at er
    linarith

/-- The tracks of two layers with one crossing turn the two strands about their middle. -/
theorem layerTracks_clasp (j : Fin (m - 1)) (p : Fin m) :
    layerTracks (clasp j 1) (slotPoint p) =
      pairTracks (j : ℕ) (fun z => (1 / 2 : ℝ) • claspDiff z)
          (fun z => -((1 / 2 : ℝ) • claspDiff z))
        (slotPoint p) := by
  funext z
  rw [layerTracks_slot]
  rcases eq_or_ne (p : ℕ) (j : ℕ) with hp | hp
  · have hl : p = BraidGroup.left j := Fin.ext hp
    rw [hp, pairTracks_left, hl]
    apply Complex.ext <;>
      simp [clasp, x, y, perm, push, middle, claspDiff, BraidGroup.left, BraidGroup.right] <;>
      ring
  rcases eq_or_ne (p : ℕ) ((j : ℕ) + 1) with hp' | hp'
  · have hr : p = BraidGroup.right j := Fin.ext hp'
    rw [hp', pairTracks_right, hr]
    apply Complex.ext <;>
      simp [clasp, x, y, perm, push, middle, claspDiff, BraidGroup.left, BraidGroup.right] <;>
      ring
  · have h₁ : p ≠ BraidGroup.left j := fun h => hp (by simp [h, BraidGroup.left])
    have h₂ : p ≠ BraidGroup.right j := fun h => hp' (by simp [h, BraidGroup.right])
    rw [pairTracks_other hp hp']
    apply Complex.ext <;>
      simp [clasp, x, y, perm, push, h₁, h₂, slotPoint, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The tracks of a clasp are homotopic to those of the twist. -/
theorem homotopic_clasp (j : Fin (m - 1)) :
    Homotopic (rect m) (slots m) (layerTracks (clasp j 1)) (claspMotion j).tracks := by
  have hj : (j : ℕ) + 2 ≤ m := by have := j.isLt; omega
  have hc₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ => claspDiff x.2 := contDiff_claspDiff.comp contDiff_snd
  have hc₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => twistDiff x.2 := contDiff_twistDiff.comp contDiff_snd
  set D : ℝ → ℝ → ℂ := fun s z => (1 - s : ℝ) • claspDiff z + s • twistDiff z
  set A : ℝ → ℝ → ℂ := fun s z => (1 / 2 : ℝ) • ((1 + s) • twistDiff z + (s : ℂ))
  set B : ℝ → ℝ → ℂ := fun s z => (1 / 2 : ℝ) • ((s : ℂ) - (1 - s) • twistDiff z)
  have hDs : ContDiff ℝ ∞ fun x : ℝ × ℝ => D x.1 x.2 :=
    ((contDiff_const.sub contDiff_fst).smul hc₁).add (contDiff_fst.smul hc₂)
  have hAs : ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 x.2 :=
    (((contDiff_const.add contDiff_fst).smul hc₂).add
      (ofRealCLM.contDiff.comp contDiff_fst)).const_smul (1 / 2 : ℝ)
  have hBs : ContDiff ℝ ∞ fun x : ℝ × ℝ => B x.1 x.2 :=
    ((ofRealCLM.contDiff.comp contDiff_fst).sub
      ((contDiff_const.sub contDiff_fst).smul hc₂)).const_smul (1 / 2 : ℝ)
  have hsm : ∀ {A B : ℝ → ℝ → ℂ}, ContDiff ℝ ∞ (fun x : ℝ × ℝ => A x.1 x.2) →
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => B x.1 x.2) → ∀ q ∈ slots m,
      ContDiff ℝ ∞ fun x : ℝ × ℝ => pairTracks (j : ℕ) (A x.1) (B x.1) q x.2 := by
    intro A B hA hB q _
    classical
    unfold pairTracks
    split_ifs
    exacts [contDiff_const.add hA, contDiff_const.add hB, contDiff_const]
  have hsec : ∀ {f : ℝ → ℝ → ℂ}, ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2) → ∀ s,
      ContDiff ℝ ∞ (f s) := fun hf s => hf.comp (contDiff_const.prodMk contDiff_id)
  have step₁ : Homotopic (rect m) (slots m)
      (pairTracks (j : ℕ) (fun z => (1 / 2 : ℝ) • D 0 z) fun z => -((1 / 2 : ℝ) • D 0 z))
      (pairTracks (j : ℕ) (fun z => (1 / 2 : ℝ) • D 1 z) fun z => -((1 / 2 : ℝ) • D 1 z)) := by
    refine .single (IsHomotopyStep.of_family (Γ := fun s => pairTracks (j : ℕ)
        (fun z => (1 / 2 : ℝ) • D s z) fun z => -((1 / 2 : ℝ) • D s z))
      (hsm (A := fun s z => (1 / 2 : ℝ) • D s z) (B := fun s z => -((1 / 2 : ℝ) • D s z))
        (hDs.const_smul (1 / 2 : ℝ)) (hDs.const_smul (1 / 2 : ℝ)).neg) (fun s hs => ?_)
      (fun _ _ => rfl) fun _ _ => rfl)
    refine isTracks_pairTracks hj ((hsec hDs s).const_smul (1 / 2 : ℝ))
      ((hsec hDs s).const_smul (1 / 2 : ℝ)).neg (fun z hz => ?_) (fun z => ?_) fun z e => ?_
    · obtain ⟨h₁, h₂⟩ := diff_ends hz
      constructor <;> simp [D, h₁, h₂] <;> apply Complex.ext <;> simp <;> ring
    · obtain ⟨h₁, h₂⟩ := claspDiff_bounds z
      obtain ⟨⟨h₃, h₄⟩, h₅⟩ := twistDiff_bounds z
      rw [abs_le] at h₁ h₂ h₅
      have h₆ := hs.1
      have h₇ := sub_nonneg.2 hs.2
      simp only [D, smul_re, smul_im, add_re, add_im, neg_re, neg_im, smul_eq_mul, abs_le]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · have e' := sub_eq_zero.2 e
      rw [sub_neg_eq_add, ← add_smul] at e'
      norm_num at e'
      exact diff_ne_zero z hs e'
  have step₂ : Homotopic (rect m) (slots m) (pairTracks (j : ℕ) (A 0) (B 0))
      (pairTracks (j : ℕ) (A 1) (B 1)) := by
    refine .single (IsHomotopyStep.of_family (Γ := fun s => pairTracks (j : ℕ) (A s) (B s))
      (hsm hAs hBs) (fun s hs => ?_) (fun _ _ => rfl)
      fun _ _ => rfl)
    refine isTracks_pairTracks hj (hsec hAs s) (hsec hBs s) (fun z hz => ?_) (fun z => ?_)
      fun z e => ?_
    · obtain ⟨-, h₂⟩ := diff_ends hz
      constructor <;> simp [A, B, h₂] <;> apply Complex.ext <;> simp <;> ring
    · obtain ⟨⟨h₃, h₄⟩, h₅⟩ := twistDiff_bounds z
      rw [abs_le] at h₅
      have h₆ := hs.1
      have h₇ := sub_nonneg.2 hs.2
      simp only [A, B, smul_re, smul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
        smul_eq_mul, abs_le]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · refine diff_ne_zero z (s := 1) (by simp) ?_
      have e' := sub_eq_zero.2 e
      simp only [A, B, Complex.real_smul] at e' ⊢
      push_cast at e' ⊢
      linear_combination e'
  refine ((Homotopic.of_eq (isTracks_layerTracks (by simp [clasp, bottom, perm])
    (isSigned_clasp j (by simp))) ?_).trans step₁).trans ((Homotopic.of_eq step₁.right ?_).trans
      (step₂.trans (Homotopic.of_eq step₂.right ?_)))
  · rintro _ ⟨p, rfl⟩
    simp only [layerTracks_clasp, D, sub_zero, one_smul, zero_smul, add_zero]
  · intro q _
    have e₁ : (fun z => (1 / 2 : ℝ) • D 1 z) = A 0 := by funext z; simp [A, D]
    have e₂ : (fun z => -((1 / 2 : ℝ) • D 1 z)) = B 0 := by funext z; simp [B, D]
    rw [e₁, e₂]
  · rintro _ ⟨p, rfl⟩
    funext z
    beta_reduce
    rcases eq_or_ne (p : ℕ) (j : ℕ) with hp | hp
    · rw [hp, pairTracks_left, tracks, claspMotion_toFun_self]
      simp only [A, twistDiff, Complex.real_smul]
      push_cast
      ring
    rw [tracks, claspMotion_toFun_of_ne hp]
    rcases eq_or_ne (p : ℕ) ((j : ℕ) + 1) with hp' | hp'
    · rw [hp', pairTracks_right]
      apply Complex.ext <;> simp [B, slotPoint, middle]; ring
    · rw [pairTracks_other hp hp']

end Canon.PlaneMotion
