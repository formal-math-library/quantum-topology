/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands

/-!
# The picture of a surgery presentation

In a diagram of a surgery presentation, the link and the graph are seen from above.  Their picture
has one crossing for every letter of the braid word.  The coupons lie apart from the crossings.

## Main results

* `Supplements.DiagramPicture.ncard_ray`: the strands are the points on a ray from the axis.
* `Supplements.DiagramPicture.ncard_crossings`: the letters are the crossings.
* `Supplements.DiagramPicture.eq_of_shadow_eq`: nothing lies above or below a coupon.
-/

open Set FurtherTheory.GraphHQFT
open Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT (spacePoint drawnPoint eq_of_spacePoint_eq)
open FieldTheoryResults.SurgeryHQFT.Exact (drawnPoint_of_abs_le)
open scoped Real

universe v'

noncomputable section

namespace Supplements.DiagramPicture

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}
  (D : ClosedBraidDiagram Q)

/-- **The strands** are the points of the link and the graph on a ray from the axis. -/
theorem ncard_ray : {r : ℝ | 0 < r ∧ !₂[0, r, 0] ∈ spaceGraph Q}.ncard = D.slots := by
  have hpi := Real.pi_pos
  have e : {r : ℝ | 0 < r ∧ !₂[0, r, 0] ∈ spaceGraph Q} =
      range fun i : Fin D.slots => (D.slots - (i : ℕ) : ℝ) := by
    ext r
    have hr : !₂[0, r, 0] = spacePoint D.slots ((D.slots - r : ℝ) : ℂ) (π / 2) := by
      simp [spacePoint, cyl, pagePos]
    have hi (i : Fin D.slots) : drawnPoint D.word i (π / 2) = (i : ℕ) :=
      drawnPoint_of_abs_le _ _ (by rw [abs_of_pos (by positivity)])
    simp only [mem_ofPred_eq, mem_range, hr]
    constructor
    · rintro ⟨h₀, h⟩
      obtain ⟨i, h⟩ := exists_strand D (by simpa using h₀) ⟨by linarith, by linarith⟩ h
      have h := congrArg Complex.re (h.trans (hi i))
      exact ⟨i, by simp at h; linarith⟩
    · rintro ⟨i, rfl⟩
      refine ⟨sub_pos.2 (by exact_mod_cast i.2), ?_⟩
      have := strand_mem D (θ := π / 2) ⟨by linarith, by linarith⟩ i
      rw [hi] at this
      simpa using this
  rw [e, ncard_range_of_injective, Nat.card_fin]
  exact fun i j h => Fin.ext (by simpa using h)

/-- A point of space seen from above. -/
def shadow (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 0, p 1)

theorem shadow_spacePoint_eq_iff {n : ℕ} {z z' : ℂ} (hz : z.re < n) (hz' : z'.re < n) {θ θ' : ℝ} :
    shadow (spacePoint n z θ) = shadow (spacePoint n z' θ') ↔
      z.re = z'.re ∧ ∃ j : ℤ, θ - θ' = j * (2 * π) := by
  have h := vertProj_cyl_eq_iff (p := pagePos n z) (p' := pagePos n z') (θ := θ) (θ' := θ')
    (by simpa [pagePos] using hz) (by simpa [pagePos] using hz')
  simp only [pagePos, sub_right_inj] at h
  rw [← h]
  simp [shadow, spacePoint, Diagram.vertProj, pagePos]

/-- A point of the link and the graph lies flat on the page or away from it. -/
theorem exists_spacePoint {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ spaceGraph Q) :
    ∃ (z : ℂ) (θ : ℝ), z.re < D.slots ∧ p = spacePoint D.slots z θ ∧
      (z.im = 0 ∧ |θ| ≤ π / 4 ∨ θ ∈ Ioo (π / 4) (7 * π / 4)) := by
  have hpi := Real.pi_pos
  have key (i) {θ : ℝ} (h : |θ| ≤ π / 4) : (drawnPoint D.word i θ).im = 0 ∧ |θ| ≤ π / 4 :=
    ⟨by rw [drawnPoint_of_abs_le _ _ (h.trans (by linarith))]; simp, h⟩
  rcases mem_spaceGraph_cases D h with ⟨i, θ, rfl⟩ | ⟨a, ha, θ, hθ, rfl⟩
  · set m := ⌊θ / (2 * π)⌋
    have h₀ : 0 ≤ θ - m * (2 * π) := by
      have := (le_div_iff₀ (by positivity)).1 (Int.floor_le (θ / (2 * π)))
      linarith
    have h₁ : θ - m * (2 * π) < 2 * π := by
      have := (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one (θ / (2 * π)))
      linarith
    have e (j : ℤ) : spacePoint D.slots (drawnPoint D.word i θ) θ =
        spacePoint D.slots (drawnPoint D.word ((strandPerm D.word ^ j) i) (θ - j * (2 * π)))
          (θ - j * (2 * π)) := by
      rw [← FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_add_int_mul,
        ← FieldTheoryResults.SurgeryHQFT.spacePoint_add_int_mul _ (θ - j * (2 * π)) j, sub_add_cancel]
    rcases le_or_gt (θ - m * (2 * π)) (π / 4) with h₂ | h₂
    · exact ⟨_, _, drawnPoint_re_lt _ _ _, e m, .inl (key _ (abs_le.2 ⟨by linarith, h₂⟩))⟩
    rcases lt_or_ge (θ - m * (2 * π)) (7 * π / 4) with h₃ | h₃
    · exact ⟨_, _, drawnPoint_re_lt _ _ _, e m, .inr ⟨h₂, h₃⟩⟩
    · refine ⟨_, _, drawnPoint_re_lt _ _ _, e (m + 1), .inl (key _ (abs_le.2 ?_))⟩
      push_cast
      constructor <;> linarith
  · exact ⟨a, θ, by simpa using ha, rfl, .inl ⟨by simp, hθ⟩⟩

/-- Angles away from the page that differ by full turns are equal. -/
theorem eq_of_turns {θ θ' : ℝ} (hθ : θ ∈ Ioo (π / 4) (7 * π / 4))
    (hθ' : θ' ∈ Ioo (π / 4) (7 * π / 4)) {j : ℤ} (h : θ - θ' = j * (2 * π)) : θ = θ' := by
  have hpi := Real.pi_pos
  have h₀ : (-1 : ℝ) < j := by
    by_contra! hj
    nlinarith [hθ.1, hθ'.2]
  have h₁ : (j : ℝ) < 1 := by
    by_contra! hj
    nlinarith [hθ.2, hθ'.1]
  have h₀ : -1 < j := by exact_mod_cast h₀
  have h₁ : j < 1 := by exact_mod_cast h₁
  obtain rfl : j = 0 := by omega
  simpa [sub_eq_zero] using h

/-- Points of the link and the graph over each other are on strands, away from the page. -/
theorem exists_strands {p p' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ spaceGraph Q)
    (hp' : p' ∈ spaceGraph Q) (hne : p ≠ p') (h : shadow p = shadow p') :
    ∃ i i', ∃ θ ∈ Ioo (π / 4) (7 * π / 4), i ≠ i' ∧
      (drawnPoint D.word i θ).re = (drawnPoint D.word i' θ).re ∧
        p = spacePoint D.slots (drawnPoint D.word i θ) θ ∧
          p' = spacePoint D.slots (drawnPoint D.word i' θ) θ := by
  obtain ⟨z, θ, hz, rfl, h₁⟩ := exists_spacePoint D hp
  obtain ⟨z', θ', hz', rfl, h₁'⟩ := exists_spacePoint D hp'
  obtain ⟨hr, j, hj⟩ := (shadow_spacePoint_eq_iff hz hz').1 h
  rcases h₁ with ⟨h₁, ha⟩ | h₁ <;> rcases h₁' with ⟨h₁', ha'⟩ | h₁'
  · refine absurd ?_ hne
    rw [show θ = θ' + j * (2 * π) by linarith, FieldTheoryResults.SurgeryHQFT.spacePoint_add_int_mul,
      Complex.ext hr (h₁.trans h₁'.symm)]
  · exact absurd ha (not_abs_le h₁' (j := j) (by linarith))
  · exact absurd ha' (not_abs_le h₁ (j := -j) (by push_cast; linarith))
  · obtain rfl := eq_of_turns h₁ h₁' hj
    obtain ⟨i, rfl⟩ := exists_strand D hz h₁ hp
    obtain ⟨i', rfl⟩ := exists_strand D hz' h₁ hp'
    exact ⟨i, i', θ, h₁, fun e => hne (by rw [e]), hr, rfl, rfl⟩

include D in
/-- **Nothing lies above or below a coupon.** -/
theorem eq_of_shadow_eq (c) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {p p' : EuclideanSpace ℝ (Fin 3)}
    (hp : Q.stabilised.graph.coupon c (s, t, 0) = Q.ofSphere (Knot.stereoInv p))
    (hp' : p' ∈ spaceGraph Q) (h : shadow p' = shadow p) : p' = p := by
  by_contra hne
  have hK : p ∈ spaceGraph Q := .inl (mem_iUnion.2 ⟨c, (s, t, 0), ⟨hs, ht, rfl⟩, hp⟩)
  obtain ⟨i, i', θ, hθ, -, -, -, rfl⟩ := exists_strands D hp' hK hne h
  obtain ⟨a, ha, θ', hθ', h'⟩ := exists_coupon_eq D c hs ht
  have := injective_ofSphere ((h' 0 (by norm_num)).symm.trans hp)
  rw [lifted_zero] at this
  obtain ⟨-, j, hj⟩ := eq_of_spacePoint_eq (by simpa using ha.le) (drawnPoint_re_lt _ _ _) this
  exact not_abs_le hθ hj hθ'

/-- The angle at the depth `t` of a word of length `m`, which is run through in the middle half of a
turn. -/
def wordAngle (m : ℕ) (t : ℝ) : ℝ :=
  π * (t / m + 1 / 2)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

theorem wordAngle_mem {m : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) m) :
    wordAngle m t ∈ Ioo (π / 4) (7 * π / 4) := by
  have hpi := Real.pi_pos
  have h₀ : 0 < t / m := div_pos ht.1 (ht.1.trans ht.2)
  have h₁ : t / m < 1 := (div_lt_one (ht.1.trans ht.2)).2 ht.2
  rw [wordAngle]
  constructor <;> nlinarith

theorem depth_mem {m : ℕ} (j : Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (j + s : ℝ) ∈ Ioo (0 : ℝ) m := by
  have : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.2
  exact ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hs.1, by linarith [hs.2]⟩

/-- In the first turn a drawn strand is the strand of the word. -/
theorem drawnPoint_eq_strand (i : Fin n) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    drawnPoint w i θ = strand w i (w.length * (θ / π - 1 / 2)) := by
  have hpi := Real.pi_pos
  have h : ⌊θ / (2 * π)⌋ = 0 := Int.floor_eq_zero_iff.2
    ⟨div_nonneg hθ.1.le (by positivity), (div_lt_one (by positivity)).2 hθ.2⟩
  rw [drawnPoint, Int.fract, h, zpow_zero, Equiv.Perm.one_apply]
  congr 2
  field_simp
  ring

/-- At the depth `t` a drawn strand is the strand of the word. -/
theorem drawnPoint_wordAngle (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) w.length) :
    drawnPoint w i (wordAngle w.length t) = strand w i t := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < w.length := ht.1.trans ht.2
  rw [drawnPoint_eq_strand w i (mem_turn (wordAngle_mem ht))]
  congr 1
  rw [wordAngle]
  field_simp
  ring

/-- The place of the crossing of a letter in the plane. -/
def crossing (j : Fin w.length) : ℝ × ℝ :=
  shadow (spacePoint n (((w.get j).1 : ℕ) + 1 / 2 : ℝ) (wordAngle w.length (j + 1 / 2)))

theorem shadow_spacePoint {z z' : ℂ} (h : z.re = z'.re) (θ : ℝ) :
    shadow (spacePoint n z θ) = shadow (spacePoint n z' θ) := by
  simp [shadow, spacePoint, cyl, pagePos, h]

theorem crossing_injective : Function.Injective (crossing w) := fun j j' h => by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) < w.length := by exact_mod_cast j.pos
  have hr (j : Fin w.length) :
      ((((w.get j).1 : ℕ) + 1 / 2 : ℝ) : ℂ).re < n := by
    have : ((w.get j).1 : ℕ) + 1 + 1 ≤ n := by omega
    have : (((w.get j).1 : ℕ) : ℝ) + 1 + 1 ≤ n := by exact_mod_cast this
    rw [Complex.ofReal_re]
    linarith
  obtain ⟨-, m, hm⟩ := (shadow_spacePoint_eq_iff (hr j) (hr j')).1 h
  have hj (j : Fin w.length) := wordAngle_mem (depth_mem j (s := 1 / 2) (by norm_num))
  have := eq_of_turns (hj j) (hj j') hm
  simp only [wordAngle] at this
  have := mul_left_cancel₀ hpi.ne' this
  field_simp at this
  exact Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = (j' : ℕ)))

/-- **The crossings of the picture are the letters of the word.** -/
theorem crossings_eq : {y | ∃ p ∈ spaceGraph Q, ∃ p' ∈ spaceGraph Q, p ≠ p' ∧
    shadow p = y ∧ shadow p' = y} = range (crossing D.word) := by
  have hpi := Real.pi_pos
  have hm (j : Fin D.word.length) := depth_mem j (s := 1 / 2) (by norm_num)
  ext y
  constructor
  · rintro ⟨p, hp, p', hp', hne, rfl, h⟩
    obtain ⟨i, i', θ, hθ, hi, hr, rfl, rfl⟩ := exists_strands D hp hp' hne h.symm
    have hθ' := mem_turn hθ
    have e := hr
    rw [drawnPoint_eq_strand _ _ hθ', drawnPoint_eq_strand _ _ hθ', strand_re_eq_iff _ hi] at e
    obtain ⟨j, hj, e⟩ := e
    have hl : (0 : ℝ) < D.word.length := by exact_mod_cast j.pos
    obtain rfl : wordAngle D.word.length (j + 1 / 2) = θ := by
      rw [wordAngle, ← hj]
      field_simp
      ring
    refine ⟨j, shadow_spacePoint ?_ _⟩
    rw [drawnPoint_wordAngle _ _ (hm j), strand_mid_re _ _ _ (e.imp And.left And.left)]
    simp
  · rintro ⟨j, rfl⟩
    have hj := wordAngle_mem (hm j)
    have h₁ : ((D.word.get j).1 : ℕ) < D.slots := by omega
    have h₂ : ((D.word.get j).1 : ℕ) + 1 < D.slots := by omega
    obtain ⟨i, hi⟩ := (strandPerm (D.word.take j)).surjective ⟨_, h₁⟩
    obtain ⟨i', hi'⟩ := (strandPerm (D.word.take j)).surjective ⟨_, h₂⟩
    have hi := congrArg Fin.val hi
    have hi' := congrArg Fin.val hi'
    refine ⟨_, strand_mem D hj i, _, strand_mem D hj i', fun h => ?_,
      shadow_spacePoint ?_ _, shadow_spacePoint ?_ _⟩
    · have := congrArg Complex.im (eq_of_spacePoint_eq (drawnPoint_re_lt _ _ _).le
        (drawnPoint_re_lt _ _ _) h).1
      rw [drawnPoint_wordAngle _ _ (hm j), drawnPoint_wordAngle _ _ (hm j),
        strand_mid_left_im _ _ _ hi, strand_mid_right_im _ _ _ hi'] at this
      generalize (D.word.get j).2 = b at this
      cases b <;> norm_num at this
    · rw [drawnPoint_wordAngle _ _ (hm j), strand_mid_re _ _ _ (.inl hi)]
      simp
    · rw [drawnPoint_wordAngle _ _ (hm j), strand_mid_re _ _ _ (.inr hi')]
      simp

include D in
/-- **No three points lie over each other.** -/
theorem eq_or_eq_of_shadow_eq {p p' p'' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ spaceGraph Q)
    (hp' : p' ∈ spaceGraph Q) (hp'' : p'' ∈ spaceGraph Q) (h' : shadow p = shadow p')
    (h'' : shadow p = shadow p'') : p = p' ∨ p = p'' ∨ p' = p'' := by
  by_contra! hne
  obtain ⟨i, i', θ, hθ, hi, hr, rfl, rfl⟩ := exists_strands D hp hp' hne.1 h'
  obtain ⟨j, i'', θ', hθ', hj, hr', e, rfl⟩ := exists_strands D hp hp'' hne.2.1 h''
  obtain ⟨e, m, hm⟩ := eq_of_spacePoint_eq (drawnPoint_re_lt _ _ _).le (drawnPoint_re_lt _ _ _) e
  obtain rfl := eq_of_turns hθ hθ' (j := m) (by linarith)
  obtain rfl : i = j := by
    by_contra hij
    have := FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_drawnPoint_sub D.word hij θ
    rw [e, sub_self, norm_zero] at this
    linarith
  simp only [drawnPoint_eq_strand _ _ (mem_turn hθ)] at hr hr'
  exact hne.2.2 (by rw [eq_of_strand_re_eq _ hi hj hr hr'])

/-- **The picture has as many crossings as the word has letters.** -/
theorem ncard_crossings : {y | ∃ p ∈ spaceGraph Q, ∃ p' ∈ spaceGraph Q, p ≠ p' ∧
    shadow p = y ∧ shadow p' = y}.ncard = D.word.length := by
  rw [crossings_eq D, ncard_range_of_injective (crossing_injective _), Nat.card_fin]

/-- A letter is determined by the place of its left strand a quarter of the way through it. -/
theorem letter_eq {n n' : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {i : Fin n} {i' : Fin n'} {j : Fin w.length} {j' : Fin w'.length}
    (hi : (strandPerm (w.take j) i : ℕ) = (w.get j).1)
    (h : strand w i (j + 1 / 4) = strand w' i' (j' + 1 / 4)) :
    ((w.get j).1 : ℕ) = (w'.get j').1 ∧ (w.get j).2 = (w'.get j').2 := by
  have hpi := Real.pi_pos
  have hb : 0 < crossBump (1 / 4) := crossBump_pos (by norm_num) (by norm_num)
  have hs : 0 < Real.smoothTransition (1 / 4) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hs' : Real.smoothTransition (1 / 4) < 1 / 2 := Real.smoothTransition_lt_half (by norm_num)
  have hc₀ : 0 < Real.cos (π * Real.smoothTransition (1 / 4)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hc₁ : Real.cos (π * Real.smoothTransition (1 / 4)) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show π * Real.smoothTransition (1 / 4) ≤ π by nlinarith) (mul_pos hpi hs)
    rwa [Real.cos_zero] at this
  rw [strand_eq_halfTurn w i j (by linarith) (by linarith), strand_eq_halfTurn w' i' j'
    (by linarith) (by linarith), add_sub_cancel_left, add_sub_cancel_left] at h
  have hr := congrArg Complex.re h
  have hm := congrArg Complex.im h
  rw [halfTurn_left_re_eq _ hi] at hr
  rw [halfTurn_left_im _ hi] at hm
  generalize strandPerm (w'.take j') i' = k at hr hm
  by_cases hk : (k : ℕ) = (w'.get j').1
  · rw [halfTurn_left_re_eq _ hk] at hr
    rw [halfTurn_left_im _ hk] at hm
    refine ⟨by exact_mod_cast (by linarith : (((w.get j).1 : ℕ) : ℝ) = (w'.get j').1), ?_⟩
    generalize (w.get j).2 = b at hm ⊢
    generalize (w'.get j').2 = b' at hm ⊢
    cases b <;> cases b' <;> simp at hm ⊢ <;> linarith
  by_cases hk' : (k : ℕ) = (w'.get j').1 + 1
  · rw [halfTurn_right_re_eq _ hk'] at hr
    have h₀ : (((w'.get j').1 : ℕ) : ℝ) < (w.get j).1 := by linarith
    have h₁ : (((w.get j).1 : ℕ) : ℝ) < (w'.get j').1 + 1 := by linarith
    have h₀ : ((w'.get j').1 : ℕ) < (w.get j).1 := by exact_mod_cast h₀
    have h₁ : ((w.get j).1 : ℕ) < (w'.get j').1 + 1 := by exact_mod_cast h₁
    omega
  · rw [halfTurn_other_im _ hk hk'] at hm
    generalize (w.get j).2 = b at hm
    cases b <;> simp at hm <;> linarith

/-- Any two diagrams of a presentation have the same number of strands. -/
theorem slots_eq (D D' : ClosedBraidDiagram Q) : D.slots = D'.slots :=
  (ncard_ray D).symm.trans (ncard_ray D')

/-- **The braid of a diagram is determined by the presentation.** -/
theorem word_eq (D D' : ClosedBraidDiagram Q) : D.word.map (fun a => ((a.1 : ℕ), a.2)) =
    D'.word.map fun a => ((a.1 : ℕ), a.2) := by
  have hl : D.word.length = D'.word.length := (ncard_crossings D).symm.trans (ncard_crossings D')
  refine List.ext_get (by simpa using hl) fun j h h' => ?_
  rw [List.length_map] at h h'
  have hs : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (j + 1 / 4 : ℝ) ∈ Ioo (0 : ℝ) D.word.length := depth_mem ⟨j, h⟩ hs
  have ht' : (j + 1 / 4 : ℝ) ∈ Ioo (0 : ℝ) D'.word.length := depth_mem ⟨j, h'⟩ hs
  obtain ⟨i, hi⟩ := (strandPerm (D.word.take j)).surjective
    ⟨(D.word.get ⟨j, h⟩).1, by omega⟩
  have hm := strand_mem D (wordAngle_mem ht) i
  have hz := drawnPoint_re_lt D.word i (wordAngle D.word.length (j + 1 / 4))
  rw [drawnPoint_wordAngle _ _ ht] at hm hz
  generalize hzi : strand D.word i (j + 1 / 4) = z at hm hz
  rw [hl, slots_eq D D'] at hm
  rw [slots_eq D D'] at hz
  obtain ⟨i', rfl⟩ := exists_strand D' hz (wordAngle_mem ht') hm
  rw [drawnPoint_wordAngle _ _ ht'] at hzi
  have := letter_eq (j := ⟨j, h⟩) (j' := ⟨j, h'⟩) (congrArg Fin.val hi) hzi
  simpa using this

end Supplements.DiagramPicture

end
