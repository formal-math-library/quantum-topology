import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Projection
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Every braid has a closure

Seen along the axis, the strands of a closed-up word cross once for each letter, in the middle of
its layer, so the closed link of the word projects to its closure diagram and every braid has a
closure.

## Main results

* `Canon.BraidWord.exists_isProjectionVia_closedLink`: the closed link of a word projects to the
  closure diagram of the word, crossings on the components of their strands.
* `Canon.BraidGroup.exists_link_isClosure`: every braid has a closure.
-/

noncomputable section

open Set Function Filter
open Real (smoothTransition)
open scoped Topology

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ} (w : BraidWord n)

/-- The position, just above a letter, of the strand that starts at the top in a position. -/
def posAbove (j : Fin w.length) : Equiv.Perm (Fin n) := Layer.bottom (Layer.ofWord (w.take j))

/-- The strand that passes in front at a letter. -/
def frontStrand (j : Fin w.length) : Fin n :=
  (posAbove w j).symm (if (w.get j).2 then right (w.get j).1 else left (w.get j).1)

/-- The strand that passes behind at a letter. -/
def backStrand (j : Fin w.length) : Fin n :=
  (posAbove w j).symm (if (w.get j).2 then left (w.get j).1 else right (w.get j).1)

/-- In the layer of a letter a strand moves as in the word of that letter alone. -/
lemma strand_in_layer (j : Fin w.length) (p : Fin n) {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1) :
    strandX w p (j + v) = strandX [w.get j] (posAbove w j p) v ∧
      strandY w p (j + v) = strandY [w.get j] (posAbove w j p) v := by
  have hw : Layer.ofWord w = Layer.ofWord (w.take j) ++
      (Layer.ofWord [w.get j] ++ Layer.ofWord (w.drop (j + 1))) := by
    simp only [Layer.ofWord, ← List.map_append]
    congr 1
    simp
  have hlen : (Layer.ofWord (w.take j)).length = j := by
    simp [Layer.ofWord, j.isLt.le]
  have hlen' : (Layer.ofWord [w.get j]).length = 1 := rfl
  constructor
  · rw [← Layer.x_ofWord, ← Layer.x_ofWord, hw, Layer.x_append, Layer.x_append, hlen, hlen',
      Layer.x_below (Layer.ofWord (w.take j)) p (by rw [hlen]; linarith), add_sub_cancel_left,
      Layer.x_above (Layer.ofWord (w.drop (j + 1))) _ (by simpa using h₁)]
    simp [posAbove]
  · rw [← Layer.y_ofWord, ← Layer.y_ofWord, hw, Layer.y_append, Layer.y_append, hlen, hlen',
      Layer.y_below (Layer.ofWord (w.take j)) p (by rw [hlen]; linarith), add_sub_cancel_left,
      Layer.y_above (Layer.ofWord (w.drop (j + 1))) _ (by simpa using h₁)]
    simp [posAbove]

/-- A letter moves the strands in its two positions across each other and fixes the others. -/
lemma strandX_singleton (l : Fin (n - 1) × Bool) (q : Fin n) (v : ℝ) :
    strandX [l] q v = (Equiv.swap (left l.1) (right l.1) q : ℝ) + 1 +
      ((q : ℝ) - (Equiv.swap (left l.1) (right l.1) q : ℝ)) * (1 - smoothTransition v) := rfl

/-- Strands are equally far to the side only in the middle of a layer, where they cross. -/
lemma strandX_eq_imp {a b : Fin n} {u : ℝ} (hne : a ≠ b) (h : strandX w a u = strandX w b u) :
    ∃ j : Fin w.length, u = j + 1 / 2 ∧ ((a = frontStrand w j ∧ b = backStrand w j) ∨
      (a = backStrand w j ∧ b = frontStrand w j)) := by
  -- crossings without depth have the same horizontal coordinates
  let z : BraidWord n → List (Layer n) := fun v => v.map fun l => some (l.1, 0)
  have hzx : ∀ (v : BraidWord n) (p : Fin n) u, Layer.x (z v) p u = strandX v p u := by
    intro v
    induction v with
    | nil => intros; rfl
    | cons l v ih => intros; simp [z, Layer.x, strandX, Layer.perm] at ih ⊢; rw [ih]
  have hzy : ∀ (v : BraidWord n) (p : Fin n) u, Layer.y (z v) p u = 0 := by
    intro v
    induction v with
    | nil => intros; rfl
    | cons l v ih => intros; simp [z, Layer.y, Layer.push] at ih ⊢; rw [ih]
  have hzb : ∀ v : BraidWord n, Layer.bottom (z v) = Layer.bottom (Layer.ofWord v) := by
    intro v
    induction v with
    | nil => rfl
    | cons l v ih => simp [z, Layer.ofWord, Layer.bottom, Layer.perm] at ih ⊢; rw [ih]
  obtain ⟨pre, i, post, hw, hu, hpos⟩ := Layer.collision (z w) hne
    (by rw [hzx, hzx, h]) (by rw [hzy, hzy])
  have hlt : pre.length < w.length := by
    have := congrArg List.length hw
    simp [z] at this; omega
  refine ⟨⟨pre.length, hlt⟩, hu, ?_⟩
  have hpre : pre = z (w.take pre.length) := by
    have := congrArg (List.take pre.length) hw
    simpa [z, List.map_take] using this.symm
  have hi : (w.get ⟨pre.length, hlt⟩).1 = i := by
    have := congrArg (fun l => l[pre.length]?) hw
    simp [z, List.getElem?_eq_getElem hlt] at this
    exact this
  rw [hpre, hzb, ← hi] at hpos
  change posAbove w ⟨pre.length, hlt⟩ a = _ ∧ posAbove w ⟨pre.length, hlt⟩ b = _ ∨
    posAbove w ⟨pre.length, hlt⟩ a = _ ∧ posAbove w ⟨pre.length, hlt⟩ b = _ at hpos
  simp only [frontStrand, backStrand, Equiv.eq_symm_apply]
  cases (w.get ⟨pre.length, hlt⟩).2 <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
    tauto

/-- In the middle of a layer the two strands of the letter are as far to the side, the front one
in front, the strands to the left being those in smaller positions. -/
lemma strand_middle (j : Fin w.length) :
    strandX w (frontStrand w j) (j + 1 / 2) = strandX w (backStrand w j) (j + 1 / 2) ∧
      strandY w (frontStrand w j) (j + 1 / 2) < strandY w (backStrand w j) (j + 1 / 2) ∧
      (Finset.univ.filter fun a =>
        strandX w a (j + 1 / 2) < strandX w (frontStrand w j) (j + 1 / 2)).card =
          ((w.get j).1 : ℕ) := by
  have e := fun p => strand_in_layer w j p (v := 1 / 2) (by norm_num) (by norm_num)
  have hB := layerBump_pos (u := 1 / 2) (by norm_num) (by norm_num)
  have hX : ∀ p, strandX w p (j + 1 / 2) = ((posAbove w j p : ℝ) +
      (Equiv.swap (left (w.get j).1) (right (w.get j).1) (posAbove w j p) : ℝ)) / 2 + 1 :=
    fun p => by
    rw [(e p).1, strandX_singleton, smoothTransition_half]; ring
  have hlr : ∀ i : Fin (n - 1), right i ≠ left i := fun i => (left_ne_right i).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [hX, frontStrand, backStrand, Equiv.apply_symm_apply]
    cases (w.get j).2 <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> ring
  · rw [(e _).2, (e _).2]
    simp only [frontStrand, backStrand, Equiv.apply_symm_apply, strandY]
    cases hb : (w.get j).2 <;> simp at hb <;> simp [hlr, -one_div] <;> linarith
  · set i := (w.get j).1 with hi
    have hl : ((left i : ℕ) : ℝ) = (i : ℕ) := rfl
    have hr : ((right i : ℕ) : ℝ) = (i : ℕ) + 1 := by simp [right]
    have hF : strandX w (frontStrand w j) (j + 1 / 2) = (i : ℕ) + 3 / 2 := by
      simp only [hX, frontStrand, Equiv.apply_symm_apply, ← hi]
      cases (w.get j).2 <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hl, hr] <;> ring
    rw [show ((i : ℕ) : ℕ) = (Finset.univ.filter fun a : Fin n => (a : ℕ) < i).card by
      rw [Fin.card_filter_val_lt, min_eq_right]; omega]
    refine Finset.card_equiv (posAbove w j) fun a => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF, hX]
    generalize posAbove w j a = q
    rcases eq_or_ne q (left i) with rfl | h1
    · simp [Equiv.swap_apply_left, hr, left]; linarith
    rcases eq_or_ne q (right i) with rfl | h2
    · simp [Equiv.swap_apply_right, hl, right]; linarith
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    constructor
    · intro h
      have hlt : ((q : ℕ) : ℝ) < ((i : ℕ) + 1 : ℕ) := by push_cast; linarith
      have := Nat.cast_lt.1 hlt
      have : (q : ℕ) ≠ i := fun e => h1 (Fin.ext e)
      omega
    · intro h
      have : ((q : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      linarith

/-- In the middle of a layer the front strand moves to the left exactly when the exponent of the
letter is positive. -/
lemma hasDerivAt_strandX_middle (j : Fin w.length) :
    HasDerivAt (strandX w (frontStrand w j)) (if (w.get j).2 then -2 else 2) (j + 1 / 2) ∧
      HasDerivAt (strandX w (backStrand w j)) (if (w.get j).2 then 2 else -2) (j + 1 / 2) := by
  have key : ∀ p, HasDerivAt (strandX w p)
      (((Equiv.swap (left (w.get j).1) (right (w.get j).1) (posAbove w j p) : ℝ) -
        (posAbove w j p : ℝ)) * 2) (j + 1 / 2) := by
    intro p
    set q := posAbove w j p with hq
    set q' : Fin n := Equiv.swap (left (w.get j).1) (right (w.get j).1) q with hq'
    have hS : HasDerivAt (fun u : ℝ => smoothTransition (u - (j : ℕ))) 2 ((j : ℕ) + 1 / 2) :=
      (smoothTransition_hasDerivAt_half.comp_of_eq _
        ((hasDerivAt_id _).sub_const ((j : ℕ) : ℝ)) (by simp)).congr_deriv (mul_one _)
    have hd : HasDerivAt (fun u : ℝ => strandX [w.get j] q (u - (j : ℕ)))
        (((q : ℝ) - q') * -2) ((j : ℕ) + 1 / 2) := by
      simp only [strandX_singleton, ← hq']
      exact ((hS.const_sub 1).const_mul _).const_add _
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioo_mem_nhds (show ((j : ℕ) : ℝ) < j + 1 / 2 by linarith)
      (show ((j : ℕ) : ℝ) + 1 / 2 < j + 1 by linarith)] with u hu
    rw [← (strand_in_layer w j p (v := u - (j : ℕ)) (by linarith [hu.1]) (by linarith [hu.2])).1,
      add_sub_cancel]
  constructor
  · refine (key _).congr_deriv ?_
    simp only [frontStrand, Equiv.apply_symm_apply]
    cases (w.get j).2 <;> simp [left, right, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · refine (key _).congr_deriv ?_
    simp only [backStrand, Equiv.apply_symm_apply]
    cases (w.get j).2 <;> simp [left, right, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The closed link of a word projects to the closure diagram of the word, the branches of each
crossing on the components through the tops of its two strands. -/
theorem exists_isProjectionVia_closedLink : w.closedLink.IsGeneric ∧
    ∃ place, w.closureDiagram.IsProjectionVia w.closedLink place ∧
      ∀ (j : Fin w.length) (b : Bool),
        (place (j, b)).1 = w.componentAt (if b then frontStrand w j else backStrand w j) := by
  set L : ℝ := (w.length : ℝ) + 1 with hL
  have hL0 : 0 < L := w.succ_length_pos
  let α : Fin w.length → ℝ := fun j => (((j : ℕ) : ℝ) + 1 / 2) / L
  have hα : ∀ j, α j * L = (j : ℕ) + 1 / 2 := fun j => div_mul_cancel₀ _ hL0.ne'
  have hmem : ∀ j, α j ∈ Ioo (0 : ℝ) 1 := fun j => by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hL0]
    have : ((j : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast j.isLt
    linarith
  have hpt : ∀ p, ∀ φ ∈ Ico (0 : ℝ) 1,
      w.closedSystem.point p φ = (strandX w p (φ * L), -strandY w p (φ * L)) := fun p φ hφ => by
    simp [closedSystem, StrandSystem.Track.close, StrandSystem.repeatPoint, track,
      Int.floor_eq_zero_iff.2 hφ, Int.fract_eq_self.2 hφ, hL]
  have hpα : ∀ p j, w.closedSystem.point p (α j) =
      (strandX w p ((j : ℕ) + 1 / 2), -strandY w p ((j : ℕ) + 1 / 2)) := fun p j => by
    rw [hpt p _ ⟨(hmem j).1.le, (hmem j).2⟩, hα]
  have hder : ∀ p (j : Fin w.length) x, HasDerivAt (strandX w p) x ((j : ℕ) + 1 / 2) →
      deriv (fun s => (w.closedSystem.point p s).1) (α j) = x * L := by
    intro p j x hx
    refine HasDerivAt.deriv (((hx.comp_of_eq (α j) ((hasDerivAt_id _).mul_const L)
      (by simp [hα])).congr_of_eventuallyEq ?_).congr_deriv (by simp))
    filter_upwards [Ioo_mem_nhds (hmem j).1 (hmem j).2] with s hs
    simp [hpt p s ⟨hs.1.le, hs.2⟩]
  refine And.imp_right (fun ⟨place, hs, hp⟩ =>
    ⟨place, hs, fun j b => (hp j b).componentOf_eq.symm⟩)
    (w.closedSystem.exists_isProjectionVia_closureDiagram w α (frontStrand w) (backStrand w)
      (fun a b hab => ?_) (fun j => ⟨(hmem j).1.le, (hmem j).2⟩) (fun j => ?_) (fun j => ?_)
      (fun φ hφ a b hab h => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => ?_))
  · exact div_lt_div_of_pos_right (by simpa using hab) hL0
  · simp only [frontStrand, backStrand, (posAbove w j).symm.injective.ne_iff]
    cases (w.get j).2 <;> simp [left_ne_right, (left_ne_right _).symm]
  · simp only [hpα, (strand_middle w j).1]
  · rw [hpt a φ hφ, hpt b φ hφ] at h
    obtain ⟨j, hj, hab'⟩ := strandX_eq_imp w hab h
    exact ⟨j, (eq_div_iff hL0.ne').2 hj, hab'⟩
  · simpa only [hpα, neg_lt_neg_iff] using (strand_middle w j).2.1
  · simpa only [hpα] using (strand_middle w j).2.2
  · obtain ⟨h₁, h₂⟩ := hasDerivAt_strandX_middle w j
    rw [hder _ _ _ h₁, hder _ _ _ h₂]
    cases (w.get j).2 <;> simp <;> linarith
  · obtain ⟨h₁, h₂⟩ := hasDerivAt_strandX_middle w j
    rw [hder _ _ _ h₁, hder _ _ _ h₂]
    cases (w.get j).2 <;> simp [hL0]; linarith

/-- The closed link of a word projects to the closure diagram of the word. -/
theorem isProjectionOf_closedLink : w.closureDiagram.IsProjectionOf w.closedLink :=
  let ⟨hgen, place, hs, _⟩ := w.exists_isProjectionVia_closedLink
  ⟨hgen, place, hs⟩

/-- The closed link of a word is a closure of the braid of the word. -/
theorem isClosure_closedLink : IsClosure (ofWord w) w.closedLink :=
  ⟨w, rfl, _, Link.isIsotopic_refl _, w.isProjectionOf_closedLink⟩

end Canon.BraidWord

namespace Canon.BraidGroup

/-- Every braid has a closure. -/
theorem exists_link_isClosure {n : ℕ} (β : BraidGroup n) : ∃ L : Link, IsClosure β L := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  exact ⟨_, w.isClosure_closedLink⟩

end Canon.BraidGroup
