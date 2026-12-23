import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Cancellation
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers

/-!
# Three blocks of layers in three intervals of height

Three lists of layers drawn in three intervals of height, one below the other with straight
strands between them, give disjoint graphs over the height. When the intervals are next to one
another and in proportion to the lengths these are the strands of the concatenated list. Turning
the box by a half turn about a vertical axis exchanges each generator with its mirror image.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.BraidWord.Layer

open BraidGroup (left right)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- The depth, in units of layers, of the height `z` in a list of `len` layers drawn between the
heights `hi` and `lo`. -/
def depth (len : ℕ) (hi lo z : ℝ) : ℝ := len * ((hi - z) / (hi - lo))

/-- Six heights in descending order, the ends of three intervals, which have positive length where
the lists of layers are not empty. -/
structure IsLayout (a b c : List (Layer n)) (I : Fin 6 → ℝ) : Prop where
  first : I 1 ≤ I 0
  above : I 2 ≤ I 1
  second : I 3 ≤ I 2
  below : I 4 ≤ I 3
  third : I 5 ≤ I 4
  pos₁ : a ≠ [] → I 1 < I 0
  pos₂ : b ≠ [] → I 3 < I 2
  pos₃ : c ≠ [] → I 5 < I 4

/-- The strands of three lists of layers in three intervals of height. -/
def blockStrands (a b c : List (Layer n)) (I : Fin 6 → ℝ) (p : Fin n) (z : ℝ) : V :=
  !₂[x a p (depth a.length (I 0) (I 1) z) +
      (x b (bottom a p) (depth b.length (I 2) (I 3) z) - ((bottom a p : ℝ) + 1)) +
      (x c (bottom b (bottom a p)) (depth c.length (I 4) (I 5) z) -
        ((bottom b (bottom a p) : ℝ) + 1)),
    y a p (depth a.length (I 0) (I 1) z) + y b (bottom a p) (depth b.length (I 2) (I 3) z) +
      y c (bottom b (bottom a p)) (depth c.length (I 4) (I 5) z), z]

/-- The point of a list of layers at a depth, at a height. -/
def layerPoint (a : List (Layer n)) (p : Fin n) (u z : ℝ) : V := !₂[x a p u, y a p u, z]

lemma blockStrands_two (a b c : List (Layer n)) (I : Fin 6 → ℝ) (p : Fin n) (z : ℝ) :
    blockStrands a b c I p z 2 = z := by simp [blockStrands]

lemma depth_nonpos {len : ℕ} {hi lo z : ℝ} (h : lo ≤ hi) (hz : hi ≤ z) :
    depth len hi lo z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma le_depth {len : ℕ} {hi lo z : ℝ} (h : len ≠ 0 → lo < hi) (hz : z ≤ lo) :
    (len : ℝ) ≤ depth len hi lo z := by
  rcases eq_or_ne len 0 with rfl | hl
  · simp [depth]
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((one_le_div (by linarith [h hl])).2 (by linarith))

variable {a b c : List (Layer n)} {I : Fin 6 → ℝ} (h : IsLayout a b c I)

include h

/-- Down to the second interval only the first list moves the strands. -/
lemma blockStrands_first (p : Fin n) {z : ℝ} (hz : I 2 ≤ z) :
    blockStrands a b c I p z = layerPoint a p (depth a.length (I 0) (I 1) z) z := by
  have h₂ : depth b.length (I 2) (I 3) z ≤ 0 := depth_nonpos h.second hz
  have h₃ : depth c.length (I 4) (I 5) z ≤ 0 :=
    depth_nonpos h.third (by linarith [h.second, h.below])
  simp [blockStrands, layerPoint, x_above _ _ h₂, y_above _ _ h₂, x_above _ _ h₃, y_above _ _ h₃]

/-- Between the first and the third interval only the second list moves the strands. -/
lemma blockStrands_second (p : Fin n) {z : ℝ} (hz : z ≤ I 1) (hz' : I 4 ≤ z) :
    blockStrands a b c I p z =
      layerPoint b (bottom a p) (depth b.length (I 2) (I 3) z) z := by
  have h₁ : (a.length : ℝ) ≤ depth a.length (I 0) (I 1) z :=
    le_depth (fun hl => h.pos₁ fun e => hl (by simp [e])) hz
  have h₃ : depth c.length (I 4) (I 5) z ≤ 0 := depth_nonpos h.third hz'
  simp [blockStrands, layerPoint, x_below _ _ h₁, y_below _ _ h₁, x_above _ _ h₃, y_above _ _ h₃]

/-- From the second interval down only the third list moves the strands. -/
lemma blockStrands_third (p : Fin n) {z : ℝ} (hz : z ≤ I 3) :
    blockStrands a b c I p z =
      layerPoint c (bottom b (bottom a p)) (depth c.length (I 4) (I 5) z) z := by
  have h₁ : (a.length : ℝ) ≤ depth a.length (I 0) (I 1) z :=
    le_depth (fun hl => h.pos₁ fun e => hl (by simp [e])) (by linarith [h.above, h.second])
  have h₂ : (b.length : ℝ) ≤ depth b.length (I 2) (I 3) z :=
    le_depth (fun hl => h.pos₂ fun e => hl (by simp [e])) hz
  simp [blockStrands, layerPoint, x_below _ _ h₁, y_below _ _ h₁, x_below _ _ h₂, y_below _ _ h₂]
  ring

/-- Above the first interval the strands are straight. -/
lemma blockStrands_top (p : Fin n) {z : ℝ} (hz : I 0 ≤ z) :
    blockStrands a b c I p z = !₂[(p : ℝ) + 1, 0, z] := by
  have h₁ : depth a.length (I 0) (I 1) z ≤ 0 := depth_nonpos h.first hz
  rw [blockStrands_first h p (by linarith [h.first, h.above])]
  simp [layerPoint, x_above _ _ h₁, y_above _ _ h₁]

/-- Below the last interval the strands are straight. -/
lemma blockStrands_bottom (p : Fin n) {z : ℝ} (hz : z ≤ I 5) :
    blockStrands a b c I p z = !₂[(bottom (a ++ b ++ c) p : ℝ) + 1, 0, z] := by
  have h₁ : (c.length : ℝ) ≤ depth c.length (I 4) (I 5) z :=
    le_depth (fun hl => h.pos₃ fun e => hl (by simp [e])) hz
  rw [blockStrands_third h p (by linarith [h.below, h.third])]
  simp [layerPoint, x_below _ _ h₁, y_below _ _ h₁, bottom_append]

/-- The strands never meet. -/
lemma blockStrands_injective (ha : IsSigned a) (hb : IsSigned b) (hc : IsSigned c) {p q : Fin n}
    {z : ℝ} (he : blockStrands a b c I p z = blockStrands a b c I q z) : p = q := by
  have key : ∀ (l : List (Layer n)), IsSigned l → ∀ (p q : Fin n) (u : ℝ),
      layerPoint l p u z = layerPoint l q u z → p = q := fun l hl p q u he =>
    injective_of_coeff_ne_zero l (fun r hr e => by simpa [e] using hl r hr)
      (by simpa [layerPoint] using congrArg (fun v : V => v 0) he)
      (by simpa [layerPoint] using congrArg (fun v : V => v 1) he)
  rcases le_or_gt (I 2) z with hz | hz
  · rw [blockStrands_first h p hz, blockStrands_first h q hz] at he
    exact key a ha p q _ he
  rcases le_or_gt (I 4) z with hz' | hz'
  · rw [blockStrands_second h p (by linarith [h.above]) hz',
      blockStrands_second h q (by linarith [h.above]) hz'] at he
    exact (bottom a).injective (key b hb _ _ _ he)
  · rw [blockStrands_third h p (by linarith [h.below]),
      blockStrands_third h q (by linarith [h.below])] at he
    exact (bottom a).injective ((bottom b).injective (key c hc _ _ _ he))

/-- The strands lie between the first and the last position, within `1 / 2` of the plane. -/
lemma blockStrands_bounds (ha : IsSigned a) (hb : IsSigned b) (hc : IsSigned c) (p : Fin n)
    (z : ℝ) : blockStrands a b c I p z 0 ∈ Icc (1 : ℝ) n ∧
      |blockStrands a b c I p z 1| ≤ 1 / 2 := by
  have key : ∀ (l : List (Layer n)), IsSigned l → ∀ (p : Fin n) (u : ℝ),
      layerPoint l p u z 0 ∈ Icc (1 : ℝ) n ∧ |layerPoint l p u z 1| ≤ 1 / 2 := fun l hl p u => by
    simpa [layerPoint] using bounds l (fun r hr => (hl r hr).le) p u
  rcases le_or_gt (I 2) z with hz | hz
  · rw [blockStrands_first h p hz]
    exact key a ha _ _
  rcases le_or_gt (I 4) z with hz' | hz'
  · rw [blockStrands_second h p (by linarith [h.above]) hz']
    exact key b hb _ _
  · rw [blockStrands_third h p (by linarith [h.below])]
    exact key c hc _ _

omit h

/-- A smooth family of layouts gives a smooth family of strands. -/
lemma contDiff_blockStrands {J : ℝ → Fin 6 → ℝ} (hJ : ∀ i, ContDiff ℝ ∞ fun s => J s i)
    (hl : ∀ s, IsLayout a b c (J s)) (p : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => blockStrands a b c (J q.1) p q.2 := by
  have hd : ∀ (l : List (Layer n)) (i j : Fin 6), (l ≠ [] → ∀ s, J s j < J s i) →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => depth l.length (J q.1 i) (J q.1 j) q.2 := by
    intro l i j hpos
    rcases eq_or_ne l [] with rfl | hne
    · simpa [depth] using contDiff_const
    · have hi := (hJ i).comp (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
      have hj := (hJ j).comp (contDiff_fst : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1)
      exact contDiff_const.mul ((hi.sub contDiff_snd).div (hi.sub hj)
        fun q => (sub_pos.2 (hpos hne q.1)).ne')
  have h₁ := hd a 0 1 fun hne s => (hl s).pos₁ hne
  have h₂ := hd b 2 3 fun hne s => (hl s).pos₂ hne
  have h₃ := hd c 4 5 fun hne s => (hl s).pos₃ hne
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [blockStrands]
  · exact (((contDiff_x a p).comp h₁).add (((contDiff_x b _).comp h₂).sub contDiff_const)).add
      (((contDiff_x c _).comp h₃).sub contDiff_const)
  · exact (((contDiff_y a p).comp h₁).add ((contDiff_y b _).comp h₂)).add
      ((contDiff_y c _).comp h₃)
  · exact contDiff_snd

/-- Three intervals next to one another, in proportion to the lengths of the lists. -/
def contiguous (a b c : List (Layer n)) (hi lo : ℝ) : Fin 6 → ℝ :=
  let w := (hi - lo) / (a.length + b.length + c.length)
  ![hi, hi - a.length * w, hi - a.length * w, hi - (a.length + b.length) * w,
    hi - (a.length + b.length) * w, hi - (a.length + b.length + c.length) * w]

lemma isLayout_contiguous (a b c : List (Layer n)) {hi lo : ℝ} (h : lo < hi) :
    IsLayout a b c (contiguous a b c hi lo) := by
  have ha : (0 : ℝ) ≤ a.length := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b.length := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c.length := Nat.cast_nonneg _
  set S : ℝ := (a.length : ℝ) + b.length + c.length
  have hw : 0 ≤ (hi - lo) / S := div_nonneg (by linarith) (by positivity)
  have hw' : 0 < S → 0 < (hi - lo) / S := fun hS => div_pos (by linarith) hS
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_⟩ <;>
    simp [contiguous]
  all_goals first
    | nlinarith
    | (have hl := List.length_pos_iff.2 hne
       rw [← Nat.cast_pos (α := ℝ)] at hl
       nlinarith [hw' (by simp only [S]; linarith)])

/-- In contiguous intervals the blocks are one list. -/
lemma blockStrands_contiguous (a b c : List (Layer n)) {hi lo : ℝ} (h : lo < hi) (p : Fin n)
    (z : ℝ) : blockStrands a b c (contiguous a b c hi lo) p z =
      layerPoint (a ++ b ++ c) p (depth (a ++ b ++ c).length hi lo z) z := by
  set S : ℝ := (a.length : ℝ) + b.length + c.length with hS
  set D : ℝ := depth (a ++ b ++ c).length hi lo z with hD
  have hd : hi - lo ≠ 0 := by linarith
  have hDS : D = S * ((hi - z) / (hi - lo)) := by
    simp [hD, hS, depth, add_assoc]
  have hw : ∀ (l : List (Layer n)) (k : ℝ), (l ≠ [] → 0 < S) →
      depth l.length (hi - k * ((hi - lo) / S)) (hi - (k + l.length) * ((hi - lo) / S)) z =
        if l = [] then 0 else D - k := by
    intro l k hpos
    by_cases hl : l = []
    · simp [hl, depth]
    · have hl' : (l.length : ℝ) ≠ 0 := by simp [hl]
      have hS' := (hpos hl).ne'
      rw [if_neg hl, depth, hDS,
        show hi - k * ((hi - lo) / S) - (hi - (k + l.length) * ((hi - lo) / S)) =
          l.length * ((hi - lo) / S) by ring]
      field_simp
      ring
  have hpos : ∀ l : List (Layer n), (l = a ∨ l = b ∨ l = c) → l ≠ [] → 0 < S := by
    intro l hl hne
    have h1 : (1 : ℝ) ≤ l.length := by exact_mod_cast List.length_pos_iff.2 hne
    have := (Nat.cast_nonneg a.length : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg b.length : (0 : ℝ) ≤ _)
    have := (Nat.cast_nonneg c.length : (0 : ℝ) ≤ _)
    rcases hl with rfl | rfl | rfl <;> simp only [hS] <;> linarith
  have e₁ := hw a 0 (hpos a (by simp))
  have e₂ := hw b a.length (hpos b (by simp))
  have e₃ := hw c (a.length + b.length) (hpos c (by simp))
  simp only [zero_mul, sub_zero, zero_add] at e₁
  rw [← hS] at e₃
  have f : ∀ (l : List (Layer n)) (q : Fin n) (k : ℝ),
      x l q (if l = [] then 0 else D - k) = x l q (D - k) ∧
        y l q (if l = [] then 0 else D - k) = y l q (D - k) := fun l q k => by
    by_cases hl : l = []
    · subst hl; simp [x, y]
    · simp [hl]
  simp only [blockStrands, contiguous, Matrix.cons_val, hS.symm, e₁, e₂, e₃, layerPoint,
    x_append, y_append, bottom_append, Equiv.Perm.mul_apply, List.length_append]
  have f₀ := f a p 0
  rw [sub_zero] at f₀
  ext j
  fin_cases j <;> simp [f₀.1, f₀.2, (f b (bottom a p) a.length).1,
    (f b (bottom a p) a.length).2, (f c (bottom b (bottom a p)) (a.length + b.length)).1,
    (f c (bottom b (bottom a p)) (a.length + b.length)).2]

/-! ### Layers on the first positions -/

/-- The layers exchange only the first `k` positions. -/
def IsBelow (k : ℕ) (u : List (Layer n)) : Prop :=
  ∀ l ∈ u, ∀ q : Fin (n - 1) × ℝ, l = some q → (q.1 : ℕ) + 1 < k

lemma IsBelow.append {k : ℕ} {u v : List (Layer n)} (hu : IsBelow k u) (hv : IsBelow k v) :
    IsBelow k (u ++ v) := fun l hl => (List.mem_append.1 hl).elim (hu l) (hv l)

lemma perm_below {k : ℕ} {l : Layer n} (hl : ∀ q, l = some q → (q.1 : ℕ) + 1 < k) (p : Fin n) :
    (k ≤ (p : ℕ) → l.perm p = p ∧ l.push p = 0) ∧ ((p : ℕ) < k → (l.perm p : ℕ) < k) := by
  rcases l with _ | ⟨i, c⟩
  · simp [perm, push]
  have hi : (i : ℕ) + 1 < k := hl _ rfl
  have h₁ : (left i : ℕ) = i := rfl
  have h₂ : (right i : ℕ) = i + 1 := rfl
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have e₁ : p ≠ left i := fun e => by rw [e, h₁] at hp; omega
    have e₂ : p ≠ right i := fun e => by rw [e, h₂] at hp; omega
    exact ⟨Equiv.swap_apply_of_ne_of_ne e₁ e₂, by simp [push, e₁, e₂]⟩
  · simp only [perm, Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The last positions stay straight, and the first ones stay to their left. -/
lemma coord_below {k : ℕ} : ∀ {u : List (Layer n)}, IsBelow k u → ∀ p : Fin n,
    (k ≤ (p : ℕ) → bottom u p = p ∧ ∀ t, x u p t = (p : ℝ) + 1 ∧ y u p t = 0) ∧
      ((p : ℕ) < k → (bottom u p : ℕ) < k ∧ ∀ t, x u p t ≤ k)
  | [], _, p => ⟨fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun hp => ⟨hp, fun _ => by
      show (p : ℝ) + 1 ≤ k
      exact_mod_cast hp⟩⟩
  | l :: u, hu, p => by
    have ih := coord_below (u := u) (fun r hr => hu r (List.mem_cons_of_mem _ hr)) (l.perm p)
    obtain ⟨hs, hb⟩ := perm_below (hu l List.mem_cons_self) p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨e₁, e₂⟩ := hs hp
      obtain ⟨h₁, h₂⟩ := ih.1 (by rw [e₁]; exact hp)
      rw [e₁] at h₁ h₂
      exact ⟨by simp [bottom, e₁, h₁], fun t => by simp [x, y, e₁, e₂, (h₂ _).1, (h₂ _).2]⟩
    · obtain ⟨h₁, h₂⟩ := ih.2 (hb hp)
      refine ⟨by simpa [bottom] using h₁, fun t => ?_⟩
      simp only [x]
      by_cases ht : 1 ≤ t
      · simpa [Real.smoothTransition.one_of_one_le ht] using h₂ (t - 1)
      · rw [x_above _ _ (by linarith)]
        have e₁ : (p : ℝ) + 1 ≤ k := by exact_mod_cast hp
        have e₂ : (l.perm p : ℝ) + 1 ≤ k := by exact_mod_cast hb hp
        nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]

/-! ### The mirror image -/

/-- A layer turned by a half turn about a vertical axis. -/
def mirror : Layer n → Layer n
  | none => none
  | some (i, c) => some (i.rev, c)

lemma perm_mirror (l : Layer n) (p : Fin n) :
    (mirror l).perm p.rev = (l.perm p).rev := by
  rcases l with _ | ⟨i, c⟩
  · rfl
  have hl : left i.rev = (right i).rev := Fin.ext (by
    simp [left, right, Fin.val_rev]; omega)
  have hr : right i.rev = (left i).rev := Fin.ext (by
    simp [left, right, Fin.val_rev]; omega)
  simp only [mirror, perm, hl, hr, Equiv.swap_comm (right i).rev]
  exact (Fin.rev_injective.swap_apply _ _ _)

lemma push_mirror (l : Layer n) (p : Fin n) : push (mirror l) p.rev = -push l p := by
  rcases l with _ | ⟨i, c⟩
  · simp [mirror, push]
  have hl : left i.rev = (right i).rev := Fin.ext (by
    simp [left, right, Fin.val_rev]; omega)
  have hr : right i.rev = (left i).rev := Fin.ext (by
    simp [left, right, Fin.val_rev]; omega)
  have hne : left i ≠ right i := fun e => by
    simpa [left, right] using congrArg Fin.val e
  simp only [mirror, push, hl, hr, Fin.rev_inj]
  by_cases h₁ : p = left i
  · simp [h₁, hne]
  by_cases h₂ : p = right i
  · simp [h₂, hne.symm]
  simp [h₁, h₂]

lemma coeff_mirror (l : Layer n) : coeff (mirror l) = coeff l := by
  rcases l with _ | ⟨i, c⟩ <;> rfl

lemma isSigned_mirror {u : List (Layer n)} (hu : IsSigned u) : IsSigned (u.map mirror) :=
  fun l hl => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    rw [coeff_mirror]
    exact hu r hr

lemma coord_mirror : ∀ (u : List (Layer n)) (p : Fin n),
    bottom (u.map mirror) p.rev = (bottom u p).rev ∧ ∀ t,
      x (u.map mirror) p.rev t = (n : ℝ) + 1 - x u p t ∧
        y (u.map mirror) p.rev t = -y u p t
  | [], p => by
    refine ⟨rfl, fun t => ?_⟩
    simp [x, y]
    ring
  | l :: u, p => by
    obtain ⟨h₁, h₂⟩ := coord_mirror u (l.perm p)
    refine ⟨by simp [bottom, perm_mirror, h₁], fun t => ?_⟩
    simp [x, y, perm_mirror, push_mirror, (h₂ _).1, (h₂ _).2]
    constructor <;> ring

/-- The mirrored blocks give the strands turned about the vertical axis. -/
lemma blockStrands_mirror (a b c : List (Layer n)) (I : Fin 6 → ℝ) (p : Fin n) (z : ℝ) :
    blockStrands (a.map mirror) (b.map mirror) (c.map mirror) I p.rev z =
      !₂[(n : ℝ) + 1 - blockStrands a b c I p z 0, -blockStrands a b c I p z 1, z] := by
  have hc : ∀ q : Fin n, ((q.rev : Fin n) : ℝ) = (n : ℝ) - (q + 1) := fun q => by
    rw [Fin.val_rev, Nat.cast_sub q.isLt]
    push_cast
    ring
  simp only [blockStrands, (coord_mirror a p).1, (coord_mirror b (bottom a p)).1,
    List.length_map, ((coord_mirror a p).2 _).1, ((coord_mirror b (bottom a p)).2 _).1,
    ((coord_mirror c (bottom b (bottom a p))).2 _).1, ((coord_mirror a p).2 _).2,
    ((coord_mirror b (bottom a p)).2 _).2, ((coord_mirror c (bottom b (bottom a p))).2 _).2, hc]
  ext j
  fin_cases j <;> simp <;> ring

end Canon.BraidWord.Layer
