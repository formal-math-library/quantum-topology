import Canon.Lemmas.Subfactor.TowerExchange
import Canon.Lemmas.Subfactor.TowerBoxExchange
import Canon.Lemmas.Subfactor.TowerRotationPeriod

/-!
# Isotopy invariance of the evaluation of tangles in a Jones tower

The element of a list of slices in a Jones tower (`Subfactor.Tower.eval`) does not change under
the isotopy moves of lists of slices: zigzags, height exchanges and full turns of boxes. A full
turn of a box with `k` strings is `k` rotations by two strings, nested.

## Main results

* `Subfactor.Tower.eval_exchange`, `Subfactor.Tower.eval_rotation`: invariance under a height
  exchange and under a full turn.
* `Subfactor.Tower.eval_eq_of_step`: invariance of `eval` under an isotopy move.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-! ### Rows of a valid list -/

/-- The number of end points below a valid list of slices is determined by the number above. -/
theorem _root_.PlanarAlgebraB.Valid.end_unique {L : ℕ → Type u} {s : Bool} {a b b' : ℕ}
    {w : List (Slice L)} (h : Valid s a w b) (h' : Valid s a w b') : b = b' := by
  induction w generalizing a with
  | nil => exact (show a = b from h).symm.trans (show a = b' from h')
  | cons g w ih => exact ih h.2 h'.2

/-- The number of end points above a valid list of slices is determined by the number below. -/
theorem _root_.PlanarAlgebraB.Valid.start_unique {L : ℕ → Type u} {s : Bool} {a a' b : ℕ}
    {w : List (Slice L)} (h : Valid s a w b) (h' : Valid s a' w b) : a = a' := by
  induction w generalizing a a' with
  | nil => exact (show a = b from h).trans (show a' = b from h').symm
  | cons g w ih =>
    have h1 := h.1.pos_add_top_le
    have h2 := h'.1.pos_add_top_le
    have h3 := ih h.2 h'.2
    omega

/-! ### Height exchanges -/

/-- Height exchange of two slices at a distance. -/
theorem eval_exchange (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c c' : ℕ} {l l' : List (Slice (Label T))}
    (hl : Exchange l l') (hv : Valid false c l c') (hN : Even (N + c)) (hN' : c + 4 ≤ N) :
    eval T e tr δ N c l = eval T e tr δ N c l' := by
  obtain ⟨g, t, d, rfl, rfl⟩ := hl
  rcases g with ⟨p, s | ⟨k, x⟩⟩
  · rcases t with t | ⟨k, x⟩
    · cases s
      · exact eval_exchange_of_inl h hδ hτ (p := p) (d := d) false t hv hN hN'
      · exact eval_exchange_of_inl h hδ hτ (p := p) (d := d) true t hv hN hN'
    · cases s
      · exact eval_exchange_box_right h (p := p) (d := d) false x hv hN'
      · exact eval_exchange_box_right h (p := p) (d := d) true x hv hN'
  · exact eval_exchange_box_left h (p := p) (d := d) x t hv hN'

/-! ### Full turns -/

/-- The caps of a box with `n + 2` strings led around it: the first two, then the others. -/
theorem map_cap_range_two_add {L : ℕ → Type u} (j n : ℕ) :
    (List.range (2 + n)).map (fun t => (Slice.cap (j + t) : Slice L)) =
      [Slice.cap j, Slice.cap (j + 1)] ++
        (List.range n).map (fun t => (Slice.cap (j + 2 + t) : Slice L)) := by
  rw [List.range_add, List.map_append, List.map_map]
  have hf : (fun t => (Slice.cap (j + t) : Slice L)) ∘ (fun x => 2 + x) =
      fun t => Slice.cap (j + 2 + t) := by
    funext t
    simp [Nat.add_assoc]
  rw [hf]
  rfl

/-- The cups of a box with `n + 2` strings led around it: the last two are the lowest. -/
theorem map_cup_reverse_range_two_add {L : ℕ → Type u} (j n : ℕ) :
    (List.range (2 + n)).reverse.map (fun t => (Slice.cup (j + t) : Slice L)) =
      (List.range n).reverse.map (fun t => (Slice.cup (j + 2 + t) : Slice L)) ++
        [Slice.cup (j + 1), Slice.cup j] := by
  rw [List.range_add, List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
  have hf : (fun t => (Slice.cup (j + t) : Slice L)) ∘ (fun x => 2 + x) =
      fun t => Slice.cup (j + 2 + t) := by
    funext t
    simp [Nat.add_assoc]
  rw [hf]
  rfl

/-- A box with `2 * (m + 1)` strings led around it is a box with `2 * m` strings led around it,
between two caps and two cups. -/
theorem turn_succ {L : ℕ → Type u} (j k m : ℕ) (x : L k) :
    (List.range (m + 1 + (m + 1))).map (fun t => (Slice.cap (j + t) : Slice L)) ++
        Slice.box (j + (m + 1 + (m + 1))) x ::
          (List.range (m + 1 + (m + 1))).reverse.map (fun t => Slice.cup (j + k + t)) =
      [Slice.cap j, Slice.cap (j + 1)] ++
        ((List.range (m + m)).map (fun t => (Slice.cap (j + 2 + t) : Slice L)) ++
          Slice.box (j + 2 + (m + m)) x ::
            (List.range (m + m)).reverse.map (fun t => Slice.cup (j + 2 + k + t))) ++
        [Slice.cup (j + k + 1), Slice.cup (j + k)] := by
  have e1 : m + 1 + (m + 1) = 2 + (m + m) := by omega
  have e2 : j + (2 + (m + m)) = j + 2 + (m + m) := by omega
  have hf : (fun t => (Slice.cup (j + 2 + k + t) : Slice L)) =
      fun t => Slice.cup (j + k + 2 + t) := by
    funext t
    rw [Nat.add_right_comm j 2 k]
  rw [e1, map_cap_range_two_add, map_cup_reverse_range_two_add, e2, hf]
  simp

/-- A box with `2 * m` strings led around it is a valid list of slices. -/
theorem valid_turn {L : ℕ → Type u} {j k c : ℕ} (m : ℕ) (x : L k) (hj : Even j)
    (hjk : j + k ≤ c) :
    Valid false c ((List.range (m + m)).map (fun t => (Slice.cap (j + t) : Slice L)) ++
      Slice.box (j + (m + m)) x ::
        (List.range (m + m)).reverse.map (fun t => Slice.cup (j + k + t))) c := by
  induction m generalizing j c with
  | zero =>
    refine ⟨⟨hjk, (shade_false_eq_false_iff _).2 hj⟩, ?_⟩
    show c - k + k = c
    omega
  | succ m ih =>
    rw [turn_succ]
    have h1 : Valid (L := L) false c [Slice.cap j, Slice.cap (j + 1)] (c + 4) := by
      refine ⟨show j ≤ c by omega, show j + 1 ≤ c - 0 + 2 by omega, ?_⟩
      show c - 0 + 2 - 0 + 2 = c + 4
      omega
    have h2 : Valid (L := L) false (c + 4) [Slice.cup (j + k + 1), Slice.cup (j + k)] c := by
      refine ⟨show j + k + 1 + 2 ≤ c + 4 by omega,
        show j + k + 2 ≤ c + 4 - 2 + 0 by omega, ?_⟩
      show c + 4 - 2 + 0 - 2 + 0 = c
      omega
    exact (h1.append (ih (j := j + 2) (c := c + 4) (by simpa [Nat.even_add] using hj)
      (by omega))).append h2

/-- The iterates of the rotation preserve the relative commutant `(T 0)' ∩ T k`. -/
theorem iterate_rot_mem (h : IsAlgebraicJonesTower T e tr) {k : ℕ} (m : ℕ) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T k)) :
    (rot T e tr k)^[m] x ∈ relativeCommutant (T 0) (T k) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact rot_mem h ih

/-- The element of a box with `2 * m` strings led around it: the label is rotated `m` times. -/
theorem eval_turn (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c j k : ℕ} (m : ℕ) (x : Label T k) (hj : Even j)
    (hjk : j + k ≤ c) (hN : Even (N + c)) (hN' : c + 2 * (4 * m + 1) ≤ N) :
    eval T e tr δ N c ((List.range (m + m)).map (fun t => Slice.cap (j + t)) ++
        Slice.box (j + (m + m)) x ::
          (List.range (m + m)).reverse.map (fun t => Slice.cup (j + k + t))) =
      shiftBy T e tr j ((rot T e tr k)^[m] (x : B)) * padTo e c N := by
  induction m generalizing j c with
  | zero => exact eval_box h x hjk
  | succ m ih =>
    rw [turn_succ]
    have hj2 : Even (j + 2) := by simpa [Nat.even_add] using hj
    have hN4 : Even (N + (c + 4)) := by
      have : N + (c + 4) = N + c + 2 * 2 := by omega
      rw [this]
      exact hN.add (even_two_mul 2)
    have hinner := ih (j := j + 2) (c := c + 4) hj2 (by omega) hN4 (by omega)
    let y : Label T k := ⟨(rot T e tr k)^[m] (x : B), iterate_rot_mem h m x.2⟩
    have hbox : eval T e tr δ N (c + 4) [Slice.box (j + 2) y] =
        shiftBy T e tr (j + 2) ((rot T e tr k)^[m] (x : B)) * padTo e (c + 4) N :=
      eval_box h y (by omega)
    have h1 : Valid (L := Label T) false c [Slice.cap j, Slice.cap (j + 1)] (c + 4) := by
      refine ⟨show j ≤ c by omega, show j + 1 ≤ c - 0 + 2 by omega, ?_⟩
      show c - 0 + 2 - 0 + 2 = c + 4
      omega
    have h2 : Valid (L := Label T) false (c + 4)
        [Slice.cup (j + k + 1), Slice.cup (j + k)] c := by
      refine ⟨show j + k + 1 + 2 ≤ c + 4 by omega,
        show j + k + 2 ≤ c + 4 - 2 + 0 by omega, ?_⟩
      show c + 4 - 2 + 0 - 2 + 0 = c
      omega
    have h3 : Valid (L := Label T) false (c + 4) [Slice.box (j + 2) y] (c + 4) := by
      refine ⟨⟨show j + 2 + k ≤ c + 4 by omega, (shade_false_eq_false_iff _).2 hj2⟩, ?_⟩
      show c + 4 - k + k = c + 4
      omega
    rw [eval_congr_context h h1 (valid_turn m x hj2 (by omega)) h3 h2 hN
      (by simp; omega) (by simp; omega) (hinner.trans hbox.symm), Function.iterate_succ_apply']
    exact eval_twoClick h hδ hτ y hj hjk hN (by omega)

/-- A full turn of a box. -/
theorem eval_rotation (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c c' : ℕ} {l l' : List (Slice (Label T))}
    (hl : Rotation (fun _ => True) l l') (hv : Valid false c l c') (hv' : Valid false c l' c')
    (hN : Even (N + c)) (hN' : c + 2 * l'.length ≤ N) :
    eval T e tr δ N c l = eval T e tr δ N c l' := by
  obtain ⟨i, k, x, -, rfl, hl'⟩ := hl
  have hik : i + k ≤ c := hv.1.1
  have hi : Even i := (shade_false_eq_false_iff i).1 hv.1.2
  have hbox : ∀ z : Label T k, eval T e tr δ N c [Slice.box i z] =
      shiftBy T e tr i (z : B) * padTo e c N := fun z => eval_box h z hik
  have hturn : ∀ z : Label T k, eval T e tr δ N c
      ((List.range (k + k)).map (fun t => Slice.cap (i + t)) ++ Slice.box (i + (k + k)) z ::
        (List.range (k + k)).reverse.map (fun t => Slice.cup (i + k + t))) =
      eval T e tr δ N c [Slice.box i z] := by
    intro z
    have hlen : c + 2 * (4 * k + 1) ≤ N := by
      rcases hl' with rfl | rfl <;> simp at hN' <;> omega
    rw [hbox, eval_turn h hδ hτ k z hi hik hN hlen, rot_iterate h z.2]
  rcases hl' with rfl | rfl
  · exact (hturn x).symm
  · have hδ' : IsUnit ((δ : ℂ) ^ (c / 2)) :=
      IsUnit.mk0 _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hδ.ne'))
    have hw : Valid (L := Label T) false c
        ((List.range (k + k)).map (fun t => Slice.cap (i + t)) ++
          Slice.box (i + (k + k)) (star x) ::
            (List.range (k + k)).reverse.map (fun t => Slice.cup (i + k + t))) c :=
      valid_turn k (star x) hi hik
    have hb : Valid (L := Label T) false c [Slice.box i (star x)] c := by
      refine ⟨⟨hik, hv.1.2⟩, ?_⟩
      show c - k + k = c
      omega
    have hs1 := eval_starWord (δ := δ) h hw hN (by simp at hN' ⊢; omega)
    have hs2 := eval_starWord (δ := δ) h hb hN (by simp at hN' ⊢; omega)
    rw [hturn (star x), ← hs2] at hs1
    have hs3 := hδ'.smul_left_cancel.1 hs1
    rw [starWord_append, starWord_cons, starWord_map_cap, starWord_map_cup,
      List.reverse_reverse] at hs3
    simpa [starWord, Slice.star, Slice.box] using hs3.symm

/-! ### Isotopy moves -/

/-- The element of a list of slices is invariant under the isotopy moves. -/
theorem eval_eq_of_step (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N a b : ℕ} {w w' : List (Slice (Label T))}
    (hw : Valid false a w b) (hw' : Valid false a w' b) (hs : Step (fun _ => True) w w')
    (hN : Even (N + a)) (hN1 : a + 2 * w.length ≤ N) (hN2 : a + 2 * w'.length ≤ N) :
    eval T e tr δ N a w = eval T e tr δ N a w' := by
  obtain ⟨u, v, l, l', rfl, rfl, hs⟩ := hs
  obtain ⟨c', huv, hv⟩ := hw.of_append
  obtain ⟨c, hu, hl⟩ := huv.of_append
  obtain ⟨d', huv', hv'⟩ := hw'.of_append
  obtain ⟨d, hu', hl'⟩ := huv'.of_append
  obtain rfl : c = d := hu.end_unique hu'
  obtain rfl : c' = d' := hv.start_unique hv'
  have hc : c ≤ a + 2 * u.length := valid_le_add_length hu
  have hNc : Even (N + c) := by
    have h1 : Even (a + c) := valid_even_add hu
    have h2 : Even (N + a + (a + c)) := hN.add h1
    have h3 : N + a + (a + c) = N + c + 2 * a := by omega
    rw [h3] at h2
    exact (Nat.even_add.1 h2).2 (even_two_mul a)
  simp only [List.length_append] at hN1 hN2
  refine eval_congr_context h hu hl hl' hv hN (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega) ?_
  rcases hs with ⟨hsn, rfl⟩ | hex | hrot
  · obtain rfl : c = c' := hl'
    have hlen : l.length = 2 := by
      obtain ⟨i, rfl | rfl⟩ := hsn <;> rfl
    exact eval_snake h hδ hτ hsn hl hNc (by omega)
  · have hlen : l.length = 2 := by
      obtain ⟨g, t, d, rfl, rfl⟩ := hex
      rfl
    exact eval_exchange h hδ hτ hex hl hNc (by omega)
  · exact eval_rotation h hδ hτ hrot hl hl' hNc (by omega)

end Tower

end Subfactor
