import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Gray
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Lines

/-!
# Duals in the two-vertex model

An object read backwards is its dual on both sides: the coevaluation repeats the bits backwards,
and the evaluation accepts exactly the states of that form.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.hasDuals`.
-/

universe u

open CategoryTheory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

theorem reverse_of_length_le_one : ∀ {l : State}, l.length ≤ 1 → l.reverse = l
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

variable {k : Type u} [Field k] {i j : Fin 2}

omit [Field k] in
theorem reverse_take (i : Fin 2) (l : State) : (l.take i.val).reverse = l.take i.val :=
  reverse_of_length_le_one (by rw [List.length_take]; omega)

omit [Field k] in
theorem reverse_drop (i : Fin 2) (l : State) :
    (l.drop (l.length - i.val)).reverse = l.drop (l.length - i.val) :=
  reverse_of_length_le_one (by rw [List.length_drop]; omega)

omit [Field k] in
theorem take_reverse' (i : Fin 2) (l : State) :
    l.reverse.take i.val = l.drop (l.length - i.val) := by
  rw [List.take_reverse, reverse_drop]

omit [Field k] in
theorem drop_reverse' (i : Fin 2) (l : State) :
    l.reverse.drop (l.length - i.val) = l.take i.val := by
  rw [List.drop_reverse, ← reverse_take i l]
  by_cases h : i.val ≤ l.length
  · rw [show l.length - (l.length - i.val) = i.val by omega]
  · rw [show l.length - (l.length - i.val) = l.length by omega, List.take_length,
      List.take_of_length_le (by omega)]

/-- The lines of the coevaluation: the bits followed by the bits backwards. -/
@[reducible]
def coevLines (i j : Fin 2) (n : ℕ) (hi : i.val ≤ n) (hj : j.val ≤ n) :
    Lines i.val (n + n - j.val) where
  T := {u // u ∈ states n}
  start u := u.1.take i.val
  stop u := u.1 ++ u.1.reverse.drop j.val
  flux _ := 0
  parity _ := 0
  sign _ := 0
  flip u := ⟨shift 1 u.1, mem_states.2 (by rw [length_shift]; exact mem_states.1 u.2)⟩
  length_start u := by rw [List.length_take, mem_states.1 u.2]; omega
  length_stop u := by
    rw [List.length_append, List.length_drop, List.length_reverse, mem_states.1 u.2]; omega
  flip_flip u := Subtype.ext (by simp [CharTwo.add_self_eq_zero])
  start_flip u := (shift_take 1 _ _).symm
  stop_flip u := by simp [shift, List.map_reverse, List.map_drop]
  flux_flip _ := rfl
  parity_flip _ := rfl
  sign_flip _ := rfl

/-- The lines of the evaluation: from the bits backwards followed by the bits. -/
@[reducible]
def evLines (i j : Fin 2) (n : ℕ) (hi : i.val ≤ n) (hj : j.val ≤ n) :
    Lines (n + n - i.val) j.val where
  T := {u // u ∈ states n}
  start u := u.1.reverse ++ u.1.drop i.val
  stop u := u.1.drop (n - j.val)
  flux _ := 0
  parity _ := 0
  sign _ := 0
  flip u := ⟨shift 1 u.1, mem_states.2 (by rw [length_shift]; exact mem_states.1 u.2)⟩
  length_start u := by
    rw [List.length_append, List.length_drop, List.length_reverse, mem_states.1 u.2]; omega
  length_stop u := by rw [List.length_drop, mem_states.1 u.2]; omega
  flip_flip u := Subtype.ext (by simp [CharTwo.add_self_eq_zero])
  start_flip u := by simp [shift, List.map_reverse, List.map_drop]
  stop_flip u := (shift_drop 1 _ _).symm
  flux_flip _ := rfl
  parity_flip _ := rfl
  sign_flip _ := rfl

section

variable (x : Obj k i j) (y : Obj k j i)

omit [Field k] in
theorem bits_tensor_dual (h : y.bits = x.bits) :
    (tensorObj x y).bits = x.bits + x.bits - j.val ∧
      (tensorObj y x).bits = x.bits + x.bits - i.val := by
  simp [tensorObj, h]

/-- The coevaluation. -/
noncomputable def coevArrow (h : y.bits = x.bits) : Arrow (unitObj k i) (tensorObj x y) where
  word := [(coevLines i j x.bits x.left_le x.right_le).atom]
  typed := ⟨by simp [Atom.dom, Lines.atom, Lines.core, unitObj],
    by simp [Atom.cod, Lines.atom, Lines.core, IsTyped, (bits_tensor_dual x y h).1]⟩
  respects s hs a ha := by
    obtain ⟨u, rfl, rfl⟩ := ((coevLines i j x.bits x.left_le x.right_le).mem_basis_atom
      (mem_states.1 hs)).1 ha
    rw [Lines.endState_atom _ (Lines.length_start _ u), Lines.flux_atom, (bits_tensor_dual x y h).1]
    have hl := mem_states.1 u.2
    have := x.left_le; have := x.right_le
    simp only [shift_zero, unitObj, Nat.sub_self, List.drop_zero]
    refine ⟨by rw [List.take_append_of_le_length (by omega), List.take_take, min_self], ?_⟩
    by_cases hle : i.val + j.val ≤ x.bits
    · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop,
        show j.val + (x.bits + x.bits - j.val - i.val - u.1.length) = u.1.length - i.val by omega,
        drop_reverse']
    · rw [List.drop_eq_nil_of_le (as := u.1.reverse) (by
        rw [List.length_reverse]; omega),
        List.append_nil, show x.bits + x.bits - j.val - i.val = 0 by omega, List.drop_zero,
        List.take_of_length_le (by omega)]

/-- The evaluation. -/
noncomputable def evArrow (h : y.bits = x.bits) : Arrow (tensorObj y x) (unitObj k j) where
  word := [(evLines i j x.bits x.left_le x.right_le).atom]
  typed := ⟨by simp [Atom.dom, Lines.atom, Lines.core, (bits_tensor_dual x y h).2],
    by simp [Atom.cod, Lines.atom, Lines.core, IsTyped, unitObj]⟩
  respects s hs a ha := by
    rw [(bits_tensor_dual x y h).2] at hs ⊢
    obtain ⟨u, rfl, rfl⟩ := ((evLines i j x.bits x.left_le x.right_le).mem_basis_atom
      (mem_states.1 hs)).1 ha
    rw [Lines.endState_atom _ (Lines.length_start _ u), Lines.flux_atom]
    have hl := mem_states.1 u.2
    have := x.left_le; have := x.right_le
    simp only [shift_zero, unitObj, Nat.sub_self, List.drop_zero]
    refine ⟨?_, ?_⟩
    · rw [List.take_of_length_le (by rw [List.length_drop]; omega),
        List.take_append_of_le_length (by rw [List.length_reverse]; omega), take_reverse', hl]
    · by_cases hle : i.val + j.val ≤ x.bits
      · rw [List.drop_append, List.drop_eq_nil_of_le (as := u.1.reverse) (by rw [List.length_reverse]; omega),
          List.nil_append, List.drop_drop, List.length_reverse, hl,
          show i.val + (x.bits + x.bits - i.val - j.val - x.bits) = x.bits - j.val by omega]
      · rw [List.drop_eq_nil_of_le (as := u.1) (i := i.val) (by omega), List.append_nil,
          show x.bits + x.bits - i.val - j.val = 0 by omega,
          show x.bits - j.val = 0 by omega, List.drop_zero, List.drop_zero,
          reverse_of_length_le_one (by omega)]

end

/-- A word with exactly one line at each state, which returns to it, is isomorphic to the empty
word. -/
noncomputable def isoId {x : Obj k i j} (V : Arrow x x) (σ : State → List ℕ)
    (hσ : ∀ s ∈ states x.bits, σ s ∈ basis V.word s)
    (huniq : ∀ s ∈ states x.bits, ∀ a ∈ basis V.word s, a = σ s)
    (hdata : ∀ s ∈ states x.bits, endState V.word s (σ s) = s ∧ flux V.word (σ s) = 0 ∧
      parity V.word (σ s) = 0 ∧ sign V.word (σ s) = 0) : V ≅ idArrow x :=
  BasisEquiv.iso
    { toFun := fun _ _ => []
      invFun := fun s _ => σ s
      twist := fun _ _ => 0
      compatible := fun s hs a ha => by
        obtain rfl := huniq s hs a ha
        obtain ⟨h₁, h₂, h₃, -⟩ := hdata s hs
        exact ⟨hs, ha, mem_basis_nil.2 rfl, h₁, h₂, h₃⟩
      invFun_mem := fun s hs _ _ => hσ s hs
      left_inv := fun s hs a ha => (huniq s hs a ha).symm
      right_inv := fun _ _ _ hb => (mem_basis_nil.1 hb).symm
      map_flip := fun _ _ _ _ => rfl
      twist_flip := fun s hs a ha => by
        obtain rfl := huniq s hs a ha
        simp [(hdata s hs).2.2.2, idArrow, sign, total] }

theorem word_chain {a b c d e f : (gray k).hom i j} (h₁ : a = b) (p : b ⟶ c) (h₂ : c = d)
    (q : d ⟶ e) (h₃ : e = f) :
    (eqToHom h₁ ≫ p ≫ eqToHom h₂ ≫ q ≫ eqToHom h₃ : Arrow (k := k) a f).word =
      Arrow.word (k := k) p ++ Arrow.word (k := k) q := by
  subst h₁; subst h₂; subst h₃
  change [] ++ (Arrow.word (k := k) p ++ ([] ++ (Arrow.word (k := k) q ++ []))) = _
  simp

omit [Field k] in
/-- A padded atom followed by another, at a state. -/
theorem mem_basis_pair {d e : Atom} {s : State} {a : List ℕ} :
    a ∈ basis [d, e] s ↔
      ∃ b c, a = [b, c] ∧ b ∈ d.choices s ∧ c ∈ e.choices (d.step s b) := by
  simp only [mem_basis_cons, mem_basis_nil]
  exact ⟨fun ⟨b, _, e, hb, c, _, e', hc, e''⟩ => ⟨b, c, by rw [e, e', e''], hb, hc⟩,
    fun ⟨b, c, e, hb, hc⟩ => ⟨b, [c], e, hb, c, [], rfl, hc, rfl⟩⟩

namespace Lines

variable {n m : ℕ} (L : Lines n m)

theorem mem_choices_padLeft {p : ℕ} {z : State} {b : ℕ} (hz : z.length = p + n) :
    b ∈ (padLeft p L.atom).choices z ↔ ∃ t, L.start t = z.drop p ∧ b = L.code t := by
  have h := L.mem_basis_atom (z := z.drop p) (a := [b]) (by rw [List.length_drop]; omega)
  simpa [choices_padLeft, cons_mem_basis, basis] using h

theorem step_padLeft_atom {p : ℕ} {z : State} (hz : z.length = p + n) (t : L.T) :
    (padLeft p L.atom).step z (L.code t) = z.take p ++ L.stop t := by
  rw [step_padLeft]
  congr 1
  exact L.endState_atom (by rw [List.length_drop]; omega) t

theorem dom_atom : L.atom.dom = n := by simp [Atom.dom, atom, core]

theorem mem_choices_padRight {q : ℕ} {z : State} {b : ℕ} (hz : z.length = n + q) :
    b ∈ (padRight q L.atom).choices z ↔ ∃ t, L.start t = z.take n ∧ b = L.code t := by
  have h := L.mem_basis_atom (z := z.take n) (a := [b]) (by rw [List.length_take]; omega)
  simpa [choices_padRight, dom_atom, cons_mem_basis, basis] using h

theorem step_padRight_atom {q : ℕ} {z : State} (hz : z.length = n + q) (t : L.T) :
    (padRight q L.atom).step z (L.code t) = L.stop t ++ shift (L.flux t) (z.drop n) := by
  rw [step_padRight _ _ _ (by rw [L.dom_atom]; omega), L.dom_atom]
  congr 1
  · exact L.endState_atom (by rw [List.length_take]; omega) t
  · congr 1
    exact (L.flux_atom t).symm.trans (by simp [TwoVertex.flux, total]) |>.symm

end Lines

omit [Field k] in
theorem two_lines {n m n' m' : ℕ} {L : Lines n m} {L' : Lines n' m'}
    {d d' : Atom} (hd : d.core = L.core) (hd' : d'.core = L'.core) (t : L.T) (t' : L'.T)
    (h0 : ∀ t, L.flux t = 0 ∧ L.parity t = 0 ∧ L.sign t = 0)
    (h0' : ∀ t, L'.flux t = 0 ∧ L'.parity t = 0 ∧ L'.sign t = 0) :
    flux [d, d'] [L.code t, L'.code t'] = 0 ∧ parity [d, d'] [L.code t, L'.code t'] = 0 ∧
      sign [d, d'] [L.code t, L'.code t'] = 0 := by
  simp [flux, parity, sign, total, hd, hd', Lines.core, L.code_injective.extend_apply,
    L'.code_injective.extend_apply, h0 t, h0' t']

section

variable (x : Obj k i j) (y : Obj k j i) (hxy : y.bits = x.bits)

/-- The first zigzag. -/
theorem nonempty_zigzag_left (V : Arrow x x)
    (hV : V.word = [padRight (x.bits - i.val) (coevLines i j x.bits x.left_le x.right_le).atom,
      padLeft (x.bits - j.val) (evLines i j x.bits x.left_le x.right_le).atom]) :
    Nonempty (V ≅ idArrow x) := by
  set C := coevLines i j x.bits x.left_le x.right_le
  set E := evLines i j x.bits x.left_le x.right_le
  have := x.left_le; have := x.right_le
  have hlen : ∀ u : State, u.length = x.bits → ∀ s : State, s.length = x.bits →
      (u ++ u.reverse.drop j.val ++ shift 0 (s.drop i.val)).length =
        (x.bits - j.val) + (x.bits + x.bits - i.val) := fun u hu s hs => by
    simp only [List.length_append, List.length_drop, List.length_reverse, length_shift]; omega
  have hwin : ∀ u : State, u.length = x.bits → ∀ s : State,
      (u ++ u.reverse.drop j.val ++ shift 0 (s.drop i.val)).drop (x.bits - j.val) =
        u.reverse ++ s.drop i.val := fun u hu s => by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), ← hu, ← take_reverse',
      ← List.append_assoc, List.take_append_drop, shift_zero]
  have hσ : ∀ s (hs : s ∈ states x.bits),
      [C.code ⟨s, hs⟩, E.code ⟨s, hs⟩] ∈ basis V.word s ∧
        endState V.word s [C.code ⟨s, hs⟩, E.code ⟨s, hs⟩] = s := fun s hs => by
    have hl := mem_states.1 hs
    have h₁ : C.code ⟨s, hs⟩ ∈ (padRight (x.bits - i.val) C.atom).choices s :=
      (C.mem_choices_padRight (by omega)).2 ⟨⟨s, hs⟩, rfl, rfl⟩
    have h₂ := C.step_padRight_atom (q := x.bits - i.val) (z := s) (by omega) ⟨s, hs⟩
    simp only [C] at h₂
    refine ⟨?_, ?_⟩
    · rw [hV, mem_basis_pair]
      refine ⟨_, _, rfl, h₁, (E.mem_choices_padLeft (by rw [h₂]; exact hlen s hl s hl)).2
        ⟨⟨s, hs⟩, ?_, rfl⟩⟩
      rw [h₂, hwin s hl]
    · rw [hV]
      change (padLeft _ E.atom).step _ _ = s
      rw [E.step_padLeft_atom (by rw [h₂]; exact hlen s hl s hl), h₂]
      simp only [E]
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_append_drop]
  refine ⟨isoId V (fun s => if hs : s ∈ states x.bits then [C.code ⟨s, hs⟩, E.code ⟨s, hs⟩] else [])
    (fun s hs => by simp only [dif_pos hs]; exact (hσ s hs).1) (fun s hs a ha => ?_)
    fun s hs => ?_⟩
  · simp only [dif_pos hs]
    have hl := mem_states.1 hs
    rw [hV, mem_basis_pair] at ha
    obtain ⟨b, c, rfl, hb, hc⟩ := ha
    obtain ⟨⟨u, hu⟩, hu₁, rfl⟩ := (C.mem_choices_padRight (by omega)).1 hb
    have h₂ := C.step_padRight_atom (q := x.bits - i.val) (z := s) (by omega) ⟨u, hu⟩
    simp only [C] at h₂ hu₁
    have hul := mem_states.1 hu
    obtain ⟨⟨v, hv⟩, hv₁, rfl⟩ :=
      (E.mem_choices_padLeft (by rw [h₂]; exact hlen u hul s hl)).1 hc
    rw [h₂, hwin u hul] at hv₁
    simp only [E] at hv₁
    obtain ⟨e₁, e₂⟩ := List.append_inj hv₁
      (by rw [List.length_reverse, List.length_reverse, mem_states.1 hv, hul])
    obtain rfl := List.reverse_inj.1 e₁
    obtain rfl : v = s := by
      rw [← List.take_append_drop i.val v, hu₁, e₂, List.take_append_drop]
    rfl
  · simp only [dif_pos hs]
    refine ⟨(hσ s hs).2, ?_⟩
    rw [hV]
    exact two_lines rfl rfl _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩

include hxy

/-- The second zigzag. -/
theorem nonempty_zigzag_right (V : Arrow y y)
    (hV : V.word = [padLeft (y.bits - i.val) (coevLines i j x.bits x.left_le x.right_le).atom,
      padRight (y.bits - j.val) (evLines i j x.bits x.left_le x.right_le).atom]) :
    Nonempty (V ≅ idArrow y) := by
  set C := coevLines i j x.bits x.left_le x.right_le
  set E := evLines i j x.bits x.left_le x.right_le
  have := x.left_le; have := x.right_le
  have hlen : ∀ u : State, u.length = x.bits → ∀ s : State, s.length = x.bits →
      (s.take (x.bits - i.val) ++ (u ++ u.reverse.drop j.val)).length =
        (x.bits + x.bits - i.val) + (x.bits - j.val) := fun u hu s hs => by
    simp only [List.length_append, List.length_drop, List.length_reverse, List.length_take]; omega
  have hwin : ∀ u : State, u.length = x.bits → ∀ s : State, s.length = x.bits →
      u.take i.val = s.drop (x.bits - i.val) →
      (s.take (x.bits - i.val) ++ (u ++ u.reverse.drop j.val)).take (x.bits + x.bits - i.val) =
        s ++ u.drop i.val ∧
      (s.take (x.bits - i.val) ++ (u ++ u.reverse.drop j.val)).drop (x.bits + x.bits - i.val) =
        u.reverse.drop j.val := fun u hu s hs e => by
    have hl : (s.take (x.bits - i.val) ++ u).length = x.bits + x.bits - i.val := by
      simp only [List.length_append, List.length_take]; omega
    rw [← List.append_assoc, List.take_left' hl, List.drop_left' hl]
    refine ⟨?_, rfl⟩
    conv_lhs => rw [← List.take_append_drop i.val u, e, ← List.append_assoc,
      List.take_append_drop]
  have hrev : ∀ s : State, s.length = x.bits →
      s.reverse.take i.val = s.drop (x.bits - i.val) := fun s hs => by rw [take_reverse', hs]
  have hσ : ∀ s (hs : s ∈ states y.bits), ∀ hr : s.reverse ∈ states x.bits,
      [C.code ⟨s.reverse, hr⟩, E.code ⟨s.reverse, hr⟩] ∈ basis V.word s ∧
        endState V.word s [C.code ⟨s.reverse, hr⟩, E.code ⟨s.reverse, hr⟩] = s := fun s hs hr => by
    have hl := (mem_states.1 hs).trans hxy
    have h₁ : C.code ⟨s.reverse, hr⟩ ∈ (padLeft (y.bits - i.val) C.atom).choices s :=
      (C.mem_choices_padLeft (by omega)).2
        ⟨⟨s.reverse, hr⟩, by simp only [C]; rw [hrev s hl, hxy], rfl⟩
    have h₂ := C.step_padLeft_atom (p := y.bits - i.val) (z := s) (by omega) ⟨s.reverse, hr⟩
    simp only [C, hxy] at h₂
    obtain ⟨w₁, w₂⟩ := hwin s.reverse (mem_states.1 hr) s hl (hrev s hl)
    have h₃ := hlen s.reverse (mem_states.1 hr) s hl
    refine ⟨?_, ?_⟩
    · rw [hV, mem_basis_pair]
      refine ⟨_, _, rfl, h₁, (E.mem_choices_padRight (by rw [hxy, h₂]; omega)).2
        ⟨⟨s.reverse, hr⟩, ?_, rfl⟩⟩
      rw [hxy, h₂, w₁]
      simp only [E, List.reverse_reverse]
    · rw [hV]
      change (padRight _ E.atom).step _ _ = s
      rw [hxy, E.step_padRight_atom (by rw [h₂]; omega), h₂, w₂]
      simp only [E, shift_zero, List.reverse_reverse]
      rw [show x.bits - j.val = s.reverse.length - j.val by rw [List.length_reverse, hl],
        ← take_reverse', List.reverse_reverse, List.take_append_drop]
  refine ⟨isoId V (fun s => if hr : s.reverse ∈ states x.bits then
      [C.code ⟨s.reverse, hr⟩, E.code ⟨s.reverse, hr⟩] else []) (fun s hs => ?_)
    (fun s hs a ha => ?_) fun s hs => ?_⟩
  all_goals
    have hl := (mem_states.1 hs).trans hxy
    have hr : s.reverse ∈ states x.bits := mem_states.2 (by rw [List.length_reverse, hl])
    simp only [dif_pos hr]
  · exact (hσ s hs hr).1
  · rw [hV, mem_basis_pair] at ha
    obtain ⟨b, c, rfl, hb, hc⟩ := ha
    obtain ⟨⟨u, hu⟩, hu₁, rfl⟩ := (C.mem_choices_padLeft (by omega)).1 hb
    have h₂ := C.step_padLeft_atom (p := y.bits - i.val) (z := s) (by omega) ⟨u, hu⟩
    simp only [C, hxy] at h₂ hu₁
    have hul := mem_states.1 hu
    obtain ⟨w₁, -⟩ := hwin u hul s hl hu₁
    have h₃ := hlen u hul s hl
    obtain ⟨⟨v, hv⟩, hv₁, rfl⟩ := (E.mem_choices_padRight (by rw [hxy, h₂]; omega)).1 hc
    rw [hxy, h₂, w₁] at hv₁
    simp only [E] at hv₁
    obtain ⟨e₁, e₂⟩ := List.append_inj hv₁
      (by rw [List.length_reverse, mem_states.1 hv, hl])
    obtain rfl : v = s.reverse := by rw [← e₁, List.reverse_reverse]
    obtain rfl : u = s.reverse := by
      rw [← List.take_append_drop i.val u, hu₁, ← hrev s hl, ← e₂, List.take_append_drop]
    rfl
  · refine ⟨(hσ s hs hr).2, ?_⟩
    rw [hV]
    exact two_lines rfl rfl _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => ⟨rfl, rfl, rfl⟩

theorem isDualPair : (gray k).IsDualPair x y := by
  refine ⟨evArrow x y hxy, coevArrow x y hxy, nonempty_zigzag_left x _ ?_,
    nonempty_zigzag_right x y hxy _ ?_⟩
  · exact (word_chain _ _ _ _ _).trans rfl
  · exact (word_chain _ _ _ _ _).trans rfl

end

/-- Every object has duals on both sides. -/
theorem hasDuals : (gray k).HasDuals := fun {i j} x =>
  let y : Obj k j i := ⟨x.bits, x.right_le, x.left_le⟩
  ⟨⟨y, isDualPair x y rfl⟩, y, isDualPair y x rfl⟩

end ShortProofs.HigherFusion.TwoVertex
