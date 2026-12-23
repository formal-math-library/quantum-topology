import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Pad

/-!
# The interchange of the two-vertex model

A word in the left factor and one in the right factor exchange: the lines of the right one are
flipped by the flux of the lines of the left one, with the sign of that flip times the sign of
exchanging the parities.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.interchangeEquiv`: the bijection of bases.
* `ShortProofs.HigherFusion.TwoVertex.interchange`: the interchange isomorphism.
-/

universe u

open CategoryTheory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

/-- Flipping a list of choices `c` times. -/
def flipBy (c : ZMod 2) (w : List Atom) (a : List ℕ) : List ℕ := if c = 0 then a else flip w a

theorem flipBy_mem {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2) (h : a ∈ basis w z) :
    flipBy c w a ∈ basis w (shift c z) := by
  rcases eq_zero_or_one c with rfl | rfl
  · simpa [flipBy] using h
  · simpa [flipBy] using flip_mem h

theorem endState_flipBy {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2)
    (h : a ∈ basis w z) :
    endState w (shift c z) (flipBy c w a) = shift c (endState w z a) := by
  rcases eq_zero_or_one c with rfl | rfl
  · simp [flipBy]
  · simpa [flipBy] using endState_flip h

theorem flipBy_flip {w : List Atom} (c : ZMod 2) (a : List ℕ) :
    flipBy c w (flip w a) = flip w (flipBy c w a) := by
  unfold flipBy; split_ifs <;> rfl

theorem flipBy_flipBy {w : List Atom} {z : State} {a : List ℕ} (c d : ZMod 2)
    (h : a ∈ basis w z) : flipBy c w (flipBy d w a) = flipBy (c + d) w a := by
  rcases eq_zero_or_one c with rfl | rfl <;> rcases eq_zero_or_one d with rfl | rfl <;>
    simp [flipBy, flip_flip h, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem total_flipBy (q : Core → ℕ → ZMod 2)
    (hq : ∀ c : Core, ∀ b ∈ c.lines, q c (c.flip b) = q c b) {w : List Atom} {z : State}
    {a : List ℕ} (c : ZMod 2) (h : a ∈ basis w z) : total q w (flipBy c w a) = total q w a := by
  rcases eq_zero_or_one c with rfl | rfl
  · simp [flipBy]
  · simpa [flipBy] using total_flip q hq h

theorem flux_flipBy {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2) (h : a ∈ basis w z) :
    flux w (flipBy c w a) = flux w a :=
  total_flipBy _ (fun c => c.flux_flip) c h

theorem parity_flipBy {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2) (h : a ∈ basis w z) :
    parity w (flipBy c w a) = parity w a :=
  total_flipBy _ (fun c => c.parity_flip) c h

theorem sign_flipBy {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2) (h : a ∈ basis w z) :
    sign w (flipBy c w a) = sign w a :=
  total_flipBy _ (fun c => c.sign_flip) c h

theorem flipBy_append {v w : List Atom} {a : List ℕ} (a' : List ℕ) (c : ZMod 2)
    (h : a.length = v.length) :
    flipBy c (v ++ w) (a ++ a') = flipBy c v a ++ flipBy c w a' := by
  unfold flipBy; split_ifs <;> simp [flip_append _ _ h]

theorem length_flipBy {w : List Atom} {z : State} {a : List ℕ} (c : ZMod 2)
    (h : a ∈ basis w z) : (flipBy c w a).length = w.length :=
  length_of_mem (flipBy_mem c h)

theorem flipBy_pad (e : Atom → Atom) (he : ∀ d, (e d).core = d.core) (c : ZMod 2)
    (w : List Atom) (a : List ℕ) : flipBy c (w.map e) a = flipBy c w a := by
  simp [flipBy, flip_pad e he]

variable {k : Type u} [Field k] {h i j l : Fin 2}

section

variable {a a' : Obj k i j} {b b' : Obj k j l} (V : Arrow a a') (W : Arrow b b')

omit [Field k] in
/-- Facts on the first factor acting first on a glued state. -/
theorem first_facts {z : State} (hz : z ∈ states (tensorObj a b).bits) {c : List ℕ}
    (hc : c ∈ basis (rightArrow b V).word z) :
    c ∈ basis V.word (z.take a.bits) ∧
    (endState (rightArrow b V).word z c).drop (a'.bits - j.val) =
        shift (flux V.word c) (z.drop (a.bits - j.val)) ∧
      (endState (rightArrow b V).word z c).take (a'.bits - j.val) =
        (endState V.word (z.take a.bits) c).take (a'.bits - j.val) := by
  have hlen : z.length = a.bits + (b.bits - j.val) := by
    rw [mem_states.1 hz, bits_tensorObj_right]
  simp only [rightArrow] at hc ⊢
  rw [basis_padRight _ V.typed hlen] at hc
  have hza : z.take a.bits ∈ states a.bits := mem_states.2 (by simp [hlen])
  have hl := length_endState V.typed (mem_states.1 hza) hc
  refine ⟨hc, ?_, ?_⟩
  · rw [endState_padRight _ V.typed hlen hc, List.drop_append_of_le_length (by omega),
      (V.respects _ hza c hc).2, ← shift_append]
    congr 1
    rw [← drop_eq_append z (by omega) (by omega)]
  · rw [endState_padRight _ V.typed hlen hc, List.take_append_of_le_length (by omega)]

omit [Field k] in
/-- Facts on the second factor acting first on a glued state. -/
theorem second_facts {z : State} (hz : z ∈ states (tensorObj a b).bits) {d : List ℕ}
    (hd : d ∈ basis (leftArrow a W).word z) :
    d ∈ basis W.word (z.drop (a.bits - j.val)) ∧
      (endState (leftArrow a W).word z d).take a.bits = z.take a.bits ∧
      (endState (leftArrow a W).word z d).drop a.bits =
        (endState W.word (z.drop (a.bits - j.val)) d).drop j.val := by
  have hlen : z.length = (a.bits - j.val) + b.bits := by
    rw [mem_states.1 hz, bits_tensorObj_left]
  simp only [leftArrow] at hd ⊢
  rw [basis_padLeft _ (by omega)] at hd
  have hzb : z.drop (a.bits - j.val) ∈ states b.bits := mem_states.2 (by simp [hlen])
  have h₁ := (W.respects _ hzb d hd).1
  rw [endState_padLeft _ (by omega) (length_of_mem hd)]
  have hlz : (z.take (a.bits - j.val)).length = a.bits - j.val := by simp [hlen]
  have hja : a.bits - (a.bits - j.val) = j.val := by have := a.right_le; omega
  refine ⟨hd, ?_, ?_⟩
  · rw [List.take_append, hlz, List.take_take, Nat.min_eq_right (by omega), hja, h₁]
    conv_rhs => rw [← List.take_append_drop (a.bits - j.val) (z.take a.bits)]
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, hja]
  · rw [List.drop_append, hlz, List.drop_eq_nil_of_le (by rw [hlz]; omega), List.nil_append, hja]

omit [Field k] in
/-- Flipping the lines of the second factor carries one order to the other. -/
theorem exchange_facts {z : State} (hz : z ∈ states (tensorObj a b).bits) {c d : List ℕ}
    (hc : c ∈ basis (rightArrow b V).word z)
    (hd : d ∈ basis W.word (shift (flux V.word c) (z.drop (a.bits - j.val)))) :
    flipBy (flux V.word c) W.word d ∈ basis (leftArrow a W).word z ∧
      c ∈ basis (rightArrow b' V).word
        (endState (leftArrow a W).word z (flipBy (flux V.word c) W.word d)) ∧
      endState (rightArrow b' V).word
          (endState (leftArrow a W).word z (flipBy (flux V.word c) W.word d)) c =
        endState (leftArrow a' W).word (endState (rightArrow b V).word z c) d := by
  obtain ⟨hc', hdrop, htake⟩ := first_facts V (a := a) (b := b) hz hc
  set f := flux V.word c with hf
  have hd' : flipBy f W.word d ∈ basis W.word (z.drop (a.bits - j.val)) := by
    simpa [CharTwo.add_self_eq_zero] using flipBy_mem f hd
  have hdm : flipBy f W.word d ∈ basis (leftArrow a W).word z := by
    rw [leftArrow, basis_padLeft _ (by rw [mem_states.1 hz, bits_tensorObj_left]; omega)]
    exact hd'
  obtain ⟨-, hu₁, hu₂⟩ := second_facts W (a := a) (b := b) hz hdm
  have hus := endState_mem_states (leftArrow a W) hz hdm
  have hcu : c ∈ basis (rightArrow b' V).word
      (endState (leftArrow a W).word z (flipBy f W.word d)) := by
    rw [rightArrow, basis_padRight _ V.typed (by rw [mem_states.1 hus, bits_tensorObj_right]),
      hu₁]
    exact hc'
  refine ⟨hdm, hcu, ?_⟩
  generalize hU : endState (leftArrow a W).word z (flipBy f W.word d) = U at hu₁ hu₂ hus hcu
  have hfU : c ∈ basis V.word (U.take a.bits) := by rw [hu₁]; exact hc'
  rw [rightArrow, endState_padRight _ V.typed (by rw [mem_states.1 hus, bits_tensorObj_right]) hfU,
    hu₁, hu₂, ← hf]
  have hes := endState_mem_states (rightArrow b V) hz hc
  simp only [leftArrow]
  rw [endState_padLeft _ (by rw [mem_states.1 hes, bits_tensorObj_left]; omega) (length_of_mem hd),
    hdrop, htake]
  have hza : z.take a.bits ∈ states a.bits := mem_states.2 (by
    rw [List.length_take, mem_states.1 hz, bits_tensorObj_right]; omega)
  have hv := (V.respects _ hza c hc').2
  have hzb : z.drop (a.bits - j.val) ∈ states b.bits := mem_states.2 (by
    rw [List.length_drop, mem_states.1 hz, bits_tensorObj_left]; omega)
  have hw := (W.respects _ hzb _ hd').1
  have he : endState W.word (z.drop (a.bits - j.val)) (flipBy f W.word d) =
      shift f (endState W.word (shift f (z.drop (a.bits - j.val))) d) := by
    rw [← endState_flipBy f hd, shift_shift, CharTwo.add_self_eq_zero, shift_zero]
  rw [he] at hw ⊢
  generalize hP : endState W.word (shift f (z.drop (a.bits - j.val))) d = P at hw ⊢
  generalize hA : endState V.word (z.take a.bits) c = A at hv ⊢
  rw [← shift_drop, shift_shift, CharTwo.add_self_eq_zero, shift_zero]
  conv_lhs => rw [← List.take_append_drop (a'.bits - j.val) A]
  rw [List.append_assoc]
  congr 1
  rw [hv, ← hf]
  conv_rhs => rw [← List.take_append_drop j.val P]
  congr 1
  have : (z.take a.bits).drop (a.bits - j.val) = (z.drop (a.bits - j.val)).take j.val := by
    rw [List.drop_take, show a.bits - (a.bits - j.val) = j.val by
      have := a.right_le; omega]
  rw [this, ← hw, ← shift_take, shift_shift, CharTwo.add_self_eq_zero, shift_zero]

/-- The lines of the two orders of exchanging words of the two factors correspond. -/
def interchangeEquiv :
    BasisEquiv (compArrow (rightArrow b V) (leftArrow a' W))
      (compArrow (leftArrow a W) (rightArrow b' V)) where
  toFun _ p := flipBy (flux V.word (p.take V.word.length)) W.word (p.drop V.word.length) ++
    p.take V.word.length
  invFun _ q := q.drop W.word.length ++
    flipBy (flux V.word (q.drop W.word.length)) W.word (q.take W.word.length)
  twist _ p := flux V.word (p.take V.word.length) * sign W.word (p.drop V.word.length) +
    parity V.word (p.take V.word.length) * parity W.word (p.drop V.word.length)
  compatible s hs p hp := by
    obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
    have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
    rw [List.take_left' hl', List.drop_left' hl']
    obtain ⟨hc', hdrop, -⟩ := first_facts V (a := a) (b := b) hs hc
    have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
      rw [leftArrow, basis_padLeft] at hd
      · rwa [hdrop] at hd
      · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
    obtain ⟨h₁, h₂, h₃⟩ := exchange_facts V W hs hc hd'
    have hl₂ := length_of_mem h₁
    refine ⟨hs, hp, (append_mem_basis hl₂).2 ⟨h₁, h₂⟩, ?_, ?_, ?_⟩
    · simp only [compArrow]
      rw [endState_append _ _ _ hl, endState_append _ _ _ hl₂, h₃]
    · simp only [compArrow, flux]
      rw [total_append _ _ _ hl, total_append _ _ _ hl₂]
      simp only [leftArrow, rightArrow, total_map_padLeft, total_map_padRight]
      rw [total_flipBy _ (fun c => c.flux_flip) _ hd', add_comm]
    · simp only [compArrow, parity]
      rw [total_append _ _ _ hl, total_append _ _ _ hl₂]
      simp only [leftArrow, rightArrow, total_map_padLeft, total_map_padRight]
      rw [total_flipBy _ (fun c => c.parity_flip) _ hd', add_comm]
  invFun_mem s hs q hq := by
    obtain ⟨d, c, rfl, hl, hd, hc⟩ := exists_split hq
    have hl' : d.length = W.word.length := hl.trans (by simp [leftArrow])
    rw [List.take_left' hl', List.drop_left' hl']
    obtain ⟨hd', hu₁, -⟩ := second_facts W (a := a) (b := b) hs hd
    have hlen : s.length = a.bits + (b.bits - j.val) := by
      rw [mem_states.1 hs, bits_tensorObj_right]
    have hus := endState_mem_states (leftArrow a W) hs hd
    have hc' : c ∈ basis (rightArrow b V).word s := by
      rw [rightArrow, basis_padRight _ V.typed hlen]
      rw [rightArrow, basis_padRight _ V.typed
        (by rw [mem_states.1 hus, bits_tensorObj_right]), hu₁] at hc
      exact hc
    obtain ⟨-, hdrop, -⟩ := first_facts V (a := a) (b := b) hs hc'
    refine (append_mem_basis ((length_of_mem hc'))).2 ⟨hc', ?_⟩
    rw [leftArrow, basis_padLeft _ (by
      rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc'), bits_tensorObj_left]; omega),
      hdrop]
    exact flipBy_mem _ hd'
  left_inv s hs p hp := by
    obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
    have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
    obtain ⟨-, hdrop, -⟩ := first_facts V (a := a) (b := b) hs hc
    have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
      rw [leftArrow, basis_padLeft] at hd
      · rwa [hdrop] at hd
      · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
    rw [List.take_left' hl', List.drop_left' hl', List.take_left' (length_flipBy _ hd'),
      List.drop_left' (length_flipBy _ hd'), flipBy_flipBy _ _ hd', CharTwo.add_self_eq_zero]
    simp [flipBy]
  right_inv s hs q hq := by
    obtain ⟨d, c, rfl, hl, hd, hc⟩ := exists_split hq
    have hl' : d.length = W.word.length := hl.trans (by simp [leftArrow])
    obtain ⟨hd', -, -⟩ := second_facts W (a := a) (b := b) hs hd
    have hlc : c.length = V.word.length := (length_of_mem hc).trans (by simp [rightArrow])
    rw [List.take_left' hl', List.drop_left' hl', List.take_left' hlc, List.drop_left' hlc,
      flipBy_flipBy _ _ hd', CharTwo.add_self_eq_zero]
    simp [flipBy]
  map_flip s hs p hp := by
    obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
    have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
    obtain ⟨hc', hdrop, -⟩ := first_facts V (a := a) (b := b) hs hc
    have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
      rw [leftArrow, basis_padLeft] at hd
      · rwa [hdrop] at hd
      · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
    simp only [compArrow]
    rw [flip_append _ _ hl]
    simp only [rightArrow, leftArrow, flip_map_padLeft, flip_map_padRight]
    rw [List.take_left' (length_of_mem (flip_mem hc')),
      List.drop_left' (length_of_mem (flip_mem hc')),
      List.take_left' hl', List.drop_left' hl', flux_flip hc', flipBy_flip,
      flip_append _ _ ((length_flipBy _ hd').trans (by simp)), flip_map_padLeft,
      flip_map_padRight]
  twist_flip s hs p hp := by
    obtain ⟨c, d, rfl, hl, hc, hd⟩ := exists_split hp
    have hl' : c.length = V.word.length := hl.trans (by simp [rightArrow])
    obtain ⟨hc', hdrop, -⟩ := first_facts V (a := a) (b := b) hs hc
    have hd' : d ∈ basis W.word (shift (flux V.word c) (s.drop (a.bits - j.val))) := by
      rw [leftArrow, basis_padLeft] at hd
      · rwa [hdrop] at hd
      · rw [mem_states.1 (endState_mem_states (rightArrow b V) hs hc), bits_tensorObj_left]; omega
    simp only [compArrow]
    rw [flip_append _ _ hl]
    simp only [rightArrow, leftArrow, flip_map_padLeft, flip_map_padRight]
    rw [List.take_left' (length_of_mem (flip_mem hc')),
      List.drop_left' (length_of_mem (flip_mem hc')),
      List.take_left' hl', List.drop_left' hl', flux_flip hc', parity_flip hc', sign_flip hd',
      parity_flip hd']
    simp only [sign]
    rw [total_append _ _ _ (hl'.trans (by simp)),
      total_append _ _ _ ((length_flipBy _ hd').trans (by simp)),
      total_map_padRight, total_map_padRight, total_map_padLeft, total_map_padLeft,
      total_flipBy _ (fun c => c.sign_flip) _ hd', add_comm (total Core.sign W.word d),
      CharTwo.add_self_eq_zero, zero_add]

/-- The interchange isomorphism. -/
def interchange :
    compArrow (rightArrow b V) (leftArrow a' W) ≅ compArrow (leftArrow a W) (rightArrow b' V) :=
  (interchangeEquiv V W).iso

/-- The entries of the interchange on lines of the first order. -/
theorem toFun_interchange {s : State} (hs : s ∈ states (tensorObj a b).bits) {c d : List ℕ}
    (q : List ℕ) (hp : c ++ d ∈ basis (compArrow (rightArrow b V) (leftArrow a' W)).word s)
    (hl : c.length = V.word.length) :
    Mat.toFun (interchange V W).hom s (c ++ d) q =
      if flipBy (flux V.word c) W.word d ++ c = q then
        unitSign k (flux V.word c * sign W.word d + parity V.word c * parity W.word d) else 0 := by
  refine ((interchangeEquiv V W).toFun_hom s _ q hs hp).trans ?_
  simp [interchangeEquiv, List.take_left' hl, List.drop_left' hl]

end

end ShortProofs.HigherFusion.TwoVertex
