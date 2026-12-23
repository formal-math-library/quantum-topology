import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.TwoCat

/-!
# Tensoring with objects in the two-vertex model

Objects are glued over the bits of the middle vertex, so tensoring a word with an object pads
its atoms with passive bits.  Padded bits on the left stay, those on the right move with the
flux.  Padding is a strict linear 2-functor.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.unitObj`, `tensorObj`: units and tensor products.
* `ShortProofs.HigherFusion.TwoVertex.leftFun`, `rightFun`: tensoring with an object.
-/

universe u

open CategoryTheory HigherFusion

namespace ShortProofs.HigherFusion.TwoVertex

/-- Padding on the left by `p` bits. -/
def padLeft (p : ℕ) (d : Atom) : Atom := { d with pre := p + d.pre }

/-- Padding on the right by `q` bits. -/
def padRight (q : ℕ) (d : Atom) : Atom := { d with post := d.post + q }

theorem padLeft_zero : padLeft 0 = _root_.id := funext fun d => by simp [padLeft]

theorem padRight_zero : padRight 0 = _root_.id := funext fun _ => rfl

theorem padLeft_padLeft (p p' : ℕ) : padLeft p ∘ padLeft p' = padLeft (p + p') :=
  funext fun d => by simp [padLeft, add_assoc]

theorem padRight_padRight (q q' : ℕ) : padRight q ∘ padRight q' = padRight (q' + q) :=
  funext fun d => by simp [padRight, add_assoc]

theorem padLeft_padRight (p q : ℕ) : padLeft p ∘ padRight q = padRight q ∘ padLeft p := rfl

theorem choices_padLeft (p : ℕ) (d : Atom) (z : State) :
    (padLeft p d).choices z = d.choices (z.drop p) := by
  exact Finset.filter_congr fun b _ => by simp [padLeft, List.drop_drop]

theorem step_padLeft (p : ℕ) (d : Atom) (z : State) (b : ℕ) :
    (padLeft p d).step z b = z.take p ++ d.step (z.drop p) b := by
  simp [Atom.step, padLeft, List.take_add, List.drop_drop, add_assoc, List.append_assoc]

theorem isTyped_padLeft : ∀ {w : List Atom} {n m : ℕ} (p : ℕ), IsTyped n w m →
    IsTyped (p + n) (w.map (padLeft p)) (p + m)
  | [], _, _, p, h => congrArg (p + ·) h
  | d :: w, n, m, p, h => by
    refine ⟨?_, ?_⟩
    · have := h.1; simp only [Atom.dom, padLeft] at this ⊢; omega
    · have := isTyped_padLeft p h.2
      rwa [show (padLeft p d).cod = p + d.cod by simp only [Atom.cod, padLeft]; omega]

theorem basis_padLeft : ∀ (w : List Atom) {p : ℕ} {z : State}, p ≤ z.length →
    basis (w.map (padLeft p)) z = basis w (z.drop p)
  | [], _, _, _ => rfl
  | d :: w, p, z, h => by
    simp only [List.map_cons, basis, choices_padLeft]
    refine Finset.biUnion_congr rfl fun b _ => ?_
    rw [step_padLeft, basis_padLeft w (by simp [h]), List.drop_left' (by simp [h])]

theorem endState_padLeft : ∀ (w : List Atom) {p : ℕ} {z : State} {a : List ℕ}, p ≤ z.length →
    a.length = w.length →
    endState (w.map (padLeft p)) z a = z.take p ++ endState w (z.drop p) a
  | [], _, z, [], _, _ => by simp [endState]
  | d :: w, p, z, b :: a, h, hl => by
    simp only [List.map_cons, endState]
    rw [step_padLeft, endState_padLeft w (by simp [h]) (by simpa using hl),
      List.drop_left' (by simp [h]), List.take_left' (by simp [h])]

theorem total_pad (q : Core → ℕ → ZMod 2) (e : Atom → Atom) (he : ∀ d, (e d).core = d.core) :
    ∀ (w : List Atom) (a : List ℕ), total q (w.map e) a = total q w a
  | [], _ => rfl
  | d :: w, [] => rfl
  | d :: w, b :: a => by simp [total, he, total_pad q e he w a]

theorem flip_pad (e : Atom → Atom) (he : ∀ d, (e d).core = d.core) :
    ∀ (w : List Atom) (a : List ℕ), flip (w.map e) a = flip w a
  | [], _ => rfl
  | d :: w, [] => rfl
  | d :: w, b :: a => by simp [flip, he, flip_pad e he w a]

@[simp] theorem total_map_padLeft (q : Core → ℕ → ZMod 2) (p : ℕ) (w : List Atom) (a : List ℕ) :
    total q (w.map (padLeft p)) a = total q w a :=
  total_pad q (padLeft p) (fun _ => rfl) w a

@[simp] theorem total_map_padRight (q : Core → ℕ → ZMod 2) (p : ℕ) (w : List Atom) (a : List ℕ) :
    total q (w.map (padRight p)) a = total q w a :=
  total_pad q (padRight p) (fun _ => rfl) w a

@[simp] theorem flip_map_padLeft (p : ℕ) (w : List Atom) (a : List ℕ) :
    flip (w.map (padLeft p)) a = flip w a :=
  flip_pad (padLeft p) (fun _ => rfl) w a

@[simp] theorem flip_map_padRight (p : ℕ) (w : List Atom) (a : List ℕ) :
    flip (w.map (padRight p)) a = flip w a :=
  flip_pad (padRight p) (fun _ => rfl) w a

theorem drop_eq_append {n a : ℕ} (z : State) (h : a ≤ n) (hn : n ≤ z.length) :
    z.drop a = (z.take n).drop a ++ z.drop n := by
  conv_lhs => rw [← List.take_append_drop n z]
  rw [List.drop_append_of_le_length (by simp; omega)]

theorem choices_padRight (q : ℕ) (d : Atom) {z : State} :
    (padRight q d).choices z = d.choices (z.take d.dom) := by
  have : ((z.take d.dom).drop d.pre).take d.core.dom = (z.drop d.pre).take d.core.dom := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by simp only [Atom.dom]; omega)]
  exact Finset.filter_congr fun b _ => by simp [padRight, this]

theorem step_padRight (q : ℕ) (d : Atom) {z : State} (b : ℕ) (hz : d.dom ≤ z.length) :
    (padRight q d).step z b =
      d.step (z.take d.dom) b ++ shift (d.core.flux b) (z.drop d.dom) := by
  simp only [Atom.step, padRight]
  rw [drop_eq_append (n := d.dom) z (by simp only [Atom.dom]; omega) hz, shift_append,
    List.take_take, Nat.min_eq_left (by simp only [Atom.dom]; omega)]
  simp [List.append_assoc]

theorem isTyped_padRight : ∀ {w : List Atom} {n m : ℕ} (q : ℕ), IsTyped n w m →
    IsTyped (n + q) (w.map (padRight q)) (m + q)
  | [], _, _, q, h => congrArg (· + q) h
  | d :: w, n, m, q, h => by
    refine ⟨?_, ?_⟩
    · have := h.1; simp only [Atom.dom, padRight] at this ⊢; omega
    · have := isTyped_padRight q h.2
      rwa [show (padRight q d).cod = d.cod + q by simp only [Atom.cod, padRight]; omega]

theorem basis_padRight : ∀ (w : List Atom) {n m q : ℕ} {z : State}, IsTyped n w m →
    z.length = n + q → basis (w.map (padRight q)) z = basis w (z.take n)
  | [], _, _, _, _, _, _ => rfl
  | d :: w, n, m, q, z, hw, hz => by
    obtain ⟨rfl, hw⟩ := hw
    simp only [List.map_cons, basis, choices_padRight]
    refine Finset.biUnion_congr rfl fun b hb => ?_
    have hl : (d.step (z.take d.dom) b).length = d.cod :=
      Atom.length_step (by simp [hz]) hb
    rw [step_padRight q d b (by omega), basis_padRight w hw (by simp [hl, hz]),
      List.take_left' hl]

theorem endState_padRight : ∀ (w : List Atom) {n m q : ℕ} {z : State} {a : List ℕ},
    IsTyped n w m → z.length = n + q → a ∈ basis w (z.take n) →
    endState (w.map (padRight q)) z a =
      endState w (z.take n) a ++ shift (flux w a) (z.drop n)
  | [], _, _, _, z, a, _, _, h => by
    simp [mem_basis_nil.1 h, endState, flux, total, List.take_append_drop]
  | d :: w, n, m, q, z, a, hw, hz, h => by
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    have hl : (d.step (z.take d.dom) b).length = d.cod :=
      Atom.length_step (by simp [hz]) hb
    simp only [List.map_cons, endState, flux, total]
    rw [step_padRight q d b (by omega),
      endState_padRight w hw (by simp [hl, hz]) (by rwa [List.take_left' hl]),
      List.take_left' hl, List.drop_left' hl, shift_shift]

variable {k : Type u} [Field k] {h i j l m : Fin 2}

variable (k) in
/-- The unit of a vertex: one bit at the vertex `1`, none at the vertex `0`. -/
def unitObj (i : Fin 2) : Obj k i i := ⟨i.val, le_rfl, le_rfl⟩

/-- The tensor product of objects: the tuples are glued over the bits of the middle vertex. -/
def tensorObj (x : Obj k i j) (y : Obj k j l) : Obj k i l :=
  ⟨x.bits + y.bits - j.val, by
    have := x.left_le; have := y.left_le; omega, by
    have := x.right_le; have := y.right_le; have := y.left_le; omega⟩

omit [Field k] in
theorem tensorObj_assoc (a : Obj k h i) (b : Obj k i j) (c : Obj k j l) :
    tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c) := by
  have := a.right_le; have := b.left_le; have := b.right_le; have := c.left_le
  ext; simp only [tensorObj]; omega

omit [Field k] in
theorem unit_tensorObj (a : Obj k i j) : tensorObj (unitObj k i) a = a := by
  ext; simp [tensorObj, unitObj]

omit [Field k] in
theorem tensorObj_unit (a : Obj k i j) : tensorObj a (unitObj k j) = a := by
  ext; simp [tensorObj, unitObj]

omit [Field k] in
theorem bits_tensorObj_left (a : Obj k i j) (x : Obj k j l) :
    (tensorObj a x).bits = (a.bits - j.val) + x.bits := by
  have := a.right_le; simp only [tensorObj]; omega

omit [Field k] in
theorem bits_tensorObj_right (x : Obj k i j) (b : Obj k j l) :
    (tensorObj x b).bits = x.bits + (b.bits - j.val) := by
  have := b.left_le; simp only [tensorObj]; omega

/-- A word tensored on the left with an object. -/
def leftArrow (a : Obj k i j) {x y : Obj k j l} (V : Arrow x y) :
    Arrow (tensorObj a x) (tensorObj a y) where
  word := V.word.map (padLeft (a.bits - j.val))
  typed := by
    rw [bits_tensorObj_left, bits_tensorObj_left]; exact isTyped_padLeft _ V.typed
  respects := by
    intro z hz c hc
    rw [bits_tensorObj_left, bits_tensorObj_left]
    have hz' := mem_states.1 hz
    rw [bits_tensorObj_left] at hz'
    set p := a.bits - j.val with hp
    rw [basis_padLeft _ (by omega)] at hc
    have hzd : z.drop p ∈ states x.bits := mem_states.2 (by simp [hz'])
    obtain ⟨h₁, h₂⟩ := V.respects _ hzd c hc
    have hlz : (z.take p).length = p := by simp [hz']
    rw [endState_padLeft _ (by omega) (length_of_mem hc), flux,
      total_pad _ (padLeft p) fun _ => rfl]
    refine ⟨?_, ?_⟩
    · have hle : i.val - p ≤ j.val := by have := a.left_le; omega
      conv_rhs => rw [← List.take_append_drop p z]
      rw [List.take_append, List.take_append, hlz]
      congr 1
      rw [← Nat.min_eq_left hle, ← List.take_take, ← List.take_take, h₁]
    · have := y.right_le; have := x.right_le
      rw [show p + y.bits - l.val = p + (y.bits - l.val) by omega,
        show p + x.bits - l.val = p + (x.bits - l.val) by omega, ← List.drop_drop,
        List.drop_left' hlz, h₂, List.drop_drop]

/-- A word tensored on the right with an object. -/
def rightArrow (b : Obj k j l) {x y : Obj k i j} (V : Arrow x y) :
    Arrow (tensorObj x b) (tensorObj y b) where
  word := V.word.map (padRight (b.bits - j.val))
  typed := by
    rw [bits_tensorObj_right, bits_tensorObj_right]; exact isTyped_padRight _ V.typed
  respects := by
    intro z hz c hc
    rw [bits_tensorObj_right, bits_tensorObj_right]
    have hz' := mem_states.1 hz
    rw [bits_tensorObj_right] at hz'
    set q := b.bits - j.val with hq
    rw [basis_padRight _ V.typed hz'] at hc
    have hzt : z.take x.bits ∈ states x.bits := mem_states.2 (by simp [hz'])
    obtain ⟨h₁, h₂⟩ := V.respects _ hzt c hc
    have hle := length_endState V.typed (mem_states.1 hzt) hc
    have hf : flux (V.word.map (padRight q)) c = flux V.word c := 
      total_pad _ (padRight q) (fun _ => rfl) _ _
    rw [endState_padRight _ V.typed hz' hc, hf]
    refine ⟨?_, ?_⟩
    · have := x.left_le; have := y.left_le
      rw [List.take_append_of_le_length (by omega), h₁, List.take_take,
        Nat.min_eq_left (by omega)]
    · have hr : l.val - q ≤ j.val := by have := b.right_le; omega
      have := x.right_le; have := y.right_le
      generalize hA : endState V.word (z.take x.bits) c = A at h₂ hle ⊢
      by_cases hlq : l.val ≤ q
      · rw [show y.bits + q - l.val = y.bits + (q - l.val) by omega, ← List.drop_drop,
          List.drop_left' hle, ← shift_drop, List.drop_drop,
          show x.bits + (q - l.val) = x.bits + q - l.val by omega]
      · rw [List.drop_append_of_le_length (by omega),
          drop_eq_append (n := x.bits) z (a := x.bits + q - l.val) (by omega) (by omega),
          shift_append]
        congr 1
        rw [show y.bits + q - l.val = (y.bits - j.val) + (j.val - (l.val - q)) by omega,
          ← List.drop_drop, h₂, ← shift_drop, List.drop_drop,
          show (x.bits - j.val) + (j.val - (l.val - q)) = x.bits + q - l.val by omega]

/-- Tensoring a 2-morphism on the left with an object. -/
def leftMat (a : Obj k i j) {x y : Obj k j l} {V W : Arrow x y} (f : V ⟶ W) :
    leftArrow a V ⟶ leftArrow a W where
  toFun s c d := if s ∈ states (tensorObj a x).bits then
    Mat.toFun f (s.drop (a.bits - j.val)) c d else 0
  supp s c d hne := by
    by_cases hs : s ∈ states (tensorObj a x).bits
    · rw [if_pos hs] at hne
      obtain ⟨-, hc, hd, he, hf, hp⟩ := f.supp _ _ _ hne
      have hle : a.bits - j.val ≤ s.length := by
        rw [mem_states.1 hs, bits_tensorObj_left]; omega
      refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
      · rw [leftArrow, basis_padLeft _ hle]; exact hc
      · rw [leftArrow, basis_padLeft _ hle]; exact hd
      · simp only [leftArrow]
        rw [endState_padLeft _ hle (length_of_mem hc), endState_padLeft _ hle (length_of_mem hd),
          he]
      · simpa [leftArrow, flux, total_pad _ (padLeft (a.bits - j.val)) fun _ => rfl] using hf
      · simpa [leftArrow, parity, total_pad _ (padLeft (a.bits - j.val)) fun _ => rfl] using hp
    · exact absurd (if_neg hs) hne
  equivariant s c d h := by
    obtain ⟨hs, hc, hd, he, hf, hp⟩ := h
    have hle : a.bits - j.val ≤ s.length := by
      rw [mem_states.1 hs, bits_tensorObj_left]; omega
    rw [if_pos (show shift 1 s ∈ states (tensorObj a x).bits from
      mem_states.2 (by rw [length_shift]; exact mem_states.1 hs)), if_pos hs]
    simp only [leftArrow, sign, flip_pad _ (show ∀ e, (padLeft (a.bits - j.val) e).core = e.core
      from fun _ => rfl), total_pad _ _ (show ∀ e, (padLeft (a.bits - j.val) e).core = e.core
      from fun _ => rfl), flux, parity] at hc hd he hf hp ⊢
    rw [basis_padLeft _ hle] at hc hd
    rw [endState_padLeft _ hle (length_of_mem hc), endState_padLeft _ hle (length_of_mem hd),
      List.append_right_inj] at he
    rw [← shift_drop]
    exact f.equivariant _ _ _ ⟨mem_states.2 (by
      rw [List.length_drop, mem_states.1 hs, bits_tensorObj_left]; omega), hc, hd, he, hf, hp⟩

/-- Tensoring a 2-morphism on the right with an object. -/
def rightMat (b : Obj k j l) {x y : Obj k i j} {V W : Arrow x y} (f : V ⟶ W) :
    rightArrow b V ⟶ rightArrow b W where
  toFun s c d := if s ∈ states (tensorObj x b).bits then
    Mat.toFun f (s.take x.bits) c d else 0
  supp s c d hne := by
    by_cases hs : s ∈ states (tensorObj x b).bits
    · rw [if_pos hs] at hne
      obtain ⟨-, hc, hd, he, hf, hp⟩ := f.supp _ _ _ hne
      have hlen : s.length = x.bits + (b.bits - j.val) := by
        rw [mem_states.1 hs, bits_tensorObj_right]
      refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rightArrow, basis_padRight _ V.typed hlen]; exact hc
      · rw [rightArrow, basis_padRight _ W.typed hlen]; exact hd
      · simp only [rightArrow]
        rw [endState_padRight _ V.typed hlen hc, endState_padRight _ W.typed hlen hd, he, hf]
      · simpa [rightArrow, flux, total_pad _ (padRight (b.bits - j.val)) fun _ => rfl] using hf
      · simpa [rightArrow, parity, total_pad _ (padRight (b.bits - j.val)) fun _ => rfl] using hp
    · exact absurd (if_neg hs) hne
  equivariant s c d h := by
    obtain ⟨hs, hc, hd, he, hf, hp⟩ := h
    have hlen : s.length = x.bits + (b.bits - j.val) := by
      rw [mem_states.1 hs, bits_tensorObj_right]
    rw [if_pos (show shift 1 s ∈ states (tensorObj x b).bits from
      mem_states.2 (by rw [length_shift]; exact mem_states.1 hs)), if_pos hs]
    simp only [rightArrow, sign, flip_pad _ (show ∀ e, (padRight (b.bits - j.val) e).core = e.core
      from fun _ => rfl), total_pad _ _ (show ∀ e, (padRight (b.bits - j.val) e).core = e.core
      from fun _ => rfl), flux, parity] at hc hd he hf hp ⊢
    rw [basis_padRight _ V.typed hlen] at hc
    rw [basis_padRight _ W.typed hlen] at hd
    rw [endState_padRight _ V.typed hlen hc, endState_padRight _ W.typed hlen hd] at he
    have hlt : (s.take x.bits).length = x.bits := by simp [hlen]
    have he' := List.append_inj_left he
      ((length_endState V.typed hlt hc).trans (length_endState W.typed hlt hd).symm)
    rw [← shift_take]
    exact f.equivariant _ _ _ ⟨mem_states.2 hlt, hc, hd, he', hf, hp⟩

omit [Field k] in
theorem leftArrow_comp (a : Obj k i j) {x y z : Obj k j l} (V : Arrow x y) (W : Arrow y z) :
    leftArrow a (compArrow V W) = compArrow (leftArrow a V) (leftArrow a W) :=
  Arrow.ext (by simp [leftArrow, compArrow])

omit [Field k] in
theorem rightArrow_comp (b : Obj k j l) {x y z : Obj k i j} (V : Arrow x y) (W : Arrow y z) :
    rightArrow b (compArrow V W) = compArrow (rightArrow b V) (rightArrow b W) :=
  Arrow.ext (by simp [rightArrow, compArrow])

omit [Field k] in
theorem mem_states_shrink_left (a : Obj k i j) {x : Obj k j l} {s : State}
    (hs : s ∈ states (tensorObj a x).bits) : s.drop (a.bits - j.val) ∈ states x.bits := by
  rw [mem_states] at *; rw [List.length_drop, hs, bits_tensorObj_left]; omega

omit [Field k] in
theorem mem_states_shrink_right (b : Obj k j l) {x : Obj k i j} {s : State}
    (hs : s ∈ states (tensorObj x b).bits) : s.take x.bits ∈ states x.bits := by
  rw [mem_states] at *; rw [List.length_take, hs, bits_tensorObj_right]; omega

/-- The functors on 1-morphisms of tensoring on the left with an object. -/
def leftMap (a : Obj k i j) (x y : Obj k j l) :
    (x ⟶ y) ⥤ (tensorObj a x ⟶ tensorObj a y) where
  obj V := leftArrow a V
  map f := leftMat a f
  map_id V := hom_ext' fun s c d h => by
    obtain ⟨hs, hc, -⟩ := h
    change (if s ∈ _ then _ else _) = _
    rw [if_pos hs]
    refine (toFun_id V _ c d).trans (Eq.trans ?_ (toFun_id (leftArrow a V) s c d).symm)
    have hle : a.bits - j.val ≤ s.length := by rw [mem_states.1 hs, bits_tensorObj_left]; omega
    have hc' : c ∈ basis V.word (s.drop (a.bits - j.val)) := by
      rwa [leftArrow, basis_padLeft _ hle] at hc
    simp [hs, hc, hc', mem_states_shrink_left a hs]
  map_comp {V W U} f g := hom_ext' fun s c d h => by
    obtain ⟨hs, -, -, -⟩ := h
    have hle : a.bits - j.val ≤ s.length := by rw [mem_states.1 hs, bits_tensorObj_left]; omega
    change (if s ∈ _ then _ else _) = _
    rw [if_pos hs]
    refine (toFun_comp f g _ c d).trans
      (Eq.trans ?_ (toFun_comp (leftMat a f) (leftMat a g) s c d).symm)
    rw [show basis (leftArrow a W).word s = basis W.word (s.drop (a.bits - j.val)) from
      basis_padLeft _ hle]
    exact Finset.sum_congr rfl fun e _ => by simp [leftMat, hs]

/-- The functors on 1-morphisms of tensoring on the right with an object. -/
def rightMap (b : Obj k j l) (x y : Obj k i j) :
    (x ⟶ y) ⥤ (tensorObj x b ⟶ tensorObj y b) where
  obj V := rightArrow b V
  map f := rightMat b f
  map_id V := hom_ext' fun s c d h => by
    obtain ⟨hs, hc, -⟩ := h
    change (if s ∈ _ then _ else _) = _
    rw [if_pos hs]
    refine (toFun_id V _ c d).trans (Eq.trans ?_ (toFun_id (rightArrow b V) s c d).symm)
    have hc' : c ∈ basis V.word (s.take x.bits) := by
      rwa [rightArrow, basis_padRight _ V.typed (by rw [mem_states.1 hs, bits_tensorObj_right])]
        at hc
    simp [hs, hc, hc', mem_states_shrink_right b hs]
  map_comp {V W U} f g := hom_ext' fun s c d h => by
    obtain ⟨hs, -, -, -⟩ := h
    change (if s ∈ _ then _ else _) = _
    rw [if_pos hs]
    refine (toFun_comp f g _ c d).trans
      (Eq.trans ?_ (toFun_comp (rightMat b f) (rightMat b g) s c d).symm)
    rw [show basis (rightArrow b W).word s = basis W.word (s.take x.bits) from
      basis_padRight _ W.typed (by rw [mem_states.1 hs, bits_tensorObj_right])]
    exact Finset.sum_congr rfl fun e _ => by simp [rightMat, hs]

/-- Tensoring on the left with an object, a strict linear 2-functor. -/
def leftFun (a : Obj k i j) :
    LinearTwoFun (twoCat k j l) (twoCat k i l) (tensorObj a) where
  map x y := leftMap a x y
  linear x y := by
    refine ⟨⟨fun {V W f g} => hom_ext fun s c d => ?_⟩, ⟨fun {V W} f r => hom_ext fun s c d => ?_⟩⟩
    · change (leftMat a (f + g)).toFun s c d = (leftMat a f).toFun s c d + (leftMat a g).toFun s c d
      simp only [leftMat]; split_ifs <;> first | rfl | simp
    · change (leftMat a (r • f)).toFun s c d = r * (leftMat a f).toFun s c d
      simp only [leftMat]; split_ifs <;> first | rfl | simp
  map_id x := Arrow.ext rfl
  map_comp p q := leftArrow_comp a p q
  map_whiskerLeft {x y z} p {q q'} θ := hom_ext' fun s c d h => by
    refine Eq.trans ?_ (toFun_conj _ _ _ s c d).symm
    obtain ⟨hs, hc, hd, -⟩ := h
    have hle : a.bits - j.val ≤ s.length := by rw [mem_states.1 hs, bits_tensorObj_left]; omega
    have hcl : (c : List ℕ) ∈ basis ((leftArrow a p).word ++ (leftArrow a q).word) s := by
      simpa [leftMap, leftArrow, compArrow, CategoryStruct.comp] using hc
    have hdl : (d : List ℕ) ∈ basis ((leftArrow a p).word ++ (leftArrow a q').word) s := by
      simpa [leftMap, leftArrow, compArrow, CategoryStruct.comp] using hd
    obtain ⟨c₁, c₂, rfl, hlc, hc₁, hc₂⟩ := exists_split hcl
    obtain ⟨d₁, d₂, rfl, hld, hd₁, hd₂⟩ := exists_split hdl
    have hc₁' : c₁ ∈ basis p.word (s.drop (a.bits - j.val)) := by
      rwa [leftArrow, basis_padLeft _ hle] at hc₁
    refine Eq.trans ?_ (toFun_whiskerLeft (leftArrow a p) (leftMat a θ) c₂ d₂ hs hc₁ hld).symm
    change (if s ∈ _ then Mat.toFun (whiskerLeftMat p θ) _ _ _ else _) = _
    rw [if_pos hs, toFun_whiskerLeft p θ c₂ d₂ (mem_states_shrink_left a hs) hc₁'
      (hld.trans (by simp [leftArrow]))]
    refine if_congr Iff.rfl ?_ rfl
    have hend : (endState (leftArrow a p).word s c₁).drop (a.bits - j.val) =
        endState p.word (s.drop (a.bits - j.val)) c₁ := by
      rw [leftArrow, endState_padLeft _ hle (length_of_mem hc₁'),
        List.drop_left' (by simp [hle])]
    change _ = if _ then _ else _
    rw [if_pos (endState_mem_states _ hs hc₁), hend]
  map_whiskerRight {x y z p p'} η q := hom_ext' fun s c d h => by
    refine Eq.trans ?_ (toFun_conj _ _ _ s c d).symm
    obtain ⟨hs, hc, hd, -⟩ := h
    have hle : a.bits - j.val ≤ s.length := by rw [mem_states.1 hs, bits_tensorObj_left]; omega
    have hcl : (c : List ℕ) ∈ basis ((leftArrow a p).word ++ (leftArrow a q).word) s := by
      simpa [leftMap, leftArrow, compArrow, CategoryStruct.comp] using hc
    have hdl : (d : List ℕ) ∈ basis ((leftArrow a p').word ++ (leftArrow a q).word) s := by
      simpa [leftMap, leftArrow, compArrow, CategoryStruct.comp] using hd
    obtain ⟨c₁, c₂, rfl, hlc, hc₁, hc₂⟩ := exists_split hcl
    obtain ⟨d₁, d₂, rfl, hld, hd₁, hd₂⟩ := exists_split hdl
    have hend : (endState (leftArrow a p).word s c₁).drop (a.bits - j.val) =
        endState p.word (s.drop (a.bits - j.val)) c₁ := by
      rw [leftArrow, endState_padLeft _ hle (hlc.trans (by simp [leftArrow])),
        List.drop_left' (by simp [hle])]
    have hc₂' : c₂ ∈ basis q.word (endState p.word (s.drop (a.bits - j.val)) c₁) := by
      rw [← hend]
      rwa [leftArrow, basis_padLeft] at hc₂
      rw [mem_states.1 (endState_mem_states (leftArrow a p) hs hc₁), bits_tensorObj_left]; omega
    refine Eq.trans ?_
      (toFun_whiskerRight (leftMat a η) (leftArrow a q) d₂ hlc hc₂ hld).symm
    change (if s ∈ _ then Mat.toFun (whiskerRightMat η q) _ _ _ else _) = _
    rw [if_pos hs, toFun_whiskerRight η q d₂ (hlc.trans (by simp [leftArrow])) hc₂'
      (hld.trans (by simp [leftArrow]))]
    refine if_congr Iff.rfl ?_ rfl
    change _ = if _ then _ else _
    rw [if_pos hs]

/-- Tensoring on the right with an object, a strict linear 2-functor. -/
def rightFun (b : Obj k j l) :
    LinearTwoFun (twoCat k i j) (twoCat k i l) (fun x => tensorObj x b) where
  map x y := rightMap b x y
  linear x y := by
    refine ⟨⟨fun {V W f g} => hom_ext fun s c d => ?_⟩, ⟨fun {V W} f r => hom_ext fun s c d => ?_⟩⟩
    · change (rightMat b (f + g)).toFun s c d =
        (rightMat b f).toFun s c d + (rightMat b g).toFun s c d
      simp only [rightMat]; split_ifs <;> first | rfl | simp
    · change (rightMat b (r • f)).toFun s c d = r * (rightMat b f).toFun s c d
      simp only [rightMat]; split_ifs <;> first | rfl | simp
  map_id x := Arrow.ext rfl
  map_comp p q := rightArrow_comp b p q
  map_whiskerLeft {x y z} p {q q'} θ := hom_ext' fun s c d h => by
    refine Eq.trans ?_ (toFun_conj _ _ _ s c d).symm
    obtain ⟨hs, hc, hd, -⟩ := h
    have hlen : s.length = x.bits + (b.bits - j.val) := by
      rw [mem_states.1 hs, bits_tensorObj_right]
    have hcl : (c : List ℕ) ∈ basis ((rightArrow b p).word ++ (rightArrow b q).word) s := by
      simpa [rightMap, rightArrow, compArrow, CategoryStruct.comp] using hc
    have hdl : (d : List ℕ) ∈ basis ((rightArrow b p).word ++ (rightArrow b q').word) s := by
      simpa [rightMap, rightArrow, compArrow, CategoryStruct.comp] using hd
    obtain ⟨c₁, c₂, rfl, hlc, hc₁, hc₂⟩ := exists_split hcl
    obtain ⟨d₁, d₂, rfl, hld, hd₁, hd₂⟩ := exists_split hdl
    have hc₁' : c₁ ∈ basis p.word (s.take x.bits) := by
      rwa [rightArrow, basis_padRight _ p.typed hlen] at hc₁
    refine Eq.trans ?_ (toFun_whiskerLeft (rightArrow b p) (rightMat b θ) c₂ d₂ hs hc₁ hld).symm
    change (if s ∈ _ then Mat.toFun (whiskerLeftMat p θ) _ _ _ else _) = _
    rw [if_pos hs, toFun_whiskerLeft p θ c₂ d₂ (mem_states_shrink_right b hs) hc₁'
      (hld.trans (by simp [rightArrow]))]
    refine if_congr Iff.rfl ?_ rfl
    have hend : (endState (rightArrow b p).word s c₁).take y.bits =
        endState p.word (s.take x.bits) c₁ := by
      rw [rightArrow, endState_padRight _ p.typed hlen hc₁',
        List.take_left' (length_endState p.typed (by simp [hlen]) hc₁')]
    change _ = if _ then _ else _
    rw [if_pos (endState_mem_states _ hs hc₁), hend]
  map_whiskerRight {x y z p p'} η q := hom_ext' fun s c d h => by
    refine Eq.trans ?_ (toFun_conj _ _ _ s c d).symm
    obtain ⟨hs, hc, hd, -⟩ := h
    have hlen : s.length = x.bits + (b.bits - j.val) := by
      rw [mem_states.1 hs, bits_tensorObj_right]
    have hcl : (c : List ℕ) ∈ basis ((rightArrow b p).word ++ (rightArrow b q).word) s := by
      simpa [rightMap, rightArrow, compArrow, CategoryStruct.comp] using hc
    have hdl : (d : List ℕ) ∈ basis ((rightArrow b p').word ++ (rightArrow b q).word) s := by
      simpa [rightMap, rightArrow, compArrow, CategoryStruct.comp] using hd
    obtain ⟨c₁, c₂, rfl, hlc, hc₁, hc₂⟩ := exists_split hcl
    obtain ⟨d₁, d₂, rfl, hld, hd₁, hd₂⟩ := exists_split hdl
    have hc₁' : c₁ ∈ basis p.word (s.take x.bits) := by
      rwa [rightArrow, basis_padRight _ p.typed hlen] at hc₁
    have hend : (endState (rightArrow b p).word s c₁).take y.bits =
        endState p.word (s.take x.bits) c₁ := by
      rw [rightArrow, endState_padRight _ p.typed hlen hc₁',
        List.take_left' (length_endState p.typed (by simp [hlen]) hc₁')]
    have hc₂' : c₂ ∈ basis q.word (endState p.word (s.take x.bits) c₁) := by
      rw [← hend]
      rwa [rightArrow, basis_padRight _ q.typed] at hc₂
      rw [mem_states.1 (endState_mem_states (rightArrow b p) hs hc₁), bits_tensorObj_right]
    refine Eq.trans ?_
      (toFun_whiskerRight (rightMat b η) (rightArrow b q) d₂ hlc hc₂ hld).symm
    change (if s ∈ _ then Mat.toFun (whiskerRightMat η q) _ _ _ else _) = _
    rw [if_pos hs, toFun_whiskerRight η q d₂ (hlc.trans (by simp [rightArrow])) hc₂'
      (hld.trans (by simp [rightArrow]))]
    refine if_congr Iff.rfl ?_ rfl
    change _ = if _ then _ else _
    rw [if_pos hs]

end ShortProofs.HigherFusion.TwoVertex
