/-
A2 webs as lists of positioned pieces.
-/
import Canon.Lemmas.Skein.Spider.A2.Literals
import Canon.Lemmas.Skein.Spider.A2.NonElliptic
import Canon.Skein.Spider.A2Web

/-!
# A2 webs as lists of positioned pieces

A web of the A2 spider keeps the words of the straight strands in each layer, a list of positioned
pieces only their number. Both forms carry the same webs and the same isotopy. As a consequence
the non-elliptic webs from the empty word are the grown webs.

## Main definitions

* `Skein.A2Layers.strip`, `Skein.A2Layers.dress`: the two translations.
* `Skein.A2Layers.webOf`: the web of a list of pieces.

## Main results

* `Skein.A2Layers.isotopic_iff_iso`: isotopic webs have isotopic lists.
* `Skein.A2Layers.isNonElliptic_iff`: non-elliptic classes are those of grown webs.
-/

namespace Skein.A2Layers

open PresentedBicategory

/-- Whether a strand points up. -/
def upOf (e : ℤˣ) : Bool :=
  decide (e = 1)

/-- The sign of a direction. -/
def signOf (x : Bool) : ℤˣ :=
  if x then 1 else -1

/-- A direction is that of its sign. -/
@[simp] theorem upOf_signOf (x : Bool) : upOf (signOf x) = x := by
  cases x <;> decide

/-- A sign is that of its direction. -/
@[simp] theorem signOf_upOf (e : ℤˣ) : signOf (upOf e) = e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

/-- The opposite sign points the other way. -/
@[simp] theorem upOf_neg (e : ℤˣ) : upOf (-e) = !upOf e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

/-- The opposite direction has the opposite sign. -/
@[simp] theorem signOf_not (x : Bool) : signOf (!x) = -signOf x := by
  cases x <;> decide

/-- The directions of a sign word. -/
abbrev ups (s : List A2.signature.Colour) : List Bool :=
  s.map upOf

/-- The signs of a direction word. -/
abbrev signs (w : List Bool) : List A2.signature.Colour :=
  w.map signOf

/-- The directions of the signs. -/
@[simp] theorem ups_signs (w : List Bool) : ups (signs w) = w := by
  simp [List.map_map, Function.comp_def]

/-- The signs of the directions. -/
@[simp] theorem signs_ups (s : List A2.signature.Colour) : signs (ups s) = s := by
  simp [List.map_map, Function.comp_def]

/-- Signs and directions are inverse. -/
@[simp] theorem signOf_comp_upOf : signOf ∘ upOf = id :=
  funext signOf_upOf

/-- Directions and signs are inverse. -/
@[simp] theorem upOf_comp_signOf : upOf ∘ signOf = id :=
  funext upOf_signOf

/-- The positioned piece of a layer. -/
def stripPiece : A2.signature.Piece → Kind
  | .cup c => .cup (upOf c)
  | .cap c => .cap (upOf c)
  | .vertex v => .vert (upOf v)

/-- The piece of the spider of a piece. -/
def dressPiece : Kind → A2.signature.Piece
  | .cup x => .cup (signOf x)
  | .cap x => .cap (signOf x)
  | .vert x => .vertex (signOf x)

/-- Translating a piece forth and back. -/
@[simp] theorem stripPiece_dressPiece (k : Kind) : stripPiece (dressPiece k) = k := by
  cases k <;> simp [stripPiece, dressPiece]

/-- Translating a piece back and forth. -/
@[simp] theorem dressPiece_stripPiece (p : A2.signature.Piece) :
    dressPiece (stripPiece p) = p := by
  cases p <;> simp [stripPiece, dressPiece]

/-- The lower ends of a translated piece. -/
theorem dom_stripPiece (p : A2.signature.Piece) : (stripPiece p).dom = ups p.dom := by
  cases p <;> simp [stripPiece, Kind.dom, PlanarWebSignature.Piece.dom]

/-- The upper ends of a translated piece. -/
theorem cod_stripPiece (p : A2.signature.Piece) : (stripPiece p).cod = ups p.cod := by
  cases p <;> simp [stripPiece, Kind.cod, PlanarWebSignature.Piece.cod]

/-- The positioned pieces of a list of layers. -/
def strip (d : List A2.signature.Layer) : List Layer :=
  d.map fun x => (x.1.length, stripPiece x.2.1)

/-- The pieces of a concatenation. -/
@[simp] theorem strip_append (a b : List A2.signature.Layer) :
    strip (a ++ b) = strip a ++ strip b := by
  simp [strip]

/-- The pieces of layers beside further strands. -/
theorem strip_whiskLayers (l r : List A2.signature.Colour) (d : List A2.signature.Layer) :
    strip (PlanarWebSignature.whiskLayers l r d) = shift (ups l).length (strip d) := by
  simp [strip, PlanarWebSignature.whiskLayers, shift, Function.comp_def]

/-- The layers on a word of a list of positioned pieces. -/
def dress : List Bool → List Layer → List A2.signature.Layer
  | _, [] => []
  | w, (i, k) :: l =>
      (signs (w.take i), dressPiece k, signs (w.drop (i + k.dom.length))) ::
        dress (w.take i ++ k.cod ++ w.drop (i + k.dom.length)) l

/-- The pieces of a web fit between the directions of its ends. -/
theorem exec_strip {s t : List A2.signature.Colour} {d : List A2.signature.Layer}
    (h : A2.signature.IsWeb s t d) : exec (ups s) (strip d) = some (ups t) := by
  induction d generalizing s with
  | nil => obtain rfl := (isDiag_nil_iff.1 h); rfl
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, rfl, h₄⟩ := isDiag_cons_iff.1 h
    have := act_append (ups l) (ups r) (stripPiece p)
    rw [dom_stripPiece, cod_stripPiece] at this
    simp only [List.length_map, List.append_assoc] at this
    simp only [strip, List.map_cons, exec_cons, List.map_append, List.append_assoc] at ih ⊢
    rw [this, Option.bind_some]
    simpa using ih h₄

/-- Dressing starts with the piece on its word. -/
theorem dress_cons_append (u v : List Bool) (k : Kind) (l : List Layer) :
    dress (u ++ k.dom ++ v) ((u.length, k) :: l) =
      (signs u, dressPiece k, signs v) :: dress (u ++ k.cod ++ v) l := by
  have h₁ : (u ++ k.dom ++ v).take u.length = u := by simp
  have h₂ : (u ++ k.dom ++ v).drop (u.length + k.dom.length) = v := by
    rw [← List.length_append, List.drop_left]
  simp only [dress, h₁, h₂]

/-- A web is the dressing of its pieces. -/
theorem dress_strip {s t : List A2.signature.Colour} {d : List A2.signature.Layer}
    (h : A2.signature.IsWeb s t d) : dress (ups s) (strip d) = d := by
  induction d generalizing s with
  | nil => rfl
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, rfl, h₄⟩ := isDiag_cons_iff.1 h
    have e := dress_cons_append (ups l) (ups r) (stripPiece p) (strip d)
    have e' := ih h₄
    simp only [List.map_append] at e' ⊢
    rw [dom_stripPiece, cod_stripPiece, e', List.length_map, signs_ups, signs_ups,
      dressPiece_stripPiece] at e
    exact e

/-- The pieces of a dressed list that fits. -/
theorem strip_dress {w t : List Bool} {l : List Layer} (h : exec w l = some t) :
    strip (dress w l) = l := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, k⟩ := x
    obtain ⟨u, v, rfl, rfl, rfl⟩ := exists_of_act hr
    have e := ih hl
    rw [dress_cons_append]
    simp only [strip, List.map_cons, List.length_map, stripPiece_dressPiece] at e ⊢
    rw [e]

/-- A dressed list that fits is a web. -/
theorem isWeb_dress {w t : List Bool} {l : List Layer} (h : exec w l = some t) :
    A2.signature.IsWeb (signs w) (signs t) (dress w l) := by
  induction l generalizing w with
  | nil =>
    obtain rfl := Option.some.inj h
    exact isDiag_nil_iff.2 rfl
  | cons x l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, k⟩ := x
    obtain ⟨u, v, rfl, rfl, rfl⟩ := exists_of_act hr
    rw [dress_cons_append]
    refine isDiag_cons_iff.2 ⟨rfl, rfl, ?_, ?_⟩
    · cases k <;> simp [dressPiece, Kind.dom, PlanarWebSignature.Piece.dom]
    · have e' := ih hl
      simp only [List.map_append, List.append_assoc] at e' ⊢
      cases k <;>
        simpa [dressPiece, Kind.cod, PlanarWebSignature.Piece.cod] using e'

/-- The web of a list of positioned pieces. -/
def webOf {s t : List A2.signature.Colour} (l : List Layer)
    (h : exec (ups s) l = some (ups t)) : A2.signature.Web s t :=
  ⟨dress (ups s) l, by simpa using isWeb_dress h⟩

/-- The web of the pieces of a web is the web. -/
theorem webOf_strip {s t : List A2.signature.Colour} (d : A2.signature.Web s t) :
    webOf (strip d.1) (exec_strip d.2) = d :=
  Subtype.ext (dress_strip d.2)

/-- Dressing a concatenation. -/
theorem dress_append {w m : List Bool} {a : List Layer} (h : exec w a = some m)
    (b : List Layer) : dress w (a ++ b) = dress w a ++ dress m b := by
  induction a generalizing w with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons x a ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, k⟩ := x
    simp only [List.cons_append, dress]
    rw [ih]
    unfold act at hr
    split at hr
    · exact Option.some.inj hr ▸ hl
    · simp at hr

/-- One elementary isotopy of lists of pieces is one step of isotopy of webs. -/
theorem isotopyStep_of_move {s t : List A2.signature.Colour} {m : List Bool} {p q : List Layer}
    {a b : List Layer} (hp : exec (ups s) p = some m) (hm : Move m a b)
    (ha : exec (ups s) (p ++ a ++ q) = some (ups t))
    (hb : exec (ups s) (p ++ b ++ q) = some (ups t)) :
    PlanarWebSignature.IsotopyStep (webOf _ ha) (webOf _ hb) := by
  obtain ⟨m', hma, hmb⟩ := hm.exec_eq
  have hq : exec m' q = some (ups t) := by
    rw [exec_append, exec_append, hp, Option.bind_some, hma, Option.bind_some] at ha
    exact ha
  have hbelow : A2.signature.IsWeb s (signs m) (dress (ups s) p) := by
    simpa using isWeb_dress hp
  have habove : A2.signature.IsWeb (signs m') t (dress m' q) := by
    simpa using isWeb_dress hq
  have key : ∀ (l r s' t' : List A2.signature.Colour) (x y : List A2.signature.Layer),
      A2.signature.IsotopyMove s' t' x y → A2.signature.IsWeb s' t' x →
      A2.signature.IsWeb s' t' y → l ++ s' ++ r = signs m → l ++ t' ++ r = signs m' →
      dress m a = PlanarWebSignature.whiskLayers l r x →
      dress m b = PlanarWebSignature.whiskLayers l r y →
      PlanarWebSignature.IsotopyStep (webOf _ ha) (webOf _ hb) := by
    intro l r s' t' x y hxy hx hy hl hr ex ey
    refine ⟨l, r, s', t', x, y, dress (ups s) p, dress m' q, hxy, hx, hy, ?_, ?_, ?_, ?_⟩
    · rw [hl]; exact hbelow
    · rw [hr]; exact habove
    · simp only [webOf]
      rw [List.append_assoc, dress_append hp, dress_append hma, ex, List.append_assoc]
    · simp only [webOf]
      rw [List.append_assoc, dress_append hp, dress_append hmb, ey, List.append_assoc]
  cases hm with
  | exchange u w v j k =>
    have hm' : m' = u ++ j.cod ++ w ++ k.cod ++ v := by
      have h₁ := act_append u (w ++ k.dom ++ v) j
      have h₂ := act_append (u ++ j.cod ++ w) v k
      simp only [List.length_append, List.append_assoc] at h₁ h₂
      simp [exec_cons, h₁, h₂, Nat.add_assoc] at hma
      simp [hma]
    subst hm'
    have hd := PlanarWebSignature.IsotopyMove.exchange (S := A2.signature) (signs u) (dressPiece j)
      (signs w) (dressPiece k) (signs v)
    have hdom : ∀ k : Kind, (dressPiece k).dom = signs k.dom := fun k => by
      cases k <;> simp [dressPiece, Kind.dom, PlanarWebSignature.Piece.dom]
    have hcod : ∀ k : Kind, (dressPiece k).cod = signs k.cod := fun k => by
      cases k <;> simp [dressPiece, Kind.cod, PlanarWebSignature.Piece.cod]
    refine key [] [] _ _ _ _ hd ?_ ?_ ?_ ?_ ?_ ?_
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, by simp, isDiag_cons_iff.2
        ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩⟩
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, by simp, isDiag_cons_iff.2
        ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩⟩
    · simp [hdom]
    · simp [hcod]
    · have h₁ := dress_cons_append u (w ++ k.dom ++ v) j
        [(u.length + j.cod.length + w.length, k)]
      have h₂ := dress_cons_append (u ++ j.cod ++ w) v k []
      simp only [List.append_assoc, List.length_append, Nat.add_assoc] at h₁ h₂ ⊢
      rw [h₁, h₂]
      simp [dress, PlanarWebSignature.whiskLayers, hdom, hcod]
    · have h₁ := dress_cons_append (u ++ j.dom ++ w) v k [(u.length, j)]
      have h₂ := dress_cons_append u (w ++ k.cod ++ v) j []
      simp only [List.append_assoc, List.length_append, Nat.add_assoc] at h₁ h₂ ⊢
      rw [h₁, h₂]
      simp [dress, PlanarWebSignature.whiskLayers, hdom, hcod]
  | zigLeft u v x =>
    have hm' : m' = u ++ [x] ++ v := by
      obtain ⟨t', ht, hb'⟩ := (Move.zigLeft u v x).exec_eq
      rw [hmb] at hb'
      simpa using (Option.some.inj hmb).symm
    subst hm'
    refine key (signs u) (signs v) _ _ _ _ (.zigzagRight (signOf x)) ?_
      (isDiag_nil_iff.2 rfl) (by simp) (by simp) ?_ ?_
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl, ?_,
        isDiag_nil_iff.2 rfl⟩⟩
      simp [PlanarWebSignature.Piece.cod, PlanarWebSignature.Piece.dom]
    · have h₁ := dress_cons_append (u ++ [x]) v (.cup (!x)) [(u.length, .cap x)]
      have h₂ := dress_cons_append u ([x] ++ v) (.cap x) []
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil, List.length_append, List.length_singleton, Bool.not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
      simp [dress, PlanarWebSignature.whiskLayers, dressPiece]
    · simp [dress, PlanarWebSignature.whiskLayers]
  | zigRight u v x =>
    have hm' : m' = u ++ [x] ++ v := by simpa using (Option.some.inj hmb).symm
    subst hm'
    refine key (signs u) (signs v) _ _ _ _ (.zigzagLeft (signOf x)) ?_
      (isDiag_nil_iff.2 rfl) (by simp) (by simp) ?_ ?_
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl, ?_,
        isDiag_nil_iff.2 rfl⟩⟩
      simp [PlanarWebSignature.Piece.cod, PlanarWebSignature.Piece.dom]
    · have h₁ := dress_cons_append u ([x] ++ v) (.cup x) [(u.length + 1, .cap (!x))]
      have h₂ := dress_cons_append (u ++ [x]) v (.cap (!x)) []
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil, List.length_append, List.length_singleton, Bool.not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
      simp [dress, PlanarWebSignature.whiskLayers, dressPiece]
    · simp [dress, PlanarWebSignature.whiskLayers]
  | turn u v x =>
    have hm' : m' = u ++ [x, x, x] ++ v := by
      have h₁ := act_append u v (.vert x)
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.nil_append] at h₁
      simp [exec_cons, h₁] at hmb
      simp [hmb]
    subst hm'
    refine key (signs u) (signs v) [] [signOf x, signOf x, signOf x] _ _
      (PlanarWebSignature.IsotopyMove.turn (S := A2.signature) (signOf x) (signOf x)
        [signOf x, signOf x] rfl) ?_ ?_ (by simp) (by simp) ?_ ?_
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_cons_iff.2 ⟨rfl, rfl, ?_,
        isDiag_cons_iff.2 ⟨rfl, rfl, ?_, isDiag_nil_iff.2 ?_⟩⟩⟩ <;>
        simp [PlanarWebSignature.Piece.cod, PlanarWebSignature.Piece.dom]
    · refine isDiag_cons_iff.2 ⟨rfl, rfl, rfl, isDiag_nil_iff.2 ?_⟩
      simp [PlanarWebSignature.Piece.cod]
    · have h₁ := dress_cons_append u v (.cup (!x)) [(u.length + 1, .vert x), (u.length, .cap (!x))]
      have h₂ := dress_cons_append (u ++ [!x]) ([x] ++ v) (.vert x) [(u.length, .cap (!x))]
      have h₃ := dress_cons_append u ([x, x, x] ++ v) (.cap (!x)) []
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil, List.length_append, List.length_singleton, Bool.not_not] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, h₃]
      simp [dress, PlanarWebSignature.whiskLayers, dressPiece]
    · have h₁ := dress_cons_append u v (.vert x) []
      simp only [Kind.dom, Kind.cod, List.append_assoc, List.nil_append] at h₁ ⊢
      rw [h₁]
      simp [dress, PlanarWebSignature.whiskLayers, dressPiece]

/-- Isotopic lists of pieces give isotopic webs. -/
theorem isotopic_webOf {s t : List A2.signature.Colour} {a b : List Layer}
    (h : Iso (ups s) a b) (ha : exec (ups s) a = some (ups t))
    (hb : exec (ups s) b = some (ups t)) :
    PlanarWebSignature.Isotopic (webOf _ ha) (webOf _ hb) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ ih => exact (ih hb ha).symm
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ ha (h₁.exec_eq ▸ ha)).trans _ _ _ (ih₂ (h₁.exec_eq ▸ ha) hb)
  | move p q hp hm => exact .rel _ _ (isotopyStep_of_move hp hm ha hb)

/-- An elementary move of webs is an isotopy of their pieces. -/
theorem iso_of_isotopyMove {s t : List A2.signature.Colour} {x y : List A2.signature.Layer}
    (h : A2.signature.IsotopyMove s t x y) : Iso (ups s) (strip x) (strip y) := by
  cases h with
  | exchange a p b p' c =>
    simpa [strip, dom_stripPiece, cod_stripPiece, Nat.add_assoc] using
      (Move.exchange (ups a) (ups b) (ups c) (stripPiece p) (stripPiece p')).iso
  | zigzagLeft c => simpa [strip, stripPiece] using (Move.zigRight [] [] (upOf c)).iso
  | zigzagRight c => simpa [strip, stripPiece] using (Move.zigLeft [] [] (upOf c)).iso
  | turn v c t h =>
    obtain ⟨rfl, rfl⟩ : c = v ∧ t = [v, v] := by simpa [eq_comm] using h
    simpa [strip, stripPiece] using (Move.turn [] [] (upOf c)).iso

/-- Isotopic webs have isotopic lists of pieces. -/
theorem iso_of_isotopic {s t : List A2.signature.Colour} {d d' : A2.signature.Web s t}
    (h : PlanarWebSignature.Isotopic d d') : Iso (ups s) (strip d.1) (strip d'.1) := by
  induction h with
  | rel a b h =>
    obtain ⟨l, r, s', t', x, y, below, above, hm, -, -, hb, -, e, e'⟩ := h
    rw [e, e', strip_append, strip_append, strip_append, strip_append, strip_whiskLayers,
      strip_whiskLayers]
    refine (((iso_of_isotopyMove hm).shift (ups l) (ups r)).append_left ?_).append_right _
    simpa using exec_strip hb
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two webs are isotopic if and only if their lists of pieces are. -/
theorem isotopic_iff_iso {s t : List A2.signature.Colour} {d d' : A2.signature.Web s t} :
    PlanarWebSignature.Isotopic d d' ↔ Iso (ups s) (strip d.1) (strip d'.1) :=
  ⟨iso_of_isotopic, fun h => by
    simpa [webOf_strip] using isotopic_webOf h (exec_strip d.2) (exec_strip d'.2)⟩

/-- The pieces of a loop. -/
theorem strip_loopLayers (e : ℤˣ) : strip (A2.loopLayers e) = loopWeb (upOf e) := by
  simp [strip, A2.loopLayers, stripPiece, loopWeb]

/-- The pieces of a bigon. -/
theorem strip_bigonLayers (e : ℤˣ) : strip (A2.bigonLayers e) = bigonTop (!upOf e) := by
  simp [strip, A2.bigonLayers, stripPiece, bigonTop]

/-- The pieces of a square. -/
theorem strip_squareLayers (e : ℤˣ) : strip (A2.squareLayers e) = squareTop (upOf e) := by
  simp [strip, A2.squareLayers, stripPiece, squareTop]

/-- A picture contained in a web is a factor of a list isotopic to its pieces. -/
theorem exists_iso_of_contains {s t s' t' : List A2.signature.Colour} {d : A2.signature.Web s t}
    {b : A2.signature.Web s' t'} (h : PlanarWebSignature.Contains d b) :
    ∃ (u v : List Bool) (p q : List Layer), exec (ups s) p = some (u ++ ups s' ++ v) ∧
      Iso (ups s) (strip d.1) (p ++ shift u.length (strip b.1) ++ q) := by
  obtain ⟨l, r, below, above, d', hb, -, e, hi⟩ := h
  refine ⟨ups l, ups r, strip below, strip above, by simpa using exec_strip hb, ?_⟩
  simpa [e, strip_whiskLayers] using iso_of_isotopic hi

/-- A web one of whose forms has the pieces of a picture as a factor contains the picture. -/
theorem contains_of_iso {s t s' t' : List A2.signature.Colour} {d : A2.signature.Web s t}
    {b : A2.signature.Web s' t'} {u v : List Bool} {p q : List Layer}
    (hp : exec (ups s) p = some (u ++ ups s' ++ v))
    (hi : Iso (ups s) (strip d.1) (p ++ shift u.length (strip b.1) ++ q)) :
    PlanarWebSignature.Contains d b := by
  have hl := hi.exec_eq.symm.trans (exec_strip d.2)
  have hb := exec_shift (exec_strip b.2) u v
  have hq : exec (u ++ ups t' ++ v) q = some (ups t) := by
    rw [exec_append, exec_append, hp, Option.bind_some, hb, Option.bind_some] at hl
    exact hl
  have hbelow : A2.signature.IsWeb s (signs u ++ s' ++ signs v) (dress (ups s) p) := by
    simpa using isWeb_dress hp
  have habove : A2.signature.IsWeb (signs u ++ t' ++ signs v) t (dress (u ++ ups t' ++ v) q) := by
    simpa using isWeb_dress hq
  have hmid : A2.signature.IsWeb (signs u ++ s' ++ signs v) (signs u ++ t' ++ signs v)
      (PlanarWebSignature.whiskLayers (signs u) (signs v) b.1) := IsDiag.whisk _ _ b.2
  refine ⟨signs u, signs v, dress (ups s) p, dress (u ++ ups t' ++ v) q,
    ⟨_, (hbelow.append hmid).append habove⟩, hbelow, habove, rfl, ?_⟩
  refine isotopic_iff_iso.2 ?_
  rw [strip_append, strip_append, strip_whiskLayers, strip_dress hp, strip_dress hq, ups_signs]
  exact hi

/-- A bigon or square of pieces gives a bigon or square of the spider. -/
theorem exists_contains_of_reducible {s : List A2.signature.Colour} {d : A2.signature.Web [] s}
    (h : Reducible [] (strip d.1)) :
    ∃ e, PlanarWebSignature.Contains d (A2.bigon e) ∨
      PlanarWebSignature.Contains d (A2.square e) := by
  obtain ⟨u, v, w, B, p, q, hB, hp, hi⟩ := h
  cases hB with
  | bigon x =>
    refine ⟨signOf (!x), .inl (contains_of_iso (u := u) (v := v) (p := p) (q := q) ?_ ?_)⟩
    · simpa using hp
    · refine hi.trans ((((bigonTop_iso x).shift u v).append_left hp).append_right q |>.trans ?_)
      rw [show (A2.bigon (signOf (!x))).1 = A2.bigonLayers (signOf (!x)) from rfl,
        strip_bigonLayers]
      simpa using Iso.refl _ _
  | square x =>
    refine ⟨signOf x, .inr (contains_of_iso (u := u ++ [!x]) (v := [x] ++ v) (p := p)
      (q := shift u.length [(0, .cap (!x)), (2, .cap (!x))] ++ q) ?_ ?_)⟩
    · simpa using hp
    · refine hi.trans ((((square_iso_squareTop x).shift u v).append_left hp).append_right q
        |>.trans ?_)
      rw [show (A2.square (signOf x)).1 = A2.squareLayers (signOf x) from rfl,
        strip_squareLayers]
      simpa [shift_append, shift_shift, List.append_assoc] using Iso.refl _ _

/-- The non-elliptic classes of webs from the empty word are those of grown webs. -/
theorem isNonElliptic_iff {s : List A2.signature.Colour} (d : A2.signature.Web [] s) :
    A2.IsNonElliptic (Quot.mk _ d) ↔ ∃ π g, Grow π g ∧ Iso [] (strip d.1) g := by
  constructor
  · intro h
    obtain ⟨l', hi, hc⟩ := good_of_exec (exec_strip d.2)
    have key : ∀ {a b : List Layer}, Erase [] a b → Iso [] (strip d.1) a → Iso [] a b := by
      intro a b hab
      induction hab with
      | iso h' => exact fun _ => h'
      | trans _ _ ih₁ ih₂ => exact fun ha => (ih₁ ha).trans (ih₂ (ha.trans (ih₁ ha)))
      | @erase u v p x q hp =>
        intro ha
        refine absurd ?_ (h d rfl (signOf x)).1
        refine contains_of_iso (u := u) (v := v) (p := p) (q := q) (by simpa using hp) ?_
        rw [show (A2.loop (signOf x)).1 = A2.loopLayers (signOf x) from rfl, strip_loopLayers]
        simpa using ha
    have hl' := key hi (.refl _ _)
    rcases hc with hr | ⟨π, hπ⟩
    · obtain ⟨e, he⟩ := exists_contains_of_reducible (hr.of_iso hl')
      exact absurd he (by simp [(h d rfl e).2.1, (h d rfl e).2.2])
    · exact ⟨π, l', hπ, hl'⟩
  · rintro ⟨π, g, hg, hi⟩ d' hd' e
    have hd : Iso [] (strip d'.1) g :=
      (iso_of_isotopic (Quot.eqvGen_exact hd')).trans hi
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;>
      obtain ⟨u, v, p, q, hp, h⟩ := exists_iso_of_contains hc
    · rw [show (A2.loop e).1 = A2.loopLayers e from rfl, strip_loopLayers] at h
      exact hg.not_loop (by simpa using hp) (hd.symm.trans h)
    · rw [show (A2.bigon e).1 = A2.bigonLayers e from rfl, strip_bigonLayers] at h
      have hp' : exec [] p = some (u ++ [!(!upOf e)] ++ v) := by simpa using hp
      exact hg.not_reducible ⟨u, v, _, _, p, q, Bad.bigon (!upOf e), hp', hd.symm.trans
        (h.trans (((((bigonTop_iso (!upOf e)).shift u v).append_left hp').append_right q).symm))⟩
    · rw [show (A2.square e).1 = A2.squareLayers e from rfl, strip_squareLayers] at h
      have hp' : exec [] p = some (u ++ [] ++ v) := by simpa using hp
      have h' := h.trans ((((squareTop_iso (upOf e)).shift u v).append_left hp').append_right q)
      refine hg.not_reducible ⟨u ++ [upOf e], [!upOf e] ++ v, _, _,
        p ++ shift u.length [(0, .cup (upOf e)), (0, .cup (upOf e))], q,
        Bad.square (upOf e), ?_, hd.symm.trans (h'.trans ?_)⟩
      · rw [exec_append, hp', Option.bind_some, exec_shift (t := [upOf e, !upOf e, upOf e, !upOf e])
          (by cases upOf e <;> rfl) u v]
        simp
      · simpa [shift, Function.comp_def, Nat.add_assoc] using Iso.refl _ _

end Skein.A2Layers
