/-
Maps between the local models of planar webs.
-/
import Canon.Lemmas.WebCategory.StateSum

/-!
# Webs under a map of signatures

A map of colours and of vertices that commutes with duality, legs and turns sends webs to webs,
isotopic webs to isotopic ones, and a picture inside a web to the image of the picture inside
the image of the web.  A number attached to vertices that turning does not change adds up to an
invariant of isotopy.

* `Skein.PlanarWebSignature.SignatureMap`: such a map.
* `Skein.PlanarWebSignature.SignatureMap.contains`: pictures inside webs are sent to pictures
  inside webs.
* `Skein.PlanarWebSignature.Contains.weight_le`: the invariant of a web bounds that of a picture
  inside it.
-/

open PresentedBicategory

namespace Skein.PlanarWebSignature

/-- A map of colours and vertices commuting with duality, legs and turns. -/
structure SignatureMap (S T : PlanarWebSignature) where
  /-- The map of colours. -/
  colour : S.Colour → T.Colour
  /-- The map of vertices. -/
  vertex : S.Vertex → T.Vertex
  /-- Duals go to duals. -/
  colour_dual : ∀ c, colour (S.dual c) = T.dual (colour c)
  /-- Legs go to legs. -/
  legs_vertex : ∀ v, T.legs (vertex v) = (S.legs v).map colour
  /-- Turns go to turns. -/
  turn_vertex : ∀ v, vertex (S.turn v) = T.turn (vertex v)

namespace SignatureMap

variable {S T : PlanarWebSignature} (F : SignatureMap S T)

/-- The image of a word. -/
abbrev word (w : List S.Colour) : List T.Colour :=
  w.map F.colour

/-- The image of a piece. -/
def piece : S.Piece → T.Piece
  | .cup c => .cup (F.colour c)
  | .cap c => .cap (F.colour c)
  | .vertex v => .vertex (F.vertex v)

/-- The image of a list of layers. -/
def layers (d : List S.Layer) : List T.Layer :=
  d.map fun x => (F.word x.1, F.piece x.2.1, F.word x.2.2)

/-- The lower word of the image of a piece. -/
theorem piece_dom (p : S.Piece) : (F.piece p).dom = F.word p.dom := by
  cases p <;> simp [piece, Piece.dom, F.colour_dual]

/-- The upper word of the image of a piece. -/
theorem piece_cod (p : S.Piece) : (F.piece p).cod = F.word p.cod := by
  cases p <;> simp [piece, Piece.cod, F.colour_dual, F.legs_vertex]

/-- The image of a web is a web. -/
theorem isWeb {s t : List S.Colour} {d : List S.Layer} (h : S.IsWeb s t d) :
    T.IsWeb (F.word s) (F.word t) (F.layers d) := by
  induction d generalizing s with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 h
    exact isDiag_nil _ _
  | cons x d ih =>
    obtain ⟨-, -, rfl, h₄⟩ := isDiag_cons_iff.1 h
    refine isDiag_cons_iff.2 ⟨rfl, rfl, ?_, ?_⟩
    · simp [piece_dom]
    · have := ih h₄
      simpa [layers, piece_cod] using this

/-- The image of a web with its ends. -/
def web {s t : List S.Colour} (d : S.Web s t) : T.Web (F.word s) (F.word t) :=
  ⟨F.layers d.1, F.isWeb d.2⟩

/-- Images of whiskered layers. -/
theorem layers_whisk (l r : List S.Colour) (d : List S.Layer) :
    F.layers (whiskLayers l r d) = whiskLayers (F.word l) (F.word r) (F.layers d) := by
  simp [layers, whiskLayers, List.map_map, Function.comp_def]

/-- The image of an elementary move is one. -/
theorem isotopyMove {s t : List S.Colour} {x y : List S.Layer} (h : S.IsotopyMove s t x y) :
    T.IsotopyMove (F.word s) (F.word t) (F.layers x) (F.layers y) := by
  cases h with
  | exchange a p b p' c =>
    have := IsotopyMove.exchange (F.word a) (F.piece p) (F.word b) (F.piece p') (F.word c)
    simp only [piece_dom, piece_cod] at this
    simpa [layers] using this
  | zigzagLeft c =>
    have := IsotopyMove.zigzagLeft (S := T) (F.colour c)
    simpa [layers, piece, F.colour_dual] using this
  | zigzagRight c =>
    have := IsotopyMove.zigzagRight (S := T) (F.colour c)
    simpa [layers, piece, F.colour_dual] using this
  | turn v c t h =>
    have := IsotopyMove.turn (F.vertex v) (F.colour c) (F.word t)
      (by rw [F.legs_vertex, h, List.map_cons])
    simpa [layers, piece, F.colour_dual, F.turn_vertex] using this

/-- The images of webs one move apart are one move apart. -/
theorem isotopyStep {s t : List S.Colour} {d d' : S.Web s t} (h : IsotopyStep d d') :
    IsotopyStep (F.web d) (F.web d') := by
  obtain ⟨l, r, s', t', x, y, below, above, hm, hx, hy, hb, ha, e, e'⟩ := h
  refine ⟨F.word l, F.word r, F.word s', F.word t', F.layers x, F.layers y, F.layers below,
    F.layers above, F.isotopyMove hm, F.isWeb hx, F.isWeb hy, ?_, ?_, ?_, ?_⟩
  · simpa using F.isWeb hb
  · simpa using F.isWeb ha
  · rw [← layers_whisk]; simp [web, e, layers]
  · rw [← layers_whisk]; simp [web, e', layers]

/-- The images of isotopic webs are isotopic. -/
theorem isotopic {s t : List S.Colour} {d d' : S.Web s t} (h : Isotopic d d') :
    Isotopic (F.web d) (F.web d') := by
  induction h with
  | rel x y h => exact .rel _ _ (F.isotopyStep h)
  | refl x => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The image of a web up to isotopy. -/
def webClass {s t : List S.Colour} : S.WebClass s t → T.WebClass (F.word s) (F.word t) :=
  Quot.map F.web fun _ _ h => F.isotopyStep h

/-- A picture inside a web goes to a picture inside the image. -/
theorem contains {s t s' t' : List S.Colour} {d : S.Web s t} {w : S.Web s' t'}
    (h : Contains d w) : Contains (F.web d) (F.web w) := by
  obtain ⟨l, r, below, above, d', hb, ha, e, hi⟩ := h
  refine ⟨F.word l, F.word r, F.layers below, F.layers above, F.web d', ?_, ?_, ?_, F.isotopic hi⟩
  · simpa using F.isWeb hb
  · simpa using F.isWeb ha
  · rw [show (F.web w).1 = F.layers w.1 from rfl, ← layers_whisk]
    simp [web, e, layers]

end SignatureMap

variable {S : PlanarWebSignature} (f : S.Vertex → ℕ)

/-- The number that a piece adds. -/
def Piece.weight : S.Piece → ℕ
  | .vertex v => f v
  | _ => 0

/-- The total of a list of layers. -/
def weight (d : List S.Layer) : ℕ :=
  (d.map fun x => x.2.1.weight f).sum

variable {f}

/-- Isotopy keeps the total when turning keeps the number of every vertex. -/
theorem Isotopic.weight_eq (hf : ∀ v, f (S.turn v) = f v) {s t : List S.Colour}
    {d d' : S.Web s t} (h : Isotopic d d') : weight f d.1 = weight f d'.1 := by
  induction h with
  | rel x y h =>
    obtain ⟨l, r, s', t', u, w, below, above, hm, -, -, -, -, e, e'⟩ := h
    have key : weight f u = weight f w := by
      cases hm <;> simp [weight, Piece.weight, hf, add_comm]
    simp only [weight, e, e', whiskLayers, List.map_append, List.map_map, List.sum_append,
      Function.comp_def] at key ⊢
    rw [key]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A web has at least the total of a picture inside it. -/
theorem Contains.weight_le (hf : ∀ v, f (S.turn v) = f v) {s t s' t' : List S.Colour}
    {d : S.Web s t} {w : S.Web s' t'} (h : Contains d w) : weight f w.1 ≤ weight f d.1 := by
  obtain ⟨l, r, below, above, d', -, -, e, hi⟩ := h
  rw [hi.weight_eq hf]
  simp only [weight, e, whiskLayers, List.map_append, List.map_map, List.sum_append,
    Function.comp_def]
  omega

end Skein.PlanarWebSignature
