/-
Framed isotopy of tangles with named components and of coloured link diagrams.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Canon.FoamCategories.LinkDiagram

/-!
# Framed isotopy of tangles and of coloured diagrams

The library has framed isotopy twice: for framed tangles whose closed components have names, in
`FoamCat.FramedTangle.IsFramedIsotopic`, and for diagrams of links coloured by `1, …, n - 1`, in
`FoamCat.FramedIsotopic`.  A framed link with named components becomes a coloured diagram when
each component gets a colour.  Isotopic framed links give isotopic coloured diagrams, and when the
components have different colours the two notions have the same moves.

## Main definitions

* `SharedLemmasB.FramedIsotopies.mapLayer`: a layer with its labels mapped.
* `SharedLemmasB.FramedIsotopies.colour`: the coloured diagram of a framed link.

## Main results

* `SharedLemmasB.FramedIsotopies.framedIsotopic_colour`: isotopic framed links give isotopic
  coloured diagrams.
* `SharedLemmasB.FramedIsotopies.framedStep_colour_iff`: the moves of the two notions agree.
-/

universe u v

open FoamCat Diagram.Layered

namespace SharedLemmasB.FramedIsotopies

variable {Λ : Type u} {Λ' : Type v}

/-- The piece with its labels mapped. -/
def mapPiece (f : Λ → Λ') : Piece Λ PEmpty.{1} → Piece Λ' PEmpty.{1}
  | .inl e => e.elim
  | .inr (.inl x) => .cap (f x)
  | .inr (.inr (.inl x)) => .cup (f x)
  | .inr (.inr (.inr (x, y, o))) => .cross (f x) (f y) o

/-- The layer with its labels mapped. -/
def mapLayer (f : Λ → Λ') (l : Layer Λ PEmpty.{1}) : Layer Λ' PEmpty.{1} :=
  (l.1.map f, mapPiece f l.2.1, l.2.2.map f)

/-- Mapping the labels of a layer along a map with a left inverse can be undone. -/
theorem mapLayer_leftInverse {f : Λ → Λ'} {g : Λ' → Λ} (h : Function.LeftInverse g f) :
    Function.LeftInverse (mapLayer g) (mapLayer f) := by
  rintro ⟨a, e | x | x | ⟨x, y, o⟩, b⟩
  · exact e.elim
  all_goals simp [mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross, h.comp_eq_id, h _]

section Reversal

variable {τ : Λ → Λ} {τ' : Λ' → Λ'} {f : Λ → Λ'} (hf : ∀ x, f (τ x) = τ' (f x))

/-- Straight strands on the sides have their labels mapped too. -/
theorem map_whisker (f : Λ → Λ') (p q : List Λ) (M : List (Layer Λ PEmpty.{1})) :
    (M.map (Layer.whisker p q)).map (mapLayer f) =
      (M.map (mapLayer f)).map (Layer.whisker (p.map f) (q.map f)) := by
  simp [mapLayer, Layer.whisker, Function.comp_def]

include hf

/-- A map of labels that respects reversal maps the word below a piece. -/
theorem dom_mapPiece (g : Piece Λ PEmpty.{1}) :
    (mapPiece f g).dom τ' PEmpty.elim = (g.dom τ PEmpty.elim).map f := by
  obtain e | x | x | ⟨x, y, o⟩ := g
  · exact e.elim
  all_goals simp [mapPiece, Piece.dom, Piece.cap, Piece.cup, Piece.cross, hf]

/-- A map of labels that respects reversal maps the word above a piece. -/
theorem cod_mapPiece (g : Piece Λ PEmpty.{1}) :
    (mapPiece f g).cod τ' PEmpty.elim = (g.cod τ PEmpty.elim).map f := by
  obtain e | x | x | ⟨x, y, o⟩ := g
  · exact e.elim
  all_goals simp [mapPiece, Piece.cod, Piece.cap, Piece.cup, Piece.cross, hf]

/-- A diagram with mapped labels is a diagram. -/
theorem isPath_map : ∀ {L : List (Layer Λ PEmpty.{1})} {P Q : List Λ},
    IsPath τ PEmpty.elim PEmpty.elim P L Q →
      IsPath τ' PEmpty.elim PEmpty.elim (P.map f) (L.map (mapLayer f)) (Q.map f)
  | [], _, _, h => congrArg _ h
  | l :: _, _, _, ⟨e, h⟩ => by
    refine ⟨?_, ?_⟩
    · simp [e, mapLayer, Layer.dom, dom_mapPiece hf]
    · have : (mapLayer f l).cod τ' PEmpty.elim = (l.cod τ PEmpty.elim).map f := by
        simp [mapLayer, Layer.cod, cod_mapPiece hf]
      rw [this]
      exact isPath_map h

/-- The moves of regular isotopy are kept when the labels are mapped. -/
theorem move_map {M M' : List (Layer Λ PEmpty.{1})} (h : Move τ PEmpty.elim PEmpty.elim M M') :
    Move τ' PEmpty.elim PEmpty.elim (M.map (mapLayer f)) (M'.map (mapLayer f)) := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨-, e, -⟩
  · exact .inl ⟨mapPiece f g, mapPiece f h, m.map f, by
      simp [mapLayer, dom_mapPiece hf, cod_mapPiece hf], by
      simp [mapLayer, dom_mapPiece hf, cod_mapPiece hf]⟩
  · exact .inr (.inl ⟨f x, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨f x, by simp [mapLayer, mapPiece, Piece.cap, Piece.cup, hf], rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨f z, f x, o, by
      simp [mapLayer, mapPiece, Piece.cap, Piece.cross, hf], by
      simp [mapLayer, mapPiece, Piece.cap, Piece.cross, hf]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨f z, f x, o, by
      simp [mapLayer, mapPiece, Piece.cup, Piece.cross, hf], by
      simp [mapLayer, mapPiece, Piece.cup, Piece.cross, hf]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨f x, f y, o, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f x, f y, f z, o, rfl, rfl⟩))))))
  · exact e.elim

/-- The steps of regular isotopy are kept when the labels are mapped. -/
theorem step_map {ls ls' : List (Layer Λ PEmpty.{1})}
    (h : Step τ PEmpty.elim PEmpty.elim ls ls') :
    Step τ' PEmpty.elim PEmpty.elim (ls.map (mapLayer f)) (ls'.map (mapLayer f)) := by
  obtain ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ := h
  exact ⟨B.map (mapLayer f), C.map (mapLayer f), _, _, p.map f, q.map f, move_map hf hm,
    by simp only [List.map_append, map_whisker], by simp only [List.map_append, map_whisker]⟩

end Reversal

variable {n r : ℕ} (c : Option (Fin r) → Strand n)

/-- The coloured strand of a strand, for colours `c` of the components. -/
def colourStrand (x : TangleStrand r) : Strand n :=
  { c x.1 with forward := x.2 }

/-- Colouring respects the direction of a strand. -/
theorem colourStrand_reverse (x : TangleStrand r) :
    colourStrand c x.reverse = (colourStrand c x).reverse :=
  rfl

/-- **The coloured diagram** of a framed link whose components have the colours `c`.  A framed
link has no arcs, so the colour of `none` is not used. -/
def colour (T : FramedTangle r [] []) : LinkDiagram n :=
  ⟨T.layers.map (mapLayer (colourStrand c)), isPath_map (colourStrand_reverse c) T.isPath⟩

/-- A framed move of tangles becomes a framed move of coloured diagrams. -/
theorem framedStep_colour {ls ls' : List (TangleLayer r)} (h : TangleStep ls ls') :
    FramedStep (ls.map (mapLayer (colourStrand c))) (ls'.map (mapLayer (colourStrand c))) := by
  rcases h with h | ⟨B, C, M, M', p, q, ⟨x, o, rfl, rfl⟩, rfl, rfl⟩
  · exact .inl (step_map (colourStrand_reverse c) h)
  · exact .inr ⟨B.map (mapLayer _), C.map (mapLayer _), _, _, p.map (colourStrand c),
      q.map (colourStrand c), ⟨colourStrand c x, o, rfl, rfl⟩,
      by simp only [List.map_append, map_whisker]; rfl,
      by simp only [List.map_append, map_whisker]; rfl⟩

/-- **Isotopic framed links give isotopic coloured diagrams.** -/
theorem framedIsotopic_colour {T T' : FramedTangle r [] []} (h : T.IsFramedIsotopic T') :
    FramedIsotopic (colour c T) (colour c T') := by
  induction h with
  | rel T T' h => exact .rel _ _ (framedStep_colour c h)
  | refl T => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

variable {c}

/-- **The moves of the two notions agree**: when the components have different colours, a framed
move between the coloured diagrams of two framed links is a framed move between these links. -/
theorem framedStep_colour_iff (hc : Function.Injective fun i ↦ (c i).colour)
    {T T' : FramedTangle r [] []} :
    FramedStep (colour c T).1 (colour c T').1 ↔ TangleStep T.layers T'.layers := by
  refine ⟨fun h ↦ ?_, framedStep_colour c⟩
  let g : Strand n → TangleStrand r := fun s ↦
    (Function.invFun (fun i ↦ (c i).colour) s.colour, s.forward)
  have hg : Function.LeftInverse (mapLayer g) (mapLayer (colourStrand c)) :=
    mapLayer_leftInverse fun x ↦ Prod.ext (Function.leftInverse_invFun hc x.1) rfl
  have hr (s : Strand n) : g s.reverse = (g s).reverse := rfl
  have key (S : FramedTangle r [] []) : S.layers = (colour c S).1.map (mapLayer g) := by
    simp [colour, hg.comp_eq_id]
  rw [key T, key T']
  rcases h with h | ⟨B, C, M, M', p, q, ⟨x, o, rfl, rfl⟩, h₁, h₂⟩
  · exact .inl (step_map hr h)
  · rw [h₁, h₂]
    exact .inr ⟨B.map (mapLayer g), C.map (mapLayer g), _, _, p.map g, q.map g,
      ⟨g x, o, rfl, rfl⟩, by simp only [List.map_append, map_whisker]; rfl,
      by simp only [List.map_append, map_whisker]; rfl⟩

end SharedLemmasB.FramedIsotopies
