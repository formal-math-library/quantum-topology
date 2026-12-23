/-
The planar picture of a word of simple tangles.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Basic
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.CrossingTurn
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.PictureAttach

/-!
# The planar picture of a word of simple tangles

A word of simple tangles from the empty row presents the value of a planar picture in the category
of ribbon graphs. The nodes of the picture are the crossings and the vertices of the word and its
closed components without crossings, and its legs are the ends of the row that is reached. Names at
the ends of the nodes and at the legs tell which of them are joined.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.PictureNode`: the nodes, with names at their ends.
* `RefinedNotions.TrivalentIsotopy.IsPictured`: a word presents the value of a picture.

## Main results

* `IsPictured.cup`, `IsPictured.cap`, `IsPictured.circle`, `IsPictured.vertex`, `IsPictured.cross`:
  the picture of a word is continued by a simple tangle.
* `IsPictured.isotopic`: two words with one picture are isotopic.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Autonomous BordismPresentation.StringNets
open Published3 Diagram.Layered Published3.RibbonGraphCat

/-- A node of the picture of a trivalent tangle, with names at its ends. -/
inductive PictureNode (κ : Type*) : Type _
  /-- A crossing of two strands of the colours `a` and `b` that are directed upwards. The strand `a`
  arrives on the left and passes over when `s` holds. The names of the arriving ends are `x`, `y`,
  those of the leaving ends `x'`, `y'`. -/
  | crossing (a b : Label) (s : Bool) (x y x' y' : κ)
  /-- A vertex with the names of its legs. -/
  | vertex (v : Vertex) (k : WFoamB.Leg → κ)
  /-- A closed component without crossings, of the colour `a`, cut open at one point. -/
  | circle (a : Label) (k : κ)

namespace PictureNode

variable {κ κ' : Type*}

/-- The ends of a node in their clockwise order, with their names. -/
def ends : PictureNode κ → List (TangleEnd Label × κ)
  | crossing a b _ x y x' y' => [((b, false), y), ((a, false), x), ((b, true), y'), ((a, true), x')]
  | vertex v k => [((.edge, v.away 0), k 0), ((.edge, v.away 2), k 2), ((.edge, v.away 1), k 1)]
  | circle a k => [((a, false), k), ((a, true), k)]

/-- A vertex as a morphism from its strand below to its strands above. -/
def vertexHom (v : Vertex) : listObj (strandObj Vertex.bot Vertex.top) v.bot ⟶
    listObj (strandObj Vertex.bot Vertex.top) v.top :=
  wordHom ⟨[([], .node v, [])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.node]⟩

/-- The value of a node. -/
def value : ∀ v : PictureNode κ, listObj (strandObj Vertex.bot Vertex.top) [] ⟶
    listObj (strandObj Vertex.bot Vertex.top) (v.ends.map Prod.fst)
  | crossing a b s _ _ _ _ =>
    (ribbonPairing Vertex.bot Vertex.top).unbend (crossHom _ _ (a, true) (b, true) s)
  | vertex v _ => (ribbonPairing Vertex.bot Vertex.top).unbend (vertexHom v) ≫
      (castIso _ (by simp [ends, revFlip, Vertex.bot, Vertex.top, TangleEnd.flip])).hom
  | circle a _ => (ribbonPairing Vertex.bot Vertex.top).unit (a, true)

/-- A node with other names. -/
def map (σ : κ → κ') : PictureNode κ → PictureNode κ'
  | crossing a b s x y x' y' => crossing a b s (σ x) (σ y) (σ x') (σ y')
  | vertex v k => vertex v (σ ∘ k)
  | circle a k => circle a (σ k)

/-- A node with other names has the same value. -/
theorem isTurnedNode_map (σ : κ → κ') (v : PictureNode κ) :
    (ribbonPairing Vertex.bot Vertex.top).IsTurnedNode ends ends value value σ v (v.map σ) := by
  refine ⟨[], (v.map σ).ends, rfl, ?_, ?_, ?_⟩
  · cases v <;> rfl
  · cases v <;> rfl
  · refine (congrArg (· ≫ _) (LetterPairing.turn_nil _ _ _ _ _)).trans ?_
    rw [Category.assoc, castIso_hom_trans]
    cases v <;> exact Category.comp_id _

end PictureNode

variable {κ κ' : Type*}

/-- The crossing of the strands `a` and `b`, of which `a` arrives on the left and passes over when
`o` holds, with the names `x`, `y` of the lower and `x'`, `y'` of the upper ends. -/
def PictureNode.cross : TangleEnd Label → TangleEnd Label → Bool → κ → κ → κ → κ → PictureNode κ
  | (i, true), (j, true), o, x, y, x', y' => crossing i j o x y x' y'
  | (i, false), (j, true), o, x, y, x', y' => crossing j i (!o) y x' y' x
  | (i, false), (j, false), o, x, y, x', y' => crossing i j o x' y' x y
  | (i, true), (j, false), o, x, y, x', y' => crossing j i (!o) y' x y x'

/-- A crossing read from its lower right end on. -/
theorem PictureNode.exists_turnNode_cross (a b : TangleEnd Label) (o : Bool) (x y x' y' : κ) :
    ∃ (U V : List (TangleEnd Label × κ)) (e : (cross a b o x y x' y').ends = U ++ V)
      (g : (V ++ U).map Prod.fst = revFlip TangleEnd.flip [a, b] ++ [b, a]),
      V ++ U = revKeyed TangleEnd.flip [(a, x), (b, y)] ++ [(b, y'), (a, x')] ∧
      (ribbonPairing Vertex.bot Vertex.top).bend [a, b] g
        ((ribbonPairing Vertex.bot Vertex.top).turnNode ends value e) = crossHom _ _ a b o := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  cases a <;> cases b
  · refine ⟨[_, _], [_, _], rfl, rfl, rfl, ?_⟩
    refine (congrArg _ (turn_crossHom₂ i j o)).trans ?_
    exact LetterPairing.bend_unbend _ rfl _
  · refine ⟨[_], [_, _, _], rfl, rfl, rfl, ?_⟩
    refine (congrArg _ (turn_crossHom₁ j i !o)).trans ?_
    rw [Bool.not_not]
    exact LetterPairing.bend_unbend _ rfl _
  · refine ⟨[_, _, _], [_], rfl, rfl, rfl, ?_⟩
    refine (congrArg _ (turn_crossHom₃ j i !o)).trans ?_
    rw [Bool.not_not]
    exact LetterPairing.bend_unbend _ rfl _
  · refine ⟨[], [_, _, _, _], rfl, rfl, rfl, ?_⟩
    refine (congrArg _ (LetterPairing.turn_nil _ _ _ _ _)).trans ?_
    exact (congrArg _ (Category.comp_id _)).trans (LetterPairing.bend_unbend _ rfl _)

/-- The word `w` of simple tangles presents the value of a planar picture with the nodes `T` and the
legs `l`. -/
def IsPictured (w : List (SimpleTangle Label Vertex)) (T : Multiset (PictureNode κ))
    (l : List (TangleEnd Label × κ)) : Prop :=
  ∃ c : listObj (strandObj Vertex.bot Vertex.top) [] ⟶
      listObj (strandObj Vertex.bot Vertex.top) (l.map Prod.fst), HasWord c w ∧
    (ribbonPairing Vertex.bot Vertex.top).IsPicture PictureNode.ends PictureNode.value T l _ c

namespace IsPictured

variable {w : List (SimpleTangle Label Vertex)} {T : Multiset (PictureNode κ)}
  {A B : List (TangleEnd Label × κ)}

/-- The empty word. -/
theorem nil : IsPictured [] (0 : Multiset (PictureNode κ)) [] :=
  ⟨_, .id _, .nil⟩

/-- A minimum is a new strand. -/
theorem cup (h : IsPictured w T (A ++ B)) (a : TangleEnd Label) {k : κ}
    (hk : k ∉ pictureKeys PictureNode.ends T (A ++ B)) :
    IsPictured (w ++ [(A.map Prod.fst, .cup a, B.map Prod.fst)]) T
      (A ++ ([(a, k), (a.flip, k)] ++ B)) := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := h.insertAt (L' := (A ++ ([(a, k), (a.flip, k)] ++ B)).map Prod.fst)
    ribbonPairing_isCyclic (.arc a.flip k)
    (Multiset.disjoint_right.2 (by simpa [pictureKeys] using hk)) (by simp)
    (by simp [TangleEnd.flip_flip])
  refine ⟨_, (hc.comp ((hasWord_unit a.flip).inWord _ _ _ _)).copy ?_,
    h1.congr (by simp) (by simp [TangleEnd.flip_flip]) rfl (Category.comp_id _)⟩
  simp [Layer.whisker, TangleEnd.flip_flip]

/-- A maximum joins two strands with different names. -/
theorem cap {a : TangleEnd Label} {k k' : κ}
    (h : IsPictured w T (A ++ ([(a.flip, k), (a, k')] ++ B))) (hk : k ≠ k') {σ : κ → κ'}
    (hσ : σ k = σ k') (hσ' : Set.InjOn σ {j | j ≠ k}) :
    IsPictured (w ++ [(A.map Prod.fst, .cap a, B.map Prod.fst)]) (T.map (PictureNode.map σ))
      (mapKeys σ (A ++ B)) := by
  obtain ⟨c, hc, h⟩ := h
  have hf : a.flip.flip = a := TangleEnd.flip_flip a
  have h1 := (h.congr (l' := A ++ ([(a.flip, k), (a.flip.flip, k')] ++ B)) rfl (by rw [hf]) rfl
    rfl).contractAt (L' := (mapKeys σ (A ++ B)).map Prod.fst) ribbonPairing_isCyclic hk
      (s' := T.map (PictureNode.map σ)) (N' := PictureNode.ends) (f' := PictureNode.value)
      (Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun v _ =>
        PictureNode.isTurnedNode_map σ v)) hσ hσ' (by simp [hf]) (by simp)
  refine ⟨_, ((hc.comp (.castIso _)).comp ((hasWord_counit a.flip).inWord _ _ _ _)).copy ?_, h1⟩
  simp [Layer.whisker, hf]

/-- A maximum closes a component without crossings. -/
theorem circle {a : TangleEnd Label} {k : κ}
    (h : IsPictured w T (A ++ ([(a.flip, k), (a, k)] ++ B))) :
    IsPictured (w ++ [(A.map Prod.fst, .cap a, B.map Prod.fst)]) (.circle a.1 k ::ₘ T)
      (A ++ B) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨U, V, e, g, e', h1⟩ : ∃ (U V : List (TangleEnd Label × κ))
      (e : (PictureNode.circle a.1 k).ends = U ++ V)
      (g : (V ++ U).map Prod.fst = revFlip TangleEnd.flip [a.flip, a] ++ []),
      V ++ U = revKeyed TangleEnd.flip [(a.flip, k), (a, k)] ++ [] ∧
      (ribbonPairing Vertex.bot Vertex.top).bend [a.flip, a] g
        ((ribbonPairing Vertex.bot Vertex.top).turnNode PictureNode.ends PictureNode.value e) =
          wordHom ⟨[([], .cap a, [])], by
            simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap]⟩ := by
    obtain ⟨i, b⟩ := a
    cases b
    · exact ⟨[_], [_], rfl, rfl, rfl, (congrArg _ (turn_unit i)).trans (bend_unit _ _)⟩
    · exact ⟨[], [_, _], rfl, rfl, rfl, (congrArg _ ((LetterPairing.turn_nil _ _ _ _ _).trans
        (Category.comp_id _))).trans (bend_unit _ _)⟩
  have h2 := isPicture_attach ribbonPairing_isCyclic e (M' := []) (L' := (A ++ B).map Prod.fst) e' h
    (by simp) (by simp) (by simp) (by simp) g
  refine ⟨_, (hc.comp (HasWord.inWord (w := [([], .cap a, [])]) _ _ _ _ ?_)).copy ?_, h2⟩
  · exact h1 ▸ hasWord_wordHom _
  · simp [Layer.whisker]

/-- A vertex is put on a strand. -/
theorem vertex {v : Vertex} {k : WFoamB.Leg → κ}
    (h : IsPictured w T (A ++ ([((.edge, !v.away 0), k 0)] ++ B))) (hk : k 2 ≠ k 1)
    (h1 : k 1 ∉ pictureKeys PictureNode.ends T (A ++ ([((.edge, !v.away 0), k 0)] ++ B)))
    (h2 : k 2 ∉ pictureKeys PictureNode.ends T (A ++ ([((.edge, !v.away 0), k 0)] ++ B))) :
    IsPictured (w ++ [(A.map Prod.fst, .node v, B.map Prod.fst)]) (.vertex v k ::ₘ T)
      (A ++ ([((.edge, v.away 2), k 2), ((.edge, v.away 1), k 1)] ++ B)) := by
  obtain ⟨c, hc, h⟩ := h
  have g : ((PictureNode.vertex v k).ends ++ []).map Prod.fst = revFlip TangleEnd.flip v.bot ++
      v.top := by simp [PictureNode.ends, revFlip, Vertex.bot, Vertex.top, TangleEnd.flip]
  have h3 := isPicture_attach ribbonPairing_isCyclic (v := PictureNode.vertex v k) (U := [])
    (M' := [((.edge, v.away 2), k 2), ((.edge, v.away 1), k 1)])
    (L' := (A ++ ([((Label.edge, v.away 2), k 2), ((.edge, v.away 1), k 1)] ++ B)).map Prod.fst) rfl
    (by simp [revKeyed, TangleEnd.flip]) h (by simpa using hk)
    (by simpa using ⟨h2, h1⟩) (by simp) (by simp) g
  have h4 : (ribbonPairing Vertex.bot Vertex.top).bend v.bot g
      ((ribbonPairing Vertex.bot Vertex.top).turnNode PictureNode.ends PictureNode.value
        (v := PictureNode.vertex v k) (U := []) rfl) = PictureNode.vertexHom v := by
    refine (congrArg _ (LetterPairing.turn_nil _ _ _ _ _)).trans ?_
    rw [PictureNode.value, Category.assoc, castIso_hom_trans, LetterPairing.bend_castIso]
    exact LetterPairing.bend_unbend _ rfl _
  refine ⟨_, (hc.comp (HasWord.inWord (w := [([], .node v, [])]) _ _ _ _ ?_)).copy ?_, h3⟩
  · exact h4 ▸ hasWord_wordHom _
  · simp [Layer.whisker]

/-- Two neighbouring strands cross. -/
theorem cross {a b : TangleEnd Label} {x y x' y' : κ}
    (h : IsPictured w T (A ++ ([(a, x), (b, y)] ++ B))) (o : Bool) (hk : y' ≠ x')
    (hx : x' ∉ pictureKeys PictureNode.ends T (A ++ ([(a, x), (b, y)] ++ B)))
    (hy : y' ∉ pictureKeys PictureNode.ends T (A ++ ([(a, x), (b, y)] ++ B))) :
    IsPictured (w ++ [(A.map Prod.fst, .cross a b o, B.map Prod.fst)])
      (.cross a b o x y x' y' ::ₘ T) (A ++ ([(b, y'), (a, x')] ++ B)) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨U, V, e, g, e', h1⟩ := PictureNode.exists_turnNode_cross a b o x y x' y'
  have h2 := isPicture_attach ribbonPairing_isCyclic e (M' := [(b, y'), (a, x')])
    (L' := (A ++ ([(b, y'), (a, x')] ++ B)).map Prod.fst) e' h (by simpa using hk)
    (by simpa using ⟨hy, hx⟩) (by simp) (by simp) g
  refine ⟨_, (hc.comp (HasWord.inWord (w := [([], .cross a b o, [])]) _ _ _ _ ?_)).copy ?_, h2⟩
  · exact h1 ▸ hasWord_crossHom a b o
  · simp [Layer.whisker]

/-- The names are changed, and different ones stay different. -/
theorem rename {l : List (TangleEnd Label × κ)} (h : IsPictured w T l) {σ : κ → κ'}
    (hσ : Set.InjOn σ {k | k ∈ pictureKeys PictureNode.ends T l}) :
    IsPictured w (T.map (PictureNode.map σ)) (mapKeys σ l) := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := h.map (s' := T.map (PictureNode.map σ)) (N' := PictureNode.ends)
    (f' := PictureNode.value) ribbonPairing_isCyclic (Multiset.rel_map_right.2
      (Multiset.rel_refl_of_refl_on fun v _ => PictureNode.isTurnedNode_map σ v)) hσ
  exact ⟨_, (hc.comp (.castIso (map_fst_mapKeys σ l).symm)).copy (List.append_nil w),
    h1.congr rfl rfl _ rfl⟩

/-- Two words with one picture are isotopic. -/
theorem isotopic {t : List (TangleEnd Label)} {w w' : Picture [] t}
    {l : List (TangleEnd Label × κ)} (h : IsPictured w.1 T l) (h' : IsPictured w'.1 T l) :
    w.Isotopic w' := by
  obtain ⟨c, ⟨hw, hc⟩, h⟩ := h
  obtain ⟨c', ⟨hw', hc'⟩, h'⟩ := h'
  have e : SlicedTangle.Isotopic _ _ :=
    Quotient.exact ((hc.symm.trans (ribbonPicture_unique h h')).trans hc')
  clear hc hc'
  generalize (listObj (strandObj Vertex.bot Vertex.top) (l.map Prod.fst)).ends = r at hw hw' e
  obtain rfl := SlicedWord.isPath_unique hw w.2
  exact e

end IsPictured

end RefinedNotions.TrivalentIsotopy
