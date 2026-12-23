/-
Planar webs as parts of drawings of coloured graphs.
-/
import Canon.Lemmas.PlaneMaps.GraphPairing
import Canon.Skein.Spider.PlanarWeb
import Canon.CategoryTheory.Monoidal.Spherical.GraphPicture

/-!
# Planar webs as drawings of coloured graphs

The colours and vertices of planar webs may stand for the ends and the vertices of the drawings of
coloured graphs. Then a web is a part of a drawing, up to moves, and isotopic webs are the same
part.

## Main definitions

* `CategoryTheory.PivotalCategoryB.WebNames`: colours and vertices of webs as names for ends and
  vertices of drawings.
* `CategoryTheory.PivotalCategoryB.WebNames.value`: a web as a part of a drawing, up to moves.

## Main results

* `CategoryTheory.PivotalCategoryB.WebNames.value_eq_of_isotopic`
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets Skein
  Skein.PlanarWebSignature

universe t v u

namespace CategoryTheory.PivotalCategoryB

open GraphParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C}

/-- Equal pieces have equal values. -/
theorem inWord_pieceValue_congr {K : Empty → SignedCoupon obj} {y y' : DrawingPiece obj Empty}
    (e : y = y') {A B U W : List (L × Bool)} (h : A = U ++ (pieceDom K y ++ W))
    (h' : B = U ++ (pieceCod K y ++ W)) : inWord U W h h' (pieceValue K y) =
      inWord U W (e ▸ h) (e ▸ h') (pieceValue K y') := by
  subst e
  rfl

/-- A strand that turns first at a lowest point on its left. -/
theorem zagzig_pieceValue (K : Empty → SignedCoupon obj) (x : L) (b : Bool)
    {A M : List (L × Bool)} (h : A = [] ++ ([] ++ [(x, b)]))
    (h₁ : M = [] ++ ([(x, b), (x, !b)] ++ [(x, b)]))
    (h₂ : M = [(x, b)] ++ ([(x, !b), (x, !!b)] ++ [])) (h₃ : A = [(x, b)] ++ ([] ++ [])) :
    inWord [] [(x, b)] h h₁ (pieceValue K (.inr (.inl (x, b, false)))) ≫
      inWord [(x, b)] [] h₂ h₃ (pieceValue K (.inr (.inl (x, !b, true)))) = 𝟙 _ := by
  subst h h₁
  cases b
  · exact (graphPairing K).zag (x, true)
  · exact (graphPairing K).zag (x, false)

/-- A strand that turns first at a lowest point on its right. -/
theorem zigzag_pieceValue (K : Empty → SignedCoupon obj) (x : L) (b : Bool)
    {A M : List (L × Bool)} (h : A = [(x, b)] ++ ([] ++ []))
    (h₁ : M = [(x, b)] ++ ([(x, !b), (x, !!b)] ++ []))
    (h₂ : M = [] ++ ([(x, b), (x, !b)] ++ [(x, b)])) (h₃ : A = [] ++ ([] ++ [(x, b)])) :
    inWord [(x, b)] [] h h₁ (pieceValue K (.inr (.inl (x, !b, false)))) ≫
      inWord [] [(x, b)] h₂ h₃ (pieceValue K (.inr (.inl (x, b, true)))) = 𝟙 _ := by
  subst h h₂
  cases b
  · exact (graphPairing K).zig (x, false)
  · exact (graphPairing K).zig (x, true)

/-- A vertex with its first end bent over to the last place. -/
theorem bend_pieceValue (K : Empty → SignedCoupon obj) (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) {M M' B : List (L × Bool)}
    (h₀ : [] = [] ++ ([] ++ [])) (h₁ : M = [] ++ ([(x, !b), (x, !!b)] ++ []))
    (h₂ : M = [(x, !b)] ++ ([] ++ [(x, b)]))
    (h₃ : M' = [(x, !b)] ++ (((x, b) :: l) ++ [(x, b)]))
    (h₄ : M' = [] ++ ([(x, !b), (x, !!b)] ++ (l ++ [(x, b)])))
    (h₅ : B = [] ++ ([] ++ (l ++ [(x, b)]))) (h₆ : B = [] ++ ((l ++ [(x, b)]) ++ [])) :
    inWord [] [] h₀ h₁ (pieceValue K (.inr (.inl (x, !b, false)))) ≫
        inWord [(x, !b)] [(x, b)] h₂ h₃ (pieceValue K (.inl ⟨(x, b) :: l, φ⟩)) ≫
          inWord [] (l ++ [(x, b)]) h₄ h₅ (pieceValue K (.inr (.inl (x, !b, true)))) =
      inWord [] [] h₀ h₆ (pieceValue K (.inl (turnStar K ⟨(x, b) :: l, φ⟩))) := by
  subst h₂ h₃ h₅
  have h := (layersValue_pieceValue K (bendVertex K x b l φ)).trans ((wordPart_congr fun D D' h =>
    .inr (.inr (.inr (.inl ⟨x, b, l, φ, h⟩)))).trans
      (layersValue_pieceValue K (vertexLayer K (l ++ [(x, b)]) _)).symm)
  exact (congrArg (· ≫ _) (Category.id_comp _).symm).trans
    ((Category.assoc _ _ _).symm.trans (h.trans (Category.id_comp _)))

/-- Colours and vertices of planar webs as names for the ends and the vertices of drawings. -/
structure WebNames (K : Empty → SignedCoupon obj) where
  /-- The colours and vertices. -/
  sig : PlanarWebSignature
  /-- The end with a given name. -/
  letter : sig.Colour → L × Bool
  /-- Different names stand for different ends. -/
  letter_injective : Function.Injective letter
  /-- The dual colour stands for the opposite end. -/
  letter_dual : ∀ c, letter (sig.dual c) = oppositeEnd (letter c)
  /-- The vertex with a given name. -/
  star : sig.Vertex → Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))
  /-- The ends of a vertex are those of its legs. -/
  fst_star : ∀ v, (star v).1 = (sig.legs v).map letter
  /-- A turned name stands for the turned vertex. -/
  star_turn : ∀ v, star (sig.turn v) = turnStar K (star v)

namespace WebNames

variable {K : Empty → SignedCoupon obj} (N : WebNames K)

/-- The piece of a drawing with a given name. -/
def piece : N.sig.Piece → DrawingPiece obj Empty
  | .cup c => .inr (.inl ((N.letter c).1, (N.letter c).2, false))
  | .cap c => .inr (.inl ((N.letter c).1, (N.letter c).2, true))
  | .vertex v => .inl (N.star v)

/-- The ends below a piece. -/
theorem pieceDom_piece : ∀ p : N.sig.Piece, pieceDom K (N.piece p) = p.dom.map N.letter
  | .cup _ => rfl
  | .cap c => by simp [piece, pieceDom, Piece.dom, N.letter_dual]
  | .vertex _ => rfl

/-- The ends above a piece. -/
theorem pieceCod_piece : ∀ p : N.sig.Piece, pieceCod K (N.piece p) = p.cod.map N.letter
  | .cup c => by simp [piece, pieceCod, Piece.cod, N.letter_dual]
  | .cap _ => rfl
  | .vertex v => N.fst_star v

/-- The highest point of the opposite end. -/
theorem piece_cap_dual (c : N.sig.Colour) : N.piece (.cap (N.sig.dual c)) =
    .inr (.inl ((N.letter c).1, !(N.letter c).2, true)) := by
  simp [piece, N.letter_dual]

/-- The lowest point of the opposite end. -/
theorem piece_cup_dual (c : N.sig.Colour) : N.piece (.cup (N.sig.dual c)) =
    .inr (.inl ((N.letter c).1, !(N.letter c).2, false)) := by
  simp [piece, N.letter_dual]

/-- A web as a part of a drawing, up to moves. -/
def value : ∀ (d : List N.sig.Layer) (s t : List N.sig.Colour), N.sig.IsWeb s t d →
    (listObj (strand K) (s.map N.letter) ⟶ listObj (strand K) (t.map N.letter))
  | [], _, _, h => (castIso _ (congrArg (List.map N.letter) h)).hom
  | x :: d, _, t, h =>
    inWord (L' := (x.1 ++ x.2.1.cod ++ x.2.2).map N.letter) (x.1.map N.letter)
      (x.2.2.map N.letter) (by rw [h.2.2.1, N.pieceDom_piece]; simp)
      (by rw [N.pieceCod_piece]; simp) (pieceValue K (N.piece x.2.1)) ≫ value d _ t h.2.2.2

variable {N} {d e : List N.sig.Layer} {r s t w : List N.sig.Colour}

/-- A web on top of another. -/
theorem value_append (hd : N.sig.IsWeb s t d) (he : N.sig.IsWeb t w e) :
    N.value (d ++ e) s w (hd.append he) = N.value d s t hd ≫ N.value e t w he := by
  induction d generalizing s with
  | nil =>
    obtain rfl : s = t := hd
    simp [value]
  | cons x d ih =>
    exact (congrArg (_ ≫ ·) (ih hd.2.2.2)).trans (Category.assoc _ _ _).symm

/-- A web read from a word with another spelling. -/
theorem value_cast {s' : List N.sig.Colour} (h : s = s') (hd : N.sig.IsWeb s t d)
    (hd' : N.sig.IsWeb s' t d) : N.value d s t hd =
      (castIso _ (congrArg (List.map N.letter) h)).hom ≫ N.value d s' t hd' := by
  subst h
  simp

/-- The words around the layers of a web between vertical strands. -/
theorem map_whisk (N : WebNames K) (l r s : List N.sig.Colour) :
    (l ++ s ++ r).map N.letter = l.map N.letter ++ (s.map N.letter ++ r.map N.letter) := by
  simp

/-- A web between vertical strands. -/
theorem value_whisk (l r : List N.sig.Colour) (hd : N.sig.IsWeb s t d)
    (h : N.sig.IsWeb (l ++ s ++ r) (l ++ t ++ r) (whiskLayers l r d)) :
    N.value (whiskLayers l r d) _ _ h = inWord (l.map N.letter) (r.map N.letter)
      (N.map_whisk l r s) (N.map_whisk l r t) (N.value d s t hd) := by
  induction d generalizing s with
  | nil =>
    obtain rfl : s = t := hd
    exact (inWord_castIso _ _ _ _ _).symm
  | cons x d ih =>
    have h₁ : l ++ x.1 ++ x.2.1.cod ++ (x.2.2 ++ r) = l ++ (x.1 ++ x.2.1.cod ++ x.2.2) ++ r := by
      simp
    have h₂ : N.sig.IsWeb (l ++ (x.1 ++ x.2.1.cod ++ x.2.2) ++ r) (l ++ t ++ r)
        (whiskLayers l r d) := h₁ ▸ h.2.2.2
    refine (congrArg (_ ≫ ·) ((value_cast h₁ h.2.2.2 h₂).trans
      (congrArg (_ ≫ ·) (ih hd.2.2.2 h₂)))).trans ?_
    refine Eq.trans ?_ (inWord_of_comp _ _ _ _ _ _).symm
    rw [inWord_nest, ← Category.assoc, inWord_comp_castIso]
    exact inWord_comp_congr _ _ (N.map_whisk l r _) List.map_append List.map_append rfl rfl
      _ _ _ _ _ _ _ _ _ _

/-- A move of webs does not change the part of the drawing. -/
theorem value_eq_of_isotopyMove (h : N.sig.IsotopyMove s t d e) (hd : N.sig.IsWeb s t d)
    (he : N.sig.IsWeb s t e) : N.value d s t hd = N.value e s t he := by
  cases h with
  | exchange a p b p' c =>
    simp only [value, inWord_comp_castIso]
    refine (inWord_swap _ _ (b.map N.letter) (by simp [N.pieceCod_piece])
      (by simp [N.pieceDom_piece]) _ _ _ _ _ _).trans ?_
    exact inWord_comp_congr _ _ (by simp [N.pieceDom_piece, N.pieceCod_piece])
      (by simp [N.pieceDom_piece]) rfl rfl (by simp [N.pieceCod_piece]) _ _ _ _ _ _ _ _ _ _
  | zigzagLeft c =>
    simp only [value, inWord_comp_castIso, castIso_refl, Iso.refl_hom]
    rw [inWord_pieceValue_congr (N.piece_cap_dual c)]
    exact zagzig_pieceValue K _ _ _ _ _ _
  | zigzagRight c =>
    simp only [value, inWord_comp_castIso, castIso_refl, Iso.refl_hom]
    rw [inWord_pieceValue_congr (N.piece_cup_dual c)]
    exact zigzag_pieceValue K _ _ _ _ _ _
  | turn v c t h =>
    obtain ⟨φ, hφ⟩ : ∃ φ, N.star v = ⟨N.letter c :: t.map N.letter, φ⟩ := by
      have h' := N.fst_star v
      rw [h] at h'
      generalize N.star v = w at h'
      obtain ⟨_, φ⟩ := w
      subst h'
      exact ⟨φ, rfl⟩
    have h₁ : N.piece (.vertex v) = .inl ⟨_, φ⟩ := congrArg Sum.inl hφ
    have h₂ : N.piece (.vertex (N.sig.turn v)) = .inl (turnStar K ⟨_, φ⟩) :=
      congrArg Sum.inl ((N.star_turn v).trans (congrArg _ hφ))
    simp only [value, inWord_comp_castIso]
    rw [inWord_pieceValue_congr (N.piece_cup_dual c), inWord_pieceValue_congr (N.piece_cap_dual c),
      inWord_pieceValue_congr h₁, inWord_pieceValue_congr h₂]
    simp only [List.map_append, List.map_cons, List.map_nil, N.letter_dual]
    exact bend_pieceValue K _ _ _ φ _ _ _ _ _ _ _

/-- A step of an isotopy does not change the part of the drawing. -/
theorem value_eq_of_isotopyStep {d d' : N.sig.Web s t} (h : IsotopyStep d d') :
    N.value d.1 s t d.2 = N.value d'.1 s t d'.2 := by
  obtain ⟨l, r, s', t', x, y, below, above, hm, hx, hy, hb, ha, e, e'⟩ := h
  have key : ∀ {z : List N.sig.Layer} (hz : N.sig.IsWeb s' t' z) {f : List N.sig.Layer}
      (hf : N.sig.IsWeb s t f) (_ : f = below ++ whiskLayers l r z ++ above), N.value f s t hf =
        (N.value below _ _ hb ≫ inWord (l.map N.letter) (r.map N.letter) (N.map_whisk l r s')
          (N.map_whisk l r t') (N.value z _ _ hz)) ≫ N.value above _ _ ha := by
    rintro z hz _ hf rfl
    have hw : N.sig.IsWeb (l ++ s' ++ r) (l ++ t' ++ r) (whiskLayers l r z) := hz.whisk l r
    rw [← value_whisk l r hz hw, ← value_append hb hw, ← value_append (hb.append hw) ha]
  rw [key hx d.2 e, key hy d'.2 e', value_eq_of_isotopyMove hm hx hy]

/-- **Isotopic webs are the same part of a drawing**, up to moves. -/
theorem value_eq_of_isotopic {d d' : N.sig.Web s t} (h : Isotopic d d') :
    N.value d.1 s t d.2 = N.value d'.1 s t d'.2 := by
  induction h with
  | rel _ _ h => exact value_eq_of_isotopyStep h
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end WebNames

end CategoryTheory.PivotalCategoryB
