/-
A full turn of a part of a graph on the sphere.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Carry
import Canon.Lemmas.PlaneMaps.GraphPairing
import Canon.Lemmas.PlaneMaps.Turned
import Canon.Lemmas.PlaneMaps.VertexTurn

/-!
# A full turn of a part of a graph

In the monoidal category of the parts of graphs on the sphere a full turn does not change a part of
a graph: the turning points slide round the other strands, and a vertex with all its edges carried
round is the vertex with its vector turned all the way round.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_turn_vertex`: a vertex with its first edges carried round.
* `CategoryTheory.PivotalCategoryB.graphPairing_isCyclic`: a full turn changes nothing.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets
  CategoryTheory.PivotalCategoryB.GraphParts

universe w t v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

/-- A vertex with its first edge carried round is a vertex with the turned vector. -/
theorem turn_singleton_vertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    (graphPairing K).turn [(x, b)] l rfl rfl (pieceValue K (.inl ⟨(x, b) :: l, φ⟩)) =
      pieceValue K (.inl ⟨l ++ [(x, b)], (denote K).map (bendVertex K x b l φ)⟩) := by
  refine (layersValue_bendVertex (hasTurnValues_pieceValue K) x b l φ).symm.trans ?_
  refine Eq.trans ?_ (layersValue_vertexLayer _ _)
  refine (layersValue_pieceValue K _).trans (Eq.trans ?_ (layersValue_pieceValue K _).symm)
  exact wordPart_congr fun _ _ h => .inr (.inr (.inr (.inl ⟨x, b, l, φ, h⟩)))

/-- A vertex with its first edges carried round is a vertex with the turned vector. -/
theorem exists_turn_vertex : ∀ (U W : List (L × Bool)) {a a' : List (L × Bool)} (h : a = U ++ W)
    (h' : a' = W ++ U) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)),
    ∃ ψ : 𝟙_ C ⟶ rowObj (endRow obj a'),
      (graphPairing K).turn U W h h' (pieceValue K (.inl ⟨a, φ⟩)) = pieceValue K (.inl ⟨a', ψ⟩) ∧
        StringNet.turnList (signedEnd obj) U W h h' (φ ≫ (wordIso obj a).inv) =
          ψ ≫ (wordIso obj a').inv
  | [], W, a, a', h, h', φ => by
    obtain rfl : a' = a := by simp [h, h']
    refine ⟨φ, ?_, StringNet.turnList_nil _ _ _ _ _⟩
    exact ((graphPairing K).turn_nil W h h' _).trans (Category.comp_id _)
  | (x, b) :: U, W, a, a', h, h', φ => by
    subst h
    obtain ⟨ψ, h₁, h₂⟩ := exists_turn_vertex U (W ++ [(x, b)]) (a := (U ++ W) ++ [(x, b)])
      (a' := a') (by simp) (by simp [h']) ((denote K).map (bendVertex K x b (U ++ W) φ))
    refine ⟨ψ, Eq.trans ?_ h₁, Eq.trans ?_ h₂⟩
    · exact ((graphPairing K).turn_append (U := [(x, b)]) (V := U) (W := W) rfl rfl (by simp)
        (by simp [h']) rfl h' _).symm.trans (congrArg _ (turn_singleton_vertex K x b (U ++ W) φ))
    · exact (StringNet.turnList_trans (signedEnd obj) [(x, b)] U W rfl rfl (by simp)
        (by simp [h']) rfl h' _).symm.trans (congrArg _ (turnList_bendVertex K x b (U ++ W) φ))

/-- A vertex with all its edges carried round is the vertex. -/
theorem turn_vertex (a : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    (graphPairing K).turn a [] (List.append_nil a).symm rfl (pieceValue K (.inl ⟨a, φ⟩)) =
      pieceValue K (.inl ⟨a, φ⟩) := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_turn_vertex K a [] (List.append_nil a).symm rfl φ
  have h₃ := StringNet.turnList_turnList (signedEnd obj) [] a rfl (List.append_nil a).symm
    (φ ≫ (wordIso obj a).inv)
  rw [StringNet.turnList_nil] at h₃
  rw [h₁, (cancel_mono _).1 (h₃.symm.trans h₂)]
  rfl

/-- The pieces of drawings slide round the other strands. -/
theorem slides_pieceValue [IsEmpty X] : ∀ x : DrawingPiece obj X,
    (graphPairing K).Slides (pieceValue K x)
  | .inl ⟨a, φ⟩ => LetterPairing.slides_of_turn (turn_vertex K a φ)
  | .inr (.inl (x, i, true)) => (graphPairing K).slides_counit (x, i)
  | .inr (.inl (x, true, false)) => (graphPairing K).slides_unit (x, false)
  | .inr (.inl (x, false, false)) => (graphPairing K).slides_unit (x, true)
  | .inr (.inr e) => isEmptyElim e

/-- A full turn does not change a part of a graph. -/
theorem turn_layersValue [IsEmpty X] : ∀ {l : Drawings K} (d : drawingRow K [] ⟶ l),
    (graphPairing K).turn l [] (List.append_nil _).symm rfl (layersValue (pieceValue K) d) =
      layersValue (pieceValue K) d
  | _, .nil => ((graphPairing K).turn_nil [] rfl rfl _).trans (Category.comp_id _)
  | _, .cons d l => LetterPairing.Slides.turn_turn (slides_pieceValue K l.1.2.1) l.2.1.symm
      l.2.2.symm (turn_layersValue d)

/-- **A full turn of a part of a graph does not change it.** -/
theorem graphPairing_isCyclic [IsEmpty X] : (graphPairing K).IsCyclic := by
  refine LetterPairing.isCyclic_of_turn fun {l} b => ?_
  obtain ⟨d, hd⟩ := _root_.Quotient.exists_rep (s := partSetoid K [] l)
    (eqToHom (listObj_strand K []).symm ≫ b ≫ eqToHom (listObj_strand K l))
  have hb : layersValue (pieceValue K) d = b := by
    refine (layersValue_pieceValue K d).trans ?_
    have h : (part K).map d =
      eqToHom (listObj_strand K []).symm ≫ b ≫ eqToHom (listObj_strand K l) := hd
    change eqToHom (listObj_strand K []) ≫ (part K).map d ≫ eqToHom (listObj_strand K l).symm = b
    rw [h]
    simp
  rw [← hb]
  exact turn_layersValue K d

end CategoryTheory.PivotalCategoryB
