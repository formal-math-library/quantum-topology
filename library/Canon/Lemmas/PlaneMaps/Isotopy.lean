/-
Two drawings of one connected graph on the sphere are joined by moves.
-/
import Canon.Lemmas.PlaneMaps.Connected
import Canon.Lemmas.PlaneMaps.Cyclic

/-!
# The moves between drawings are the isotopies

Two drawings of one connected graph on the sphere are joined by moves.  The graph is given by its
vertices, each with its ends in cyclic order, the names of the edges there and the vector.

## Main results

* `CategoryTheory.PivotalCategoryB.eqvGen_sphereMove_of_sameVertices`
-/

open CategoryTheory MonoidalCategory StringDiagram BordismPresentation.StringNets

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}
  {E : Type z}

/-- The ends of a vertex read from another first end. -/
theorem SameVertices.perm_flatMap {V V' : List (NamedVertex obj E)} (h : SameVertices K V V')
    {F : Type*} (g : (L × Bool) × E → F) :
    (V.flatMap fun v => v.1.map g).Perm (V'.flatMap fun v => v.1.map g) := by
  obtain ⟨W, h₁, h₂⟩ := h
  refine (h₁.flatMap_right _).trans ?_
  clear h₁
  induction h₂ with
  | nil => exact .refl _
  | cons h _ ih =>
    refine List.Perm.append (List.Perm.map g ?_) ih
    clear ih
    induction h with
    | rel v v' h =>
      subst h
      obtain ⟨_ | ⟨a, n⟩, φ⟩ := v
      · exact .refl _
      · exact List.perm_append_comm (l₁ := [a])
    | refl v => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The moves are the isotopies**: two drawings of one connected graph on the sphere are joined
by moves.  An edge has one end of either kind at the vertices. -/
theorem eqvGen_sphereMove_of_sameVertices [IsEmpty X] {D D' : drawingRow K [] ⟶ drawingRow K []}
    {T T' : List (NamedVertex obj E ⊕ E)} (h : HasNames K D [] [] T) (h' : HasNames K D' [] [] T')
    (hD : IsConnectedDrawing K D) (hD' : IsConnectedDrawing K D') (hn : (vertexEnds T).Nodup)
    (hv : verticesOf T ≠ []) (hT : SameVertices K (verticesOf T) (verticesOf T')) :
    Relation.EqvGen (SphereMove K) D D' := by
  have hn' : (vertexEnds T').Nodup := (hT.perm_flatMap _).nodup_iff.1 hn
  have hv' : verticesOf T' ≠ [] := by
    obtain ⟨W, h₁, h₂⟩ := hT
    rintro h₀
    rw [h₀, List.forall₂_nil_right_iff] at h₂
    exact hv (h₁.trans (.of_eq h₂)).eq_nil
  have hP := graphPairing_isCyclic K
  have hF := isPicture_of_hasNames (graphPairing K) hP (hasTurnValues_pieceValue K) h hD hn hv
  have hF' := isPicture_of_hasNames (graphPairing K) hP (hasTurnValues_pieceValue K) h' hD' hn' hv'
  have hr := hT.rel_isTurnedNode hP (hasTurnValues_pieceValue K) fun x b l φ => by
    refine (layersValue_pieceValue K _).trans (Eq.trans ?_ (layersValue_pieceValue K _).symm)
    exact GraphParts.wordPart_congr fun _ _ h => .inr (.inr (.inr (.inl ⟨x, b, l, φ, h⟩)))
  have key := (hF.map hP hr Function.injective_id.injOn).sphere_unique hP
    (graphPairing_isSpherical K) (hD'.nodesConnected h' hn') hF'
  have hD₀ : ∀ D : drawingRow K [] ⟶ drawingRow K [],
      GraphParts.graph (layersValue (GraphParts.pieceValue K) D) = Quot.mk (SphereMove K) D :=
    fun D => (congrArg _ (layersValue_pieceValue K D)).trans (GraphParts.graph_wordPart K D)
  exact Quot.eqvGen_exact ((hD₀ D).symm.trans (key.trans (hD₀ D')))

end CategoryTheory.PivotalCategoryB
