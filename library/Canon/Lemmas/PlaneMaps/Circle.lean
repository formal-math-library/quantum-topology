/-
Drawings of a closed strand without vertices.
-/
import Canon.Lemmas.PlaneMaps.Germs

/-!
# Isotopic drawings of a connected graph are joined by moves

A connected graph without vertices is a closed strand of one colour, and two drawings of closed
strands with the same colour are joined by moves. So isotopic drawings of a connected graph, with or
without vertices, are joined by moves.

## Main results

* `CategoryTheory.PivotalCategoryB.exists_mk_eq_circle`: a connected drawing without vertices is
  that of a circle.
* `CategoryTheory.PivotalCategoryB.IsotopicDrawings.eqvGen_sphereMove_of_isPreconnected`: isotopic
  drawings of a connected graph are joined by moves.
-/

open CategoryTheory MonoidalCategory StringDiagram Set BordismPresentation.StringNets

universe t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {K : Empty → SignedCoupon obj} {E : Type z}

/-- A piece whose ends are named by their colours. -/
theorem exists_pieceHasNames_colour (g : L → E) (x : DrawingPiece obj Empty) :
    ∃ t, PieceHasNames Empty x ((pieceDom K x).map fun a => (a, g a.1))
      ((pieceCod K x).map fun a => (a, g a.1)) t ∧
        ∀ a ∈ pieceCod K x, g a.1 ∈ pieceNames t := by
  obtain ⟨a, φ⟩ | ⟨y, i, _ | _⟩ | e := x
  · have h : (a.map fun a => (a, g a.1)).map _root_.Prod.fst = a := by
      simp [Function.comp_def]
    let v : NamedVertex obj E := ⟨a.map fun a => (a, g a.1),
      φ ≫ eqToHom (congrArg (fun a => rowObj (endRow obj a)) h.symm)⟩
    refine ⟨.inl v, ?_, fun b hb => ?_⟩
    · have := PieceHasNames.vertex (X := Empty) v
      rwa [show (⟨v.1.map _root_.Prod.fst, v.2⟩ :
        Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) = ⟨a, φ⟩ from
          mk_comp_eqToHom h _ _] at this
    · exact List.mem_map_of_mem (List.mem_map_of_mem hb)
  · exact ⟨_, .cup y i (g y), by simp [pieceCod, pieceNames]⟩
  · exact ⟨_, .cap y i (g y), by simp [pieceCod]⟩
  · exact e.elim

/-- The strands of a drawing may be named by their colours. -/
theorem exists_hasNames_colour (g : L → E) : ∀ {b : Drawings K} (d : drawingRow K [] ⟶ b),
    ∃ T, HasNames K d [] ((show List (L × Bool) from b).map fun a => (a, g a.1)) T ∧
      (∀ a ∈ (show List (L × Bool) from b), ∃ t ∈ T, g a.1 ∈ pieceNames t) ∧
        ∀ s ∈ drawnArrows K d, ∃ t ∈ T, g s.1 ∈ pieceNames t
  | _, .nil => ⟨[], .id [], by simp [drawingRow], fun _ h => absurd h (notMem_empty _)⟩
  | _, .cons d ⟨(p, x, q), ha, hb⟩ => by
    obtain ⟨T, hT, hr, hd⟩ := exists_hasNames_colour g d
    obtain ⟨t, ht, htx⟩ := exists_pieceHasNames_colour (K := K) g x
    subst ha hb
    have hc : ∀ a ∈ p ++ (pieceCod K x ++ q), ∃ t' ∈ T ++ [t], g a.1 ∈ pieceNames t' := by
      intro a h
      simp only [List.mem_append] at h hr
      obtain h | h | h := h
      · obtain ⟨t', h1, h2⟩ := hr a (.inl h)
        exact ⟨t', List.mem_append_left _ h1, h2⟩
      · exact ⟨t, by simp, htx a h⟩
      · obtain ⟨t', h1, h2⟩ := hr a (.inr (.inr h))
        exact ⟨t', List.mem_append_left _ h1, h2⟩
    refine ⟨T ++ [t], ?_, hc, ?_⟩
    · have h1 : ∀ a : List (L × Bool), (a.map fun a => (a, g a.1)).map _root_.Prod.fst = a := by
        simp [Function.comp_def]
      have h2 : HasNames K d [] ((p.map fun a => (a, g a.1)) ++
          (((pieceDom K x).map fun a => (a, g a.1)) ++ q.map fun a => (a, g a.1))) T := by
        simpa using hT
      simpa using h2.cons (l := ⟨(p, x, q), rfl, rfl⟩) (h1 p) ht (h1 q)
    · rintro s ((hs | ⟨i, e, hi, rfl⟩) | ⟨i, e, hi, rfl⟩)
      · obtain ⟨t', h1, h2⟩ := hd s hs
        exact ⟨t', List.mem_append_left _ h1, h2⟩
      · obtain ⟨t', h1, h2⟩ := hr e (List.mem_of_getElem? hi)
        exact ⟨t', List.mem_append_left _ h1, h2⟩
      · exact hc e (List.mem_of_getElem? hi)

/-- A drawing without vertices in the plane has no vertices. -/
theorem HasNames.verticesOf_eq_nil {a b : Drawings K} {d : a ⟶ b} {r s : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T) (hv : vertexPoints K d = ∅) :
    verticesOf T = [] := by
  induction h with
  | id r => rfl
  | vertex p q v ha hb h ih =>
    rw [vertexPoints_comp_layer, union_empty_iff] at hv
    exact absurd (a := _ = _) hv.2 (Set.Nonempty.ne_empty ⟨_, rfl, rfl⟩)
  | cup p q x i e ha hb h ih =>
    rw [vertexPoints_comp_layer, union_empty_iff] at hv
    simp [ih hv.1]
  | cap p q x i e ha hb h ih =>
    rw [vertexPoints_comp_layer, union_empty_iff] at hv
    simp [ih hv.1]

/-- A drawing without points is empty. -/
theorem eq_id_of_picture_eq_empty {D : drawingRow K [] ⟶ drawingRow K []} (h : picture K D = ∅) :
    D = 𝟙 _ := by
  rcases D with _ | ⟨d, l⟩
  · rfl
  · exact absurd h (Set.Nonempty.ne_empty ⟨_, .inr (.inl (.inl rfl))⟩)

variable [PivotalCategoryB C]

/-- The circles of one colour are joined by moves. -/
theorem mk_circle_eq (x : L) (i : Bool) :
    Quot.mk (SphereMove K) (cupRight K x i ≫ capRight K x i) =
      Quot.mk (SphereMove K) (cupRight K x true ≫ capRight K x true) := by
  cases i
  · exact (Quot.sound (.inr (.inr (.inr (.inr ⟨x, true, 𝟙 _, rfl, rfl⟩))))).symm
  · rfl

/-- A part of a drawing without vertices and without closed strands that ends with the two ends of
a strand is that strand. -/
theorem wordPart_eq_cupRight {x : L} {i : Bool}
    {d : drawingRow K [] ⟶ drawingRow K [(x, i), (x, !i)]} (hv : vertexPoints K d = ∅)
    {T : List (NamedVertex obj E ⊕ E)} {s : List ((L × Bool) × E)} (hT : HasNames K d [] s T)
    (hd : ¬HasCircle d T) : GraphParts.wordPart K d = GraphParts.wordPart K (cupRight K x i) := by
  classical
  have hP := graphPairing_isCyclic K
  have hval := hasTurnValues_pieceValue K
  obtain ⟨l, Q, h, -, -⟩ :=
    (exists_isKeyedPicture_or_hasCircle (graphPairing K) hP hval d hT).resolve_right hd
  have hQ := h.1.verticesOf_eq_nil hv
  obtain ⟨⟨_, k⟩, R, rfl, rfl, hR⟩ := List.map_eq_cons_iff.1 h.1.map_eq.2
  obtain ⟨⟨_, k'⟩, R', rfl, rfl, hR'⟩ := List.map_eq_cons_iff.1 hR
  obtain rfl := List.map_eq_nil_iff.1 hR'
  have h2 := h.2
  rw [hQ] at h2
  obtain rfl : k = k' := by
    by_contra hk
    have := h2.count_keys k
    simp [pictureKeys, Ne.symm hk] at this
  refine (layersValue_pieceValue K d).symm.trans ?_
  cases i
  · exact h2.unique_zero hP (.arc (x, true) k)
  · exact h2.unique_zero hP (.arc (x, false) k)

/-- A connected drawing of strands without vertices is a circle of one colour. -/
theorem exists_mk_eq_circle {D : drawingRow K [] ⟶ drawingRow K []} (hD : IsConnectedDrawing K D)
    (hv : vertexPoints K D = ∅) (hne : (drawnArrows K D).Nonempty) :
    ∃ x, (∀ s ∈ drawnArrows K D, s.1 = x) ∧
      Quot.mk (SphereMove K) D = Quot.mk _ (cupRight K x true ≫ capRight K x true) := by
  classical
  have hT : ∀ {T : List (NamedVertex obj Bool ⊕ Bool)}, HasNames K D [] [] T →
      ∃ i, ∀ t ∈ T, ∀ j ∈ pieceNames t, j = i := fun {T} hT => by
    obtain ⟨i, hi⟩ := hD T hT fun t ht => by
      rcases t with v | e
      · exact absurd (mem_verticesOf.2 ht) (hT.verticesOf_eq_nil hv ▸ List.not_mem_nil)
      · simp [pieceNames]
    exact ⟨i, fun t ht => (hi t ht).1⟩
  rcases D with _ | ⟨d, ⟨p, y, q⟩, ha, hb⟩
  · exact absurd hne not_nonempty_empty
  obtain ⟨rfl, hb⟩ := List.append_eq_nil_iff.1 hb
  obtain ⟨hy, rfl⟩ := List.append_eq_nil_iff.1 hb
  obtain v | ⟨x, i, _ | _⟩ | e := y
  · exact absurd hv (Set.Nonempty.ne_empty ⟨_, .inr ⟨rfl, rfl⟩⟩)
  · exact absurd hy (List.cons_ne_nil _ _)
  · subst ha
    refine ⟨x, fun s hs => ?_, ?_⟩
    · obtain ⟨T, h, -, hc⟩ := exists_hasNames_colour (K := K) (fun z => decide (z = x))
        (Quiver.Path.cons d ⟨([], .inr (.inl (x, i, true)), []), rfl, rfl⟩)
      obtain ⟨j, hj⟩ := hT h
      obtain ⟨t, ht, hs⟩ := hc s hs
      obtain ⟨t', ht', hx⟩ := hc _ (.inl (.inr ⟨0, (x, i), rfl, rfl⟩))
      exact of_decide_eq_true ((hj t ht _ hs).trans
        ((hj t' ht' _ hx).symm.trans (decide_eq_true rfl)))
    · obtain ⟨T, h, -⟩ := exists_hasNames_colour (K := K) (fun _ => ()) d
      have hv' : vertexPoints K d = ∅ := (union_empty_iff.1 hv).1
      have hc : ¬HasCircle d T := by
        rintro ⟨s, T', h', hs, -, ht, -⟩
        obtain rfl : s = [((x, i), false), ((x, !i), false)] :=
          eq_renameEnds_false (R := [((x, i), ()), ((x, !i), ())]) h'.map_eq.2 hs
        obtain ⟨j, hj⟩ := hT (h'.cons (P := []) (Q := []) (N := []) rfl (.cap x i false) rfl)
        exact absurd ((hj _ (List.mem_append_left _ ht) true (by simp [pieceNames])).trans
          (hj (.inr false) (by simp) false (by simp [pieceNames])).symm) (by decide)
      refine Eq.trans ?_ (mk_circle_eq x i)
      refine (GraphParts.graph_wordPart K _).symm.trans (Eq.trans (congrArg GraphParts.graph ?_)
        (GraphParts.graph_wordPart K _))
      exact (GraphParts.wordPart_comp K d (capRight K x i)).trans ((congrArg (· ≫ _)
        (wordPart_eq_cupRight hv' h hc)).trans (GraphParts.wordPart_comp K _ _).symm)
  · exact e.elim

/-- **Isotopic drawings of a connected graph are joined by moves.** -/
theorem IsotopicDrawings.eqvGen_sphereMove_of_isPreconnected
    {D D' : drawingRow K [] ⟶ drawingRow K []} (h : IsotopicDrawings K D D')
    (hc : _root_.IsPreconnected (picture K D)) : Relation.EqvGen (SphereMove K) D D' := by
  rcases (vertexPoints K D).eq_empty_or_nonempty with hv | hv
  · obtain ⟨φ, -, h⟩ := h
    have hv' : vertexPoints K D' = ∅ := by simpa [hv] using h.image_vertexPoints
    rcases (drawnArrows K D).eq_empty_or_nonempty with hn | ⟨s, hs⟩
    · have hD : picture K D = ∅ := by simpa [hn, hv] using picture_eq_union (K := K) D
      have hD' : picture K D' = ∅ := by simpa [hD] using h.image_picture
      rw [eq_id_of_picture_eq_empty hD, eq_id_of_picture_eq_empty hD']
      exact .refl _
    · have hc' : _root_.IsPreconnected (picture K D') := by
        rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, ← h.image_picture]
        exact (hc.image _ OnePoint.continuous_coe.continuousOn).image _ φ.continuous.continuousOn
      have h1 : (s.1, segmentGerm s.2.1 s.2.2) ∈ strandGerms K D :=
        ⟨s, hs, _, left_mem_segment ℝ _ _, ne_of_mem_drawnArrows _ hs, rfl⟩
      have h2 := h.1 ▸ mem_image_of_mem _ h1
      obtain ⟨s', hs', _, -, -, h3⟩ := h2
      obtain ⟨x, hx, h4⟩ := exists_mk_eq_circle (isConnectedDrawing_of_isPreconnected hc) hv ⟨s, hs⟩
      obtain ⟨x', hx', h5⟩ := exists_mk_eq_circle (isConnectedDrawing_of_isPreconnected hc') hv'
        ⟨s', hs'⟩
      obtain rfl : x = x' := (hx s hs).symm.trans ((congrArg _root_.Prod.fst h3).trans (hx' s' hs'))
      exact Quot.eqvGen_exact (h4.trans h5.symm)
  · exact h.eqvGen_sphereMove hc hv

end CategoryTheory.PivotalCategoryB
