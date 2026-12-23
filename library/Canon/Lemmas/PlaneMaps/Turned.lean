/-
Vertices read from another first end are turned nodes.
-/
import Canon.Lemmas.PlaneMaps.LayerPicture
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Map

/-!
# Vertices read from another first end

When the vertices of two drawings are the same up to their order and the choice of the first ends,
the nodes of their planar pictures are the same up to rotation.

## Main results

* `CategoryTheory.PivotalCategoryB.layersValue_bendVertex`: a vertex with its first edge carried
  round has the turned value.
* `CategoryTheory.PivotalCategoryB.SameVertices.rel_isTurnedNode`: vertices that are the same are
  the same nodes up to rotation.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets

universe w t v u z v' u'

namespace BordismPresentation.StringNets.LetterPairing

variable {ι κ ν C : Type*} [Category C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}
  {P : LetterPairing o flip} {N : ν → List (ι × κ)}
  {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}

/-- A keyed word with its own keys. -/
theorem mapKeys_id (l : List (ι × κ)) : mapKeys id l = l := by
  simp [mapKeys]

/-- A value rotated by one letter, step by step. -/
theorem turn_singleton_comp (a : ι) {V L L' : List ι} (h : L = [a] ++ V) (h' : L' = V ++ [a])
    (c : listObj o [] ⟶ listObj o L) :
    P.turn [a] V h h' c = P.unit a ≫
      inWord (L' := [flip a] ++ (L ++ [a])) [flip a] [a] rfl rfl c ≫
        inWord [] (V ++ [a]) (by rw [P.flip_flip, h]; simp) (by simp [h']) (P.counit (flip a)) := by
  rw [turn_singleton a h h' (by simp) rfl (by rw [P.flip_flip, h]; simp) (by simp)]
  simp only [inWord_of_comp, inWord_nest]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

/-- A node is itself up to rotation. -/
theorem IsTurnedNode.refl (v : ν) : P.IsTurnedNode N N f f id v v := by
  refine ⟨[], N v, rfl, by simp, by simp [mapKeys_id], ?_⟩
  refine (congrArg (· ≫ _) (P.turn_nil _ _ _ _)).trans ?_
  rw [Category.assoc, castIso_hom_trans]
  exact Category.comp_id _

/-- A node is the node from which it is rotated, up to rotation. -/
theorem IsTurnedNode.symm (hP : P.IsCyclic) {v v' : ν} (h : P.IsTurnedNode N N f f id v v') :
    P.IsTurnedNode N N f f id v' v := by
  obtain ⟨U, V, e, h, h₀, hv⟩ := h
  rw [mapKeys_id] at h₀
  refine ⟨V, U, h₀.symm, by rw [e], by rw [mapKeys_id, e], ?_⟩
  rw [turnNode, ← hv, P.turn_castIso_left, P.turn_castIso _ _ _ (by rw [e, List.map_append])]
  exact hP _ _ _ _ _

/-- Nodes that are the same up to rotation as a third one are the same up to rotation. -/
theorem IsTurnedNode.trans (hP : P.IsCyclic) {v v' v'' : ν} (h : P.IsTurnedNode N N f f id v v')
    (h' : P.IsTurnedNode N N f f id v' v'') : P.IsTurnedNode N N f f id v v'' := by
  obtain ⟨U, V, e, h, h₀, hv⟩ := h
  obtain ⟨U', V', e', h₁, h₁', hv'⟩ := h'.exists_turnNode hP e
  rw [mapKeys_id] at h₁'
  refine ⟨U', V', e', h₁.trans h, h₁'.trans h₀, ?_⟩
  rw [← hv, ← hv', Category.assoc, castIso_hom_trans]

end BordismPresentation.StringNets.LetterPairing

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}
  {G : Type u'} [Category.{v'} G] [MonoidalCategory G] {o : L × Bool → G}
  {P : LetterPairing o oppositeEnd} [PivotalCategoryB C]

section Values

variable {val : ∀ x : DrawingPiece obj X, listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)}

omit [PivotalCategoryB C] in
/-- The value of a vertex. -/
theorem layersValue_vertexLayer (m : List (L × Bool)) (ψ : 𝟙_ C ⟶ rowObj (endRow obj m)) :
    layersValue val (vertexLayer K m ψ) = val (.inl ⟨m, ψ⟩) :=
  (Category.id_comp _).trans ((inWord_whole _ _ _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

omit [PivotalCategoryB C] in
private theorem val_comp_eqToHom {m m' : List (L × Bool)} (h : m = m')
    (ψ : 𝟙_ C ⟶ rowObj (endRow obj m)) (e : rowObj (endRow obj m) = rowObj (endRow obj m')) :
    val (.inl ⟨m', ψ ≫ eqToHom e⟩) = val (.inl ⟨m, ψ⟩) ≫ (castIso o h).hom := by
  subst h
  have h : ∀ f, f = ψ → val (.inl ⟨m, f⟩) = val (.inl ⟨m, ψ⟩) := by
    rintro _ rfl
    rfl
  exact (h _ (Category.comp_id ψ)).trans (Category.comp_id _).symm

omit [PivotalCategoryB C] in
/-- The value of a vertex with its first edge carried round is the turned value. -/
theorem layersValue_bendVertex (hval : HasTurnValues P val) (x : L) (b : Bool)
    (l : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    layersValue val (bendVertex K x b l φ) =
      P.turn [(x, b)] l rfl rfl (val (.inl ⟨(x, b) :: l, φ⟩)) := by
  refine Eq.trans ?_ (P.turn_singleton_comp (x, b) rfl rfl _).symm
  have h₁ : ∀ (c : listObj o [] ⟶ listObj o [(x, !b), (x, b)])
      (m : listObj o [(x, !b), (x, b)] ⟶ listObj o ([(x, !b)] ++ (((x, b) :: l) ++ [(x, b)])))
      (z : listObj o ([(x, !b)] ++ (((x, b) :: l) ++ [(x, b)])) ⟶ listObj o (l ++ [(x, b)])),
      ((𝟙 (listObj o []) ≫ inWord [] [] rfl rfl c) ≫ m) ≫ z = c ≫ m ≫ z := by
    intro c m z
    rw [inWord_whole]
    simp
  have h₂ : ∀ {c c' : listObj o [] ⟶ listObj o [(x, !b), (x, b)]}
      {z z' : listObj o [(x, !b), (x, b)] ⟶ listObj o []}, c = c' → z = z' →
      ((𝟙 (listObj o []) ≫ inWord [] [] rfl rfl c) ≫
        inWord (L' := [(x, !b)] ++ (((x, b) :: l) ++ [(x, b)])) [(x, !b)] [(x, b)] rfl rfl
          (val (.inl ⟨(x, b) :: l, φ⟩))) ≫ inWord [] (l ++ [(x, b)]) rfl rfl z =
      ((𝟙 (listObj o []) ≫ inWord [] [] rfl rfl c') ≫
        inWord (L' := [(x, !b)] ++ (((x, b) :: l) ++ [(x, b)])) [(x, !b)] [(x, b)] rfl rfl
          (val (.inl ⟨(x, b) :: l, φ⟩))) ≫ inWord [] (l ++ [(x, b)]) rfl rfl z' := by
    rintro _ _ _ _ rfl rfl
    rfl
  cases b
  · exact (h₂ (hval x).2.1 ((hval x).1 true)).trans (h₁ (P.unit (x, false)) _ _)
  · exact (h₂ (hval x).2.2 ((hval x).1 false)).trans (h₁ (P.unit (x, true)) _ _)

end Values

/-- **Vertices that are the same** up to their order and the choice of the first ends are the same
nodes up to rotation. -/
theorem SameVertices.rel_isTurnedNode (hP : P.IsCyclic)
    {val : ∀ x : DrawingPiece obj X, listObj o (pieceDom K x) ⟶ listObj o (pieceCod K x)}
    (hval : HasTurnValues P val)
    (hmove : ∀ (x : L) (b : Bool) (l : List (L × Bool))
        (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))),
      layersValue val (bendVertex K x b l φ) =
        layersValue val (vertexLayer K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l φ))))
    {V V' : List (NamedVertex obj E)} (h : SameVertices K V V') :
    Multiset.Rel (P.IsTurnedNode (fun v : NamedVertex obj E => v.1)
      (fun v : NamedVertex obj E => v.1) (vertexValue val) (vertexValue val) id) V V' := by
  obtain ⟨W, h₁, h₂⟩ := h
  rw [Multiset.coe_eq_coe.2 h₁]
  clear h₁
  induction h₂ with
  | nil => exact .zero
  | cons h₁ _ ih =>
    refine Multiset.Rel.cons ?_ ih
    clear ih
    induction h₁ with
    | rel v v' h =>
      subst h
      obtain ⟨_ | ⟨⟨⟨x, b⟩, e⟩, n⟩, φ⟩ := v
      · exact .refl _
      · refine LetterPairing.IsTurnedNode.symm hP
          ⟨[((x, b), e)], n, rfl, rfl, (LetterPairing.mapKeys_id _).symm, ?_⟩
        have h₁ := (layersValue_bendVertex hval x b _ φ).symm.trans
          ((hmove x b (n.map _root_.Prod.fst) φ).trans (layersValue_vertexLayer _ _))
        have h₂ : (n ++ [((x, b), e)]).map _root_.Prod.fst = n.map _root_.Prod.fst ++ [(x, b)] := by
          simp
        refine Eq.trans ?_ (val_comp_eqToHom h₂.symm _ _).symm
        rw [← h₁]
        exact (P.turn_castIso (U := [(x, b)]) (V := n.map _root_.Prod.fst) rfl rfl h₂ h₂ _).trans
          (P.turn_castIso (U := [(x, b)]) rfl h₂.symm rfl h₂ _).symm
    | refl v => exact .refl v
    | symm _ _ _ ih => exact ih.symm hP
    | trans _ _ _ _ _ ih ih' => exact ih.trans hP ih'

end CategoryTheory.PivotalCategoryB
