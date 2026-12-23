/-
The states of a labelled tetrahedron as a graph on its boundary sphere.
-/
import Canon.Lemmas.StringNet.FaceDualityTurn
import Canon.Lemmas.TuraevViro.Simplicial.Letters

/-!
# The states of a labelled tetrahedron as a graph on its boundary sphere

A state of a triangle `x < y < z` of a labelled tetrahedron is an element of a basis of the
morphisms `B ⟶ A ⊗ D`, for the labels `A`, `B` and `D` of the edges `yz`, `xz` and `xy`, or the dual
element.  Seen from outside the tetrahedron it is a vertex in the triangle.  The evaluation of the
graph with these vertices is the partition function of the tetrahedron.

## Main definitions

* `PreAbstractSimplicialComplex.stateVertex`: the vertex of a state in a triangle.

## Main results

* `PreAbstractSimplicialComplex.graphEvaluation_stateVertex`: the evaluation of the graph is the
  partition function.
* `PreAbstractSimplicialComplex.heq_stateVertex_of_isSplit`,
  `PreAbstractSimplicialComplex.heq_stateVertex_of_not_isSplit`,
  `PreAbstractSimplicialComplex.heq_stateVertex_of_first`: the vertices, read from the last and from
  the first vertex of the triangle.
* `PreAbstractSimplicialComplex.faceDuality_stateVertex_of_last`,
  `PreAbstractSimplicialComplex.faceDuality_stateVertex_of_first`: their pairing with the states
  seen from inside.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB StateSum
open TuraevViro
open Published3.CombinatorialMap (tetrahedron)
open ShortProofs.TuraevViroExtended (isDualPair_modelBasis tracePairing_modelDualBasis)

namespace PreAbstractSimplicialComplex

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} {P : Set (Fin 4 → Fin m)}

/-- The labels of the edges of a tetrahedron. -/
theorem comp_edge_eq_edgeColours {C : Type u} (X : K.OrdEdge → C) (σ : K.OrdTetrahedron) :
    (fun e => X (σ.edge e)) = edgeColours (X σ.face3.edge2) (X σ.face3.edge1) (X σ.face3.edge0)
      (X σ.face0.edge0) (X σ.face0.edge1) (X σ.face1.edge1) := by
  funext ⟨e, he⟩
  induction e with | _ i j
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl he | rfl

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (P)
  (X : K.OrdEdge → C)

/-- The word of a triangle, seen from outside the tetrahedron. -/
abbrev outerWord {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts) (σ : K.OrdTetrahedron)
    (i : Fin 4) : C :=
  boundaryWord (cellSphere P σ).mirror (mirrorOrientation (cellSphere P σ) (cellDirection P σ))
    (mirrorBase (cellSphere P σ) (cornerBase P hc σ)).1 (fun e => X (σ.edge e)) i

open Classical in
/-- The word of a triangle, read from its last vertex. -/
theorem outerWord_last (σ : K.OrdTetrahedron) (i : Fin 4) : outerWord P X last_mem_verts σ i =
    if IsSplit P σ i then (X (σ.triangle i).edge0 ⊗ X (σ.triangle i).edge2 ⊗
      ((X (σ.triangle i).edge1)ᘁ : C) ⊗ 𝟙_ C : C)
    else (X (σ.triangle i).edge1 ⊗ ((X (σ.triangle i).edge2)ᘁ : C) ⊗
      ((X (σ.triangle i).edge0)ᘁ : C) ⊗ 𝟙_ C : C) := by
  rw [outerWord, boundaryWord_mirror_eq_letters, faceLetters_cellSphere]
  split_ifs <;> rfl

end Word

/-! ### The vertices -/

variable (P) (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (l : K.OrdEdge → SimpleClass C)

open Classical in
/-- The vertex of a state in a triangle, read from the last vertex of the triangle. -/
def lastVertex (σ : K.OrdTetrahedron) (i : Fin 4) (a : DiscClosure.State k l (σ.triangle i)) :
    𝟙_ C ⟶ outerWord P (fun e => (l e).out) last_mem_verts σ i :=
  if h : IsSplit P σ i then turnOutgoing k _ _ _ (modelBasis k _ _ _ a) ≫
    eqToHom ((outerWord_last P (fun e => (l e).out) σ i).trans (if_pos h)).symm
  else turnMerging k _ _ _ (modelDualBasis k _ _ _ a) ≫
    eqToHom ((outerWord_last P (fun e => (l e).out) σ i).trans (if_neg h)).symm

/-- The vertex of a state in a triangle, seen from outside the tetrahedron. -/
def stateVertex {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts) {σ : K.OrdTetrahedron}
    {i : Fin 4} {t : K.OrdTriangle} (h : σ.triangle i = t) (a : DiscClosure.State k l t) :
    𝟙_ C ⟶ outerWord P (fun e => (l e).out) hc σ i :=
  turnWalk (cellSphere P σ).mirror
    (leg _ (mirrorOrientation _ (cellDirection P σ)) fun e => (l (σ.edge e)).out)
    (((mirrorBase _ (cornerBase P last_mem_verts σ)).2 i).trans
      ((mirrorBase _ (cornerBase P hc σ)).2 i).symm)
    (lastVertex P k l σ i (cast (congrArg (DiscClosure.State k l) h.symm) a))

variable {P k l} {σ : K.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle}

/-- The vertex in a triangle that is read as `(z, x, y)` from inside. -/
theorem heq_lastVertex_of_isSplit (h : IsSplit P σ i) (a) :
    HEq (lastVertex P k l σ i a) (turnOutgoing k _ _ _ (modelBasis k _ _ _ a)) := by
  rw [lastVertex, dif_pos h]
  exact comp_eqToHom_heq _ _

/-- The vertex in a triangle that is read as `(z, y, x)` from inside. -/
theorem heq_lastVertex_of_not_isSplit (h : ¬ IsSplit P σ i) (a) :
    HEq (lastVertex P k l σ i a) (turnMerging k _ _ _ (modelDualBasis k _ _ _ a)) := by
  rw [lastVertex, dif_neg h]
  exact comp_eqToHom_heq _ _

variable {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts) (ht : σ.triangle i = t)

/-- The vertices of a family of states. -/
theorem stateVertex_apply (s : ∀ t, DiscClosure.State k l t) :
    stateVertex P k l hc ht (s t) = stateVertex P k l hc rfl (s (σ.triangle i)) := by
  subst ht
  rfl

/-- The vertex of a state in a triangle that is read from its last vertex. -/
private theorem heq_stateVertex_of_last (h : c (σ.triangle i) = (σ.triangle i).1.2.2) (a) :
    HEq (stateVertex P k l hc rfl a) (lastVertex P k l σ i a) := by
  have key : ∀ {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} {L : D → C} {d d' : D}
      (_ : d' = d) (h : M.face d = M.face d') (ψ : 𝟙_ C ⟶ listObj L (walk M d)),
      HEq (turnWalk M L h ψ) ψ := by
    rintro D V E F _ M L d _ rfl h ψ
    exact heq_of_eq (turnWalk_self _ _ _)
  exact key (congrArg (cellSphere P σ).rot (cornerBase_congr hc last_mem_verts h)) _ _

include ht in
/-- The vertex of a state in a triangle that is read as `(z, x, y)` from inside. -/
theorem heq_stateVertex_of_isSplit (h : c t = t.1.2.2) (hs : IsSplit P σ i) (a) :
    HEq (stateVertex P k l hc ht a) (turnOutgoing k _ _ _ (modelBasis k _ _ _ a)) := by
  subst ht
  exact (heq_stateVertex_of_last hc h a).trans (heq_lastVertex_of_isSplit hs a)

include ht in
/-- The vertex of a state in a triangle that is read as `(z, y, x)` from inside. -/
theorem heq_stateVertex_of_not_isSplit (h : c t = t.1.2.2) (hs : ¬ IsSplit P σ i) (a) :
    HEq (stateVertex P k l hc ht a) (turnMerging k _ _ _ (modelDualBasis k _ _ _ a)) := by
  subst ht
  exact (heq_stateVertex_of_last hc h a).trans (heq_lastVertex_of_not_isSplit hs a)

/-- The vertex of a state in a triangle that is read from its first vertex. -/
theorem heq_stateVertex_of_first (h : c t = t.1.1) (hs : ¬ IsSplit P σ i) (a) :
    HEq (stateVertex P k l hc ht a) (turnIncoming k _ _ _ (modelDualBasis k _ _ _ a)) := by
  subst ht
  refine heq_turnWalk_turnMerging k ?_ ((next_cornerBase hc h).2 hs) _
    (heq_lastVertex_of_not_isSplit hs a)
  refine (faceLetters_mirror _ (cellDirection P σ) (fun e => (l (σ.edge e)).out)
    (cornerBase P last_mem_verts σ) i).trans ?_
  rw [faceLetters_cellSphere P (fun e => (l e).out), if_neg hs]
  rfl

/-! ### The pairing with the states seen from inside -/

open Classical in
/-- The elements of the dual bases. -/
theorem sphericalTrace_modelBasis_comp {a b c : {X : C // IsSimpleObject k X}} (i j) :
    sphericalTrace k b.1 (modelBasis k a b c i ≫ modelDualBasis k a b c j) =
      if i = j then 1 else 0 := by
  have h := tracePairing_modelDualBasis k a b c (modelBasis k a b c i) j
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  rw [sphericalTrace_eq_scalarTraceForm]
  exact h

variable {a a' : DiscClosure.State k l t} {ψ : 𝟙_ C ⟶ boundaryWord (cellSphere P σ)
  (cellDirection P σ) (cornerBase P hc σ).1 (fun e => (l (σ.edge e)).out) i}

open Classical in
/-- The pairing of the states in a triangle that is read from its last vertex. -/
theorem faceDuality_stateVertex_of_last (h : c t = t.1.2.2) (hs : ¬ IsSplit P σ i)
    (hψ : HEq ψ (turnOutgoing k _ _ _ (modelBasis k (label k (l t.edge0)) (label k (l t.edge1))
      (label k (l t.edge2)) a'))) :
    faceDuality (cellSphere P σ) (cellDirection P σ) k (fun e => (l (σ.edge e)).out)
      (cornerBase P hc σ) i (stateVertex P k l hc ht a) ψ = if a' = a then 1 else 0 := by
  refine (faceDuality_turnMerging k ?_ (heq_stateVertex_of_not_isSplit hc ht h hs a) hψ).trans
    (sphericalTrace_modelBasis_comp _ _)
  subst ht
  rw [faceLetters, cornerBase_congr hc last_mem_verts h]
  exact (faceLetters_cellSphere P (fun e => (l e).out) σ i).trans (if_neg hs)

open Classical in
/-- The pairing of the states in a triangle that is read from its first vertex. -/
theorem faceDuality_stateVertex_of_first (h : c t = t.1.1) (hs : IsSplit P σ i)
    (hψ : HEq ψ (turnIncoming k _ _ _ (modelDualBasis k (label k (l t.edge0)) (label k (l t.edge1))
      (label k (l t.edge2)) a'))) :
    faceDuality (cellSphere P σ) (cellDirection P σ) k (fun e => (l (σ.edge e)).out)
      (cornerBase P hc σ) i (stateVertex P k l hc ht a) ψ = if a = a' then 1 else 0 := by
  subst ht
  have hl := (faceLetters_cellSphere P (fun e => (l e).out) σ i).trans (if_pos hs)
  have e : ((l (σ.triangle i).edge1).out ⊗ ((l (σ.triangle i).edge2).outᘁ : C) ⊗
      ((l (σ.triangle i).edge0).outᘁ : C) ⊗ 𝟙_ C : C) = boundaryWord (cellSphere P σ)
        (cellDirection P σ) (cornerBase P last_mem_verts σ).1 (fun e => (l (σ.edge e)).out) i := by
    rw [boundaryWord_eq_letters, hl]
    rfl
  let φ := turnMerging k _ _ _ (modelDualBasis k (label k (l (σ.triangle i).edge0))
    (label k (l (σ.triangle i).edge1)) (label k (l (σ.triangle i).edge2)) a') ≫ eqToHom e
  have hφ : HEq φ _ := comp_eqToHom_heq _ _
  have hturn := heq_turnWalk_turnMerging k (o := cellDirection P σ)
    (X := fun e => (l (σ.edge e)).out) hl ((next_cornerBase hc h).1 hs)
    (((cornerBase P last_mem_verts σ).2 i).trans ((cornerBase P hc σ).2 i).symm) hφ
  obtain rfl := eq_of_heq (hψ.trans hturn.symm)
  refine (faceDuality_turnWalk _ _ k _ (cornerBase P last_mem_verts σ) (cornerBase P hc σ) i _
    φ).trans ?_
  exact (faceDuality_turnOutgoing k hl (heq_lastVertex_of_isSplit hs a) hφ).trans
    (sphericalTrace_modelBasis_comp _ _)

/-! ### The evaluation of the graph -/

variable [CharZero k]

omit [CharZero k] in
/-- The coordinates of a vector that is given by its trace pairings. -/
private theorem repr_modelBasis (a b c a' b' c' : {X : C // IsSimpleObject k X}) (φ) (i j) :
    ((modelBasis k a b c).tensorProduct (modelBasis k a' b' c')).repr (inverseOrZero (tracePairing₂
      (sphericalTrace k) b.1 (a.1 ⊗ c.1) b'.1 (a'.1 ⊗ c'.1)) φ) (i, j) =
        φ (modelDualBasis k a b c i ⊗ₜ modelDualBasis k a' b' c' j) := by
  rw [sphericalTrace_eq_scalarTraceForm]
  exact repr_inverseOrZero_tracePairing₂ _ _ _ _ _ (isDualPair_modelBasis k _ _ _)
    (isDualPair_modelBasis k _ _ _) (tracePairing_modelDualBasis k _ _ _)
    (tracePairing_modelDualBasis k _ _ _) _ _ _

open Classical in
/-- The evaluation with the vertices read from the last vertices of the triangles. -/
private theorem graphEvaluation_lastVertex (s : ∀ t : K.OrdTriangle, DiscClosure.State k l t)
    (σ : K.OrdTetrahedron) {hM} :
    graphEvaluation k (cellSphere P σ).mirror hM (mirrorOrientation _ (cellDirection P σ))
      (mirrorBase _ (cornerBase P last_mem_verts σ)) (fun e => (l (σ.edge e)).out)
      (fun i => lastVertex P k l σ i (s (σ.triangle i))) =
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Pᶜ
      (fun e => label k (l e)) s σ := by
  have hX := comp_edge_eq_edgeColours (fun e => (l e).out) σ
  have hb : ∀ i, ((mirrorBase _ (cornerBase P last_mem_verts σ)).1 i).fst =
      if i = 3 then 2 else 3 := fun i => (fst_rot σ _).trans (fst_cornerBase_last P σ i)
  unfold Model.tetrahedronWeight
  by_cases h : σ.toFun ∈ P
  · have h1 : ∀ i : Fin 4, i = 0 ∨ i = 2 → IsSplit P σ i := fun i hi => iff_of_true h hi
    have h2 : ∀ i : Fin 4, ¬ (i = 0 ∨ i = 2) → ¬ IsSplit P σ i := fun i hi hs => hi (hs.1 h)
    rw [if_neg fun h' => h' h]
    refine (graphEvaluation_mirror_tetrahedron k (fun _ => rfl) hb hX
      (congrArg CombinatorialMapB.mirror (if_pos h))
      (heq_lastVertex_of_isSplit (h1 0 (by decide)) _)
      (heq_lastVertex_of_not_isSplit (h2 1 (by decide)) _)
      (heq_lastVertex_of_isSplit (h1 2 (by decide)) _)
      (heq_lastVertex_of_not_isSplit (h2 3 (by decide)) _)).trans ?_
    simp only [categoryModel]
    exact ((repr_modelBasis (k := k) (C := C) (label k _) (label k _) (label k _) (label k _)
      (label k _) (label k _) _ _ _).trans
      (negForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm
  · have h1 : ∀ i : Fin 4, ¬ (i = 0 ∨ i = 2) → IsSplit P σ i := fun i hi => iff_of_false h hi
    have h2 : ∀ i : Fin 4, i = 0 ∨ i = 2 → ¬ IsSplit P σ i := fun i hi hs => h (hs.2 hi)
    rw [if_pos (show σ.toFun ∈ Pᶜ from h)]
    refine (graphEvaluation_tetrahedron k (fun _ => rfl) hb hX
      (congrArg CombinatorialMapB.mirror (if_neg h))
      (heq_lastVertex_of_not_isSplit (h2 0 (by decide)) _)
      (heq_lastVertex_of_isSplit (h1 1 (by decide)) _)
      (heq_lastVertex_of_not_isSplit (h2 2 (by decide)) _)
      (heq_lastVertex_of_isSplit (h1 3 (by decide)) _)).trans ?_
    simp only [categoryModel]
    exact ((repr_modelBasis (k := k) (C := C) (label k _) (label k _) (label k _) (label k _)
      (label k _) (label k _) _ _ _).trans
      (posForm_tmul _ _ _ _ _ _ _ _ _ _ _)).symm

open Classical in
/-- **The partition function of a tetrahedron** is the value of the graph dual to its boundary, with
the vertices of the states in the triangles. -/
theorem graphEvaluation_stateVertex (s : ∀ t : K.OrdTriangle, DiscClosure.State k l t)
    (σ : K.OrdTetrahedron) {hM} :
    graphEvaluation k (cellSphere P σ).mirror hM (mirrorOrientation _ (cellDirection P σ))
      (mirrorBase _ (cornerBase P hc σ)) (fun e => (l (σ.edge e)).out)
      (fun i => stateVertex P k l hc (i := i) rfl (s (σ.triangle i))) =
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Pᶜ
      (fun e => label k (l e)) s σ :=
  (graphEvaluation_turnWalk k hM _ _ _ _ _).trans (graphEvaluation_lastVertex s σ)

end PreAbstractSimplicialComplex
