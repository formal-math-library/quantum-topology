/-
Sweeping a path across the link of a vertex in a state sum.
-/
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Sweeping a path across the link of a vertex

The link of a vertex has a colour `a` on each of its vertices, the colour of the edge that joins it
to the vertex, and a state on each of its edges, the state of the triangle that joins it to the
vertex.  A route in the link gives the tree of the vectors of these triangles, a morphism from
the colour of its head into the product of the colours of its edges and the colour of its end.
An expansion of a route across a triangle of the link and the deletion of a backtrack carry trees
to combinations of trees.  When a sequence of these moves uses every triangle once and ends in a
simple route, the coefficient of a tree of the last route in the image of one of the first is the
sum over the colours and states of all cells of the link of the products of the weights of the
triangles and of the dimensions.

## Main definitions

* `ShortProofs.TuraevViroExtended.LinkData`: the objects, vectors and weights of a link.
* `ShortProofs.TuraevViroExtended.LinkData.tree`: the tree of a labelled route.
* `ShortProofs.TuraevViroExtended.LinkData.Sweeps`: the sequences of moves.

## Main results

* `ShortProofs.TuraevViroExtended.LinkData.Sweeps.exists_tree_comp`: the coefficient of a sweep.
-/

universe w v u uJ uI uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory

/-- A route in a graph, from its head to its end. -/
inductive Route (U : Type) : U → U → Type
  | nil (u : U) : Route U u u
  | cons {u a : U} (v : U) (γ : Route U u a) : Route U v a

namespace Route

variable {U : Type}

/-- The vertices of a route. -/
def verts : ∀ {v a : U}, Route U v a → List U
  | _, _, nil u => [u]
  | _, _, cons v γ => v :: γ.verts

/-- The edges of a route. -/
def edges : ∀ {v a : U}, Route U v a → List (Sym2 U)
  | _, _, nil _ => []
  | v, _, cons (u := u) _ γ => s(u, v) :: γ.edges

theorem head_mem : ∀ {v a : U} (γ : Route U v a), v ∈ γ.verts
  | _, _, nil u => List.mem_singleton_self u
  | _, _, cons _ _ => List.mem_cons_self

theorem last_mem : ∀ {v a : U} (γ : Route U v a), a ∈ γ.verts
  | _, _, nil u => List.mem_singleton_self u
  | _, _, cons _ γ => List.mem_cons_of_mem _ γ.last_mem

theorem mem_verts_of_mem_edges :
    ∀ {v a : U} (γ : Route U v a) {e : Sym2 U}, e ∈ γ.edges → ∀ {x : U}, x ∈ e → x ∈ γ.verts
  | _, _, nil _, e, he, _, _ => absurd he List.not_mem_nil
  | v, _, cons (u := u) _ γ, e, he, x, hx => by
    rcases List.mem_cons.1 he with rfl | h
    · rcases Sym2.mem_iff.1 hx with rfl | rfl
      exacts [List.mem_cons_of_mem _ γ.head_mem, List.mem_cons_self]
    · exact List.mem_cons_of_mem _ (γ.mem_verts_of_mem_edges h hx)

/-- The expansion of one edge of a route by a vertex. -/
inductive Expands : ∀ {p a : U}, Route U p a → U → U → U → Route U p a → Prop
  | head {u a : U} (v w : U) (γ : Route U u a) :
      Expands (cons v γ) u w v (cons v (cons w γ))
  | cons {p a u w v : U} {γ γ₁ : Route U p a} (p' : U) (h : Expands γ u w v γ₁) :
      Expands (Route.cons p' γ) u w v (Route.cons p' γ₁)

/-- The deletion of one backtrack of a route. -/
inductive Deletes : ∀ {p a : U}, Route U p a → U → U → Route U p a → Prop
  | head {u a : U} (w : U) (γ : Route U u a) : Deletes (cons u (cons w γ)) u w γ
  | cons {p a u w : U} {γ γ₁ : Route U p a} (p' : U) (h : Deletes γ u w γ₁) :
      Deletes (Route.cons p' γ) u w (Route.cons p' γ₁)

variable {p a u w v : U} {γ γ₁ : Route U p a}

theorem Expands.perm (h : Expands γ u w v γ₁) : γ₁.verts.Perm (w :: γ.verts) := by
  induction h with
  | head v w γ => exact List.Perm.swap _ _ _
  | cons p' _ ih => exact (ih.cons p').trans (List.Perm.swap _ _ _)

theorem Expands.mem_verts (h : Expands γ u w v γ₁) : u ∈ γ.verts ∧ v ∈ γ.verts := by
  induction h with
  | head v w γ => exact ⟨List.mem_cons_of_mem _ γ.head_mem, List.mem_cons_self⟩
  | cons p' _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem Expands.edges_perm (h : Expands γ u w v γ₁) :
    (s(u, v) :: γ₁.edges).Perm (s(w, v) :: s(u, w) :: γ.edges) := by
  induction h with
  | head v w γ => exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  | cons p' _ ih =>
    simp only [edges]
    exact (List.Perm.swap _ _ _).trans ((ih.cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)))

theorem Deletes.perm (h : Deletes γ u w γ₁) : γ.verts.Perm (u :: w :: γ₁.verts) := by
  induction h with
  | head w γ => exact List.Perm.refl _
  | cons p' _ ih =>
    exact (ih.cons p').trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))

theorem Deletes.mem_verts (h : Deletes γ u w γ₁) : u ∈ γ₁.verts := by
  induction h with
  | head w γ => exact γ.head_mem
  | cons p' _ ih => exact List.mem_cons_of_mem _ ih

theorem Deletes.edges_perm (h : Deletes γ u w γ₁) :
    γ.edges.Perm (s(w, u) :: s(u, w) :: γ₁.edges) := by
  induction h with
  | head w γ => exact List.Perm.refl _
  | cons p' _ ih =>
    simp only [edges]
    exact (ih.cons _).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))

end Route

open Route

open Classical in
/-- The data of the link of a vertex in a state sum: the objects on the edges from the vertex to
the vertices of the link and on the edges of the link, the dimensions of the colours, the states
of the edges of the link, their vectors, and for every triangle its vertices, its edges and its
weight, with the expansion across a triangle and the closing of a backtrack. -/
structure LinkData (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (U : Type) [DecidableEq U] (J : Type uJ) [Fintype J]
    (I : Type uI) [Fintype I] [DecidableEq I] (T : Type uT) where
  /-- The object of the edge to a vertex of the link. -/
  vertexObj : U → J → C
  /-- The object of an edge of the link. -/
  edgeObj : U → U → C
  /-- The dimension of a colour. -/
  dim : J → k
  dim_ne_zero : ∀ j, dim j ≠ 0
  /-- The states of an edge of the link. -/
  states : U → U → J → J → Finset I
  states_comm : ∀ u v a b, states u v a b = states v u b a
  /-- The vector of a state. -/
  node : ∀ (u v : U) (a b : J), I → (vertexObj v b ⟶ edgeObj u v ⊗ vertexObj u a)
  /-- The vertices of a triangle. -/
  triVerts : T → Finset U
  /-- The edges of a triangle. -/
  triEdges : T → Finset (Sym2 U)
  /-- The weight of a triangle. -/
  weight : T → ((U → J) × (Sym2 U → I)) → k
  /-- The triangle has the corners in a sense in which a route expands across it. -/
  IsAcross : T → U → U → U → Prop
  triVerts_eq : ∀ {t u w v}, IsAcross t u w v → triVerts t = {u, w, v}
  triEdges_eq : ∀ {t u w v}, IsAcross t u w v → triEdges t = {s(u, v), s(u, w), s(w, v)}
  expand : ∀ {t u w v}, IsAcross t u w v →
    ∃ (σ : edgeObj u v ⟶ edgeObj w v ⊗ edgeObj u w) (τ : J → J → J → I → I → I → k),
      (∀ g, weight t g =
        τ (g.1 u) (g.1 w) (g.1 v) (g.2 s(u, v)) (g.2 s(u, w)) (g.2 s(w, v))) ∧
      ∀ a b, ∀ i ∈ states u v a b,
        node u v a b i ≫ σ ▷ vertexObj u a ≫ (α_ _ _ _).hom =
          ∑ c, dim c • ∑ i₁ ∈ states u w a c, ∑ i₂ ∈ states w v c b,
            τ a c b i i₁ i₂ • (node w v c b i₂ ≫ edgeObj w v ◁ node u w a c i₁)
  backtrack : ∀ {u w : U}, u ≠ w → ∃ ε : edgeObj w u ⊗ edgeObj u w ⟶ 𝟙_ C,
    ∀ a c b, ∀ i ∈ states u w a c, ∀ i' ∈ states w u c b,
      node w u c b i' ≫ edgeObj w u ◁ node u w a c i ≫ (α_ _ _ _).inv ≫ ε ▷ vertexObj u a ≫
          (λ_ (vertexObj u a)).hom =
        if h : b = a ∧ i' = i then (dim a)⁻¹ • eqToHom (congrArg (vertexObj u) h.1) else 0

namespace LinkData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J]
  {I : Type uI} [Fintype I] [DecidableEq I] {T : Type uT} (D : LinkData k C U J I T)

/-- The product of the objects of the edges of a route. -/
def word : ∀ {p a : U}, Route U p a → C
  | _, _, .nil _ => 𝟙_ C
  | v, _, .cons (u := u) _ γ => D.edgeObj u v ⊗ word γ

/-- The labellings of a route with given colours at its two ends. -/
inductive Lab : ∀ {p a : U}, Route U p a → J → J → Type max uJ uI
  | nil (u : U) (b : J) : Lab (.nil u) b b
  | cons {u a v : U} {γ : Route U u a} {b a' : J} (c : J) (i : D.states u v c b)
      (x : Lab γ c a') : Lab (.cons v γ) b a'

variable {D}

/-- A labelling of a longer route is a colour, a state and a labelling of the rest. -/
def labConsEquiv {u a v : U} (γ : Route U u a) (b a' : J) :
    D.Lab (.cons v γ) b a' ≃ Σ c : J, D.states u v c b × D.Lab γ c a' where
  toFun x := match x with | .cons c i y => ⟨c, i, y⟩
  invFun z := .cons z.1 z.2.1 z.2.2
  left_inv x := by cases x; rfl
  right_inv _ := rfl

variable (D)

instance finite_lab {p a : U} (γ : Route U p a) (b a' : J) : Finite (D.Lab γ b a') := by
  induction γ generalizing b with
  | nil u =>
    have : Subsingleton (D.Lab (.nil u) b a') := ⟨fun x y => by cases x; cases y; rfl⟩
    infer_instance
  | cons v γ ih => exact Finite.of_equiv _ (labConsEquiv γ b a').symm

noncomputable instance fintypeLab {p a : U} (γ : Route U p a) (b a' : J) :
    Fintype (D.Lab γ b a') :=
  Fintype.ofFinite _

/-- The tree of a labelled route. -/
def tree : ∀ {p a : U} (γ : Route U p a) {b a' : J}, D.Lab γ b a' →
    (D.vertexObj p b ⟶ D.word γ ⊗ D.vertexObj a a')
  | _, _, _, _, _, .nil _ _ => (λ_ _).inv
  | _, _, _, _, _, .cons (u := u) (v := v) (γ := γ) (b := b) c i x =>
    D.node u v c b i ≫ D.edgeObj u v ◁ tree γ x ≫ (α_ _ _ _).inv

/-- A colouring of the link gives the labels of a route. -/
def Agree : ∀ {p a : U} (γ : Route U p a) {b a' : J}, D.Lab γ b a' →
    ((U → J) × (Sym2 U → I)) → Prop
  | _, _, _, _, _, .nil u b, g => g.1 u = b
  | _, _, _, _, _, .cons (u := u) (v := v) (γ := γ) (b := b) _ i x, g =>
    g.1 v = b ∧ g.2 s(u, v) = i ∧ Agree γ x g

variable {p a : U} {γ γ₁ : Route U p a} {b a' : J}

@[simp]
theorem agree_cons_iff {u v : U} {γ : Route U u a} {c : J} {i : D.states u v c b}
    {x : D.Lab γ c a'} {g : (U → J) × (Sym2 U → I)} :
    D.Agree (.cons v γ) (.cons c i x) g ↔ g.1 v = b ∧ g.2 s(u, v) = i ∧ D.Agree γ x g :=
  Iff.rfl

theorem agree_head {x : D.Lab γ b a'} {g} (h : D.Agree γ x g) : g.1 p = b := by
  cases x with
  | nil => exact h
  | cons => exact h.1

/-- A colouring gives at most one labelling of a route. -/
theorem agree_unique {x y : D.Lab γ b a'} {g} (hx : D.Agree γ x g) (hy : D.Agree γ y g) :
    x = y := by
  induction x with
  | nil => cases y; rfl
  | cons c i x ih =>
    cases y with
    | cons c' i' y =>
      obtain rfl : c = c' := (D.agree_head hx.2.2).symm.trans (D.agree_head hy.2.2)
      obtain rfl : i = i' := Subtype.ext (hx.2.1.symm.trans hy.2.1)
      rw [ih hx.2.2 hy.2.2]

/-- The states of a colouring on an edge of a route that it labels are valid. -/
theorem agree_states {x : D.Lab γ b a'} {g} (hx : D.Agree γ x g) {u v : U}
    (h : s(u, v) ∈ γ.edges) : g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v) := by
  induction x with
  | nil => exact absurd h List.not_mem_nil
  | cons c i x ih =>
    rcases List.mem_cons.1 h with h | h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hx.2.1, hx.1, D.agree_head hx.2.2]
        exact i.2
      · rw [D.states_comm, Sym2.eq_swap, hx.2.1, hx.1, D.agree_head hx.2.2]
        exact i.2
    · exact ih hx.2.2 h

open Classical in
/-- The indicator of the agreement of a colouring with a labelling of a route. -/
def agreeInd (γ : Route U p a) (g : (U → J) × (Sym2 U → I)) (x : D.Lab γ b a') : k :=
  if D.Agree γ x g then 1 else 0

/-- The vertices of a route and some triangles. -/
def scopeVerts (γ : Route U p a) (R : Finset T) : Finset U :=
  γ.verts.toFinset ∪ R.biUnion D.triVerts

/-- The edges of a route and some triangles. -/
def scopeEdges (γ : Route U p a) (R : Finset T) : Finset (Sym2 U) :=
  γ.edges.toFinset ∪ R.biUnion D.triEdges

open Classical in
/-- The colourings that extend a given one over the cells of a route and some triangles. -/
def extensions [Fintype U] (γ : Route U p a) (R : Finset T) (g₀ : (U → J) × (Sym2 U → I)) :
    Finset ((U → J) × (Sym2 U → I)) :=
  Finset.univ.filter fun g => (∀ u ∉ D.scopeVerts γ R, g.1 u = g₀.1 u) ∧
    (∀ e ∉ D.scopeEdges γ R, g.2 e = g₀.2 e) ∧
    ∀ u v, s(u, v) ∈ D.scopeEdges γ R → g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v)

/-- The weight of a colouring over a route and some triangles. -/
def sweepWeight (γ : Route U p a) (R : Finset T) (g : (U → J) × (Sym2 U → I)) : k :=
  (∏ t ∈ R, D.weight t g) *
    ∏ u ∈ D.scopeVerts γ R, D.dim (g.1 u) ^ (1 - (γ.verts.count u : ℤ))

/-- The sequences of moves that sweep a route across some triangles onto a simple one. -/
inductive Sweeps [DecidableEq T] {p a : U} (γ' : Route U p a) :
    Route U p a → Finset T → Prop
  | refl (h : γ'.verts.Nodup) : Sweeps γ' γ' ∅
  | expand {γ γ₁ : Route U p a} {R : Finset T} {t : T} {u w v : U} (ht : t ∈ R)
      (hacross : D.IsAcross t u w v) (hmove : γ.Expands u w v γ₁)
      (hedge : s(u, v) ∉ D.scopeEdges γ₁ (R.erase t)) (h : Sweeps γ' γ₁ (R.erase t)) :
      Sweeps γ' γ R
  | delete {γ γ₁ : Route U p a} {R : Finset T} {u w : U} (hne : u ≠ w)
      (hmove : γ.Deletes u w γ₁) (hvert : w ∉ D.scopeVerts γ₁ R)
      (hedge : s(u, w) ∉ D.scopeEdges γ₁ R) (h : Sweeps γ' γ₁ R) : Sweeps γ' γ R

theorem agree_congr {x : D.Lab γ b a'} {g g' : (U → J) × (Sym2 U → I)} (h : D.Agree γ x g)
    (hV : ∀ u ∈ γ.verts, g.1 u = g'.1 u) (hE : ∀ e ∈ γ.edges, g.2 e = g'.2 e) :
    D.Agree γ x g' := by
  induction x with
  | nil => exact (hV _ (List.mem_singleton_self _)).symm.trans h
  | cons c i x ih =>
    exact ⟨(hV _ List.mem_cons_self).symm.trans h.1,
      (hE _ List.mem_cons_self).symm.trans h.2.1,
      ih h.2.2 (fun u hu => hV u (List.mem_cons_of_mem _ hu))
        fun e he => hE e (List.mem_cons_of_mem _ he)⟩

theorem agree_verts {x : D.Lab γ b a'} {g g' : (U → J) × (Sym2 U → I)} (h : D.Agree γ x g)
    (h' : D.Agree γ x g') {u : U} (hu : u ∈ γ.verts) : g.1 u = g'.1 u := by
  induction x with
  | nil => rw [List.mem_singleton.1 hu]; exact h.trans h'.symm
  | cons c i x ih =>
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1.trans h'.1.symm
    · exact ih h.2.2 h'.2.2 hu

theorem agree_edges {x : D.Lab γ b a'} {g g' : (U → J) × (Sym2 U → I)} (h : D.Agree γ x g)
    (h' : D.Agree γ x g') {e : Sym2 U} (he : e ∈ γ.edges) : g.2 e = g'.2 e := by
  induction x with
  | nil => exact absurd he List.not_mem_nil
  | cons c i x ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact h.2.1.trans h'.2.1.symm
    · exact ih h.2.2 h'.2.2 he

theorem mem_extensions [Fintype U] {R : Finset T} {g g₀ : (U → J) × (Sym2 U → I)} :
    g ∈ D.extensions γ R g₀ ↔ (∀ u ∉ D.scopeVerts γ R, g.1 u = g₀.1 u) ∧
      (∀ e ∉ D.scopeEdges γ R, g.2 e = g₀.2 e) ∧
      ∀ u v, s(u, v) ∈ D.scopeEdges γ R → g.2 s(u, v) ∈ D.states u v (g.1 u) (g.1 v) := by
  simp [extensions]

theorem scopeVerts_expand [DecidableEq T] {R : Finset T} {t : T} {u w v : U} (ht : t ∈ R)
    (hacross : D.IsAcross t u w v) (hmove : γ.Expands u w v γ₁) :
    D.scopeVerts γ₁ (R.erase t) = D.scopeVerts γ R := by
  ext x
  have hR : (∃ t' ∈ R, x ∈ D.triVerts t') ↔
      (x ∈ ({u, w, v} : Finset U) ∨ ∃ t' ∈ R.erase t, x ∈ D.triVerts t') := by
    conv_lhs => rw [← Finset.insert_erase ht]
    simp only [Finset.exists_mem_insert, D.triVerts_eq hacross]
  have hu := hmove.mem_verts
  simp only [scopeVerts, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
    hmove.perm.mem_iff, List.mem_cons, hR, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | h) | h)
    exacts [Or.inr (Or.inl (Or.inr (Or.inl rfl))), Or.inl h, Or.inr (Or.inr h)]
  · rintro (h | (rfl | rfl | rfl) | h)
    exacts [Or.inl (Or.inr h), Or.inl (Or.inr hu.1), Or.inl (Or.inl rfl), Or.inl (Or.inr hu.2),
      Or.inr h]

theorem scopeEdges_expand [DecidableEq T] {R : Finset T} {t : T} {u w v : U} (ht : t ∈ R)
    (hacross : D.IsAcross t u w v) (hmove : γ.Expands u w v γ₁) :
    D.scopeEdges γ R = insert s(u, v) (D.scopeEdges γ₁ (R.erase t)) := by
  ext e
  have hR : (∃ t' ∈ R, e ∈ D.triEdges t') ↔
      (e ∈ ({s(u, v), s(u, w), s(w, v)} : Finset (Sym2 U)) ∨
        ∃ t' ∈ R.erase t, e ∈ D.triEdges t') := by
    conv_lhs => rw [← Finset.insert_erase ht]
    simp only [Finset.exists_mem_insert, D.triEdges_eq hacross]
  have hp := hmove.edges_perm.mem_iff (a := e)
  simp only [List.mem_cons] at hp
  simp only [scopeEdges, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, hR,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | (h | h | h) | h)
    · rcases hp.2 (Or.inr (Or.inr h)) with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · exact Or.inl h
    · rcases hp.2 (Or.inr (Or.inl h)) with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rcases hp.2 (Or.inl h) with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases hp.1 (Or.inr h) with h | h | h
      exacts [Or.inr (Or.inl (Or.inr (Or.inr h))), Or.inr (Or.inl (Or.inr (Or.inl h))), Or.inl h]
    · exact Or.inr (Or.inr h)

theorem scopeVerts_delete {R : Finset T} {u w : U} (hmove : γ.Deletes u w γ₁) :
    D.scopeVerts γ R = insert w (D.scopeVerts γ₁ R) := by
  ext x
  have hu := hmove.mem_verts
  simp only [scopeVerts, Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
    hmove.perm.mem_iff, List.mem_cons]
  constructor
  · rintro ((rfl | rfl | h) | h)
    exacts [Or.inr (Or.inl hu), Or.inl rfl, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · rintro (rfl | h | h)
    exacts [Or.inl (Or.inr (Or.inl rfl)), Or.inl (Or.inr (Or.inr h)), Or.inr h]

theorem scopeEdges_delete {R : Finset T} {u w : U} (hmove : γ.Deletes u w γ₁) :
    D.scopeEdges γ R = insert s(u, w) (D.scopeEdges γ₁ R) := by
  ext e
  have hp := hmove.edges_perm.mem_iff (a := e)
  simp only [List.mem_cons, Sym2.eq_swap (a := w) (b := u)] at hp
  simp only [scopeEdges, Finset.mem_union, List.mem_toFinset, Finset.mem_insert, hp]
  tauto

theorem mem_extensions_expand [Fintype U] [DecidableEq T] {R : Finset T} {t : T} {u w v : U}
    (ht : t ∈ R) (hacross : D.IsAcross t u w v) (hmove : γ.Expands u w v γ₁)
    (hedge : s(u, v) ∉ D.scopeEdges γ₁ (R.erase t)) (g₀ : (U → J) × (Sym2 U → I)) (i : I) :
    (∀ g ∈ D.extensions γ₁ (R.erase t) (g₀.1, Function.update g₀.2 s(u, v) i),
      g.2 s(u, v) = i ∧ g.2 s(u, w) ∈ D.states u w (g.1 u) (g.1 w) ∧
        g.2 s(w, v) ∈ D.states w v (g.1 w) (g.1 v)) ∧
      ∀ {b a' : J} {x : D.Lab γ b a'} (g), D.Agree γ x g → g.2 s(u, v) = i →
        (g ∈ D.extensions γ₁ (R.erase t) (g₀.1, Function.update g₀.2 s(u, v) i) ↔
          g ∈ D.extensions γ R g₀) := by
  have hV := D.scopeVerts_expand ht hacross hmove
  have hE := D.scopeEdges_expand ht hacross hmove
  have hsides : s(u, w) ∈ γ₁.edges ∧ s(w, v) ∈ γ₁.edges := by
    clear hedge hV hE ht hacross
    induction hmove with
    | head v w γ => exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    | cons p' _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩
  constructor
  · intro g hg
    obtain ⟨-, hg₂, hg₃⟩ := D.mem_extensions.1 hg
    refine ⟨(hg₂ _ hedge).trans (Function.update_self _ _ _), hg₃ _ _ ?_, hg₃ _ _ ?_⟩
    exacts [Finset.mem_union_left _ (List.mem_toFinset.2 hsides.1),
      Finset.mem_union_left _ (List.mem_toFinset.2 hsides.2)]
  · intro b a' x g hx hi
    rw [D.mem_extensions, D.mem_extensions, hV, hE]
    refine and_congr Iff.rfl ⟨fun h => ⟨fun e he => ?_, fun p q hpq => ?_⟩,
      fun h => ⟨fun e he => ?_, fun p q hpq => h.2 p q (Finset.mem_insert_of_mem hpq)⟩⟩
    · exact (h.1 e fun h' => he (Finset.mem_insert_of_mem h')).trans
        (Function.update_of_ne (fun h' : e = s(u, v) => he (h' ▸ Finset.mem_insert_self _ _)) _ _)
    · rcases Finset.mem_insert.1 hpq with h' | h'
      · refine D.agree_states hx ?_
        rw [h']
        rcases List.mem_cons.1 (hmove.edges_perm.mem_iff.1 List.mem_cons_self) with e | h''
        · exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 (e ▸ hsides.2))) hedge
        rcases List.mem_cons.1 h'' with e | h''
        · exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 (e ▸ hsides.1))) hedge
        · exact h''
      · exact h.2 p q h'
    · by_cases h' : e = s(u, v)
      · show g.2 e = Function.update g₀.2 _ i e
        rw [h', Function.update_self, hi]
      · show g.2 e = Function.update g₀.2 _ i e
        rw [Function.update_of_ne h']
        exact h.1 e fun h'' => (Finset.mem_insert.1 h'').elim h' he

theorem mem_extensions_delete [Fintype U] {R : Finset T} {u w : U}
    (hmove : γ.Deletes u w γ₁) (hvert : w ∉ D.scopeVerts γ₁ R)
    (hedge : s(u, w) ∉ D.scopeEdges γ₁ R) (g₀ : (U → J) × (Sym2 U → I)) (c : J) (i : I) :
    (∀ g ∈ D.extensions γ₁ R (Function.update g₀.1 w c, Function.update g₀.2 s(u, w) i),
      g.1 w = c ∧ g.2 s(u, w) = i) ∧
      ∀ {b a' : J} {x : D.Lab γ b a'} (g), D.Agree γ x g → g.1 w = c ∧ g.2 s(u, w) = i →
        (g ∈ D.extensions γ₁ R (Function.update g₀.1 w c, Function.update g₀.2 s(u, w) i) ↔
          g ∈ D.extensions γ R g₀) := by
  have hV := D.scopeVerts_delete (R := R) hmove
  have hE := D.scopeEdges_delete (R := R) hmove
  constructor
  · intro g hg
    obtain ⟨hg₁, hg₂, -⟩ := D.mem_extensions.1 hg
    exact ⟨(hg₁ _ hvert).trans (Function.update_self _ _ _),
      (hg₂ _ hedge).trans (Function.update_self _ _ _)⟩
  · intro b a' x g hx ⟨hc, hi⟩
    rw [D.mem_extensions, D.mem_extensions, hV, hE]
    refine ⟨fun h => ⟨fun z hz => ?_, fun e he => ?_, fun p q hpq => ?_⟩,
      fun h => ⟨fun z hz => ?_, fun e he => ?_,
        fun p q hpq => h.2.2 p q (Finset.mem_insert_of_mem hpq)⟩⟩
    · exact (h.1 z fun h' => hz (Finset.mem_insert_of_mem h')).trans
        (Function.update_of_ne (fun h' : z = w => hz (h' ▸ Finset.mem_insert_self _ _)) _ _)
    · exact (h.2.1 e fun h' => he (Finset.mem_insert_of_mem h')).trans
        (Function.update_of_ne (fun h' : e = s(u, w) => he (h' ▸ Finset.mem_insert_self _ _)) _ _)
    · rcases Finset.mem_insert.1 hpq with h' | h'
      · refine D.agree_states hx (hmove.edges_perm.mem_iff.2 ?_)
        simp [h', Sym2.eq_swap]
      · exact h.2.2 p q h'
    · by_cases h' : z = w
      · show g.1 z = Function.update g₀.1 _ c z
        rw [h', Function.update_self, hc]
      · show g.1 z = Function.update g₀.1 _ c z
        rw [Function.update_of_ne h']
        exact h.1 z fun h'' => (Finset.mem_insert.1 h'').elim h' hz
    · by_cases h' : e = s(u, w)
      · show g.2 e = Function.update g₀.2 _ i e
        rw [h', Function.update_self, hi]
      · show g.2 e = Function.update g₀.2 _ i e
        rw [Function.update_of_ne h']
        exact h.2.1 e fun h'' => (Finset.mem_insert.1 h'').elim h' he

theorem sweepWeight_expand [DecidableEq T] {R : Finset T} {t : T} {u w v : U} (ht : t ∈ R)
    (hacross : D.IsAcross t u w v) (hmove : γ.Expands u w v γ₁) {g : (U → J) × (Sym2 U → I)} :
    D.sweepWeight γ R g = D.dim (g.1 w) * D.weight t g * D.sweepWeight γ₁ (R.erase t) g := by
  have hV := D.scopeVerts_expand ht hacross hmove
  have hw : w ∈ D.scopeVerts γ R := Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨t, ht, by simp [D.triVerts_eq hacross]⟩)
  simp only [sweepWeight, hV, ← Finset.mul_prod_erase R (fun t => D.weight t g) ht]
  have h : ∏ x ∈ D.scopeVerts γ R, D.dim (g.1 x) ^ (1 - (γ.verts.count x : ℤ)) =
      D.dim (g.1 w) *
        ∏ x ∈ D.scopeVerts γ R, D.dim (g.1 x) ^ (1 - (γ₁.verts.count x : ℤ)) := by
    rw [← Finset.mul_prod_erase _ _ hw, ← Finset.mul_prod_erase _ _ hw, ← mul_assoc]
    congr 1
    · rw [hmove.perm.count_eq, List.count_cons_self, mul_comm,
        ← zpow_add_one₀ (D.dim_ne_zero _)]
      congr 1
      push_cast
      ring
    · refine Finset.prod_congr rfl fun x hx => ?_
      rw [hmove.perm.count_eq, List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
  rw [h]
  ring

theorem sweepWeight_delete {R : Finset T} {u w : U} (hne : u ≠ w)
    (hmove : γ.Deletes u w γ₁) (hvert : w ∉ D.scopeVerts γ₁ R) {g : (U → J) × (Sym2 U → I)} :
    D.sweepWeight γ R g = (D.dim (g.1 u))⁻¹ * D.sweepWeight γ₁ R g := by
  have hu : u ∈ D.scopeVerts γ₁ R :=
    Finset.mem_union_left _ (List.mem_toFinset.2 hmove.mem_verts)
  have hw0 : γ₁.verts.count w = 0 := List.count_eq_zero_of_not_mem fun h =>
    hvert (Finset.mem_union_left _ (List.mem_toFinset.2 h))
  simp only [sweepWeight, D.scopeVerts_delete hmove, Finset.prod_insert hvert]
  rw [← Finset.mul_prod_erase _ _ hu, ← Finset.mul_prod_erase _ _ hu]
  have h₁ : γ.verts.count u = γ₁.verts.count u + 1 := by
    rw [hmove.perm.count_eq, List.count_cons_self, List.count_cons_of_ne hne.symm]
  have h₂ : γ.verts.count w = 1 := by
    rw [hmove.perm.count_eq, List.count_cons_of_ne hne, List.count_cons_self, hw0]
  have h₃ : ∀ x ∈ (D.scopeVerts γ₁ R).erase u, γ.verts.count x = γ₁.verts.count x := by
    intro x hx
    obtain ⟨hxu, hx'⟩ := Finset.mem_erase.1 hx
    rw [hmove.perm.count_eq, List.count_cons_of_ne hxu.symm,
      List.count_cons_of_ne fun h : w = x => hvert (h ▸ hx')]
  have h₄ : ∏ x ∈ (D.scopeVerts γ₁ R).erase u, D.dim (g.1 x) ^ (1 - (γ.verts.count x : ℤ)) =
      ∏ x ∈ (D.scopeVerts γ₁ R).erase u, D.dim (g.1 x) ^ (1 - (γ₁.verts.count x : ℤ)) :=
    Finset.prod_congr rfl fun x hx => by rw [h₃ x hx]
  rw [h₁, h₂, h₄]
  rw [show (1 - ((γ₁.verts.count u + 1 : ℕ) : ℤ)) = (1 - (γ₁.verts.count u : ℤ)) + (-1) by
      push_cast; ring,
    zpow_add₀ (D.dim_ne_zero _), zpow_neg_one]
  simp only [Nat.cast_one, sub_self, zpow_zero]
  ring

theorem sum_congr_of_ne_zero {α : Type*} {A B : Finset α} (f : α → k)
    (h : ∀ x, f x ≠ 0 → (x ∈ A ↔ x ∈ B)) : ∑ x ∈ A, f x = ∑ x ∈ B, f x := by
  classical
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := B)]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨(h x hx.2).1 hx.1, hx.2⟩, fun hx => ⟨(h x hx.2).2 hx.1, hx.2⟩⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An expansion carries the tree of a labelling to trees of labellings of the new route. -/
theorem exists_expand {u w v : U} {t : T} (ht : D.IsAcross t u w v)
    (hmove : γ.Expands u w v γ₁) :
    ∃ s : D.word γ ⟶ D.word γ₁, ∀ (b a' : J) (x : D.Lab γ b a'),
      ∃ (i : I) (K : D.Lab γ₁ b a' →₀ k),
        D.tree γ x ≫ s ▷ D.vertexObj a a' = Finsupp.linearCombination k (D.tree γ₁) K ∧
        (∀ g, D.Agree γ x g → g.2 s(u, v) = i) ∧
        ∀ g : (U → J) × (Sym2 U → I), g.2 s(u, v) = i →
          g.2 s(u, w) ∈ D.states u w (g.1 u) (g.1 w) →
          g.2 s(w, v) ∈ D.states w v (g.1 w) (g.1 v) →
          Finsupp.linearCombination k (D.agreeInd γ₁ g) K =
            D.agreeInd γ g x * (D.dim (g.1 w) * D.weight t g) := by
  classical
  induction hmove with
  | @head u a v w γ =>
    obtain ⟨σ, τ, hτ, hexp⟩ := D.expand ht
    refine ⟨σ ▷ D.word γ ≫ (α_ _ _ _).hom, fun b a' x => ?_⟩
    cases x with | cons c₀ i x => ?_
    refine ⟨i.1, ∑ c, ∑ i₁ : D.states u w c₀ c, ∑ i₂ : D.states w v c b,
      Finsupp.single (Lab.cons c i₂ (Lab.cons c₀ i₁ x) : D.Lab (.cons v (.cons w γ)) b a')
        (D.dim c * τ c₀ c b i.1 i₁.1 i₂.1), ?_, fun g hg => hg.2.1, fun g hi hw₁ hw₂ => ?_⟩
    · have h1 : D.tree (.cons v γ) (.cons c₀ i x) ≫
          (σ ▷ D.word γ ≫ (α_ _ _ _).hom) ▷ D.vertexObj a a' =
          (D.node u v c₀ b i ≫ σ ▷ D.vertexObj u c₀ ≫ (α_ _ _ _).hom) ≫
            (D.edgeObj w v ◁ (D.edgeObj u w ◁ D.tree γ x ≫ (α_ _ _ _).inv)) ≫
            (α_ _ _ _).inv := by
        simp only [tree, word, comp_whiskerRight, Category.assoc]
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
        monoidal
      refine h1.trans ?_
      rw [hexp c₀ b i.1 i.2]
      simp only [map_sum, Finsupp.linearCombination_single, Preadditive.sum_comp,
        Linear.smul_comp, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_coe_sort (D.states u w c₀ c)]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [← Finset.sum_coe_sort (D.states w v c b)]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      congr 1
      simp only [tree, word, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul]
      by_cases hA : D.Agree (.cons v γ) (.cons c₀ i x) g
      · obtain ⟨hv, -, hx⟩ := hA
        have hu : g.1 u = c₀ := D.agree_head hx
        rw [hu] at hw₁
        rw [hv] at hw₂
        rw [Finset.sum_eq_single (g.1 w)]
        · rw [Finset.sum_eq_single (⟨_, hw₁⟩ : D.states u w c₀ (g.1 w)),
            Finset.sum_eq_single (⟨_, hw₂⟩ : D.states w v (g.1 w) b)]
          · simp [agreeInd, Agree, hv, hx, hτ, hu, hi]
          · exact fun i₂ _ h => by
              simp [agreeInd, Agree, show g.2 s(w, v) ≠ i₂.1 from fun e => h (Subtype.ext e.symm)]
          · simp
          · exact fun i₁ _ h => Finset.sum_eq_zero fun i₂ _ => by
              simp [agreeInd, Agree, show g.2 s(u, w) ≠ i₁.1 from fun e => h (Subtype.ext e.symm)]
          · simp
        · exact fun c _ h => Finset.sum_eq_zero fun i₁ _ => Finset.sum_eq_zero fun i₂ _ => by
            simp [agreeInd, Agree, Ne.symm h]
        · simp
      · have hA' : ¬(g.1 v = b ∧ D.Agree γ x g) := fun h => hA ⟨h.1, hi, h.2⟩
        simp only [agreeInd, if_neg hA, zero_mul]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i₁ _ =>
          Finset.sum_eq_zero fun i₂ _ => ?_
        rw [if_neg fun h => hA' ⟨h.1, h.2.2.2.2⟩, mul_zero]
  | @cons q a u w v γ γ₁ p' hmove ih =>
    obtain ⟨s, hs⟩ := ih ht
    refine ⟨D.edgeObj q p' ◁ s, fun b a' x => ?_⟩
    cases x with | cons c j x => ?_
    obtain ⟨i, K, hK₁, hK₂, hK₃⟩ := hs c a' x
    refine ⟨i, K.mapDomain fun y => (Lab.cons c j y : D.Lab (.cons p' γ₁) b a'), ?_,
      fun g hg => hK₂ g hg.2.2, fun g h₁ h₂ h₃ => ?_⟩
    · rw [Finsupp.linearCombination_mapDomain]
      have h1 : D.tree (.cons p' γ) (.cons c j x) ≫ (D.edgeObj q p' ◁ s) ▷ D.vertexObj a a' =
          D.node q p' c b j ≫ D.edgeObj q p' ◁ (D.tree γ x ≫ s ▷ D.vertexObj a a') ≫
            (α_ _ _ _).inv := by
        simp only [tree, word, Category.assoc]
        rw [← associator_inv_naturality_middle, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      refine h1.trans ?_
      rw [hK₁]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, whiskerLeft_sum,
        MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Preadditive.sum_comp,
        Linear.comp_smul, Linear.smul_comp]
      rfl
    · rw [Finsupp.linearCombination_mapDomain]
      by_cases hA : g.1 p' = b ∧ g.2 s(q, p') = j
      · convert hK₃ g h₁ h₂ h₃ using 2
        · ext y
          simp [agreeInd, Agree, hA]
        · simp [agreeInd, Agree, hA]
      · have h : ∀ y : D.Lab γ₁ c a', D.agreeInd (b := b) (.cons p' γ₁) g (.cons c j y) = 0 := fun y =>
          if_neg fun h => hA ⟨(D.agree_cons_iff.1 h).1, (D.agree_cons_iff.1 h).2.1⟩
        have h' : D.agreeInd (b := b) (.cons p' γ) g (.cons c j x) = 0 :=
          if_neg fun h => hA ⟨(D.agree_cons_iff.1 h).1, (D.agree_cons_iff.1 h).2.1⟩
        simp [Finsupp.linearCombination_apply, h, h']

/-- The deletion of a backtrack carries the tree of a labelling to trees of labellings of the
shorter route. -/
theorem exists_delete {u w : U} (hne : u ≠ w) (hmove : γ.Deletes u w γ₁) :
    ∃ s : D.word γ ⟶ D.word γ₁, ∀ (b a' : J) (x : D.Lab γ b a'),
      ∃ (c : J) (i : I) (K : D.Lab γ₁ b a' →₀ k),
        D.tree γ x ≫ s ▷ D.vertexObj a a' = Finsupp.linearCombination k (D.tree γ₁) K ∧
        (∀ g, D.Agree γ x g → g.1 w = c ∧ g.2 s(u, w) = i) ∧
        ∀ g : (U → J) × (Sym2 U → I), g.1 w = c → g.2 s(u, w) = i →
          Finsupp.linearCombination k (D.agreeInd γ₁ g) K =
            D.agreeInd γ g x * (D.dim (g.1 u))⁻¹ := by
  classical
  induction hmove with
  | @head u a w γ =>
    obtain ⟨ε, hε⟩ := D.backtrack hne
    refine ⟨(α_ _ _ _).inv ≫ ε ▷ D.word γ ≫ (λ_ _).hom, fun b a' x => ?_⟩
    cases x with | cons c i' x => ?_
    cases x with | cons a₀ i x => ?_
    refine ⟨c, i.1, if h : b = a₀ ∧ i'.1 = i.1 then
      Finsupp.single (h.1 ▸ x : D.Lab γ b a') (D.dim a₀)⁻¹ else 0, ?_,
      fun g hg => ⟨(D.agree_cons_iff.1 (D.agree_cons_iff.1 hg).2.2).1,
        (D.agree_cons_iff.1 (D.agree_cons_iff.1 hg).2.2).2.1⟩, fun g hw hi => ?_⟩
    · have h1 : D.tree (.cons u (.cons w γ)) (.cons c i' (.cons a₀ i x)) ≫
          ((α_ _ _ _).inv ≫ ε ▷ D.word γ ≫ (λ_ _).hom) ▷ D.vertexObj a a' =
          (D.node w u c b i' ≫ D.edgeObj w u ◁ D.node u w a₀ c i ≫ (α_ _ _ _).inv ≫
            ε ▷ D.vertexObj u a₀ ≫ (λ_ (D.vertexObj u a₀)).hom) ≫ D.tree γ x := by
        simp only [tree, word, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        have e : 𝟙_ C ◁ D.tree γ x ≫ (λ_ _).hom = (λ_ _).hom ≫ D.tree γ x :=
          leftUnitor_naturality _
        rw [← e, ← whisker_exchange_assoc]
        monoidal
      refine h1.trans ?_
      rw [hε a₀ c b i.1 i.2 i'.1 i'.2]
      by_cases h : b = a₀ ∧ i'.1 = i.1
      · rw [dif_pos h, dif_pos h, Linear.smul_comp, Finsupp.linearCombination_single]
        obtain ⟨rfl, -⟩ := h
        simp
      · rw [dif_neg h, dif_neg h]
        simp
    · by_cases h : b = a₀ ∧ i'.1 = i.1
      · rw [dif_pos h, Finsupp.linearCombination_single, smul_eq_mul]
        obtain ⟨rfl, hii⟩ := h
        by_cases hA : D.Agree γ x g
        · have hu : g.1 u = b := D.agree_head hA
          simp [agreeInd, hA, hu, hw, hi, hii, Sym2.eq_swap (a := w) (b := u)]
        · simp [agreeInd, hA]
      · rw [dif_neg h, map_zero]
        have hA : ¬D.Agree (.cons u (.cons w γ)) (.cons c i' (.cons a₀ i x) : D.Lab _ b a') g := by
          rintro ⟨hb, hi', -, -, hx⟩
          exact h ⟨hb.symm.trans (D.agree_head hx), by rw [← hi', Sym2.eq_swap, hi]⟩
        simp [agreeInd, hA]
  | @cons q a u w γ γ₁ p' hmove ih =>
    obtain ⟨s, hs⟩ := ih hne
    refine ⟨D.edgeObj q p' ◁ s, fun b a' x => ?_⟩
    cases x with | cons c j x => ?_
    obtain ⟨e, i, K, hK₁, hK₂, hK₃⟩ := hs c a' x
    refine ⟨e, i, K.mapDomain fun y => (Lab.cons c j y : D.Lab (.cons p' γ₁) b a'), ?_,
      fun g hg => hK₂ g (D.agree_cons_iff.1 hg).2.2, fun g h₁ h₂ => ?_⟩
    · rw [Finsupp.linearCombination_mapDomain]
      have h1 : D.tree (.cons p' γ) (.cons c j x) ≫ (D.edgeObj q p' ◁ s) ▷ D.vertexObj a a' =
          D.node q p' c b j ≫ D.edgeObj q p' ◁ (D.tree γ x ≫ s ▷ D.vertexObj a a') ≫
            (α_ _ _ _).inv := by
        simp only [tree, word, Category.assoc]
        rw [← associator_inv_naturality_middle, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      refine h1.trans ?_
      rw [hK₁]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, whiskerLeft_sum,
        MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum, Preadditive.sum_comp,
        Linear.comp_smul, Linear.smul_comp]
      rfl
    · rw [Finsupp.linearCombination_mapDomain]
      by_cases hA : g.1 p' = b ∧ g.2 s(q, p') = j
      · convert hK₃ g h₁ h₂ using 2
        · ext y
          simp [agreeInd, hA]
        · simp [agreeInd, hA]
      · have h : ∀ y : D.Lab γ₁ c a', D.agreeInd (b := b) (.cons p' γ₁) g (.cons c j y) = 0 :=
          fun y => if_neg fun h => hA ⟨(D.agree_cons_iff.1 h).1, (D.agree_cons_iff.1 h).2.1⟩
        have h' : D.agreeInd (b := b) (.cons p' γ) g (.cons c j x) = 0 :=
          if_neg fun h => hA ⟨(D.agree_cons_iff.1 h).1, (D.agree_cons_iff.1 h).2.1⟩
        simp [Finsupp.linearCombination_apply, h, h']

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A labelling of a simple route comes from one colouring over its cells. -/
theorem exists_agree (hγ : γ.verts.Nodup) (x : D.Lab γ b a')
    (g₀ : (U → J) × (Sym2 U → I)) :
    ∃ g, D.Agree γ x g ∧ (∀ u ∉ γ.verts, g.1 u = g₀.1 u) ∧ ∀ e ∉ γ.edges, g.2 e = g₀.2 e := by
  induction x with
  | nil u b =>
    exact ⟨(Function.update g₀.1 u b, g₀.2), by simp [Agree],
      fun v hv => Function.update_of_ne (fun e => hv (by simp [verts, e])) _ _, fun _ _ => rfl⟩
  | @cons u a v γ b a' c i x ih =>
    obtain ⟨g, hg, hV, hE⟩ := ih (List.nodup_cons.1 hγ).2
    have hv : v ∉ γ.verts := (List.nodup_cons.1 hγ).1
    have he : s(u, v) ∉ γ.edges := fun h' =>
      hv (γ.mem_verts_of_mem_edges h' (Sym2.mem_mk_right _ _))
    refine ⟨(Function.update g.1 v b, Function.update g.2 s(u, v) i.1),
      ⟨Function.update_self _ _ _, Function.update_self _ _ _, ?_⟩,
      fun w hw => ?_, fun e he' => ?_⟩
    · exact D.agree_congr hg (fun w hw => (Function.update_of_ne
        (fun e : w = v => hv (e ▸ hw)) _ _).symm)
        fun e he' => (Function.update_of_ne (fun e' : e = s(u, v) => he (e' ▸ he')) _ _).symm
    · simp only [verts, List.mem_cons, not_or] at hw
      exact (Function.update_of_ne hw.1 _ _).trans (hV w hw.2)
    · simp only [edges, List.mem_cons, not_or] at he'
      exact (Function.update_of_ne he'.1 _ _).trans (hE e he'.2)

/-- **A sweep.**  Some morphism of the words carries the tree of every labelling of the first
route to the combination of the trees of the last one whose coefficients are the sums of the
weights of the colourings that agree with both. -/
theorem Sweeps.exists_tree_comp [Fintype U] [DecidableEq T] {γ' : Route U p a} {R : Finset T}
    (h : D.Sweeps γ' γ R) :
    ∃ T₀ : D.word γ ⟶ D.word γ', ∀ (g₀ : (U → J) × (Sym2 U → I)) (b a' : J) (x : D.Lab γ b a'),
      D.tree γ x ≫ T₀ ▷ D.vertexObj a a' =
        ∑ z : D.Lab γ' b a', (∑ g ∈ D.extensions γ R g₀,
          D.agreeInd γ g x * D.agreeInd γ' g z * D.sweepWeight γ R g) • D.tree γ' z := by
  classical
  induction h with
  | refl h =>
    refine ⟨𝟙 _, fun g₀ b a' x => ?_⟩
    rw [id_whiskerRight, Category.comp_id]
    obtain ⟨g₁, hg₁, hV, hE⟩ := D.exists_agree h x g₀
    have hext : g₁ ∈ D.extensions γ' ∅ g₀ := by
      simp only [extensions, scopeVerts, scopeEdges, Finset.biUnion_empty, Finset.union_empty,
        Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨hV, hE, fun u v huv => D.agree_states hg₁ huv⟩
    have huniq : ∀ g ∈ D.extensions γ' ∅ g₀, D.Agree γ' x g → g = g₁ := by
      intro g hg hgx
      simp only [extensions, scopeVerts, scopeEdges, Finset.biUnion_empty, Finset.union_empty,
        Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hg
      refine Prod.ext (funext fun u => ?_) (funext fun e => ?_)
      · by_cases hu : u ∈ γ'.verts
        · exact D.agree_verts hgx hg₁ hu
        · exact (hg.1 u hu).trans (hV u hu).symm
      · by_cases he : e ∈ γ'.edges
        · exact D.agree_edges hgx hg₁ he
        · exact (hg.2.1 e he).trans (hE e he).symm
    have hw : D.sweepWeight γ' ∅ g₁ = 1 := by
      rw [sweepWeight, Finset.prod_empty, one_mul]
      refine Finset.prod_eq_one fun u hu => ?_
      simp only [scopeVerts, Finset.biUnion_empty, Finset.union_empty, List.mem_toFinset] at hu
      rw [List.count_eq_one_of_mem h hu]
      simp
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single g₁ (fun g hg hne => ?_) (fun h' => absurd hext h')]
      · simp [agreeInd, hg₁, hw]
      · have : ¬D.Agree γ' x g := fun hgx => hne (huniq g hg hgx)
        simp [agreeInd, this]
    · intro z _ hz
      rw [Finset.sum_eq_zero fun g _ => ?_, zero_smul]
      by_cases hgx : D.Agree γ' x g
      · have : ¬D.Agree γ' z g := fun hgz => hz (D.agree_unique hgz hgx)
        simp [agreeInd, this]
      · simp [agreeInd, hgx]
    · simp
  | @expand γ γ₁ R t u w v ht hacross hmove hedge _ ih =>
    obtain ⟨s₀, hs⟩ := D.exists_expand hacross hmove
    obtain ⟨T₁, hT₁⟩ := ih
    refine ⟨s₀ ≫ T₁, fun g₀ b a' x => ?_⟩
    obtain ⟨i, K, hK₁, hK₂, hK₃⟩ := hs b a' x
    let g₀' : (U → J) × (Sym2 U → I) := (g₀.1, Function.update g₀.2 s(u, v) i)
    rw [comp_whiskerRight, reassoc_of% hK₁]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
      Linear.smul_comp, hT₁ g₀', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmem := D.mem_extensions_expand ht hacross hmove hedge g₀ i
    have hsw := fun g => D.sweepWeight_expand ht hacross hmove (g := g)
    calc ∑ g ∈ D.extensions γ₁ (R.erase t) g₀', ∑ y ∈ K.support,
          K y * (D.agreeInd γ₁ g y * D.agreeInd γ' g z * D.sweepWeight γ₁ (R.erase t) g) =
        ∑ g ∈ D.extensions γ₁ (R.erase t) g₀',
          Finsupp.linearCombination k (D.agreeInd γ₁ g) K *
            (D.agreeInd γ' g z * D.sweepWeight γ₁ (R.erase t) g) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by rw [smul_eq_mul]; ring
      _ = ∑ g ∈ D.extensions γ₁ (R.erase t) g₀',
          D.agreeInd γ g x * D.agreeInd γ' g z * D.sweepWeight γ R g := by
          refine Finset.sum_congr rfl fun g hg => ?_
          obtain ⟨hi, hw₁, hw₂⟩ := hmem.1 g hg
          rw [hK₃ g hi hw₁ hw₂, hsw g]
          ring
      _ = _ := by
          refine sum_congr_of_ne_zero _ fun g hg => ?_
          have hgx : D.Agree γ x g := by
            by_contra hgx
            exact hg (by simp [agreeInd, hgx])
          exact hmem.2 g hgx (hK₂ g hgx)
  | @delete γ γ₁ R u w hne hmove hvert hedge _ ih =>
    obtain ⟨s₀, hs⟩ := D.exists_delete hne hmove
    obtain ⟨T₁, hT₁⟩ := ih
    refine ⟨s₀ ≫ T₁, fun g₀ b a' x => ?_⟩
    obtain ⟨c, i, K, hK₁, hK₂, hK₃⟩ := hs b a' x
    let g₀' : (U → J) × (Sym2 U → I) :=
      (Function.update g₀.1 w c, Function.update g₀.2 s(u, w) i)
    rw [comp_whiskerRight, reassoc_of% hK₁]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
      Linear.smul_comp, hT₁ g₀', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmem := D.mem_extensions_delete hmove hvert hedge g₀ c i
    have hsw := fun g => D.sweepWeight_delete hne hmove hvert (g := g)
    calc ∑ g ∈ D.extensions γ₁ R g₀', ∑ y ∈ K.support,
          K y * (D.agreeInd γ₁ g y * D.agreeInd γ' g z * D.sweepWeight γ₁ R g) =
        ∑ g ∈ D.extensions γ₁ R g₀', Finsupp.linearCombination k (D.agreeInd γ₁ g) K *
            (D.agreeInd γ' g z * D.sweepWeight γ₁ R g) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by rw [smul_eq_mul]; ring
      _ = ∑ g ∈ D.extensions γ₁ R g₀',
          D.agreeInd γ g x * D.agreeInd γ' g z * D.sweepWeight γ R g := by
          refine Finset.sum_congr rfl fun g hg => ?_
          obtain ⟨hc, hi⟩ := hmem.1 g hg
          rw [hK₃ g hc hi, hsw g]
          ring
      _ = _ := by
          refine sum_congr_of_ne_zero _ fun g hg => ?_
          have hgx : D.Agree γ x g := by
            by_contra hgx
            exact hg (by simp [agreeInd, hgx])
          exact hmem.2 g hgx (hK₂ g hgx)

end LinkData

end ShortProofs.TuraevViroExtended
