import Canon.Other.Proofs.FiniteType.JacobiDiagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Spaces of Jacobi diagrams

The moves AS, IHX, STU and the grafting of a leg used in link relations, and the modules spanned by
Jacobi diagrams modulo these relations.

## Main definitions

* `Canon.FiniteType.JacobiModule R P`: diagrams satisfying `P` modulo isomorphism, AS, IHX and STU.
* `Canon.FiniteType.ClosedJacobiSpace R X`, `Canon.FiniteType.OpenJacobiSpace R C`: closed diagrams
  on a skeleton, and open diagrams with coloured legs.
* `Canon.FiniteType.MixedJacobiSpace R X C`: mixed diagrams modulo link relations as well.
* `Canon.FiniteType.TrivalentSpace R`: all trivalent graphs.
-/

namespace Canon.FiniteType

open JacobiDiagram

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- The diagram with the cyclic order at the internal vertex `w` reversed. -/
def flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) : JacobiDiagram X C :=
  D.rewire (Equiv.swap (vertexEnd w 1) (vertexEnd w 2))

/-- For internal vertices `u` and `w` joined by an edge from the end `i` of `u` to the end `j` of
`w`: the cyclic permutation `(u, i+1) ↦ (u, i+2) ↦ (w, j+1) ↦ (u, i+1)` of three of the four other
ends at these vertices. -/
def ihxCycle (D : JacobiDiagram X C) (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) : Equiv.Perm D.Ends :=
  Equiv.swap (vertexEnd u (i + 1)) (vertexEnd u (i + 2)) *
    Equiv.swap (vertexEnd u (i + 2)) (vertexEnd w (j + 1))

/-- The diagram with the vertices numbered `p` and `p + 1` on the component `x` exchanged. -/
def swapPoints (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) : JacobiDiagram X C :=
  D.rewire (Equiv.swap (pointEnd x ⟨p, by omega⟩) (pointEnd x ⟨p + 1, hp⟩))

/-- The ends of the diagram obtained by merging the vertices `p` and `p + 1` of the component `x`
into one, joined to a new internal vertex (the last one): the new edge runs from its end `0` to the
merged vertex, the vertex `p` becomes its end `2` and the vertex `p + 1` its end `1`. -/
def mergeEnd (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) :
    D.Ends ⊕ Fin 2 → End (D.numVertices + 1)
      (fun y => if y = x then D.numPoints y - 1 else D.numPoints y) D.numLegs
  | .inl (.inl (w, i)) => vertexEnd w.castSucc i
  | .inl (.inr (.inl ⟨y, j⟩)) =>
    if h : y = x ∧ (j : ℕ) = p then vertexEnd (Fin.last _) 2
    else if h' : y = x ∧ (j : ℕ) = p + 1 then vertexEnd (Fin.last _) 1
    else pointEnd y ⟨if y = x ∧ p + 1 < j then j - 1 else j, by
      rcases eq_or_ne y x with rfl | hy
      · simp only [true_and, if_true] at h h' ⊢
        have := j.2
        split_ifs <;> omega
      · simp [hy]⟩
  | .inl (.inr (.inr a)) => legEnd a
  | .inr i =>
    if i = 0 then vertexEnd (Fin.last _) 0
    else pointEnd x ⟨p, by simp only [if_true]; omega⟩

/-- The ends of the diagram obtained by grafting the leg `a` at the leg `b`: a new internal vertex
(the last one) is put on the edge of `b` next to it, with the ends `0`, `1`, `2` leading to the edge
of `a`, to `b` and to the rest of the edge of `b`; the legs after `a` move down by one. -/
def graftEnd (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) :
    D.Ends ⊕ Fin 2 → End (D.numVertices + 1) D.numPoints (D.numLegs - 1)
  | .inl (.inl (w, i)) => vertexEnd w.castSucc i
  | .inl (.inr (.inl q)) => .inr (.inl q)
  | .inl (.inr (.inr c)) =>
    if h : c = a then vertexEnd (Fin.last _) 0
    else if c = b then vertexEnd (Fin.last _) 2
    else legEnd ⟨if a < c then c - 1 else c, by
      have := c.2; have := a.2; have := Fin.val_ne_of_ne h
      split_ifs <;> omega⟩
  | .inr i =>
    if i = 0 then vertexEnd (Fin.last _) 1
    else legEnd ⟨if a < b then b - 1 else b, by
      have := b.2; have := a.2; have := Fin.val_ne_of_ne hab
      split_ifs <;> omega⟩

theorem mergeEnd_bijective (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) : Function.Bijective (D.mergeEnd x p hp) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have key : ∀ q q' : Σ y, Fin (D.numPoints y), q.1 = q'.1 → (q.2 : ℕ) = q'.2 → q = q' := by
      rintro ⟨y, j⟩ ⟨y', j'⟩ (e : y = y') h
      subst e
      exact congrArg (Sigma.mk y) (Fin.ext h)
    rintro ((⟨w, i⟩ | ⟨y, j⟩ | a) | i) ((⟨w', i'⟩ | ⟨y', j'⟩ | a') | i') h <;>
      simp only [mergeEnd] at h
    all_goals (try split_ifs at h)
    all_goals replace h := congrArg (Sum.map id (Sum.map (fun q => (q.1, (q.2 : ℕ))) id)) h
    all_goals (try simp only [Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h)
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
    all_goals first | grind | (apply key <;> grind)
  · have h : ∑ y, ((if y = x then D.numPoints y - 1 else D.numPoints y) +
        if y = x then 1 else 0) = ∑ y, D.numPoints y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_ne y x with rfl | hy
      · simp only [if_true]; omega
      · simp [hy]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h
    simp only [Finset.mem_univ, if_true] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    omega

/-- The diagram obtained by merging two neighbouring vertices of the skeleton into one that is
joined to a new internal vertex: the left-hand side of the STU relation. -/
def mergePoints (D : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) : JacobiDiagram X C :=
  ofBijection D.colour (Sum.map D.mate Fin.rev) (fun e => by rcases e with e | e <;> simp)
    (fun e => by
      rcases e with e | e
      · simp [D.mate_ne e]
      · fin_cases e <;> simp)
    (D.mergeEnd x p hp) (D.mergeEnd_bijective x p hp)

theorem graftEnd_bijective (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) :
    Function.Bijective (D.graftEnd a b hab) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ((⟨w, i⟩ | q | c) | i) ((⟨w', i'⟩ | q' | c') | i') h <;>
      simp only [graftEnd] at h
    all_goals (try split_ifs at h)
    all_goals (try simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at h)
    all_goals grind
  · have := a.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    omega

/-- The diagram obtained by attaching the edge of the leg `a` to the edge of the leg `b`, next to
`b`: one term of a link relation. -/
def graft (D : JacobiDiagram X C) (a b : Fin D.numLegs) (hab : b ≠ a) : JacobiDiagram X C :=
  ofBijection (fun c => D.colour ⟨if (c : ℕ) < a then c else c + 1, by
      have := c.2; split_ifs <;> omega⟩)
    (Sum.map D.mate Fin.rev) (fun e => by rcases e with e | e <;> simp)
    (fun e => by
      rcases e with e | e
      · simp [D.mate_ne e]
      · fin_cases e <;> simp)
    (D.graftEnd a b hab) (D.graftEnd_bijective a b hab)

end JacobiDiagram

noncomputable section

variable (R : Type*) [CommRing R] {X : Skeleton} {C : Type*}

/-- The relations between Jacobi diagrams: isomorphic diagrams are equal; AS, a diagram plus the
same diagram with the cyclic order reversed at one internal vertex; IHX, the sum of the three
diagrams obtained from one by cyclically permuting three of the four ends around an edge joining
two different internal vertices; STU, `S - T + U` for a diagram `T` with neighbouring vertices `p`,
`p + 1` on the skeleton, `U` with the two exchanged and `S` with the two merged.


-/
def jacobiRelations : Set (JacobiDiagram X C →₀ R) :=
  {r | ∃ D D' : JacobiDiagram X C, Nonempty (D.Iso D') ∧
    r = Finsupp.single D 1 - Finsupp.single D' 1} ∪
  {r | ∃ (D : JacobiDiagram X C) (w : Fin D.numVertices),
    r = Finsupp.single D 1 + Finsupp.single (D.flipVertex w) 1} ∪
  {r | ∃ (D : JacobiDiagram X C) (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3), u ≠ w ∧ D.mate (vertexEnd u i) = vertexEnd w j ∧
    r = Finsupp.single D 1 + Finsupp.single (D.rewire (D.ihxCycle u i w j)) 1 +
      Finsupp.single (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) 1} ∪
  {r | ∃ (T : JacobiDiagram X C) (x : X.Component) (p : ℕ) (hp : p + 1 < T.numPoints x),
    r = Finsupp.single (T.mergePoints x p hp) 1 - Finsupp.single T 1 +
      Finsupp.single (T.swapPoints x p hp) 1}

/-- The submodule of combinations of diagrams satisfying `P` spanned by the relations all of whose
terms satisfy `P`. -/
def jacobiRelationSubmodule (P : JacobiDiagram X C → Prop) : Submodule R ({D // P D} →₀ R) :=
  Submodule.span R {r | r.mapDomain Subtype.val ∈ jacobiRelations R}

/-- The module spanned by the Jacobi diagrams on `X` with legs coloured by `C` that satisfy `P`,
modulo isomorphism and those AS, IHX and STU relations all of whose terms satisfy `P`.


-/
def JacobiModule (P : JacobiDiagram X C → Prop) : Type _ :=
  ({D // P D} →₀ R) ⧸ jacobiRelationSubmodule R P

instance (P : JacobiDiagram X C → Prop) : AddCommGroup (JacobiModule R P) :=
  inferInstanceAs (AddCommGroup (({D // P D} →₀ R) ⧸ jacobiRelationSubmodule R P))

instance (P : JacobiDiagram X C → Prop) : Module R (JacobiModule R P) :=
  inferInstanceAs (Module R (({D // P D} →₀ R) ⧸ jacobiRelationSubmodule R P))

namespace JacobiModule

variable {R} {P : JacobiDiagram X C → Prop}

/-- The class of a combination of diagrams. -/
def ofCombination : ({D // P D} →₀ R) →ₗ[R] JacobiModule R P :=
  (jacobiRelationSubmodule R P).mkQ

/-- The class of a diagram in the module of diagrams modulo the relations.

-/
def mk (D : JacobiDiagram X C) (h : P D) : JacobiModule R P :=
  ofCombination (Finsupp.single ⟨D, h⟩ 1)

theorem ofCombination_eq_zero {r : {D // P D} →₀ R}
    (h : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    (ofCombination r : JacobiModule R P) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

theorem mk_sub_mk_eq_zero {D D' : JacobiDiagram X C} (h : P D) (h' : P D') (e : D.Iso D') :
    (mk D h : JacobiModule R P) - mk D' h' = 0 := by
  rw [mk, mk, ← map_sub]
  refine ofCombination_eq_zero ?_
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  exact Or.inl (Or.inl (Or.inl ⟨D, D', ⟨e⟩, rfl⟩))

/-- Isomorphic diagrams have the same class. -/
theorem mk_eq_of_iso {D D' : JacobiDiagram X C} (h : P D) (h' : P D') (e : D.Iso D') :
    (mk D h : JacobiModule R P) = mk D' h' :=
  sub_eq_zero.1 (mk_sub_mk_eq_zero h h' e)

/-- A linear map out of a module of Jacobi diagrams is fixed by its values on diagrams. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : JacobiModule R P →ₗ[R] M}
    (h : ∀ D hD, f (mk D hD) = g (mk D hD)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (h D.1 D.2))

/-- The linear map with given values on diagrams which respect the relations. -/
def lift {M : Type*} [AddCommGroup M] [Module R M] (f : {D // P D} → M)
    (hf : ∀ r : {D // P D} →₀ R, r.mapDomain Subtype.val ∈ jacobiRelations R →
      Finsupp.linearCombination R f r = 0) : JacobiModule R P →ₗ[R] M :=
  (jacobiRelationSubmodule R P).liftQ (Finsupp.linearCombination R f) <| by
    rw [jacobiRelationSubmodule, Submodule.span_le]
    exact fun r hr => hf r hr

@[simp]
theorem lift_mk {M : Type*} [AddCommGroup M] [Module R M] (f : {D // P D} → M)
    (hf : ∀ r : {D // P D} →₀ R, r.mapDomain Subtype.val ∈ jacobiRelations R →
      Finsupp.linearCombination R f r = 0) (D : JacobiDiagram X C) (h : P D) :
    lift f hf (mk D h) = f ⟨D, h⟩ := by
  exact (Submodule.liftQ_apply _ _ _).trans (by simp)

variable (R P)

/-- The part of degree `n`: the span of the diagrams with `2 n` vertices.

-/
def degreePart (n : ℕ) : Submodule R (JacobiModule R P) :=
  Submodule.span R {v | ∃ (D : JacobiDiagram X C) (h : P D), D.degree = n ∧ mk D h = v}

end JacobiModule

/-- The diagrams on the skeleton `X` with legs coloured by `C` in which every component meets the
skeleton or has a leg, modulo AS, IHX and STU alone (no label has link relations): the module from
which the spaces of closed, open and mixed diagrams are made. -/
abbrev StarredSpace (X : Skeleton) (C : Type*) : Type _ :=
  JacobiModule R (fun D : JacobiDiagram X C => D.HasNoClosedComponent)

/-- The space `C(X)` of closed Jacobi diagrams on the skeleton `X`.

-/
abbrev ClosedJacobiSpace (X : Skeleton) : Type _ :=
  JacobiModule R (fun D : JacobiDiagram X Empty => D.HasNoClosedComponent)

/-- The space of open Jacobi diagrams with legs coloured by `C`; for one colour it is `B`.


-/
abbrev OpenJacobiSpace (C : Type*) : Type _ :=
  JacobiModule R (fun D : JacobiDiagram (Skeleton.circles 0) C => D.HasNoClosedComponent)

/-- The space of vertex-oriented trivalent graphs modulo AS and IHX, the empty graph included.


-/
abbrev TrivalentSpace : Type _ :=
  JacobiModule R (fun _ : JacobiDiagram (Skeleton.circles 0) Empty => True)

/-- The submodule spanned by the link relations: for a diagram, a leg `a` and a colour `y`, the sum
over the other legs `b` of colour `y` of the diagrams with the edge of `a` attached at `b`.


-/
def linkRelations [DecidableEq C] :
    Submodule R (JacobiModule R fun D : JacobiDiagram X C => D.HasNoClosedComponent) :=
  Submodule.span R {v | ∃ (D : JacobiDiagram X C) (a : Fin D.numLegs) (y : C)
    (h : ∀ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
      (D.graft a b b.2.1).HasNoClosedComponent),
    D.HasNoClosedComponent ∧
      v = ∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
        JacobiModule.mk (D.graft a b b.2.1) (h b)}

/-- The space `C(x₁, …, xₙ | y₁, …, yₘ)` of mixed Jacobi diagrams: skeleton `X`, legs coloured by
`C`, modulo STU, IHX, AS and link relations.


-/
abbrev MixedJacobiSpace (X : Skeleton) (C : Type*) [DecidableEq C] : Type _ :=
  JacobiModule R (fun D : JacobiDiagram X C => D.HasNoClosedComponent) ⧸
    linkRelations R (X := X) (C := C)

end

end Canon.FiniteType
