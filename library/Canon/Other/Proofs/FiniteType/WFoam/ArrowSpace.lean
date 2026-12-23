import Canon.Other.Proofs.FiniteType.WFoam.Skeleton
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Arrow diagrams on foam skeleta

Arrow diagrams on uni-trivalent skeleta with caps and wens, their relations and the quotient in
each degree, which is written `A^sw` in Bar-Natan and Dancso's paper. In the class of orientable
foams the diagrams have no wens.
-/

namespace Canon.FiniteType.WFoam

open WKnot ArrowEnd

/-- An arrow diagram of degree `m` on a graph in a class of foams: a word on the graph, allowed
in the class, with `m` arrows, which carry no signs. The chiralities and wens of the word belong
to its skeleton; on orientable foams there are no wens.

-/
abbrev ArrowFoam (c : FoamClass) (G : FoamGraph) (m : ℕ) : Type :=
  {W : FoamWord G // c.Allows W ∧ W.arrows.card = m}

namespace ArrowFoam

variable {c : FoamClass} {G : FoamGraph} {m k : ℕ}

/-- The diagram has the chiralities `χ` and is obtained by putting the pieces `site` in the places
of the context `ctx`. -/
def IsFilling (W : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
    (ctx : G.Strand → List (Mark ⊕ Fin k)) (site : Fin k → List Mark) : Prop :=
  W.1.chirality = χ ∧ W.1.word = fill ctx site

end ArrowFoam

variable (K : Type*) [CommRing K] (c : FoamClass) (G : FoamGraph) (m : ℕ)

/-- The relators that forget the names of the arrows and the point from which a circle is read. -/
def renamingRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ W W' : ArrowFoam c G m, W'.1.chirality = W.1.chirality ∧
    ((∃ f : ℕ → ℕ, Set.InjOn f ↑W.1.arrows ∧
        ∀ s, W'.1.word s = (W.1.word s).map (renameMark f)) ∨
      ∃ o u v, W.1.word (Sum.inr o) = u ++ v ∧ W'.1.word (Sum.inr o) = v ++ u ∧
        ∀ s, s ≠ Sum.inr o → W'.1.word s = W.1.word s) ∧
    x = Finsupp.single W 1 - Finsupp.single W' 1}

/-- The tails commute (TC) relators: two diagrams which differ in the order of two neighbouring
tails. -/
def tcRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W W' : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 1)) (a b : ℕ), IsContext ctx ∧
    W.IsFilling χ ctx ![[Mark.foot (a, tail), Mark.foot (b, tail)]] ∧
    W'.IsFilling χ ctx ![[Mark.foot (b, tail), Mark.foot (a, tail)]] ∧
    x = Finsupp.single W 1 - Finsupp.single W' 1}

/-- The RI relators: an arrow between neighbouring points minus the same arrow reversed. -/
def riRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W W' : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 1)) (a : ℕ), IsContext ctx ∧
    W.IsFilling χ ctx ![[Mark.foot (a, tail), Mark.foot (a, head)]] ∧
    W'.IsFilling χ ctx ![[Mark.foot (a, head), Mark.foot (a, tail)]] ∧
    x = Finsupp.single W 1 - Finsupp.single W' 1}

/-- The four ways in which arrows `a` and `b` meet three strands `i`, `j`, `k` in the 4T relation,
`b` running from `j` to `k` and `a` from `i` to either of them. Read along the strands they are
`a_ij a_jk`, `a_ik a_jk` and the reversed products `a_jk a_ij`, `a_jk a_ik`. -/
def fourTermSites (a b : ℕ) : Fin 4 → Fin 3 → List Mark :=
  ![![[Mark.foot (a, tail)], [Mark.foot (a, head), Mark.foot (b, tail)], [Mark.foot (b, head)]],
    ![[Mark.foot (a, tail)], [Mark.foot (b, tail)], [Mark.foot (a, head), Mark.foot (b, head)]],
    ![[Mark.foot (a, tail)], [Mark.foot (b, tail), Mark.foot (a, head)], [Mark.foot (b, head)]],
    ![[Mark.foot (a, tail)], [Mark.foot (b, tail)], [Mark.foot (b, head), Mark.foot (a, head)]]]

/-- The 4T relators: `a_ij + a_ik` commutes with `a_jk`, where the three places lie on any
strands.
-/
def fourTermRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W : Fin 4 → ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 3)) (a b : ℕ), IsContext ctx ∧
    (∀ i, (W i).IsFilling χ ctx (fourTermSites a b i)) ∧
    x = Finsupp.single (W 0) 1 + Finsupp.single (W 1) 1 -
      (Finsupp.single (W 2) 1 + Finsupp.single (W 3) 1)}

/-- The vertex invariance (VI) relators: with the other end of an arrow held fixed, the sum over
the three edges at a vertex of the diagrams in which the remaining end, a tail or a head, sits on
that edge next to the vertex, each with sign `+` if the edge points into the vertex and `-` if
not. -/
def viRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W : Fin 3 → ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 3)) (v : Fin G.numVertices) (e : EndPoint ℕ),
    IsContext ctx ∧
    (∀ i, IsPlaceAtSlot ctx v (![Role.stem, Role.inner, Role.outer] i) i) ∧
    (∀ i, (W i).IsFilling χ ctx fun j => if j = i then [Mark.foot e] else []) ∧
    x = ∑ i, Finsupp.single (W i)
      (((G.slotSign v (![Role.stem, Role.inner, Role.outer] i) : ℤ) : K))}

/-- The cap pull-out (CP) relators: diagrams with an arrow head next to a cap.
-/
def cpRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 1)) (a : ℕ), IsContext ctx ∧
    IsPlaceAtCap ctx 0 ∧ W.IsFilling χ ctx ![[Mark.foot (a, head)]] ∧
    x = Finsupp.single W 1}

/-- The W² and CW relators: two neighbouring wens, and one wen next to a cap, may be deleted. -/
def wenCancelRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W W' : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 1)) (wens : List Mark), IsContext ctx ∧
    (wens = [Mark.wen, Mark.wen] ∨ IsPlaceAtCap ctx 0 ∧ wens = [Mark.wen]) ∧
    W.IsFilling χ ctx ![wens] ∧ W'.IsFilling χ ctx ![[]] ∧
    x = Finsupp.single W 1 - Finsupp.single W' 1}

/-- The flip (FR) relators: a wen commutes with a head and anticommutes with a tail. -/
def flipRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W W' : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 1)) (a : ℕ) (t : ArrowEnd), IsContext ctx ∧
    W.IsFilling χ ctx ![[Mark.wen, Mark.foot (a, t)]] ∧
    W'.IsFilling χ ctx ![[Mark.foot (a, t), Mark.wen]] ∧
    x = Finsupp.single W 1 - Finsupp.single W' (if t = head then 1 else -1)}

/-- The twisted vertex (TV) relators: a wen on each edge next to a vertex changes its chirality. -/
def twistRelators : Set (ArrowFoam c G m →₀ K) :=
  {x | ∃ (W W' : ArrowFoam c G m) (χ : Fin G.numVertices → ℤˣ)
      (ctx : G.Strand → List (Mark ⊕ Fin 3)) (v : Fin G.numVertices), IsContext ctx ∧
    (∀ i, IsPlaceAtSlot ctx v (![Role.stem, Role.inner, Role.outer] i) i) ∧
    W.IsFilling χ ctx (fun _ => []) ∧
    W'.IsFilling (Function.update χ v (-χ v)) ctx (fun _ => [Mark.wen]) ∧
    x = Finsupp.single W 1 - Finsupp.single W' 1}

/-- The relators that do not involve wens: 4T, TC, RI, VI and CP, with the relators that forget
names and starting points. -/
def arrowRelators : Set (ArrowFoam c G m →₀ K) :=
  renamingRelators K c G m ∪ tcRelators K c G m ∪ riRelators K c G m ∪
    fourTermRelators K c G m ∪ viRelators K c G m ∪ cpRelators K c G m

/-- The relators of wens: W², CW, FR and TV. -/
def wenRelators : Set (ArrowFoam c G m →₀ K) :=
  wenCancelRelators K c G m ∪ flipRelators K c G m ∪ twistRelators K c G m

/-- The relations between arrow diagrams of degree `m` on foam skeleta: 4T, TC, RI, VI and CP,
and in the class of all foams also the relations W², CW, FR and TV of wens.

-/
noncomputable def arrowRelations : Submodule K (ArrowFoam c G m →₀ K) :=
  Submodule.span K (arrowRelators K c G m ∪ {x | c = .all ∧ x ∈ wenRelators K c G m})

/-- The space `A^sw` of arrow diagrams of degree `m` on the skeleta of a class over a graph.

-/
abbrev ArrowFoamSpace : Type _ := (ArrowFoam c G m →₀ K) ⧸ arrowRelations K c G m

/-- A series of arrow diagrams on the skeleta over a graph: one term in each degree. -/
abbrev ArrowFoamSeries : Type _ := ∀ m, ArrowFoamSpace K c G m

variable {c G m}

/-- The class of an arrow diagram modulo the relations. -/
noncomputable def ArrowFoam.toSpace (W : ArrowFoam c G m) : ArrowFoamSpace K c G m :=
  Submodule.Quotient.mk (Finsupp.single W 1)

end Canon.FiniteType.WFoam
