/-
The colours and states around a vertex of a triangulated manifold.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStates
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkSum

/-!
# The colours and states around one vertex

Labels and states of everything that does not contain a vertex `p` are fixed.  A colour for
every other vertex `x`, that of the edge `p x`, and a state for every pair, that of the triangle
on `p` and the pair, complete them to labels and states of all edges and triangles.

## Main definitions

* `starLabels`, `starStates`: the completed labels and states.
* `starObj`: the object of the edge from `p` to another vertex.
* `starStateSet`, `starNode`: the states of the triangle on `p` and two vertices, and their
  vectors.
* `starWeight`: the weight of a tetrahedron at `p`.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : Type} [LinearOrder V] (p : V) (χ₀ : V → V → SimpleClass C)
  (σ₀ : V → V → V → StateIndex k C)

/-- The labels `χ₀`, with the colour `g x` on the edge from `p` to `x` in either order. -/
def starLabels (g : V → SimpleClass C) (x y : V) : SimpleClass C :=
  if x = p then g y else if y = p then g x else χ₀ x y

/-- The states `σ₀`, with the state `s` of the other two corners on the triangles at `p`. -/
def starStates (s : Sym2 V → StateIndex k C) (x y z : V) : StateIndex k C :=
  if x = p then s s(y, z) else if y = p then s s(x, z) else if z = p then s s(x, y) else σ₀ x y z

/-- The object of the edge from `p` to `x` with the colour `a`; at `x = p` it is that of an edge
against the order, so that it is simple at every vertex. -/
abbrev starObj (x : V) (a : SimpleClass C) : C :=
  if p < x then a.out else (a.outᘁ : C)

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of the edge from `p` is the one of the completed labels. -/
theorem modelObj_starLabels {x : V} (h : p ≠ x) (g : V → SimpleClass C) :
    (modelEdges k (starLabels p χ₀ g)).obj p x = starObj p x (g x) := by
  rcases h.lt_or_gt with h' | h'
  · rw [modelObj_of_lt k _ h', starObj, if_pos h', starLabels, if_pos rfl]
  · rw [modelObj_of_gt k _ h', starObj, if_neg h'.asymm, starLabels, if_neg h.symm, if_pos rfl]

omit [IsAlgClosed k] [IsFusion k C] in
/-- The object of an edge off `p` is that of the fixed labels. -/
theorem modelObj_starLabels_off {x y : V} (hx : p ≠ x) (hy : p ≠ y) (g : V → SimpleClass C) :
    (modelEdges k (starLabels p χ₀ g)).obj x y = (modelEdges k χ₀).obj x y := by
  have h : ∀ a b : V, p ≠ a → p ≠ b → starLabels p χ₀ g a b = χ₀ a b := fun a b ha hb => by
    rw [starLabels, if_neg ha.symm, if_neg hb.symm]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · rw [modelObj_of_lt k _ hxy, modelObj_of_lt k _ hxy, h x y hx hy]
  · simp [modelEdges, labelledEdges, edgeObject]
  · rw [modelObj_of_gt k _ hxy, modelObj_of_gt k _ hxy]
    exact congrArg (fun i : SimpleClass C => (i.outᘁ : C)) (h y x hy hx)

/-- The colour `b` at `v` and `a` elsewhere. -/
def starColours (v : V) (a b : SimpleClass C) (x : V) : SimpleClass C :=
  if x = v then b else a

/-- The labels of the sides of three vertices, opposite the first, second and third of them in
increasing order. -/
def sortedLabels (χ : V → V → SimpleClass C) (x y z : V) :
    SimpleClass C × SimpleClass C × SimpleClass C :=
  let lo := min x (min y z)
  let hi := max x (max y z)
  let mid := max (min x y) (min (max x y) z)
  (χ mid hi, χ lo hi, χ lo mid)

open Classical in
/-- The states of the triangle on `p`, `u` and `v` with the colours `a` and `b` at `u` and
`v`. -/
def starStateSet [Fintype (SimpleClass C)] (u v : V) (a b : SimpleClass C) :
    Finset (StateIndex k C) :=
  if u = v ∨ p = u ∨ p = v then ∅ else
    Finset.univ.filter fun i =>
      i.labels = sortedLabels (starLabels p χ₀ (starColours v a b)) p u v

/-- The vector of a state of the triangle on `p`, `u` and `v`. -/
def starNode (u v : V) (a b : SimpleClass C) (i : StateIndex k C) :
    starObj p v b ⟶ (modelEdges k χ₀).obj u v ⊗ starObj p u a :=
  if h : p ≠ u ∧ p ≠ v ∧ u ≠ v then
    eqToHom (((modelObj_starLabels k p χ₀ h.2.1 (starColours v a b)).trans
        (congrArg (starObj p v) (if_pos rfl))).symm) ≫
      (modelState k (starLabels p χ₀ (starColours v a b)) (starStates k p σ₀ fun _ => i) p u v
        h.1 h.2.1 h.2.2).1 ≫
      (eqToHom (modelObj_starLabels_off k p χ₀ h.1 h.2.1 (starColours v a b)) ⊗ₘ
        eqToHom ((modelObj_starLabels k p χ₀ h.1 (starColours v a b)).trans
          (congrArg (starObj p u) (if_neg h.2.2))))
  else 0

open Classical in
/-- The weight of the negatively ordered tetrahedron on `p` and three corners in the completed
labels and states. -/
def starWeight (c : Fin 3 → V) (g : (V → SimpleClass C) × (Sym2 V → StateIndex k C)) : k :=
  if h : Function.Injective ![p, c 0, c 1, c 2] then
    (modelEdges k (starLabels p χ₀ g.1)).weightAt
      (modelState k (starLabels p χ₀ g.1) (starStates k p σ₀ g.2)) false ![p, c 0, c 1, c 2] h
  else 0

end ShortProofs.TuraevViroExtended
