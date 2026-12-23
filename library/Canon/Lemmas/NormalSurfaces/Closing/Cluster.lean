/-
The discs around a partition of the corners of a tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations

/-!
# The discs around clusters of corners

The relation of being joined by an edge of the set, on the corners of a tetrahedron, closed under
triangles, is an equivalence; its classes are clusters.  The boundary of a neighbourhood of the
joining edges meets the tetrahedron in one disc around each cluster that is not everything.  Its
numbers of discs leave in a face arcs that depend on the edges of that face alone, and they cross an
edge twice or, inside a cluster, never.

## Main definitions and results

* `NormalSurfaces.clusterVector`: the numbers of discs.
* `NormalSurfaces.sum_arcNumber_clusterVector`: their arcs.
* `NormalSurfaces.cluster_defect`: their contribution to the Euler characteristic.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

/-- The corners make up a cluster, `P` say, and are not all of them. -/
def IsProperCluster (E : Fin 4 → Fin 4 → Bool) (P : Finset (Fin 4)) : Bool :=
  decide (P ≠ Finset.univ ∧ ∃ a, P = Finset.univ.filter fun b => E a b = true)

/-- The numbers of discs around the clusters: the type separating a set of corners counts that set
and the set of the others, for each that is a proper cluster. -/
def clusterVector (E : Fin 4 → Fin 4 → Bool) (k : Fin 10) : ℕ :=
  if h : k.val < 7 then
    (if IsProperCluster E (separatedCorners ⟨k.val, h⟩) then 1 else 0) +
      if IsProperCluster E (separatedCorners ⟨k.val, h⟩)ᶜ then 1 else 0
  else 0

/-- The arcs around a corner `b` of the face `a` that the edges of that face call for. -/
def clusterArcs (E : Fin 4 → Fin 4 → Bool) (a b : Fin 4) : ℕ :=
  if a = b then 0 else
    (if ∀ c, c ≠ a → c ≠ b → E b c = false then 1 else 0) +
      if ∀ c d, c ≠ a → c ≠ b → d ≠ a → d ≠ b → E c d = true ∧ E b c = false then 1 else 0

/-- The number of faces all whose edges are in clusters. -/
def fullFaces (E : Fin 4 → Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun a => ∀ i j, i ≠ a → j ≠ a → E i j = true).card

/-- The relation is an equivalence. -/
structure IsClusterRelation (E : Fin 4 → Fin 4 → Bool) : Prop where
  /-- Each corner is related to itself. -/
  refl : ∀ a, E a a = true
  /-- The relation is symmetric. -/
  symm : ∀ a b, E a b = E b a
  /-- The relation is transitive. -/
  trans : ∀ a b c, E a b = true → E b c = true → E a c = true

/-- A relation given by the values on the six edges. -/
private def ofEdges (e₁ e₂ e₃ e₄ e₅ e₆ : Bool) (a b : Fin 4) : Bool :=
  a == b || (e₁ && (a.val + b.val == 1)) || (e₂ && (a.val + b.val == 2) && (a.val * b.val == 0)) ||
    (e₃ && (a.val + b.val == 3) && (a.val * b.val == 0)) ||
    (e₄ && (a.val + b.val == 3) && (a.val * b.val == 2)) ||
    (e₅ && (a.val + b.val == 4) && (a.val * b.val == 3)) || (e₆ && (a.val + b.val == 5))

/-- A cluster relation is determined by its six edges. -/
private theorem eq_ofEdges {E : Fin 4 → Fin 4 → Bool} (hE : IsClusterRelation E) :
    E = ofEdges (E 0 1) (E 0 2) (E 0 3) (E 1 2) (E 1 3) (E 2 3) := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [ofEdges, hE.refl, hE.symm 1 0, hE.symm 2 0, hE.symm 3 0, hE.symm 2 1, hE.symm 3 1,
      hE.symm 3 2]

/-- To prove a decidable fact of all clusterings it is enough to look at the 64 edge sets. -/
private theorem forall_cluster {P : (Fin 4 → Fin 4 → Bool) → Prop}
    (h : ∀ e₁ e₂ e₃ e₄ e₅ e₆, (∀ a b c, ofEdges e₁ e₂ e₃ e₄ e₅ e₆ a b = true →
      ofEdges e₁ e₂ e₃ e₄ e₅ e₆ b c = true → ofEdges e₁ e₂ e₃ e₄ e₅ e₆ a c = true) →
      P (ofEdges e₁ e₂ e₃ e₄ e₅ e₆))
    {E : Fin 4 → Fin 4 → Bool} (hE : IsClusterRelation E) : P E := by
  rw [eq_ofEdges hE]
  refine h _ _ _ _ _ _ ?_
  rw [← eq_ofEdges hE]
  exact hE.trans

variable {E : Fin 4 → Fin 4 → Bool}

/-- The arcs of the discs around the clusters. -/
theorem sum_arcNumber_clusterVector (hE : IsClusterRelation E) (a b : Fin 4) :
    ∑ k, arcNumber k a b * clusterVector E k = clusterArcs E a b :=
  forall_cluster (P := fun E => ∀ a b, ∑ k, arcNumber k a b * clusterVector E k = clusterArcs E a b)
    (by decide +kernel) hE a b

/-- Inside a cluster an edge is not crossed, otherwise twice. -/
theorem clusterArcs_add (hE : IsClusterRelation E) {a b c : Fin 4} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) : clusterArcs E c a + clusterArcs E c b = if E a b then 0 else 2 :=
  forall_cluster (P := fun E => ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b →
    clusterArcs E c a + clusterArcs E c b = if E a b then 0 else 2)
    (by decide +kernel) hE a b c hab hca hcb

/-- Four plus twice the discs less the arcs is twice the full faces, less four for a full
tetrahedron. -/
theorem cluster_defect (hE : IsClusterRelation E) :
    4 + 2 * ∑ k, clusterVector E k + (if fullFaces E = 4 then 4 else 0) =
      ∑ a, ∑ b, clusterArcs E a b + 2 * fullFaces E :=
  forall_cluster (P := fun E => 4 + 2 * ∑ k, clusterVector E k +
      (if fullFaces E = 4 then 4 else 0) = ∑ a, ∑ b, clusterArcs E a b + 2 * fullFaces E)
    (by decide +kernel) hE

/-- The discs around clusters are compatible. -/
theorem clusterVector_compatible (hE : IsClusterRelation E) {k l : Fin 10} (hk : 4 ≤ k.val)
    (hl : 4 ≤ l.val) (hne : k ≠ l) : clusterVector E k = 0 ∨ clusterVector E l = 0 :=
  forall_cluster (P := fun E => ∀ k l : Fin 10, 4 ≤ k.val → 4 ≤ l.val → k ≠ l →
    clusterVector E k = 0 ∨ clusterVector E l = 0) (by decide +kernel) hE k l hk hl hne

/-- There is no triangle at a corner that lies in a larger cluster. -/
theorem clusterVector_corner (hE : IsClusterRelation E) {a b : Fin 4} (hab : a ≠ b)
    (h : E a b = true) : clusterVector E (a.castLE (by norm_num)) = 0 :=
  forall_cluster (P := fun E => ∀ a b : Fin 4, a ≠ b → E a b = true →
    clusterVector E (a.castLE (by norm_num)) = 0) (by decide +kernel) hE a b hab h

/-- A cluster with three corners leaves room for no square. -/
theorem clusterVector_square (hE : IsClusterRelation E) {a b c : Fin 4} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h₁ : E a b = true) (h₂ : E a c = true) {k : Fin 10}
    (hk : 4 ≤ k.val) : clusterVector E k = 0 :=
  forall_cluster (P := fun E => ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → E a b = true →
    E a c = true → ∀ k : Fin 10, 4 ≤ k.val → clusterVector E k = 0) (by decide +kernel)
    hE a b c hab hac hbc h₁ h₂ k hk

/-- All faces of a tetrahedron are full exactly when all corners form one cluster. -/
theorem fullFaces_eq_four_iff : fullFaces E = 4 ↔ ∀ i j, E i j = true := by
  constructor
  · intro h i j
    have hall : (Finset.univ.filter fun a => ∀ i j, i ≠ a → j ≠ a → E i j = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin 4).symm)
    obtain ⟨a, hai, haj⟩ := (by decide : ∀ i j : Fin 4, ∃ a, a ≠ i ∧ a ≠ j) i j
    exact (Finset.mem_filter.1 (Finset.eq_univ_iff_forall.1 hall a)).2 i j hai.symm haj.symm
  · intro h
    simp [fullFaces, h]

end NormalSurfaces
