import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Coordinates

/-!
# Ideal tetrahedra with paired faces

Ideal tetrahedra are given by null vectors at their vertices; the length of a vector records a
horosphere at the vertex. Each face is paired with another by a special linear matrix that carries
the three null forms to those of the partner face, so horospheres are matched, and the opposite
vertex to the other side. Elements of a group that act as these matrices satisfy the edge
conditions when their product round every edge is one and the dihedral angles there make one full
turn.

## Main definitions

* `Canon.IdealGluing`: the data.
* `Canon.IdealGluing.IsMatched`: the conditions on the faces.
* `Canon.IdealGluing.IsEdgeCycle`, `Canon.IdealGluing.IsGauge`: the conditions on the edges.
-/

noncomputable section

open Matrix Real
open scoped MatrixGroups ComplexConjugate

namespace Canon

open UpperHalfSpace3 IdealTetrahedron

/-- Data of ideal tetrahedra with paired faces. The face of `i` opposite its vertex `a` is paired
with the face of `neighbour i a` opposite `perm i a a` by the matrix `pairing i a`, and the vertex
`b` goes to `perm i a b`. -/
structure IdealGluing (ι : Type*) where
  /-- Null vectors at the vertices. -/
  vertex : ι → Fin 4 → Fin 2 → ℂ
  /-- The tetrahedron across a face. -/
  neighbour : ι → Fin 4 → ι
  /-- The correspondence of the vertices across a face. -/
  perm : ι → Fin 4 → Equiv.Perm (Fin 4)
  /-- The matrix that pairs a face. -/
  pairing : ι → Fin 4 → SL(2, ℂ)

namespace IdealGluing

variable {ι : Type*} (D : IdealGluing ι)

/-- The conditions on the faces: each pairing carries the null forms of a face to those of its
partner, the opposite vertex to the other side, and pairing back returns. -/
structure IsMatched : Prop where
  independent : ∀ i, IsIndependent (D.vertex i)
  nullForm_pairing : ∀ i a b, b ≠ a →
    nullForm ((D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i b) =
      nullForm (D.vertex (D.neighbour i a) (D.perm i a b))
  opposite : ∀ i a, coord (D.vertex (D.neighbour i a))
    (nullForm ((D.pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.vertex i a)) (D.perm i a a) < 0
  neighbour_neighbour : ∀ i a, D.neighbour (D.neighbour i a) (D.perm i a a) = i
  perm_neighbour : ∀ i a, D.perm (D.neighbour i a) (D.perm i a a) = (D.perm i a).symm
  ne_self : ∀ i a, ¬(D.neighbour i a = i ∧ D.perm i a a = a)

/-! ### Going round an edge -/

/-- An edge of a tetrahedron with the faces to enter and to leave by: the vertices `τ 0`, `τ 1`
span the edge, the walk enters by the face opposite `τ 2` and leaves by that opposite `τ 3`. -/
abbrev Flag (ι : Type*) : Type _ := ι × Equiv.Perm (Fin 4)

/-- The next flag round an edge. -/
def next (F : Flag ι) : Flag ι :=
  (D.neighbour F.1 (F.2 3), D.perm F.1 (F.2 3) * F.2 * Equiv.swap 2 3)

/-- Two flags have one edge of one tetrahedron. -/
def SameEdge (F F' : Flag ι) : Prop :=
  F.1 = F'.1 ∧ (F.2 2 = F'.2 2 ∧ F.2 3 = F'.2 3 ∨ F.2 2 = F'.2 3 ∧ F.2 3 = F'.2 2)

instance [DecidableEq ι] (F F' : Flag ι) : Decidable (SameEdge F F') := by
  unfold SameEdge
  infer_instance

/-- The direction of a vertex seen along the edge of two vectors. -/
def direction (v w x : Fin 2 → ℂ) : ℂ := vecDet v x * conj (vecDet w x)

/-- The ratio of the directions of the two other vertices of a flag, seen along its edge: the
cross ratio of the four vertices, up to conjugation and inversion. -/
def flagRatio (F : Flag ι) : ℂ :=
  direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2)) /
    direction (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 3))

/-- The dihedral angle at the edge of a flag. -/
def angle (F : Flag ι) : ℝ := |(D.flagRatio F).arg|

variable {G : Type*} [Group G] (p : ι → Fin 4 → G)

/-- The element that places the tetrahedron met after `n` crossings round an edge, for given
elements of the pairings. -/
def cycleElt (F : Flag ι) : ℕ → G
  | 0 => 1
  | n + 1 => cycleElt F n * (p (D.next^[n] F).1 ((D.next^[n] F).2 3))⁻¹

/-- The flags from `F` close up after `m` crossings, the product of the crossed elements is one,
the edges met are distinct, and the angles have sum one full turn. -/
structure IsEdgeCycle (F : Flag ι) (m : ℕ) : Prop where
  iterate_eq : D.next^[m] F = F
  cycleElt_eq : D.cycleElt p F m = 1
  not_sameEdge : ∀ s t, s < t → t < m → ¬SameEdge (D.next^[s] F) (D.next^[t] F)
  sum_angle : ∑ t ∈ Finset.range m, D.angle (D.next^[t] F) = 2 * π

/-- The conditions on elements of a group that act as the pairings: they pair back, every edge
lies in a cycle, and trivial pairings connect the tetrahedra. -/
structure IsGauge [MulAction G UpperHalfSpace3] : Prop where
  smul_eq : ∀ i a (x : UpperHalfSpace3), p i a • x = D.pairing i a • x
  pairing_back : ∀ i a, p (D.neighbour i a) (D.perm i a a) = (p i a)⁻¹
  exists_cycle : ∀ i k l, k ≠ l → ∃ F m t, D.IsEdgeCycle p F m ∧ t < m ∧ (D.next^[t] F).1 = i ∧
    ((D.next^[t] F).2 0 = k ∧ (D.next^[t] F).2 1 = l ∨
      (D.next^[t] F).2 0 = l ∧ (D.next^[t] F).2 1 = k)
  connected : ∀ i j, Relation.EqvGen (fun i j => ∃ a, D.neighbour i a = j ∧ p i a = 1) i j

/-- The isometry that pairs a face. -/
def pairingIsometry (i : ι) (a : Fin 4) : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (D.pairing i a)

/-- The group generated by the pairings. -/
def group : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
  Subgroup.closure (Set.range fun q : ι × Fin 4 => D.pairingIsometry q.1 q.2)

/-- The pairings as elements of the group they generate. -/
def groupPairing (i : ι) (a : Fin 4) : D.group :=
  ⟨D.pairingIsometry i a, Subgroup.subset_closure ⟨(i, a), rfl⟩⟩

/-- A homomorphism takes the placing elements to those of the images. -/
theorem map_cycleElt {H : Type*} [Group H] (φ : G →* H) (F : Flag ι) (n : ℕ) :
    φ (D.cycleElt p F n) = D.cycleElt (fun i a => φ (p i a)) F n := by
  induction n with
  | zero => simp [cycleElt]
  | succ n ih => simp [cycleElt, ih]

/-- Conditions on isometries hold in the group they generate. -/
theorem isGauge_groupPairing (h : D.IsGauge D.pairingIsometry) : D.IsGauge D.groupPairing where
  smul_eq := h.smul_eq
  pairing_back i a := Subtype.ext (h.pairing_back i a)
  exists_cycle i k l hkl := by
    obtain ⟨F, m, t, hF, ht⟩ := h.exists_cycle i k l hkl
    refine ⟨F, m, t, ⟨hF.iterate_eq, Subtype.ext ?_, hF.not_sameEdge, hF.sum_angle⟩, ht⟩
    exact (D.map_cycleElt D.groupPairing D.group.subtype F m).trans hF.cycleElt_eq
  connected i j := by
    refine Relation.EqvGen.mono (fun i j hij => ?_) i j (h.connected i j)
    obtain ⟨a, ha, ha'⟩ := hij
    exact ⟨a, ha, Subtype.ext ha'⟩

/-- The pairings generate their group. -/
theorem closure_range_groupPairing :
    Subgroup.closure (Set.range fun q : ι × Fin 4 => D.groupPairing q.1 q.2) = ⊤ := by
  refine Subgroup.map_injective D.group.subtype_injective ?_
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← Set.range_comp]
  rfl

/-! ### The glued space -/

/-- A tetrahedron with weights that give one of its points. -/
abbrev WeightedPoint (ι : Type*) : Type _ := {q : ι × (Fin 4 → ℝ) // q.2 ∈ weightSimplex}

/-- One gluing: a point of a face and the point with the corresponding weights across it. -/
def Glue (q q' : WeightedPoint ι) : Prop :=
  ∃ a, q.1.2 a = 0 ∧ q'.1 = (D.neighbour q.1.1 a, q.1.2 ∘ (D.perm q.1.1 a).symm)

end IdealGluing

end Canon

end
