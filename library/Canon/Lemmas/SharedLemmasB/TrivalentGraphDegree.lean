/-
The degree of a trivalent graph in the two descriptions of uni-trivalent graphs.
-/
import Canon.Jacobi.Truncation
import Canon.Topology.Knot.FiniteType.JacobiDegree

/-!
# The degree of trivalent graphs

A `UniTrivalentGraph` has a type of half-edges with a permutation whose orbits are the vertices, and
its degree is half the number of these. A `Jacobi.Diagram` has a type of vertices, and the part of
degree `d` of the space of trivalent graphs is spanned by those with `2 * d` vertices.

## Main results

* `SharedLemmasB.exists_isGraphOf`: every trivalent graph of the first kind is one of the second.
* `SharedLemmasB.degreePart_eq_span`: the part of degree `d` is spanned by the graphs whose degree in
  the first sense is `d`.
-/

namespace SharedLemmasB

variable {α V : Type*} {G : UniTrivalentGraph α} {D : Jacobi.Diagram V Empty}
  {e : G.HalfEdge ≃ Jacobi.HalfEdge V Empty}

/-- The diagram `D` without legs is the trivalent graph `G`: under the bijection `e` of the
half-edges the edges and the cyclic orders at the vertices correspond. -/
structure IsGraphOf (G : UniTrivalentGraph α) (D : Jacobi.Diagram V Empty)
    (e : G.HalfEdge ≃ Jacobi.HalfEdge V Empty) : Prop where
  /-- The edges correspond. -/
  pair : ∀ h, e (G.pair h) = D.pair (e h)
  /-- The cyclic orders correspond. -/
  rot : ∀ v i, G.rot (e.symm (.inl (v, i))) = e.symm (.inl (v, i + 1))

/-- The vertices of the graph are those of the diagram. -/
theorem IsGraphOf.card_vertexFinset [Fintype V] (h : IsGraphOf G D e) :
    G.vertexFinset.card = Fintype.card V := by
  classical
  let f (v : V) : Finset G.HalfEdge := Finset.univ.image fun i : Fin 3 => e.symm (.inl (v, i))
  have hf : Function.Injective f := fun v w hvw => by
    have : e.symm (.inl (v, 0)) ∈ f w := hvw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact (congrArg Prod.fst (Sum.inl_injective (e.symm.injective hi))).symm
  have hv (v : V) (i : Fin 3) : ({e.symm (.inl (v, i)), G.rot (e.symm (.inl (v, i))),
      G.rot (G.rot (e.symm (.inl (v, i))))} : Finset G.HalfEdge) = f v := by
    have hi : ∀ i : Fin 3, Finset.univ = {i, i + 1, i + 1 + 1} := by decide
    simp only [f, hi i, Finset.image_insert, Finset.image_singleton, h.rot]
  have : G.vertexFinset = Finset.univ.image f := by
    ext s
    simp only [UniTrivalentGraph.vertexFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨v, i⟩ | y, rfl⟩ := e.symm.surjective x
      · exact ⟨v, (hv v i).symm⟩
      · exact y.elim
    · rintro ⟨v, rfl⟩
      exact ⟨_, hv v 0⟩
  rw [this, Finset.card_image_of_injective _ hf, Finset.card_univ]

/-- The number of vertices is twice the degree of the graph. -/
theorem IsGraphOf.two_mul_diagramDegree [Fintype V] (h : IsGraphOf G D e) :
    2 * G.diagramDegree = Fintype.card V := by
  classical
  rw [UniTrivalentGraph.diagramDegree, h.card_vertexFinset]
  refine Nat.two_mul_div_two_of_even ?_
  have h2 : D.pair ^ 2 = 1 := Equiv.ext fun x => by simp [pow_two]
  have hs : D.pair.support = Finset.univ := Finset.ext fun x => by simp [D.pair_ne]
  have := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_empty, add_zero, ← even_iff_two_dvd, Nat.even_mul] at this
  exact this.resolve_right (by decide)

/-- Every trivalent graph given by its half-edges is given by a diagram without legs. -/
theorem exists_isGraphOf (G : UniTrivalentGraph α) (hG : ∀ h, G.rot h ≠ h) :
    ∃ (n : ℕ) (D : Jacobi.Diagram (Fin n) Empty) (e : G.HalfEdge ≃ Jacobi.HalfEdge (Fin n) Empty),
      IsGraphOf G D e := by
  classical
  have hrep (s : G.vertexFinset) : ∃ h, ({h, G.rot h, G.rot (G.rot h)} : Finset _) = s := by
    obtain ⟨h, -, hs⟩ := Finset.mem_image.1 s.2
    exact ⟨h, hs⟩
  choose rep hrep using hrep
  have h3 (h : G.HalfEdge) : G.rot (G.rot h) ≠ h := fun h' =>
    hG h (by rw [← congrArg G.rot h', G.rot_rot_rot])
  let f (p : Fin G.vertexFinset.card × Fin 3) : G.HalfEdge :=
    G.rot^[p.2] (rep (G.vertexFinset.equivFin.symm p.1))
  have hf (v) (i : Fin 3) : G.rot (f (v, i)) = f (v, i + 1) := by
    fin_cases i
    · rfl
    · rfl
    · exact G.rot_rot_rot _
  have horb (v) (i : Fin 3) : ({f (v, i), G.rot (f (v, i)), G.rot (G.rot (f (v, i)))} : Finset _) =
      G.vertexFinset.equivFin.symm v := by
    rw [← hrep]
    fin_cases i <;> ext x <;> simp [f, G.rot_rot_rot] <;> tauto
  have hbij : f.Bijective := by
    refine ⟨fun ⟨v, i⟩ ⟨w, j⟩ h => ?_, fun x => ?_⟩
    · have hvw := (horb v i).symm.trans ((by rw [h]) : _ = _) |>.trans (horb w j)
      obtain rfl : v = w := G.vertexFinset.equivFin.symm.injective (Subtype.ext hvw)
      have h1 := hG (f (v, 0))
      have h2 := hG (f (v, 1))
      have h4 := h3 (f (v, 0))
      rw [hf, hf] at h4
      rw [hf] at h1 h2
      congr 1
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · let s : G.vertexFinset := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      have hx : x ∈ (s : Finset G.HalfEdge) := Finset.mem_insert_self _ _
      have hs := horb (G.vertexFinset.equivFin s) 0
      rw [Equiv.symm_apply_apply] at hs
      rw [← hs, hf, hf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> exact ⟨_, h.symm⟩
  let e := (Equiv.ofBijective f hbij).symm.trans (Equiv.sumEmpty _ Empty).symm
  let t : Equiv.Perm G.HalfEdge := ⟨G.pair, G.pair, G.pair_pair, G.pair_pair⟩
  have ht (h) : t h = G.pair h := rfl
  refine ⟨_, ⟨(e.symm.trans t).trans e, fun x => ?_, fun x hx => ?_⟩, e, fun h => ?_, hf⟩
  · simp [ht, G.pair_pair]
  · exact G.pair_ne (e.symm x) (e.injective (hx.trans (e.apply_symm_apply x).symm))
  · simp [ht]

/-- Every diagram without legs is a trivalent graph given by its half-edges. -/
theorem exists_isGraphOf_diagram {n : ℕ} (D : Jacobi.Diagram (Fin n) Empty) :
    ∃ (G : UniTrivalentGraph α) (e : G.HalfEdge ≃ Jacobi.HalfEdge (Fin n) Empty),
      IsGraphOf G D e :=
  ⟨{  HalfEdge := Jacobi.HalfEdge (Fin n) Empty
      pair := D.pair
      pair_pair := D.pair_pair
      pair_ne := D.pair_ne
      rot := Sum.map (fun p => (p.1, p.2 + 1)) id
      rot_rot_rot := by
        rintro (⟨v, i⟩ | y)
        · simp [add_assoc]
        · exact y.elim
      foot := fun _ => none
      rot_eq_of_foot := by simp
      foot_injective := by simp }, .refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- **The part of degree `d` of the space of trivalent graphs.** It is spanned by the classes of the
trivalent graphs with half of the number of vertices equal to `d`. -/
theorem degreePart_eq_span (R : Type*) [CommRing R] (d : ℕ) :
    Jacobi.Space.degreePart R d = .span R {x | ∃ (G : UniTrivalentGraph Empty) (n : ℕ)
      (D : Jacobi.Diagram (Fin n) Empty) (e : G.HalfEdge ≃ Jacobi.HalfEdge (Fin n) Empty),
        IsGraphOf G D e ∧ G.diagramDegree = d ∧ x = Jacobi.Space.of R n D} := by
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨D, rfl⟩
    obtain ⟨G, e, h⟩ := exists_isGraphOf_diagram (α := Empty) D
    have := h.two_mul_diagramDegree
    rw [Fintype.card_fin] at this
    exact ⟨G, _, D, e, h, by omega, rfl⟩
  · rintro ⟨G, n, D, e, h, rfl, rfl⟩
    obtain rfl : n = 2 * G.diagramDegree := by rw [h.two_mul_diagramDegree, Fintype.card_fin]
    exact ⟨D, rfl⟩

end SharedLemmasB
