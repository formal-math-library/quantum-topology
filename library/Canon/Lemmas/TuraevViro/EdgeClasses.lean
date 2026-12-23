/-
Counting the edges of a triangulation along its tetrahedra and along its faces.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Edges of tetrahedra and of their sides

Combinatorial lemmas on a triangulation by glued tetrahedra: the two sides of a face carry the same
three edges of the triangulation, and every edge of the triangulation occurs as often among the
edges of the tetrahedra as among the edges of the faces.  The second fact is stated as an equality
of products in an arbitrary commutative monoid.

The last section determines the edges and the vertices of two small triangulations: the doubled
tetrahedron has the six edges and the four vertices of a tetrahedron, and the rotated tetrahedron
has two edges and one vertex.
-/

namespace TuraevViro

/-- The edge `{a, b}` of a tetrahedron, for distinct vertices `a` and `b`. -/
def TetEdge.mk' (a b : Fin 4) (h : a ≠ b) : TetEdge :=
  ⟨{a, b}, Finset.card_pair h⟩

/-- The action of a permutation of the vertices of a tetrahedron on its edges. -/
def TetEdge.map (σ : Equiv.Perm (Fin 4)) : TetEdge ≃ TetEdge where
  toFun s := ⟨s.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective]; exact s.2⟩
  invFun s := ⟨s.1.image σ.symm, by
    rw [Finset.card_image_of_injective _ σ.symm.injective]; exact s.2⟩
  left_inv s := Subtype.ext (by simp [Finset.image_image])
  right_inv s := Subtype.ext (by simp [Finset.image_image])

/-- The three edges of the side of a tetrahedron opposite to its vertex `a`: the edges that do not
contain `a`. -/
def sideEdges (a : Fin 4) : Finset TetEdge :=
  Finset.univ.filter fun s => a ∉ s.1

/-- Every edge of a tetrahedron misses exactly two of its vertices, that is, it lies on exactly two
of its sides. -/
theorem card_filter_notMem_tetEdge :
    ∀ s : TetEdge, (Finset.univ.filter fun a : Fin 4 => a ∉ s.1).card = 2 := by
  decide

/-- The six edges of a tetrahedron, listed in the order `e₁₂, e₁₃, e₂₃, e₃₄, e₂₄, e₁₄` of the
source (with vertices numbered from `0`). -/
theorem univ_tetEdge : (Finset.univ : Finset TetEdge) =
    {TetEdge.mk' 0 1 (by decide), TetEdge.mk' 0 2 (by decide), TetEdge.mk' 1 2 (by decide),
      TetEdge.mk' 2 3 (by decide), TetEdge.mk' 1 3 (by decide), TetEdge.mk' 0 3 (by decide)} := by
  decide

/-- `Fin.succAbove a` is injective. -/
theorem succAbove_ne (a : Fin 4) {i j : Fin 3} (h : i ≠ j) : a.succAbove i ≠ a.succAbove j :=
  fun h' => h (Fin.succAbove_right_injective h')

/-- The three edges of the side opposite to `a`, in terms of the three other vertices in
increasing order. -/
theorem sideEdges_eq : ∀ a : Fin 4, sideEdges a =
    {TetEdge.mk' (a.succAbove 0) (a.succAbove 1) (succAbove_ne a (by decide)),
      TetEdge.mk' (a.succAbove 0) (a.succAbove 2) (succAbove_ne a (by decide)),
      TetEdge.mk' (a.succAbove 1) (a.succAbove 2) (succAbove_ne a (by decide))} := by
  decide

/-- The three edges listed in `sideEdges_eq` are distinct. -/
theorem sideEdges_nodup : ∀ a : Fin 4,
    TetEdge.mk' (a.succAbove 0) (a.succAbove 1) (succAbove_ne a (by decide)) ≠
        TetEdge.mk' (a.succAbove 0) (a.succAbove 2) (succAbove_ne a (by decide)) ∧
      TetEdge.mk' (a.succAbove 0) (a.succAbove 1) (succAbove_ne a (by decide)) ≠
        TetEdge.mk' (a.succAbove 1) (a.succAbove 2) (succAbove_ne a (by decide)) ∧
      TetEdge.mk' (a.succAbove 0) (a.succAbove 2) (succAbove_ne a (by decide)) ≠
        TetEdge.mk' (a.succAbove 1) (a.succAbove 2) (succAbove_ne a (by decide)) := by
  decide

/-- A permutation `σ` of the vertices carries the edges of the side opposite to `a` onto the edges
of the side opposite to `σ a`. -/
theorem mem_sideEdges_map (σ : Equiv.Perm (Fin 4)) (a : Fin 4) (s : TetEdge) :
    TetEdge.map σ s ∈ sideEdges (σ a) ↔ s ∈ sideEdges a := by
  simp [sideEdges, TetEdge.map]

/-- The edges of the side opposite to `σ a` are the images under `σ` of those of the side opposite
to `a`. -/
theorem sideEdges_apply (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    sideEdges (σ a) = (sideEdges a).map (TetEdge.map σ).toEmbedding := by
  ext s
  rw [Finset.mem_map_equiv, ← mem_sideEdges_map σ a, Equiv.apply_symm_apply]

/-- Three distinct vertices of a tetrahedron span the side opposite to the fourth vertex: the
three edges joining them are the edges of that side. -/
theorem exists_sideEdges_eq : ∀ (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
    ∃ x : Fin 4, ({TetEdge.mk' a b hab, TetEdge.mk' a d had, TetEdge.mk' b d hbd} :
      Multiset TetEdge) = (sideEdges x).val := by
  decide

namespace GluedTetrahedra

variable {X : Type*} [TopologicalSpace X] (T : GluedTetrahedra X)

/-- Two edges of tetrahedra that are glued by a face give the same edge of the triangulation. -/
theorem edge_glue (f : T.Face) (s : TetEdge) (hs : (T.side (f, false)).2 ∉ s.1) :
    T.edge (T.side (f, true)).1 (TetEdge.map (T.perm f) s) = T.edge (T.side (f, false)).1 s :=
  (Quot.sound ⟨f, rfl, hs, rfl, rfl⟩).symm

/-- The multiset of the three edges of the triangulation carried by a side of a tetrahedron. -/
def sideEdgeClasses (x : T.Tet × Fin 4) : Multiset T.Edge :=
  (sideEdges x.2).val.map (T.edge x.1)

/-- The two sides of a face carry the same three edges of the triangulation. -/
theorem sideEdgeClasses_glue (f : T.Face) :
    T.sideEdgeClasses (T.side (f, true)) = T.sideEdgeClasses (T.side (f, false)) := by
  unfold sideEdgeClasses
  rw [← T.perm_apex f, sideEdges_apply, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun s hs => ?_
  have hs' : s ∈ sideEdges (T.side (f, false)).2 := hs
  simp only [sideEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
  exact T.edge_glue f s hs'

/-- The square of the product over all edges of all tetrahedra equals the square of the product
over the three edges of all faces, in any commutative monoid. -/
theorem prod_tetEdge_sq {M : Type*} [CommMonoid M] (g : T.Edge → M) :
    (∏ t : T.Tet, ∏ s : TetEdge, g (T.edge t s)) ^ 2 =
      (∏ f : T.Face, ((T.sideEdgeClasses (T.side (f, false))).map g).prod) ^ 2 := by
  have h1 : ∀ t : T.Tet, (∏ s : TetEdge, g (T.edge t s)) ^ 2 =
      ∏ a : Fin 4, ((T.sideEdgeClasses (t, a)).map g).prod := by
    intro t
    have : ∀ a : Fin 4, ((T.sideEdgeClasses (t, a)).map g).prod =
        ∏ s ∈ sideEdges a, g (T.edge t s) := by
      intro a
      rw [sideEdgeClasses, Multiset.map_map]
      rfl
    simp only [this, sideEdges]
    rw [Finset.prod_comm' (s' := fun s : TetEdge => Finset.univ.filter fun a : Fin 4 => a ∉ s.1)
      (t' := Finset.univ) (by intro a s; simp)]
    simp [Finset.prod_const, card_filter_notMem_tetEdge, Finset.prod_pow]
  rw [← Finset.prod_pow, Finset.prod_congr rfl fun t _ => h1 t, ← Fintype.prod_prod_type
    (f := fun x : T.Tet × Fin 4 => ((T.sideEdgeClasses x).map g).prod),
    ← Equiv.prod_comp T.side, Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [Fintype.prod_bool, T.sideEdgeClasses_glue f, pow_two]

/-- Every edge of the triangulation occurs as often among the edges of the tetrahedra as among the
edges of the faces: the product of any function of the edges over all edges of all tetrahedra
equals its product over the three edges of all faces. -/
theorem prod_tetEdge_eq_prod_face {M : Type*} [CommMonoid M] (g : T.Edge → M) :
    ∏ t : T.Tet, ∏ s : TetEdge, g (T.edge t s) =
      ∏ f : T.Face, ((T.sideEdgeClasses (T.side (f, false))).map g).prod := by
  classical
  let φ : Multiplicative (Multiset T.Edge) →* M :=
    { toFun := fun m => (m.toAdd.map g).prod
      map_one' := by simp
      map_mul' := fun a b => by simp [Multiset.map_add] }
  have key := T.prod_tetEdge_sq (M := Multiplicative (Multiset T.Edge))
    fun e => Multiplicative.ofAdd {e}
  have key' := pow_left_injective (M := Multiplicative (Multiset T.Edge)) two_ne_zero key
  have hφ : ∀ e : T.Edge, φ (Multiplicative.ofAdd {e}) = g e := fun e => by
    show (Multiset.map g {e}).prod = g e
    simp
  have := congrArg φ key'
  simp only [map_prod, map_multiset_prod, Multiset.map_map, Function.comp_def, hφ] at this
  exact this

end GluedTetrahedra

/-! ### The edges and vertices of two small triangulations -/

/-- A quotient by a relation is in bijection with a set of labels, given a label which every step
of the relation preserves and, for each label, a representative to which every element with that
label is identified. -/
def quotEquivOfLabel {α β : Type*} {r : α → α → Prop} (lab : α → β) (rep : β → α)
    (h₁ : ∀ a b, r a b → lab a = lab b) (h₂ : ∀ b, lab (rep b) = b)
    (h₃ : ∀ a, Quot.mk r a = Quot.mk r (rep (lab a))) : Quot r ≃ β where
  toFun := Quot.lift lab h₁
  invFun b := Quot.mk r (rep b)
  left_inv q := by
    induction q using Quot.ind with
    | _ a => exact (h₃ a).symm
  right_inv := h₂

namespace doubledTetrahedron

variable (I : Fin 4 → Prop)

/-- The edges of the doubled tetrahedron are the six edges of a tetrahedron: the two copies of each
edge are glued, and distinct edges are not. -/
def edgeEquiv : (doubledTetrahedron I).Edge ≃ TetEdge :=
  quotEquivOfLabel (r := (doubledTetrahedron I).EdgeStep) (fun x => x.2) (fun s => (false, s))
    (by
      rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, -, -, -, h⟩
      exact Subtype.ext
        (by simpa [doubledTetrahedron] using h.symm))
    (fun _ => rfl)
    (by
      rintro ⟨t, s⟩
      cases t
      · rfl
      · obtain ⟨f, hf⟩ : ∃ f : Fin 4, f ∉ s.1 := by
          by_contra h
          have : s.1 = Finset.univ := Finset.eq_univ_iff_forall.mpr fun f => by
            by_contra hf
            exact h ⟨f, hf⟩
          have := s.2
          simp_all
        exact (Quot.sound ⟨f, rfl, hf, rfl,
          by simp [doubledTetrahedron]⟩).symm)

@[simp]
theorem edgeEquiv_edge (t : Bool) (s : TetEdge) :
    edgeEquiv I ((doubledTetrahedron I).edge t s) = s :=
  rfl

theorem edgeEquiv_symm_apply (t : Bool) (s : TetEdge) :
    (edgeEquiv I).symm s = (doubledTetrahedron I).edge t s := by
  rw [Equiv.symm_apply_eq, edgeEquiv_edge]

/-- The doubled tetrahedron has six edges. -/
theorem card_edge : Nat.card (doubledTetrahedron I).Edge = 6 := by
  rw [Nat.card_congr (edgeEquiv I), Nat.card_eq_fintype_card]
  decide

/-- The vertices of the doubled tetrahedron that are not ideal are those of a tetrahedron. -/
def vertexEquiv : (doubledTetrahedron I).Vertex ≃ {a : Fin 4 // ¬ I a} :=
  quotEquivOfLabel
    (r := fun x y : {x : Bool × Fin 4 // ¬ I x.2} => (doubledTetrahedron I).VertexStep x.1 y.1)
    (fun x => ⟨x.1.2, x.2⟩) (fun a => ⟨(false, a.1), a.2⟩)
    (by
      rintro ⟨⟨t, a⟩, ha⟩ ⟨⟨t', a'⟩, ha'⟩ ⟨f, -, -, h⟩
      have : a' = a := by
        simpa [doubledTetrahedron] using congrArg Prod.snd h
      exact Subtype.ext this.symm)
    (fun _ => rfl)
    (by
      rintro ⟨⟨t, a⟩, ha⟩
      cases t
      · rfl
      · have h : ∀ b : Fin 4, b ≠ b + 1 := by decide
        exact (Quot.sound ⟨a + 1, rfl, h a, rfl⟩).symm)

/-- The colouring of the doubled tetrahedron with the colour `g s` on the edge `s`. -/
def colouring (g : TetEdge → ℕ) : (doubledTetrahedron I).Edge → ℕ :=
  fun e => g (edgeEquiv I e)

/-- The colour of the edge of the doubled tetrahedron carried by the edge `s` of either
tetrahedron. -/
theorem colouring_edge (g : TetEdge → ℕ) (t : Bool) (s : TetEdge) :
    colouring I g ((doubledTetrahedron I).edge t s) = g s :=
  rfl

/-- Every colouring of the doubled tetrahedron is given by the colours of the six edges of its
first tetrahedron. -/
theorem eq_colouring (c : (doubledTetrahedron I).Edge → ℕ) :
    c = colouring I fun s => c ((doubledTetrahedron I).edge false s) := by
  funext e
  obtain ⟨s, rfl⟩ := (edgeEquiv I).symm.surjective e
  rw [edgeEquiv_symm_apply I false, colouring_edge]

/-- A product over the edges of the doubled tetrahedron. -/
theorem prod_edge {M : Type*} [CommMonoid M] (G : (doubledTetrahedron I).Edge → M) :
    ∏ e, G e = ∏ s : TetEdge, G ((doubledTetrahedron I).edge false s) := by
  refine Fintype.prod_equiv (edgeEquiv I) _ _ fun e => ?_
  obtain ⟨s, rfl⟩ := (edgeEquiv I).symm.surjective e
  rw [Equiv.apply_symm_apply, edgeEquiv_symm_apply I false]

end doubledTetrahedron

namespace rotatedTetrahedron

/-- Whether an edge of the tetrahedron is one of the two diagonals `{0, 2}` and `{1, 3}`, the
edges that the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices exchanges. -/
def isDiagonal (s : TetEdge) : Bool :=
  decide (s.1 = {0, 2} ∨ s.1 = {1, 3})

theorem isDiagonal_image : ∀ (f : Fin 2) (s s' : TetEdge),
    s'.1 = s.1.image (rotatedTetrahedron.perm f) → isDiagonal s = isDiagonal s' := by
  decide

/-- In the rotated tetrahedron an edge other than `{0, 2}` is glued to its image under the
rotation. -/
theorem edge_rotate (s : TetEdge) (hs : s.1 ≠ {0, 2}) :
    rotatedTetrahedron.edge () (TetEdge.map (Equiv.addRight 1) s) =
      rotatedTetrahedron.edge () s := by
  have key : ∀ s : TetEdge, s.1 ≠ {0, 2} → (0 : Fin 4) ∉ s.1 ∨ (2 : Fin 4) ∉ s.1 := by
    decide
  rcases key s hs with h | h
  · exact rotatedTetrahedron.edge_glue (0 : Fin 2) s h
  · exact rotatedTetrahedron.edge_glue (1 : Fin 2) s h

/-- The rotated tetrahedron has two edges: the class of the four edges `{0, 1}`, `{1, 2}`,
`{2, 3}`, `{0, 3}` and the class of the two diagonals `{0, 2}`, `{1, 3}`.  The equivalence sends
the class of the diagonals to `true`. -/
def edgeEquiv : rotatedTetrahedron.Edge ≃ Bool :=
  quotEquivOfLabel (r := rotatedTetrahedron.EdgeStep) (fun x => isDiagonal x.2)
    (fun b => ((), if b then TetEdge.mk' 0 2 (by decide) else TetEdge.mk' 0 1 (by decide)))
    (by
      rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩ ⟨f, _, _, _, hf⟩
      exact isDiagonal_image f s s' hf)
    (by decide)
    (by
      rintro ⟨⟨⟩, s⟩
      have e1 := edge_rotate (TetEdge.mk' 0 1 (by decide)) (by decide)
      have e2 := edge_rotate (TetEdge.mk' 1 2 (by decide)) (by decide)
      have e3 := edge_rotate (TetEdge.mk' 2 3 (by decide)) (by decide)
      have e4 := edge_rotate (TetEdge.mk' 1 3 (by decide)) (by decide)
      rw [show TetEdge.map (Equiv.addRight 1) (TetEdge.mk' 0 1 (by decide)) =
        TetEdge.mk' 1 2 (by decide) from by decide] at e1
      rw [show TetEdge.map (Equiv.addRight 1) (TetEdge.mk' 1 2 (by decide)) =
        TetEdge.mk' 2 3 (by decide) from by decide] at e2
      rw [show TetEdge.map (Equiv.addRight 1) (TetEdge.mk' 2 3 (by decide)) =
        TetEdge.mk' 0 3 (by decide) from by decide] at e3
      rw [show TetEdge.map (Equiv.addRight 1) (TetEdge.mk' 1 3 (by decide)) =
        TetEdge.mk' 0 2 (by decide) from by decide] at e4
      have hs := Finset.mem_univ s
      rw [univ_tetEdge] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact e1
      · exact e2.trans e1
      · exact e4.symm
      · exact e3.trans (e2.trans e1))

@[simp]
theorem edgeEquiv_edge (s : TetEdge) :
    edgeEquiv (rotatedTetrahedron.edge () s) = isDiagonal s :=
  rfl

/-- The rotated tetrahedron has two edges. -/
theorem card_edge : Nat.card rotatedTetrahedron.Edge = 2 := by
  rw [Nat.card_congr edgeEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The four vertices of the rotated tetrahedron are glued to one vertex. -/
def vertexEquiv : rotatedTetrahedron.Vertex ≃ Unit :=
  quotEquivOfLabel
    (r := fun x y : {x : Unit × Fin 4 // ¬ False} => rotatedTetrahedron.VertexStep x.1 y.1)
    (fun _ => ()) (fun _ => ⟨((), 0), not_false⟩) (fun _ _ _ => rfl) (fun _ => rfl)
    (by
      have step : ∀ a : Fin 4, Quot.mk
          (fun x y : {x : Unit × Fin 4 // ¬ False} => rotatedTetrahedron.VertexStep x.1 y.1)
          ⟨((), a), not_false⟩ = Quot.mk _ ⟨((), a + 1), not_false⟩ := by
        intro a
        have key : ∀ a : Fin 4, a ≠ 0 ∨ a ≠ 2 := by decide
        rcases key a with h | h
        · exact Quot.sound ⟨(0 : Fin 2), rfl, h, rfl⟩
        · exact Quot.sound ⟨(1 : Fin 2), rfl, h, rfl⟩
      rintro ⟨⟨⟨⟩, a⟩, _⟩
      have h1 := step 1
      have h2 := step 2
      have h3 := step 3
      fin_cases a
      · rfl
      · exact h1.trans (h2.trans h3)
      · exact h2.trans h3
      · exact h3)

/-- The rotated tetrahedron has one vertex. -/
theorem card_vertex : Nat.card rotatedTetrahedron.Vertex = 1 := by
  rw [Nat.card_congr vertexEquiv, Nat.card_eq_fintype_card, Fintype.card_unit]


/-- The colouring of the rotated tetrahedron with the colour `a` on the class of the four edges
`{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}` and the colour `b` on the class of the two diagonals. -/
def colouring (a b : ℕ) : rotatedTetrahedron.Edge → ℕ :=
  fun e => if edgeEquiv e then b else a

/-- Every colouring of the rotated tetrahedron is given by its two colours. -/
theorem eq_colouring (c : rotatedTetrahedron.Edge → ℕ) :
    c = colouring (c (edgeEquiv.symm false)) (c (edgeEquiv.symm true)) := by
  funext e
  obtain ⟨b, rfl⟩ := edgeEquiv.symm.surjective e
  cases b <;> simp [colouring]

theorem colouring_symm_false (a b : ℕ) : colouring a b (edgeEquiv.symm false) = a := by
  simp [colouring]

theorem colouring_symm_true (a b : ℕ) : colouring a b (edgeEquiv.symm true) = b := by
  simp [colouring]

/-- A colouring of the rotated tetrahedron has even values exactly when its two colours are
even. -/
theorem forall_even_colouring (a b : ℕ) :
    (∀ e, Even (colouring a b e)) ↔ Even a ∧ Even b := by
  constructor
  · intro h
    have h1 := h (edgeEquiv.symm false)
    have h2 := h (edgeEquiv.symm true)
    rw [colouring_symm_false] at h1
    rw [colouring_symm_true] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨ha, hb⟩ e
    unfold colouring
    split_ifs
    exacts [hb, ha]

/-- A product over the two edges of the rotated tetrahedron. -/
theorem prod_edge {M : Type*} [CommMonoid M] (F : rotatedTetrahedron.Edge → M) :
    ∏ e : rotatedTetrahedron.Edge, F e = F (edgeEquiv.symm false) * F (edgeEquiv.symm true) := by
  rw [← Equiv.prod_comp edgeEquiv.symm, Fintype.prod_bool, mul_comm]

end rotatedTetrahedron

end TuraevViro
