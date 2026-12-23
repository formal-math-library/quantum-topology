/-
The colours of the edges of the sides of a tetrahedron under a colouring.
-/
import Canon.TuraevViro.Colouring
import Canon.Lemmas.TuraevViro.EdgeClasses

/-!
# Colours of the sides of a tetrahedron

The three colours that a colouring of a triangulation by glued tetrahedra gives to a side of a
tetrahedron form a multiset which is the same for the two sides of a face, and admissibility of a
triple of colours depends only on its multiset.  The last two sections describe the admissible
colourings of two small triangulations.  Those of the doubled tetrahedron at the level `3` are the
eight colourings by differences modulo `2` of numbers at the vertices.  Those of the rotated
tetrahedron are given by two colours `a` and `b` with `(a, a, b)` admissible, and sums over them
are double sums.
-/

namespace TuraevViro

/-- Admissibility of a triple of colours depends only on the multiset of the three colours. -/
theorem admissible_iff_multiset (r i j k : ℕ) :
    Admissible r i j k ↔
      (∀ p ∈ ({i, j, k} : Multiset ℕ), p + 2 ≤ r ∧ 2 * p ≤ ({i, j, k} : Multiset ℕ).sum) ∧
        Even ({i, j, k} : Multiset ℕ).sum ∧ ({i, j, k} : Multiset ℕ).sum + 4 ≤ 2 * r := by
  simp only [Admissible, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, forall_eq_or_imp, forall_eq, ← add_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩, h7, h8⟩
  · rintro ⟨⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩, h7, h8⟩
    exact ⟨h1, h2, h3, by omega, by omega, by omega, h7, h8⟩

/-- Admissibility of a triple of colours depends only on the multiset of the three colours. -/
theorem admissible_congr {r i j k i' j' k' : ℕ} (h : ({i, j, k} : Multiset ℕ) = {i', j', k'}) :
    Admissible r i j k ↔ Admissible r i' j' k' := by
  rw [admissible_iff_multiset, admissible_iff_multiset, h]

namespace GluedTetrahedra

variable {X : Type*} [TopologicalSpace X] (T : GluedTetrahedra X)

/-- The colour of the edge `{a, b}` of a tetrahedron, `a ≠ b`, is the colour of its class. -/
theorem colour_eq (c : T.Edge → ℕ) (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    T.colour c t a b h = c (T.edge t (TetEdge.mk' a b h)) :=
  rfl

/-- The colours of the three edges of a side, as a multiset. -/
theorem sideColours_multiset (c : T.Edge → ℕ) (x : T.Tet × Fin 4) :
    ({(T.sideColours c x).1, (T.sideColours c x).2.1, (T.sideColours c x).2.2} : Multiset ℕ) =
      (T.sideEdgeClasses x).map c := by
  obtain ⟨h1, h2, h3⟩ := sideEdges_nodup x.2
  have hv : (sideEdges x.2).val =
      {TetEdge.mk' (x.2.succAbove 0) (x.2.succAbove 1) (succAbove_ne x.2 (by decide)),
        TetEdge.mk' (x.2.succAbove 0) (x.2.succAbove 2) (succAbove_ne x.2 (by decide)),
        TetEdge.mk' (x.2.succAbove 1) (x.2.succAbove 2) (succAbove_ne x.2 (by decide))} := by
    rw [sideEdges_eq]
    rw [Finset.insert_val_of_notMem (by simp [h1, h2]), Finset.insert_val_of_notMem (by simp [h3])]
    rfl
  rw [sideEdgeClasses, hv]
  simp only [sideColours, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rfl

/-- The multiset of the colours of the three edges of a side. -/
def sideMultiset (c : T.Edge → ℕ) (x : T.Tet × Fin 4) : Multiset ℕ :=
  (T.sideEdgeClasses x).map c

/-- The two sides of a face carry the same three colours. -/
theorem sideMultiset_glue (c : T.Edge → ℕ) (f : T.Face) :
    T.sideMultiset c (T.side (f, true)) = T.sideMultiset c (T.side (f, false)) := by
  rw [sideMultiset, sideMultiset, T.sideEdgeClasses_glue]

/-- The colours of the three edges joining three distinct vertices of a tetrahedron are the
colours of the side opposite to the fourth vertex. -/
theorem exists_sideMultiset_eq (c : T.Edge → ℕ) (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b)
    (had : a ≠ d) (hbd : b ≠ d) :
    ∃ x : Fin 4, ({T.colour c t a b hab, T.colour c t a d had, T.colour c t b d hbd} :
      Multiset ℕ) = T.sideMultiset c (t, x) := by
  obtain ⟨x, hx⟩ := exists_sideEdges_eq a b d hab had hbd
  refine ⟨x, ?_⟩
  rw [sideMultiset, sideEdgeClasses, ← hx]
  rfl

/-- The colours of the side opposite to the vertex `3`. -/
theorem sideColours_three (c : T.Edge → ℕ) (t : T.Tet) :
    T.sideColours c (t, 3) = (T.colour c t 0 1 (by decide), T.colour c t 0 2 (by decide),
      T.colour c t 1 2 (by decide)) :=
  rfl

/-- The colours of the side opposite to the vertex `2`. -/
theorem sideColours_two (c : T.Edge → ℕ) (t : T.Tet) :
    T.sideColours c (t, 2) = (T.colour c t 0 1 (by decide), T.colour c t 0 3 (by decide),
      T.colour c t 1 3 (by decide)) :=
  rfl

/-- The colours of the side opposite to the vertex `1`. -/
theorem sideColours_one (c : T.Edge → ℕ) (t : T.Tet) :
    T.sideColours c (t, 1) = (T.colour c t 0 2 (by decide), T.colour c t 0 3 (by decide),
      T.colour c t 2 3 (by decide)) :=
  rfl

/-- The colours of the side opposite to the vertex `0`. -/
theorem sideColours_zero (c : T.Edge → ℕ) (t : T.Tet) :
    T.sideColours c (t, 0) = (T.colour c t 1 2 (by decide), T.colour c t 1 3 (by decide),
      T.colour c t 2 3 (by decide)) :=
  rfl

end GluedTetrahedra

/-! ### The colourings of the rotated tetrahedron -/

namespace doubledTetrahedron

open GluedTetrahedra

variable (I : Fin 4 → Prop)

/-- The colour of the edge `{a, b}` of a tetrahedron of the doubled tetrahedron. -/
theorem colour_colouring (g : TetEdge → ℕ) (t : Bool) (a b : Fin 4) (h : a ≠ b) :
    (doubledTetrahedron I).colour (colouring I g) t a b h = g (TetEdge.mk' a b h) :=
  rfl

/-- The colours of the three edges of the four sides of a tetrahedron of the doubled
tetrahedron. -/
theorem sideColours_colouring (g : TetEdge → ℕ) (t : Bool) :
    (doubledTetrahedron I).sideColours (colouring I g) (t, 0) =
      (g (TetEdge.mk' 1 2 (by decide)), g (TetEdge.mk' 1 3 (by decide)),
        g (TetEdge.mk' 2 3 (by decide))) ∧
    (doubledTetrahedron I).sideColours (colouring I g) (t, 1) =
      (g (TetEdge.mk' 0 2 (by decide)), g (TetEdge.mk' 0 3 (by decide)),
        g (TetEdge.mk' 2 3 (by decide))) ∧
    (doubledTetrahedron I).sideColours (colouring I g) (t, 2) =
      (g (TetEdge.mk' 0 1 (by decide)), g (TetEdge.mk' 0 3 (by decide)),
        g (TetEdge.mk' 1 3 (by decide))) ∧
    (doubledTetrahedron I).sideColours (colouring I g) (t, 3) =
      (g (TetEdge.mk' 0 1 (by decide)), g (TetEdge.mk' 0 2 (by decide)),
        g (TetEdge.mk' 1 2 (by decide))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A colouring of the doubled tetrahedron is admissible at the level `r` exactly when its colours
are at most `r - 2` and the colours of the three edges of each of the four sides of a tetrahedron
form an admissible triple. -/
theorem colouring_mem_admissibleColourings (r : ℕ) (g : TetEdge → ℕ) :
    colouring I g ∈ (doubledTetrahedron I).admissibleColourings r ↔
      (∀ s, g s < r - 1) ∧
        Admissible r (g (TetEdge.mk' 1 2 (by decide))) (g (TetEdge.mk' 1 3 (by decide)))
          (g (TetEdge.mk' 2 3 (by decide))) ∧
        Admissible r (g (TetEdge.mk' 0 2 (by decide))) (g (TetEdge.mk' 0 3 (by decide)))
          (g (TetEdge.mk' 2 3 (by decide))) ∧
        Admissible r (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 3 (by decide)))
          (g (TetEdge.mk' 1 3 (by decide))) ∧
        Admissible r (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 2 (by decide)))
          (g (TetEdge.mk' 1 2 (by decide))) := by
  classical
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h0, h1', h2', h3⟩ := sideColours_colouring I g false
    refine ⟨fun s => h1 ((doubledTetrahedron I).edge false s), ?_, ?_, ?_, ?_⟩
    · have := h2 (false, 0)
      rwa [h0] at this
    · have := h2 (false, 1)
      rwa [h1'] at this
    · have := h2 (false, 2)
      rwa [h2'] at this
    · have := h2 (false, 3)
      rwa [h3] at this
  · rintro ⟨h1, k0, k1, k2, k3⟩
    refine ⟨fun e => h1 _, ?_⟩
    rintro ⟨t, a⟩
    obtain ⟨h0, h1', h2', h3⟩ := sideColours_colouring I g t
    fin_cases a
    · change Admissible r ((doubledTetrahedron I).sideColours (colouring I g) (t, 0)).1 _ _
      rw [h0]
      exact k0
    · change Admissible r ((doubledTetrahedron I).sideColours (colouring I g) (t, 1)).1 _ _
      rw [h1']
      exact k1
    · change Admissible r ((doubledTetrahedron I).sideColours (colouring I g) (t, 2)).1 _ _
      rw [h2']
      exact k2
    · change Admissible r ((doubledTetrahedron I).sideColours (colouring I g) (t, 3)).1 _ _
      rw [h3]
      exact k3

/-- The colouring of the edges of a tetrahedron by the differences modulo `2` of the numbers
`u`, `v`, `w`, `0` at its four vertices: the edge `{a, b}` gets the colour `(x a + x b) % 2`. -/
def coboundary (u v w : ℕ) : TetEdge → ℕ :=
  fun s => (∑ a ∈ s.1, ![u, v, w, 0] a) % 2

/-- The colour of the edge `{a, b}` in the colouring by differences modulo `2`. -/
theorem coboundary_mk' (u v w : ℕ) (a b : Fin 4) (h : a ≠ b) :
    coboundary u v w (TetEdge.mk' a b h) = (![u, v, w, 0] a + ![u, v, w, 0] b) % 2 := by
  simp [coboundary, TetEdge.mk', Finset.sum_pair h]

/-- At the level `3` the admissible colourings of the doubled tetrahedron are the eight
colourings by the differences modulo `2` of numbers `0` or `1` at the vertices, the last vertex
carrying `0`. -/
theorem sum_admissibleColourings_three {M : Type*} [AddCommMonoid M]
    (F : ((doubledTetrahedron I).Edge → ℕ) → M) :
    ∑ c ∈ (doubledTetrahedron I).admissibleColourings 3, F c =
      ∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ w ∈ Finset.range 2,
        F (colouring I (coboundary u v w)) := by
  have hR : (∑ u ∈ Finset.range 2, ∑ v ∈ Finset.range 2, ∑ w ∈ Finset.range 2,
      F (colouring I (coboundary u v w))) =
      ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2,
        F (colouring I (coboundary p.1 p.2.1 p.2.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_product]
  have hL : ∀ c ∈ (doubledTetrahedron I).admissibleColourings 3,
      colouring I (coboundary (c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 3 (by decide))))
        (c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 3 (by decide))))
        (c ((doubledTetrahedron I).edge false (TetEdge.mk' 2 3 (by decide))))) = c := by
    intro c hc
    obtain ⟨g, rfl⟩ : ∃ g, c = colouring I g := ⟨_, eq_colouring I c⟩
    obtain ⟨h1, k0, k1, k2, k3⟩ := (colouring_mem_admissibleColourings I 3 g).1 hc
    simp only [colouring_edge]
    congr 1
    funext s
    have b01 := h1 (TetEdge.mk' 0 1 (by decide))
    have b02 := h1 (TetEdge.mk' 0 2 (by decide))
    have b12 := h1 (TetEdge.mk' 1 2 (by decide))
    have b23 := h1 (TetEdge.mk' 2 3 (by decide))
    have b13 := h1 (TetEdge.mk' 1 3 (by decide))
    have b03 := h1 (TetEdge.mk' 0 3 (by decide))
    simp only [Admissible, Nat.even_iff] at k0 k1 k2 k3
    have hs := Finset.mem_univ s
    rw [univ_tetEdge] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [coboundary_mk'] <;>
      simp <;> omega
  rw [hR]
  refine Finset.sum_nbij'
    (fun c => (c ((doubledTetrahedron I).edge false (TetEdge.mk' 0 3 (by decide))),
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 1 3 (by decide))),
      c ((doubledTetrahedron I).edge false (TetEdge.mk' 2 3 (by decide)))))
    (fun p => colouring I (coboundary p.1 p.2.1 p.2.2)) ?_ ?_ hL ?_ ?_
  · intro c hc
    obtain ⟨g, rfl⟩ : ∃ g, c = colouring I g := ⟨_, eq_colouring I c⟩
    obtain ⟨h1, -⟩ := (colouring_mem_admissibleColourings I 3 g).1 hc
    simp only [Finset.mem_product, Finset.mem_range, colouring_edge]
    exact ⟨h1 _, h1 _, h1 _⟩
  · rintro ⟨u, v, w⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨hu, hv, hw⟩ := hp
    rw [colouring_mem_admissibleColourings]
    refine ⟨fun s => Nat.mod_lt _ two_pos, ?_, ?_, ?_, ?_⟩ <;>
      simp only [coboundary_mk', Admissible, Nat.even_iff] <;> simp <;> omega
  · rintro ⟨u, v, w⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨hu, hv, hw⟩ := hp
    simp only [colouring_edge, coboundary_mk']
    simp
    omega
  · intro c hc
    exact congrArg F (hL c hc).symm

/-- A product over the two tetrahedra of the doubled tetrahedron. -/
theorem prod_tet {M : Type*} [CommMonoid M] (G : (doubledTetrahedron I).Tet → M) :
    ∏ t : (doubledTetrahedron I).Tet, G t = G true * G false :=
  Fintype.prod_bool (α := M) G

/-- A product over the four faces of the doubled tetrahedron. -/
theorem prod_face {M : Type*} [CommMonoid M] (G : (doubledTetrahedron I).Face → M) :
    ∏ f : (doubledTetrahedron I).Face, G f =
      G (0 : Fin 4) * G (1 : Fin 4) * G (2 : Fin 4) * G (3 : Fin 4) :=
  Fin.prod_univ_four (M := M) G

end doubledTetrahedron

namespace rotatedTetrahedron

open GluedTetrahedra

/-- The colours of the three edges of the four sides of the rotated tetrahedron. -/
theorem sideColours_colouring (a b : ℕ) :
    rotatedTetrahedron.sideColours (colouring a b) ((), 0) = (a, b, a) ∧
    rotatedTetrahedron.sideColours (colouring a b) ((), 1) = (b, a, a) ∧
    rotatedTetrahedron.sideColours (colouring a b) ((), 2) = (a, a, b) ∧
    rotatedTetrahedron.sideColours (colouring a b) ((), 3) = (a, b, a) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A product over the tetrahedron of the rotated tetrahedron. -/
theorem prod_tet {M : Type*} [CommMonoid M] (G : rotatedTetrahedron.Tet → M) :
    ∏ t : rotatedTetrahedron.Tet, G t = G () :=
  Fintype.prod_unique (ι := Unit) _

/-- A product over the two faces of the rotated tetrahedron. -/
theorem prod_face {M : Type*} [CommMonoid M] (G : rotatedTetrahedron.Face → M) :
    ∏ f : rotatedTetrahedron.Face, G f = G (0 : Fin 2) * G (1 : Fin 2) :=
  Fin.prod_univ_two (M := M) _

/-- The colour of the edge `{0, 1}` of the rotated tetrahedron. -/
theorem colour_zero_one (a b : ℕ) (h : (0 : Fin 4) ≠ 1) :
    rotatedTetrahedron.colour (colouring a b) () 0 1 h = a :=
  rfl

/-- The colour of the edge `{0, 2}` of the rotated tetrahedron. -/
theorem colour_zero_two (a b : ℕ) (h : (0 : Fin 4) ≠ 2) :
    rotatedTetrahedron.colour (colouring a b) () 0 2 h = b :=
  rfl

/-- The colour of the edge `{1, 2}` of the rotated tetrahedron. -/
theorem colour_one_two (a b : ℕ) (h : (1 : Fin 4) ≠ 2) :
    rotatedTetrahedron.colour (colouring a b) () 1 2 h = a :=
  rfl

/-- The colour of the edge `{2, 3}` of the rotated tetrahedron. -/
theorem colour_two_three (a b : ℕ) (h : (2 : Fin 4) ≠ 3) :
    rotatedTetrahedron.colour (colouring a b) () 2 3 h = a :=
  rfl

/-- The colour of the edge `{1, 3}` of the rotated tetrahedron. -/
theorem colour_one_three (a b : ℕ) (h : (1 : Fin 4) ≠ 3) :
    rotatedTetrahedron.colour (colouring a b) () 1 3 h = b :=
  rfl

/-- The colour of the edge `{0, 3}` of the rotated tetrahedron. -/
theorem colour_zero_three (a b : ℕ) (h : (0 : Fin 4) ≠ 3) :
    rotatedTetrahedron.colour (colouring a b) () 0 3 h = a :=
  rfl

/-- The colours of the three edges of the first face of the rotated tetrahedron, read off its
first side. -/
theorem sideColours_face_zero (a b : ℕ) :
    rotatedTetrahedron.sideColours (colouring a b) (rotatedTetrahedron.side ((0 : Fin 2), false)) =
      (a, b, a) :=
  rfl

/-- The colours of the three edges of the second face of the rotated tetrahedron, read off its
first side. -/
theorem sideColours_face_one (a b : ℕ) :
    rotatedTetrahedron.sideColours (colouring a b) (rotatedTetrahedron.side ((1 : Fin 2), false)) =
      (a, a, b) :=
  rfl

/-- A colouring of the rotated tetrahedron with colours `a` and `b` is admissible at the level `r`
exactly when `(a, a, b)` is an admissible triple. -/
theorem colouring_mem_admissibleColourings (r a b : ℕ) :
    colouring a b ∈ rotatedTetrahedron.admissibleColourings r ↔ Admissible r a a b := by
  classical
  obtain ⟨h0, h1, h2, h3⟩ := sideColours_colouring a b
  simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    have := h ((), 2)
    rwa [h2] at this
  · intro h
    have hab : a + 2 ≤ r ∧ b + 2 ≤ r := ⟨h.1, h.2.2.1⟩
    refine ⟨fun e => ?_, ?_⟩
    · unfold colouring
      split_ifs <;> omega
    · simp only [Admissible, Nat.even_iff] at h
      have A0 : Admissible r (rotatedTetrahedron.sideColours (colouring a b) ((), 0)).1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 0)).2.1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 0)).2.2 := by
        rw [h0]
        simp only [Admissible, Nat.even_iff]
        omega
      have A1 : Admissible r (rotatedTetrahedron.sideColours (colouring a b) ((), 1)).1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 1)).2.1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 1)).2.2 := by
        rw [h1]
        simp only [Admissible, Nat.even_iff]
        omega
      have A2 : Admissible r (rotatedTetrahedron.sideColours (colouring a b) ((), 2)).1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 2)).2.1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 2)).2.2 := by
        rw [h2]
        simp only [Admissible, Nat.even_iff]
        omega
      have A3 : Admissible r (rotatedTetrahedron.sideColours (colouring a b) ((), 3)).1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 3)).2.1
          (rotatedTetrahedron.sideColours (colouring a b) ((), 3)).2.2 := by
        rw [h3]
        simp only [Admissible, Nat.even_iff]
        omega
      rintro ⟨⟨⟩, k⟩
      fin_cases k
      exacts [A0, A1, A2, A3]

/-- A sum over the admissible colourings of the rotated tetrahedron is a sum over the pairs of
colours `(a, b)` with `(a, a, b)` admissible. -/
theorem sum_admissibleColourings {M : Type*} [AddCommMonoid M] (r : ℕ)
    (F : (rotatedTetrahedron.Edge → ℕ) → M) :
    ∑ c ∈ rotatedTetrahedron.admissibleColourings r, F c =
      ∑ a ∈ Finset.range (r - 1), ∑ b ∈ Finset.range (r - 1),
        if Admissible r a a b then F (colouring a b) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun c => (c (edgeEquiv.symm false), c (edgeEquiv.symm true)))
    (fun p => colouring p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [eq_colouring c, colouring_mem_admissibleColourings] at hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hc.1; omega, by have := hc.2.2.1; omega⟩, hc⟩
  · intro p hp
    simp only [Finset.mem_filter] at hp
    exact (colouring_mem_admissibleColourings r p.1 p.2).2 hp.2
  · intro c _
    exact (eq_colouring c).symm
  · intro p _
    simp [colouring_symm_false, colouring_symm_true]
  · intro c _
    rw [← eq_colouring c]

end rotatedTetrahedron

end TuraevViro
