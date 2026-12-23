/-
Tests for foams.
-/
import Canon.LinkPoly.FoamEvaluation.Colouring
import Canon.LinkPoly.FoamEvaluation.Degree
import Canon.LinkPoly.FoamEvaluation.Foam
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundaryLink
import Canon.LinkPoly.FoamEvaluation.Witnesses.Foams
import Canon.Lemmas.LinkPoly.FoamEvaluation.Binding
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases

/-!
# Tests for foams

* Foams: the sphere, the theta foam, the septum foam with two singular points, and a disc.  The
  first three are closed and the disc is not.  They have one, three, six and one facet.
* A binding of the theta foam has one thick side, and the septum foam has a point with four
  branches in its link.
* Three pages along an edge are a foam with a binding that ends on the boundary.
* No foams: the septum with the cyclic order turned round at one binding; the theta foam with it
  turned round along one edge of its circle; the theta foam with its
  cyclic order forgotten, with the thick disc turned round, or with thicknesses that do not add
  up; a sphere with one triangle turned round; four pages along an edge; two spheres with a common
  vertex; a degenerate triangle; a triangle counted twice; a facet of thickness zero.
* No foam has two bindings meeting on the boundary, although orientations, cyclic orders, flows
  and Euler's formula would allow it: the link of their common point is a letter `H`.
* In a closed foam every edge has two or three sides.
* A foam without bindings is an oriented triangulated surface with a thickness on every facet, and
  nothing more.
* For labels at most `N` only: a foam with a facet thicker than `N` has no colouring by `N` pigments.
* The boundary of a tetrahedron is one of the closed foams, and it can be decorated in more than
  one way.
* Decorations are symmetric: the first of two variables is no decoration, their sum is one, and
  it decorates a facet of thickness two homogeneously.
* Decorated foams with homogeneous decorations are the foams with a homogeneous symmetric
  polynomial on every facet; every decoration is a finite sum of homogeneous ones; the sum `x + 1`
  is a decoration that is not homogeneous; a homogeneous `x ^ k` adds `2 k` to the degree.
-/

namespace GlFoam.FoamTest

open Triangulation FiniteCheck Witness

/-- One triangle. -/
def discVertex : Fin 1 → Fin 3 → Fin 3 := fun _ k => k

/-- A disc of thickness `1`. -/
def disc : Foam (Fin 3) where
  numTriangles := 1
  vertex := discVertex
  prev := id
  vertex_injective _ _ _ h := h
  triangle_injective _ _ _ := Subsingleton.elim _ _
  sides_le := by decide
  regular_opposite := by decide
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (by revert s; decide)
  exists_thick s h := absurd h (by revert s; decide)
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  flow s h := absurd h.1 (by revert s; decide)
  link v _ := Or.inr <| by
    have key : ∀ v, ∃ a, reach (linkGraph discVertex v).Adj 2 a = Finset.univ ∧
        (Finset.univ.filter fun p : neighbours discVertex v × neighbours discVertex v =>
          (linkGraph discVertex v).Adj p.1 p.2).card + 2 =
            2 * Fintype.card (neighbours discVertex v) ∧
        2 ≤ Fintype.card (neighbours discVertex v) ∧
        (∀ w, (Finset.univ.filter fun x => (linkGraph discVertex v).Adj w x).card ≤ 3) ∧
        (branchFinset (linkGraph discVertex v)).card ≤ 1 := by decide +kernel
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := key v
    exact isBoundaryLink_of_check _ 2 a h1 h2 h3 h4 h5
  compatible v _ :=
    isCompatibleAt_of_certificate discVertex id
      (fun d => dartOfIndex (([3, 4, 5, 0, 1, 2] : List ℕ).getD (dartIndex d) 0))
      (fun d => ([0, 1, 2, 0, 1, 2] : List ℕ).getD (dartIndex d) 0) 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) v
      (by revert v; decide +kernel)

/-- The sphere is closed. -/
theorem sphere_closed (a : ℕ) (ha : 0 < a) : (sphere a ha).IsClosed :=
  sphere_isClosed a ha

/-- The theta foam is closed. -/
theorem theta_closed (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (theta a b ha hb).IsClosed :=
  theta_isClosed a b ha hb

/-- The septum foam is closed. -/
theorem septum_closed : septumFoam.IsClosed :=
  septumFoam_isClosed

/-- There is a closed foam on the four triangles of a tetrahedron, oriented coherently. -/
theorem exists_tetrahedron : ∃ (F : Foam (Fin 4)) (h : F.numTriangles = 4), F.IsClosed ∧
    ∀ t, F.vertex t =
      (![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]] : Fin 4 → Fin 3 → Fin 4) (t.cast h) :=
  ⟨sphere 1 Nat.one_pos, rfl, sphere_isClosed 1 Nat.one_pos, fun _ => rfl⟩

/-- A foam can be decorated in more than one way. -/
theorem exists_two_decorations :
    ∃ F G : DecoratedFoam (Fin 4), F.toFoam = G.toFoam ∧ F ≠ G := by
  refine ⟨{ sphere 1 Nat.one_pos with decoration := fun _ => 0 },
    { sphere 1 Nat.one_pos with decoration := fun _ => 1 }, rfl, fun h => ?_⟩
  injection h with _ h'
  exact zero_ne_one (congrFun h' (facetOf sphereVertex 0))

/-- The disc is not closed. -/
theorem disc_not_closed : ¬ disc.IsClosed := fun h => h ((0 : Fin 1), 0) (by decide)

/-- In a closed foam every edge has two or three sides. -/
theorem closed_two_or_three {α : Type} [DecidableEq α] (F : Foam α) (hF : F.IsClosed)
    (s : Fin F.numTriangles × Fin 3) :
    (sidesAlong F.vertex s).card = 2 ∨ (sidesAlong F.vertex s).card = 3 :=
  hF.regular_or_binding s

/-- A foam without bindings has no datum besides its oriented triangles and the thicknesses of its
facets. -/
theorem eq_of_no_binding {α : Type} [DecidableEq α] {F G : Foam α}
    (h : F.numTriangles = G.numTriangles) (hv : ∀ t, F.vertex t = G.vertex (t.cast h))
    (hl : ∀ t, F.thickness (facetOf F.vertex t) = G.thickness (facetOf G.vertex (t.cast h)))
    (hb : ∀ s, ¬ IsBinding F.vertex s) : F = G := by
  obtain ⟨T, vertex, prev, _, _, _, _, hp, _, _, thickness, _, _, _, _⟩ := F
  obtain ⟨T', vertex', prev', _, _, _, _, hp', _, _, thickness', _, _, _, _⟩ := G
  dsimp only at h hv hl hb hp hp'
  subst h
  obtain rfl : vertex = vertex' := funext hv
  obtain rfl : prev = prev' := funext fun s => (hp s (hb s)).trans (hp' s (hb s)).symm
  obtain rfl : thickness = thickness' := funext <| Quot.ind hl
  rfl

/-- The facets of a foam are counted by the sets reached across regular edges. -/
theorem facets_count {T m : ℕ} (vertex : Fin T → Fin 3 → Fin m) (n k : ℕ)
    (h : (∀ a b, RegularAdj vertex a b →
        reach (RegularAdj vertex) n a = reach (RegularAdj vertex) n b) ∧
      (Finset.univ.image (reach (RegularAdj vertex) n)).card = k) :
    Nat.card (Facet vertex) = k :=
  (card_quot_eq _ n h.1).trans h.2

/-- The sphere has one facet. -/
theorem sphere_facets : Nat.card (Facet (sphere 1 Nat.one_pos).vertex) = 1 :=
  facets_count sphereVertex 3 1 (by decide +kernel)

/-- The theta foam has three facets. -/
theorem theta_facets : Nat.card (Facet (theta 1 1 Nat.one_pos Nat.one_pos).vertex) = 3 :=
  facets_count thetaVertex 3 3 (by decide +kernel)

/-- The septum foam has six facets. -/
theorem septum_facets : Nat.card (Facet septumFoam.vertex) = 6 :=
  facets_count septumVertex 4 6 (by decide +kernel)

/-- The thick disc of the theta foam is as thick as the other two. -/
theorem theta_thickness (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (theta a b ha hb).thickness (facetOf thetaVertex 6) = a + b ∧
      (theta a b ha hb).thickness (facetOf thetaVertex 0) = a ∧
      (theta a b ha hb).thickness (facetOf thetaVertex 3) = b :=
  ⟨rfl, rfl, rfl⟩

/-- The septum foam has a singular point: four branches in the link of a vertex. -/
theorem septum_singular : (branchPoints (linkGraph septumFoam.vertex (1 : Fin 7))).ncard = 4 := by
  show (branchPoints (linkGraph septumVertex (1 : Fin 7))).ncard = 4
  rw [← coe_branchFinset, Set.ncard_coe_finset]
  decide +kernel

/-- The septum foam with its cyclic order turned round at one binding. -/
def septumFlipped (s : Fin 14 × Fin 3) : Fin 14 × Fin 3 :=
  if s = (0, 1) ∨ s = (2, 1) ∨ s = (1, 1) then septumNext (septumNext s) else septumNext s

/-- The successor of a dart in the septum with one cyclic order turned round. -/
def flippedSucc (d : (Fin 14 × Fin 3) × Bool) : (Fin 14 × Fin 3) × Bool :=
  dartOfIndex (([14, 55, 54, 23, 22, 9, 15, 25, 24, 75, 64, 3, 2, 31, 30, 71, 73, 8, 26, 1, 0, 41, 40, 33,
    20, 81, 42, 11, 10, 32, 27, 49, 83, 17, 16, 21, 44, 19, 18, 59, 58, 51, 38, 61, 60, 80,
    28, 50, 45, 67, 66, 35, 82, 39, 62, 37, 36, 5, 4, 69, 56, 74, 6, 47, 46, 68, 63, 13, 72,
    53, 52, 57, 65, 79, 78, 12, 70, 7, 43, 34, 48, 77, 76, 29] : List ℕ).getD (dartIndex d) 0)

/-- The region of a dart in the septum with one cyclic order turned round. -/
def flippedRegion (d : (Fin 14 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 0, 4, 2, 2, 7, 0, 2, 10, 0, 2, 13, 0, 2, 16, 0, 18, 1, 0, 21, 4, 0, 0, 7, 18, 0,
    10, 29, 0, 13, 29, 0, 16, 21, 36, 1, 18, 39, 4, 21, 18, 43, 36, 45, 10, 47, 45, 13, 47,
    21, 52, 39, 2, 1, 36, 2, 4, 39, 36, 43, 2, 47, 10, 65, 47, 13, 65, 39, 52, 2, 65, 16, 43,
    2, 52, 7, 43, 16, 45, 7, 52, 29] : List ℕ).getD (dartIndex d) 0

theorem flippedRegion_turns : ∀ a b, dartPoint septumVertex a = dartPoint septumVertex b →
    TurnsTo septumVertex septumFlipped (otherCorner a) b → flippedRegion a = flippedRegion b := by
  decide +kernel

theorem flippedSucc_turns : ∀ a, dartPoint septumVertex (flippedSucc a) = dartPoint septumVertex a ∧
    TurnsTo septumVertex septumFlipped (otherCorner a) (flippedSucc a) := by
  decide +kernel

theorem flippedRegion_orbit : ∀ a b, dartPoint septumVertex a = dartPoint septumVertex b →
    flippedRegion a = flippedRegion b → ∃ j : Fin 14, flippedSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula fails at one end of that binding. -/
theorem flipped_euler : ¬ ((Finset.univ.filter fun d => dartPoint septumVertex d = 1).image
      flippedRegion).card + (Finset.univ.filter fun w => w ∈ neighbours septumVertex 1).card =
    (Finset.univ.filter fun t => ∃ k, septumVertex t k = 1).card + 2 := by
  decide +kernel

/-- No foam is the septum foam with one cyclic order turned round. -/
theorem septum_flipped_no_foam (F : Foam (Fin 7)) (h : F.numTriangles = 14)
    (hv : ∀ t, F.vertex t = septumVertex (t.cast h))
    (hn : ∀ s, F.prev s =
      ((septumFlipped (s.1.cast h, s.2)).1.cast h.symm, (septumFlipped (s.1.cast h, s.2)).2)) :
    False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := F
  dsimp only at h hv hn hc
  subst h
  obtain rfl : vertex = septumVertex := funext hv
  obtain rfl : next = septumFlipped := funext hn
  have h1 := hc 1 (by decide +kernel)
  rw [IsCompatibleAt, card_linkFace_of_certificate septumVertex septumFlipped
      flippedSucc flippedRegion 14 flippedRegion_turns flippedSucc_turns flippedRegion_orbit,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  exact flipped_euler h1

/-- No foam is the theta foam without a cyclic order. -/
theorem theta_no_order_no_foam (F : Foam (Fin 6)) (h : F.numTriangles = 9)
    (hv : ∀ t, F.vertex t = thetaVertex (t.cast h)) (hn : ∀ s, F.prev s = s) : False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, hb, _, _, _, _, _, _⟩ := F
  dsimp only at h hv hn hb
  subst h
  obtain rfl : vertex = thetaVertex := funext hv
  exact (hb (0, 0) (by decide +kernel)).2.1 (hn _)

/-- The thick disc of the theta foam turned round. -/
def thetaAllAlike : Fin 9 → Fin 3 → Fin 6 :=
  ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4], ![2, 0, 4],
    ![0, 1, 5], ![1, 2, 5], ![2, 0, 5]]

/-- No foam has three sides along an edge that are directed alike. -/
theorem theta_all_alike_no_foam (F : Foam (Fin 6)) (h : F.numTriangles = 9)
    (hv : ∀ t, F.vertex t = thetaAllAlike (t.cast h)) : False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, hb, ht, _, _, _, _, _⟩ := F
  dsimp only at h hv hb ht
  subst h
  obtain rfl : vertex = thetaAllAlike := funext hv
  have same : ∀ s s' : Fin 9 × Fin 3, IsBinding thetaAllAlike s →
      edge thetaAllAlike s' = edge thetaAllAlike s →
        tail thetaAllAlike s' = tail thetaAllAlike s := by decide +kernel
  have hs : IsBinding thetaAllAlike (0, 0) := by decide +kernel
  obtain h' | h' | h' := ht (0, 0) hs <;>
    exact h'.2.1 (same _ _ h'.1 (hb _ h'.1).1)

/-- No foam is the theta foam with thicknesses `1`, `1`, `1`. -/
theorem theta_bad_flow_no_foam (F : Foam (Fin 6)) (h : F.numTriangles = 9)
    (hv : ∀ t, F.vertex t = thetaVertex (t.cast h)) (hl : ∀ f, F.thickness f = 1) : False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, _, ht, thickness, _, hf, _, _⟩ := F
  dsimp only at h hv hl ht hf
  subst h
  obtain rfl : vertex = thetaVertex := funext hv
  obtain h' | h' | h' := ht (0, 0) (by decide +kernel) <;>
    exact absurd ((hl _).symm.trans ((hf _ h').trans (congrArg₂ (· + ·) (hl _) (hl _))))
      (by decide)

/-- The boundary of the tetrahedron with one triangle turned round. -/
def sphereTurned : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]]

/-- No foam is a sphere with one triangle turned round. -/
theorem sphere_turned_no_foam (F : Foam (Fin 4)) (h : F.numTriangles = 4)
    (hv : ∀ t, F.vertex t = sphereTurned (t.cast h)) : False := by
  obtain ⟨T, vertex, next, _, _, _, hr, _, _, _, _, _, _, _, _⟩ := F
  dsimp only at h hv hr
  subst h
  obtain rfl : vertex = sphereTurned := funext hv
  exact absurd (hr (0, 0) (1, 0) (by decide) (by decide) (by decide)) (by decide)

/-- Four pages along the edge from `0` to `1`. -/
def fourPages : Fin 4 → Fin 3 → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 3], ![1, 0, 4], ![1, 0, 5]]

/-- No foam has four pages along an edge. -/
theorem four_pages_no_foam (F : Foam (Fin 6)) (h : F.numTriangles = 4)
    (hv : ∀ t, F.vertex t = fourPages (t.cast h)) : False := by
  obtain ⟨T, vertex, next, _, _, hs, _, _, _, _, _, _, _, _, _⟩ := F
  dsimp only at h hv hs
  subst h
  obtain rfl : vertex = fourPages := funext hv
  exact absurd (hs (0, 0)) (by decide)

/-- Two tetrahedra with the vertex `0` in common. -/
def twoSpheres : Fin 8 → Fin 3 → Fin 7 :=
  ![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2], ![0, 5, 4], ![0, 4, 6], ![4, 5, 6],
    ![0, 6, 5]]

/-- No foam consists of two spheres with one vertex in common. -/
theorem two_spheres_no_foam (F : Foam (Fin 7)) (h : F.numTriangles = 8)
    (hv : ∀ t, F.vertex t = twoSpheres (t.cast h)) : False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := F
  dsimp only at h hv hl
  subst h
  obtain rfl : vertex = twoSpheres := funext hv
  have step : ∀ a b : neighbours twoSpheres 0, (linkGraph twoSpheres 0).Adj a b →
      (a.1 < 4 ↔ b.1 < 4) := by decide +kernel
  have conn : (linkGraph twoSpheres 0).Connected :=
    (hl 0 (by decide +kernel)).elim (fun h => h.1) (fun h => h.1.connected)
  obtain ⟨p⟩ := conn.preconnected ⟨1, by decide +kernel⟩ ⟨4, by decide +kernel⟩
  have key : ∀ {a b : neighbours twoSpheres 0}, (linkGraph twoSpheres 0).Walk a b →
      (a.1 < 4 ↔ b.1 < 4) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hab _ ih => exact (step _ _ hab).trans ih
  exact absurd (key p) (by decide)

/-- Five triangles around two edges from `0`, to `1` and to `2`, three pages at each, the triangle
`0 1 2` at both. -/
def hShape : Fin 5 → Fin 3 → Fin 7 :=
  ![![0, 1, 2], ![1, 0, 3], ![1, 0, 4], ![0, 2, 5], ![0, 2, 6]]

/-- No foam has two bindings that meet on the boundary, the link of their common point being a
letter `H`: it is no local model. -/
theorem hShape_no_foam (F : Foam (Fin 7)) (h : F.numTriangles = 5)
    (hv : ∀ t, F.vertex t = hShape (t.cast h)) : False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := F
  dsimp only at h hv hl
  subst h
  obtain rfl : vertex = hShape := funext hv
  rcases hl 0 (by decide +kernel) with hi | hb
  · have key : ((linkGraph hShape (0 : Fin 7)).neighborSet ⟨3, by decide +kernel⟩).ncard = 1 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      decide +kernel
    rcases hi.2.1 ⟨3, by decide +kernel⟩ with e | e <;> omega
  · have key : (branchPoints (linkGraph hShape (0 : Fin 7))).ncard = 2 := by
      rw [← coe_branchFinset, Set.ncard_coe_finset]
      decide +kernel
    have := hb.2.2.2
    omega

/-- A facet thicker than `N` leaves no colouring by `N` pigments: the source's bound on the labels
is the condition of having any. -/
theorem colouring_isEmpty_of_thicker {α : Type} [DecidableEq α] (F : Foam α) (N : ℕ)
    (f : Facet F.vertex) (h : N < F.thickness f) : IsEmpty (Colouring N F) := by
  refine ⟨fun c => ?_⟩
  have h1 := Finset.card_le_univ (c.1 f)
  rw [c.2.1 f, Fintype.card_fin] at h1
  omega

/-- No foam has a triangle with a repeated vertex. -/
theorem degenerate_no_foam (F : Foam (Fin 4)) (t : Fin F.numTriangles)
    (h : F.vertex t = ![0, 0, 1]) : False := by
  have h' := F.vertex_injective t (a₁ := 0) (a₂ := 1) (by rw [h]; rfl)
  exact absurd h' (by decide)

/-- No foam counts a triangle twice. -/
theorem repeated_no_foam (F : Foam (Fin 4)) (t t' : Fin F.numTriangles)
    (h : F.vertex t = ![0, 1, 2]) (h' : F.vertex t' = ![1, 0, 2]) : False := by
  have e : t = t' := F.triangle_injective (by
    show Finset.univ.image (F.vertex t) = Finset.univ.image (F.vertex t')
    rw [h, h']
    decide)
  subst e
  exact absurd (congrFun (h.symm.trans h') 0) (by decide)

/-- No facet has thickness zero. -/
theorem zero_thickness_no_foam (F : Foam (Fin 4)) (f : Facet F.vertex)
    (h : F.thickness f = 0) : False :=
  (F.thickness_pos f).ne' h

/-- The theta foam of thicknesses `1`, `1`, `2`, decorated by ones. -/
noncomputable def plainTheta : DecoratedFoam (Fin 6) :=
  { theta 1 1 Nat.one_pos Nat.one_pos with decoration := fun _ => 1 }

/-- The source's decorations are among these: a facet of thickness `2` can carry the sum of its two
variables, symmetric and homogeneous of degree one. -/
theorem exists_thick_decoration : ∃ (F : DecoratedFoam (Fin 4)) (f : Facet F.vertex),
    F.thickness f = 2 ∧ 1 < (F.decoration f).1.vars.card ∧ (F.decoration f).1.IsHomogeneous 1 := by
  refine ⟨{ sphere 2 Nat.two_pos with
      decoration := fun f => ⟨MvPolynomial.psum (Fin ((sphere 2 Nat.two_pos).thickness f)) ℤ 1,
        MvPolynomial.psum_isSymmetric _ _ _⟩ }, facetOf sphereVertex 0, rfl, ?_, ?_⟩
  · change 1 < (MvPolynomial.psum (Fin 2) ℤ 1).vars.card
    have e : MvPolynomial.psum (Fin 2) ℤ 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      simp [MvPolynomial.psum, Fin.sum_univ_two]
    rw [e, MvPolynomial.vars_add_of_disjoint (by simp)]
    simp
  · change (MvPolynomial.psum (Fin 2) ℤ 1).IsHomogeneous 1
    simpa [MvPolynomial.psum] using
      MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun i _ =>
        MvPolynomial.isHomogeneous_X ℤ (i : Fin 2)

/-- Decorations of a facet of thickness `2` are symmetric in the two variables. -/
theorem decoration_symmetric {α : Type} [DecidableEq α] (F : DecoratedFoam α) (f : Facet F.vertex)
    (e : Equiv.Perm (Fin (F.thickness f))) :
    MvPolynomial.rename e (F.decoration f).1 = (F.decoration f).1 :=
  (F.decoration f).2 e

/-- The first of two variables is no decoration. -/
theorem first_variable_no_decoration :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∉ MvPolynomial.symmetricSubalgebra (Fin 2) ℤ := by
  intro h
  have h' := h (Equiv.swap 0 1)
  rw [MvPolynomial.rename_X] at h'
  exact absurd (MvPolynomial.X_injective h') (by decide)

/-- The sum of two variables is a decoration. -/
theorem sum_variables_decoration :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈
      MvPolynomial.symmetricSubalgebra (Fin 2) ℤ := by
  intro e
  rw [map_add, MvPolynomial.rename_X, MvPolynomial.rename_X]
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  obtain h | h := key (e 0) (e 1) fun h => absurd (e.injective h) (by decide)
  · rw [h.1, h.2]
  · rw [h.1, h.2, add_comm]

/-- Every decoration is a sum of homogeneous ones: its homogeneous parts are symmetric. -/
theorem decoration_homogeneous_parts {α : Type} [DecidableEq α] (F : DecoratedFoam α)
    (f : Facet F.vertex) :
    (∀ d, (MvPolynomial.homogeneousComponent d (F.decoration f).1).IsSymmetric ∧
        (MvPolynomial.homogeneousComponent d (F.decoration f).1).IsHomogeneous d) ∧
      ∑ d ∈ Finset.range ((F.decoration f).1.totalDegree + 1),
        MvPolynomial.homogeneousComponent d (F.decoration f).1 = (F.decoration f).1 := by
  refine ⟨fun d => ⟨fun e => ?_, MvPolynomial.homogeneousComponent_isHomogeneous _ _⟩,
    MvPolynomial.sum_homogeneousComponent _⟩
  rw [MvPolynomial.rename_homogeneousComponent, (F.decoration f).2 e]

/-- The decorated foams with homogeneous decorations are the same as foams with, on every facet of
thickness `l`, a homogeneous symmetric polynomial in `l` variables. -/
def homogeneousEquiv (α : Type) [DecidableEq α] :
    {F : DecoratedFoam α // ∀ f, ∃ d, (F.decoration f).1.IsHomogeneous d} ≃
      Σ F : Foam α, ∀ f : Facet F.vertex, {p : MvPolynomial (Fin (F.thickness f)) ℤ //
        p.IsSymmetric ∧ ∃ d, p.IsHomogeneous d} where
  toFun F := ⟨F.1.toFoam, fun f => ⟨(F.1.decoration f).1, (F.1.decoration f).2, F.2 f⟩⟩
  invFun P := ⟨{ P.1 with decoration := fun f => ⟨(P.2 f).1, (P.2 f).2.1⟩ }, fun f => (P.2 f).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homogeneous decorations of the equivalence are the homogeneous decorated foams. -/
theorem homogeneous_iff {α : Type} [DecidableEq α] (F : DecoratedFoam α) :
    F.IsHomogeneous ↔ ∀ f, ∃ d, (F.decoration f).1.IsHomogeneous d :=
  Iff.rfl

/-- Every decorated foam is, facet by facet, a finite sum of decorations of the same foam that are
homogeneous. -/
theorem exists_sum_homogeneous {α : Type} [DecidableEq α] (F : DecoratedFoam α) :
    ∃ G : ℕ → ∀ f : Facet F.vertex, MvPolynomial.symmetricSubalgebra (Fin (F.thickness f)) ℤ,
      (∀ d, ∀ f, ∃ e, (G d f).1.IsHomogeneous e) ∧
      ∀ f, ∃ n : ℕ, (F.decoration f).1 = ∑ d ∈ Finset.range n, (G d f).1 :=
  ⟨fun d f => ⟨MvPolynomial.homogeneousComponent d (F.decoration f).1,
      ((decoration_homogeneous_parts F f).1 d).1⟩,
    fun d f => ⟨d, ((decoration_homogeneous_parts F f).1 d).2⟩,
    fun f => ⟨_, (decoration_homogeneous_parts F f).2.symm⟩⟩

/-- The sphere of thickness `1` with a polynomial in its one variable on it. -/
noncomputable def dottedSphere (p : MvPolynomial (Fin 1) ℤ) : DecoratedFoam (Fin 4) :=
  { sphere 1 Nat.one_pos with
    decoration := fun _ => ⟨p, fun e => by
      change Equiv.Perm (Fin 1) at e
      show MvPolynomial.rename (⇑e) p = p
      rw [Subsingleton.elim e (Equiv.refl _)]
      exact MvPolynomial.rename_id_apply p⟩ }

/-- The sum `x + 1` is a decoration, and it is not homogeneous. -/
theorem exists_not_homogeneous :
    ∃ F : DecoratedFoam (Fin 4), ¬ ∀ f, ∃ d, (F.decoration f).1.IsHomogeneous d := by
  refine ⟨dottedSphere (MvPolynomial.X 0 + 1), fun h => ?_⟩
  obtain ⟨d, hd⟩ := h (facetOf sphereVertex 0)
  change (MvPolynomial.X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℤ).IsHomogeneous d at hd
  have h1 := @hd (Finsupp.single 0 1)
    (by simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one, eq_comm])
  have h0 := @hd 0 (by simp [MvPolynomial.coeff_X])
  simp [Finsupp.weight_apply] at h1 h0
  omega

/-- A decoration `x ^ k` of the sphere is homogeneous and adds `2 k` to the degree of the foam. -/
theorem dotted_degree (k N : ℕ) :
    (∀ f, ∃ d, ((dottedSphere (MvPolynomial.X 0 ^ k)).decoration f).1.IsHomogeneous d) ∧
      (dottedSphere (MvPolynomial.X 0 ^ k)).degree N =
        (sphere 1 Nat.one_pos).degree N + 2 * k := by
  refine ⟨fun _ => ⟨k, MvPolynomial.isHomogeneous_X_pow _ _⟩, ?_⟩
  have one : Nat.card (Facet sphereVertex) = 1 := sphere_facets
  have : Subsingleton (Facet sphereVertex) := (Nat.card_eq_one_iff_unique.1 one).1
  rw [DecoratedFoam.degree]
  refine congrArg₂ (· + ·) rfl ?_
  show ∑ᶠ _f : Facet sphereVertex,
      2 * ((MvPolynomial.X (0 : Fin 1) ^ k : MvPolynomial (Fin 1) ℤ).totalDegree : ℤ) = 2 * k
  rw [finsum_eq_single _ (facetOf sphereVertex 0) fun f hf => absurd (Subsingleton.elim f _) hf]
  simp

/-- There is a closed theta foam of thicknesses `1`, `1`, `2`. -/
theorem exists_theta : ∃ (F : Foam (Fin 6)) (h : F.numTriangles = 9), F.IsClosed ∧
    (∀ t, F.vertex t = (![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4], ![2, 0, 4],
        ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]] : Fin 9 → Fin 3 → Fin 6) (t.cast h)) ∧
    F.thickness (facetOf F.vertex ((0 : Fin 9).cast h.symm)) = 1 ∧
    F.thickness (facetOf F.vertex ((3 : Fin 9).cast h.symm)) = 1 ∧
    F.thickness (facetOf F.vertex ((6 : Fin 9).cast h.symm)) = 2 :=
  ⟨theta 1 1 Nat.one_pos Nat.one_pos, rfl, theta_isClosed 1 1 _ _, fun _ => rfl, rfl, rfl, rfl⟩

/-- There is a foam on one triangle. -/
theorem exists_disc : ∃ (F : Foam (Fin 3)) (h : F.numTriangles = 1),
    ∀ t, F.vertex t = (![![0, 1, 2]] : Fin 1 → Fin 3 → Fin 3) (t.cast h) :=
  ⟨disc, rfl, fun t => by
    show discVertex t = (![![0, 1, 2]] : Fin 1 → Fin 3 → Fin 3) t
    funext k
    exact (by decide : ∀ (t : Fin 1) (k : Fin 3),
      discVertex t k = (![![0, 1, 2]] : Fin 1 → Fin 3 → Fin 3) t k) t k⟩

/-- Three pages along the edge from `0` to `1`, the third directed against the other two. -/
def threePages : Fin 3 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 1, 3], ![1, 0, 4]]

/-- The cyclic order of the three pages along their common edge. -/
def threePagesNext (s : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if s.2 = 0 then (s.1 + 1, 0) else s

/-- Three pages along an edge, of thicknesses `1`, `1` and `2`: a foam with a binding that runs
from one boundary point to another. -/
def pages : Foam (Fin 5) where
  numTriangles := 3
  vertex := threePages
  prev := threePagesNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (![1, 1, 2] : Fin 3 → ℕ) (by decide +kernel)
  thickness_pos := by
    rintro ⟨t⟩
    fin_cases t <;> simp
  flow := by
    have key : ∀ s, IsThick threePages threePagesNext s →
        (![1, 1, 2] : Fin 3 → ℕ) s.1 = (![1, 1, 2] : Fin 3 → ℕ) (threePagesNext s).1 +
          (![1, 1, 2] : Fin 3 → ℕ) (threePagesNext (threePagesNext s)).1 := by
      decide +kernel
    exact key
  link v _ := Or.inr <| by
    have key : ∀ v, ∃ a, reach (linkGraph threePages v).Adj 3 a = Finset.univ ∧
        (Finset.univ.filter fun p : neighbours threePages v × neighbours threePages v =>
          (linkGraph threePages v).Adj p.1 p.2).card + 2 =
            2 * Fintype.card (neighbours threePages v) ∧
        2 ≤ Fintype.card (neighbours threePages v) ∧
        (∀ w, (Finset.univ.filter fun x => (linkGraph threePages v).Adj w x).card ≤ 3) ∧
        (branchFinset (linkGraph threePages v)).card ≤ 1 := by decide +kernel
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := key v
    exact isBoundaryLink_of_check _ 3 a h1 h2 h3 h4 h5
  compatible v _ :=
    isCompatibleAt_of_certificate threePages threePagesNext
      (fun d => dartOfIndex (([3, 4, 5, 13, 7, 2, 9, 10, 11, 0, 12, 8, 15, 16, 17, 1, 6, 14] :
        List ℕ).getD (dartIndex d) 0))
      (fun d => ([0, 1, 2, 0, 1, 2, 0, 1, 8, 0, 1, 8, 1, 0, 14, 1, 0, 14] :
        List ℕ).getD (dartIndex d) 0) 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel) v
      (by revert v; decide +kernel)

/-- A foam can have a binding that ends on the boundary: three pages along an edge, the link of
either end being a letter `Y`. -/
theorem exists_binding_to_boundary :
    ∃ (F : Foam (Fin 5)) (h : F.numTriangles = 3), ¬ F.IsClosed ∧
      (∀ t, F.vertex t = threePages (t.cast h)) ∧
      (branchPoints (linkGraph F.vertex (0 : Fin 5))).ncard = 1 := by
  refine ⟨pages, rfl, fun h => h ((0 : Fin 3), (1 : Fin 3))
    (show IsBoundary threePages (0, 1) by decide +kernel), fun _ => rfl, ?_⟩
  show (branchPoints (linkGraph threePages (0 : Fin 5))).ncard = 1
  rw [← coe_branchFinset, Set.ncard_coe_finset]
  decide +kernel

/-- The links tell the closed foams apart: a foam is closed exactly when the link of every vertex is
one of the three local models of an interior point, so that the foams of the source are the closed
ones among these. -/
theorem isClosed_iff_links {α : Type} [DecidableEq α] (F : Foam α) :
    F.IsClosed ↔ ∀ v ∈ points F.vertex, IsInteriorLink (linkGraph F.vertex v) :=
  F.isClosed_iff_links

/-- The theta foam with its cyclic order turned round along one of the three edges of its
circle. -/
def thetaTwisted (s : Fin 9 × Fin 3) : Fin 9 × Fin 3 :=
  if s = (0, 0) ∨ s = (3, 0) ∨ s = (6, 0) then thetaNext (thetaNext s) else thetaNext s

/-- The successor of a dart in the theta foam with one edge of its circle turned round. -/
def twistedSucc (d : (Fin 9 × Fin 3) × Bool) : (Fin 9 × Fin 3) × Bool :=
  dartOfIndex (([10, 15, 14, 18, 36, 11, 16, 3, 2, 43, 25, 17, 4, 9, 8, 49, 31, 5, 28, 33, 32, 37,
    1, 29, 34, 21, 20, 6, 42, 35, 22, 27, 26, 12, 48, 23, 52, 45, 44, 19, 0, 53, 40, 51, 50, 7, 24,
    41, 46, 39, 38, 13, 30, 47] : List ℕ).getD (dartIndex d) 0)

/-- The region of a dart in the theta foam with one edge of its circle turned round. -/
def twistedRegion (d : (Fin 9 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 0, 1, 5, 6, 0, 2, 9, 0, 5, 1, 9, 2, 1, 6, 5, 0, 1, 20, 0, 1, 23, 24, 0, 20, 6, 0, 23,
    1, 6, 20, 1, 24, 23, 1, 0, 38, 1, 0, 41, 0, 9, 38, 0, 24, 41, 24, 1, 38, 9, 1, 41] :
      List ℕ).getD (dartIndex d) 0

/-- Turning a cyclic order round along a part of a binding breaks compatibility: no foam is the
theta foam with one edge of its circle turned round. -/
theorem theta_twisted_no_foam (F : Foam (Fin 6)) (h : F.numTriangles = 9)
    (hv : ∀ t, F.vertex t = thetaVertex (t.cast h))
    (hn : ∀ s, F.prev s =
      ((thetaTwisted (s.1.cast h, s.2)).1.cast h.symm, (thetaTwisted (s.1.cast h, s.2)).2)) :
    False := by
  obtain ⟨T, vertex, next, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := F
  dsimp only at h hv hn hc
  subst h
  obtain rfl : vertex = thetaVertex := funext hv
  obtain rfl : next = thetaTwisted := funext hn
  have h1 := hc 0 (by decide +kernel)
  rw [IsCompatibleAt, card_linkFace_of_certificate thetaVertex thetaTwisted
      twistedSucc twistedRegion 12 (by decide +kernel) (by decide +kernel) (by decide +kernel),
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  revert h1
  decide +kernel

end GlFoam.FoamTest
