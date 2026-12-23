/-
The two forms of the weight of a colouring in the Turaev–Viro state sums.
-/
import Canon.TuraevViro.StateSum
import Canon.Lemmas.TuraevViro.Coefficient
import Canon.Lemmas.TuraevViro.Colouring

/-!
# The weight of an admissible colouring

For an admissible colouring of a triangulation by glued tetrahedra, the weight of Kauffman and Lins
(tetrahedral coefficients divided by trihedral coefficients) equals the weight built from the face
symbols and the quantum `6j`-symbols.  The tetrahedral coefficient of a tetrahedron is its
`6j`-symbol times a product of quantum factorials attached to its four sides, divided by the
quantum factorials of the colours of its six edges; the inverse of the trihedral coefficient of a
face is its face symbol times the quantum factorials of its three colours, divided by the square of
the product attached to the face.  As every face is a side of tetrahedra twice, and every edge of a
tetrahedron lies on two of its sides, all these factors cancel in the product over the
triangulation.
-/

namespace TuraevViro

open QuantumGroup

/-- Exchanging the last two of three elements does not change the multiset. -/
theorem multiset_triple_swap {α : Type*} (x y z : α) : ({x, y, z} : Multiset α) = {x, z, y} := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.insert_eq_cons, ← Multiset.cons_zero, ← Multiset.cons_zero, Multiset.cons_swap y z]

/-- The product of a function over the six edges of a tetrahedron, written out. -/
theorem prod_tetEdge {M : Type*} [CommMonoid M] (g : TetEdge → M) :
    ∏ s : TetEdge, g s =
      g (TetEdge.mk' 0 1 (by decide)) * g (TetEdge.mk' 0 2 (by decide)) *
        g (TetEdge.mk' 1 2 (by decide)) * g (TetEdge.mk' 2 3 (by decide)) *
        g (TetEdge.mk' 1 3 (by decide)) * g (TetEdge.mk' 0 3 (by decide)) := by
  rw [univ_tetEdge]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [mul_assoc]

namespace GluedTetrahedra

variable {X : Type*} [TopologicalSpace X] (T : GluedTetrahedra X) {K : Type*} [Field K]

/-- The tetrahedral coefficient of a tetrahedron under an admissible colouring. -/
theorem tet_colour_eq (A : Kˣ) {r : ℕ} {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (t : T.Tet) :
    tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
        (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
        (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) =
      (∏ a : Fin 4, triX A (T.sideMultiset c (t, a))) /
          (∏ s : TetEdge, qFactorial (A ^ 2) (c (T.edge t s))) * T.tetWeight A c t := by
  have h3 := hc (t, 3)
  have h2 := hc (t, 2)
  have h1 := hc (t, 1)
  have h0 := hc (t, 0)
  rw [sideColours_three] at h3
  rw [sideColours_two] at h2
  rw [sideColours_one] at h1
  rw [sideColours_zero] at h0
  have m3 := T.sideColours_multiset c (t, 3)
  have m2 := T.sideColours_multiset c (t, 2)
  have m1 := T.sideColours_multiset c (t, 1)
  have m0 := T.sideColours_multiset c (t, 0)
  rw [sideColours_three] at m3
  rw [sideColours_two] at m2
  rw [sideColours_one] at m1
  rw [sideColours_zero] at m0
  dsimp only at m0 m1 m2 m3
  simp only [Admissible] at h0 h1 h2 h3
  rw [tet_eq A ⟨h3.2.2.2.2.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1⟩
    ⟨by have := h2.2.2.2.2.2.2.1; rw [Nat.even_iff] at this ⊢; omega, by omega, by omega, by omega⟩
    ⟨by have := h1.2.2.2.2.2.2.1; rw [Nat.even_iff] at this ⊢; omega, by omega, by omega, by omega⟩
    ⟨by have := h0.2.2.2.2.2.2.1; rw [Nat.even_iff] at this ⊢; omega, by omega, by omega, by omega⟩]
  rw [Fin.prod_univ_four, prod_tetEdge, tetWeight]
  simp only [sideMultiset]
  rw [← m0, ← m1, ← m2, ← m3]
  rw [← T.colour_eq c t, ← T.colour_eq c t, ← T.colour_eq c t, ← T.colour_eq c t,
    ← T.colour_eq c t, ← T.colour_eq c t]
  rw [multiset_triple_swap (T.colour c t 0 1 (by decide)) (T.colour c t 1 3 (by decide)),
    multiset_triple_swap (T.colour c t 0 2 (by decide)) (T.colour c t 2 3 (by decide)),
    multiset_triple_swap (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))]
  ring


/-- The inverse of the trihedral coefficient of a face under an admissible colouring. -/
theorem inv_theta_face {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (f : T.Face) :
    (theta A (T.sideColours c (T.side (f, false))).1 (T.sideColours c (T.side (f, false))).2.1
        (T.sideColours c (T.side (f, false))).2.2)⁻¹ =
      T.faceWeight A c f * triD A (T.sideMultiset c (T.side (f, false))) /
        triX A (T.sideMultiset c (T.side (f, false))) ^ 2 := by
  rw [inv_theta_eq hA (hc _), faceWeight, sideMultiset, ← T.sideColours_multiset]

/-- The product `triX` of the colours of a side does not vanish under an admissible colouring. -/
theorem triX_sideMultiset_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (x : T.Tet × Fin 4) : triX A (T.sideMultiset c x) ≠ 0 := by
  rw [sideMultiset, ← T.sideColours_multiset]
  exact triX_ne_zero hA (hc x)

/-- The product `triD` of the colours of a side does not vanish under an admissible colouring. -/
theorem triD_sideMultiset_ne_zero {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2)
    (x : T.Tet × Fin 4) : triD A (T.sideMultiset c x) ≠ 0 := by
  rw [sideMultiset, ← T.sideColours_multiset]
  exact triD_ne_zero hA (hc x)

/-- The product over all sides of all tetrahedra of a quantity that agrees on the two sides of
every face is the square of its product over the faces. -/
theorem prod_side_eq_sq {M : Type*} [CommMonoid M] (X : T.Tet × Fin 4 → M)
    (hX : ∀ f : T.Face, X (T.side (f, true)) = X (T.side (f, false))) :
    ∏ t : T.Tet, ∏ a : Fin 4, X (t, a) = (∏ f : T.Face, X (T.side (f, false))) ^ 2 := by
  rw [← Fintype.prod_prod_type' (f := fun t a => X (t, a)), ← Equiv.prod_comp T.side,
    Fintype.prod_prod_type, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [Fintype.prod_bool, hX, sq]

/-- The product over the tetrahedra of the quantum factorials of the colours of their six edges is
the product over the faces of the products `triD` of the colours of their three edges. -/
theorem prod_qFactorial_tetEdge (A : Kˣ) (c : T.Edge → ℕ) :
    ∏ t : T.Tet, ∏ s : TetEdge, qFactorial (A ^ 2) (c (T.edge t s)) =
      ∏ f : T.Face, triD A (T.sideMultiset c (T.side (f, false))) := by
  rw [T.prod_tetEdge_eq_prod_face fun e => qFactorial (A ^ 2) (c e)]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [triD, sideMultiset, Multiset.map_map]
  rfl

/-- The weight of an admissible colouring in the state sum of Kauffman and Lins is the product of
the weights of the edges, of the face symbols of the faces and of the `6j`-symbols of the
tetrahedra. -/
theorem kauffmanLinsWeight_eq {A : Kˣ} {r : ℕ} (hA : QIntNeZero (A ^ 2) r) {c : T.Edge → ℕ}
    (hc : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2) :
    T.kauffmanLinsWeight A c =
      (∏ e : T.Edge, (-1) ^ c e * qInt (A ^ 2) (c e + 1)) * (∏ f : T.Face, T.faceWeight A c f) *
        ∏ t : T.Tet, T.tetWeight A c t := by
  have hP : (∏ f : T.Face, triX A (T.sideMultiset c (T.side (f, false)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun f _ => T.triX_sideMultiset_ne_zero hA hc _
  have hD : (∏ f : T.Face, triD A (T.sideMultiset c (T.side (f, false)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun f _ => T.triD_sideMultiset_ne_zero hA hc _
  have hT : ∏ t : T.Tet, tet A (T.colour c t 0 1 (by decide)) (T.colour c t 0 2 (by decide))
      (T.colour c t 1 2 (by decide)) (T.colour c t 2 3 (by decide))
      (T.colour c t 1 3 (by decide)) (T.colour c t 0 3 (by decide)) =
      (∏ f : T.Face, triX A (T.sideMultiset c (T.side (f, false)))) ^ 2 /
        (∏ f : T.Face, triD A (T.sideMultiset c (T.side (f, false)))) *
          ∏ t : T.Tet, T.tetWeight A c t := by
    rw [Finset.prod_congr rfl fun t _ => T.tet_colour_eq A hc t, Finset.prod_mul_distrib,
      Finset.prod_div_distrib,
      T.prod_side_eq_sq (fun x => triX A (T.sideMultiset c x))
        (fun f => by rw [T.sideMultiset_glue]),
      T.prod_qFactorial_tetEdge]
  have hF : (∏ f : T.Face, theta A (T.sideColours c (T.side (f, false))).1
      (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2)⁻¹ =
      (∏ f : T.Face, T.faceWeight A c f) *
        (∏ f : T.Face, triD A (T.sideMultiset c (T.side (f, false)))) /
          (∏ f : T.Face, triX A (T.sideMultiset c (T.side (f, false)))) ^ 2 := by
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl fun f _ => T.inv_theta_face hA hc f,
      Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  rw [kauffmanLinsWeight, div_eq_mul_inv, hT, hF]
  field_simp

/-- The weight of the colouring with all colours zero is `1`. -/
theorem kauffmanLinsWeight_zero (A : Kˣ) : T.kauffmanLinsWeight A (fun _ => 0) = 1 := by
  simp [kauffmanLinsWeight, colour, sideColours, theta, tet, Fin.prod_univ_succ]

end GluedTetrahedra

/-- The weight of a colouring of the rotated tetrahedron: two edges, one tetrahedron and two
faces. -/
theorem rotatedTetrahedron.kauffmanLinsWeight_colouring {K : Type*} [Field K] (A : Kˣ) (a b : ℕ) :
    rotatedTetrahedron.kauffmanLinsWeight A (rotatedTetrahedron.colouring a b) =
      ((-1) ^ a * qInt (A ^ 2) (a + 1)) * ((-1) ^ b * qInt (A ^ 2) (b + 1)) *
        tet A a b a a b a / (theta A a b a * theta A a a b) := by
  simp only [GluedTetrahedra.kauffmanLinsWeight, rotatedTetrahedron.prod_edge,
    rotatedTetrahedron.colouring_symm_false, rotatedTetrahedron.colouring_symm_true,
    rotatedTetrahedron.prod_tet, rotatedTetrahedron.prod_face,
    rotatedTetrahedron.colour_zero_one, rotatedTetrahedron.colour_zero_two,
    rotatedTetrahedron.colour_one_two, rotatedTetrahedron.colour_two_three,
    rotatedTetrahedron.colour_one_three, rotatedTetrahedron.colour_zero_three,
    rotatedTetrahedron.sideColours_face_zero, rotatedTetrahedron.sideColours_face_one]

/-- The weight of a colouring of the doubled tetrahedron: six edges, two tetrahedra and four
faces. -/
theorem doubledTetrahedron.kauffmanLinsWeight_colouring {K : Type*} [Field K] (I : Fin 4 → Prop)
    (A : Kˣ) (g : TetEdge → ℕ) :
    (doubledTetrahedron I).kauffmanLinsWeight A (doubledTetrahedron.colouring I g) =
      (∏ s : TetEdge, (-1) ^ g s * qInt (A ^ 2) (g s + 1)) *
        (tet A (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 2 (by decide)))
          (g (TetEdge.mk' 1 2 (by decide))) (g (TetEdge.mk' 2 3 (by decide)))
          (g (TetEdge.mk' 1 3 (by decide))) (g (TetEdge.mk' 0 3 (by decide))) *
         tet A (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 2 (by decide)))
          (g (TetEdge.mk' 1 2 (by decide))) (g (TetEdge.mk' 2 3 (by decide)))
          (g (TetEdge.mk' 1 3 (by decide))) (g (TetEdge.mk' 0 3 (by decide)))) /
        (theta A (g (TetEdge.mk' 1 2 (by decide))) (g (TetEdge.mk' 1 3 (by decide)))
            (g (TetEdge.mk' 2 3 (by decide))) *
          theta A (g (TetEdge.mk' 0 2 (by decide))) (g (TetEdge.mk' 0 3 (by decide)))
            (g (TetEdge.mk' 2 3 (by decide))) *
          theta A (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 3 (by decide)))
            (g (TetEdge.mk' 1 3 (by decide))) *
          theta A (g (TetEdge.mk' 0 1 (by decide))) (g (TetEdge.mk' 0 2 (by decide)))
            (g (TetEdge.mk' 1 2 (by decide)))) := by
  have k0 : (doubledTetrahedron I).sideColours (doubledTetrahedron.colouring I g)
      ((doubledTetrahedron I).side ((0 : Fin 4), false)) =
      (g (TetEdge.mk' 1 2 (by decide)), g (TetEdge.mk' 1 3 (by decide)),
        g (TetEdge.mk' 2 3 (by decide))) := rfl
  have k1 : (doubledTetrahedron I).sideColours (doubledTetrahedron.colouring I g)
      ((doubledTetrahedron I).side ((1 : Fin 4), false)) =
      (g (TetEdge.mk' 0 2 (by decide)), g (TetEdge.mk' 0 3 (by decide)),
        g (TetEdge.mk' 2 3 (by decide))) := rfl
  have k2 : (doubledTetrahedron I).sideColours (doubledTetrahedron.colouring I g)
      ((doubledTetrahedron I).side ((2 : Fin 4), false)) =
      (g (TetEdge.mk' 0 1 (by decide)), g (TetEdge.mk' 0 3 (by decide)),
        g (TetEdge.mk' 1 3 (by decide))) := rfl
  have k3 : (doubledTetrahedron I).sideColours (doubledTetrahedron.colouring I g)
      ((doubledTetrahedron I).side ((3 : Fin 4), false)) =
      (g (TetEdge.mk' 0 1 (by decide)), g (TetEdge.mk' 0 2 (by decide)),
        g (TetEdge.mk' 1 2 (by decide))) := rfl
  simp only [GluedTetrahedra.kauffmanLinsWeight, doubledTetrahedron.prod_edge,
    doubledTetrahedron.colouring_edge, doubledTetrahedron.prod_tet, doubledTetrahedron.prod_face,
    doubledTetrahedron.colour_colouring, k0, k1, k2, k3]

end TuraevViro
