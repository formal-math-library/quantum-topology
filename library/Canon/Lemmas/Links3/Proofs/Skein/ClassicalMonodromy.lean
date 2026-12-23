import Canon.Other.Proofs.Skein.QuantumTrace.ClassicalTrace
import Canon.QuantumTrace.SLn.Monodromy

/-!
# The monodromy of a curve in shear coordinates

For `n = 2` the small vertices of the `n`-triangulation are the midpoints of the edges, and the
official Fock–Goncharov monodromy along a route is the product of shear and turn matrices of the
word of a curve, evaluated at the square roots of the shear coordinates. Only a U-turn without full
turns has the opposite sign in the two parts of the library: it turns clockwise in one and counterclockwise in
the other.

## Main results

* `Published3.Links.evalEdges`, `Published3.Links.edgeVertex`, `Published3.Links.passage`
* `Published3.Links.map_monodromyMatrix`
-/

open Surface

noncomputable section

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
  {A : Type*} [CommRing A]

/-- The midpoint of the side `a` of a triangle, as a small vertex. -/
def sideVertex (a : Fin 3) : SmallVertex 2 :=
  ⟨fun k => if k = a + 2 then 0 else 1, by revert a; decide⟩

/-- The barycentric coordinates of the midpoint of the side `a`. -/
theorem sideVertex_point (a k : Fin 3) :
    ((sideVertex a).point : Fin 3 → ℝ) k = if k = a + 2 then 0 else 1 / 2 := by
  simp only [SmallVertex.point, sideVertex]
  split <;> simp

/-- The midpoint of an edge of an ideal triangulation, as a small vertex. -/
def edgeVertex (e : E) : lam.smallVertices 2 :=
  lam.smallVertex (lam.side_surjective e).choose
    (sideVertex (lam.side_surjective e).choose_spec.choose)

/-- The midpoints of glued sides are one point. -/
theorem edgeVertex_side (f : F) (a : Fin 3) :
    edgeVertex lam (lam.side f a) = lam.smallVertex f (sideVertex a) := by
  have hs : lam.side (lam.side_surjective (lam.side f a)).choose
      (lam.side_surjective (lam.side f a)).choose_spec.choose = lam.side f a :=
    (lam.side_surjective (lam.side f a)).choose_spec.choose_spec
  rw [edgeVertex]
  generalize (lam.side_surjective (lam.side f a)).choose_spec.choose = b at hs ⊢
  generalize (lam.side_surjective (lam.side f a)).choose = g at hs ⊢
  by_cases h : (g, b) = (f, a)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · refine Subtype.ext (congrArg lam.toHomeomorph (Quot.sound ⟨b, a, h, hs, ?_⟩))
    simp [sideVertex_point]

/-- The value of a family of units at the midpoint of a side. -/
theorem coordinateAt_side (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) {c : Fin 3 → ℕ}
    (hc : ∀ k, c k = if k = a + 2 then 0 else 1) :
    lam.coordinateAt x f c = x (edgeVertex lam (lam.side f a)) := by
  obtain rfl : c = fun k => ((sideVertex a).1 k : ℕ) :=
    funext fun k => (hc k).trans (by simp [sideVertex, apply_ite Fin.val])
  rw [edgeVertex_side]
  exact dif_pos ⟨fun k => ((sideVertex a).1 k).isLt, (sideVertex a).2⟩

/-- For `n = 2` the matrix of crossing an edge is `diag(z, z⁻¹)`. -/
theorem crossingMatrix_two (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) :
    lam.crossingMatrix x f a = Matrix.diagonal ![(x (edgeVertex lam (lam.side f a)) : A),
      ((x (edgeVertex lam (lam.side f a)))⁻¹ : Aˣ)] := by
  rw [IdealTriangulation.crossingMatrix]
  simp only [Nat.add_one_sub_one, List.range_one, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zero_add]
  rw [coordinateAt_side lam x f a (by revert a; decide), IdealTriangulation.edgeSnake]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two]

/-- For `n = 2` the matrix of a turn is unitriangular. -/
theorem turnMatrix_two (x : lam.smallVertices 2 → Aˣ) (f : F) (a : Fin 3) (left : Bool) :
    lam.turnMatrix x f a left = Canon.turnMatrix A left := by
  rw [IdealTriangulation.turnMatrix]
  simp only [Nat.add_one_sub_one, List.range_one, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zero_add]
  cases left <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [IdealTriangulation.leftSnake, IdealTriangulation.rightSnake, Canon.turnMatrix]

/-- The passage through a face given by a step of a route: the same face, side of entry and turn,
and the sign of the turning integer, which for a U-turn is the opposite sign. -/
def passage (s : F × Fin 3 × Option Bool × ℤ) : Canon.TriangleGluing.Step F where
  entry := (s.1, s.2.1)
  turn := s.2.2.1.elim .back fun left => bif left then .left else .right
  sign := (-1) ^ (s.2.2.2 + if s.2.2.1 = none then 1 else 0)

/-- Every passage is given by a step. -/
theorem passage_surjective : Function.Surjective (passage (F := F)) := by
  rintro ⟨⟨f, a⟩, turn, sign⟩
  obtain rfl | rfl := Int.units_eq_one_or sign
  · cases turn
    exacts [⟨(f, a, some true, 0), rfl⟩, ⟨(f, a, some false, 0), rfl⟩, ⟨(f, a, none, 1), rfl⟩]
  · cases turn
    exacts [⟨(f, a, some true, 1), rfl⟩, ⟨(f, a, some false, 1), rfl⟩, ⟨(f, a, none, 0), rfl⟩]

/-- The sign of an integer in a ring. -/
theorem cast_neg_one_zpow (t : ℤ) :
    ((((-1 : ℤˣ) ^ t : ℤˣ) : ℤ) : A) = (((-1 : Aˣ) ^ t : Aˣ) : A) := by
  have h : Units.map (Int.castRingHom A : ℤ →* A) (-1) = -1 := Units.ext (by simp)
  rw [← h, ← map_zpow]
  rfl

variable {R : Type*} [CommRing R] [Algebra R A] [Fintype E]

/-- The evaluation of the classical Chekhov–Fock algebra at units on the edges. -/
def evalEdges (G : Canon.TriangleGluing E F) (z : E → Aˣ) :
    G.ChekhovFockAlgebra (1 : Rˣ) →ₐ[R] A :=
  Canon.BasedQuantumTorus.lift (fun a => ((∏ e, z e ^ a e : Aˣ) : A)) (by simp) fun a b => by
    simp [zpow_add, Finset.prod_mul_distrib]

/-- The evaluation of a power of one generator. -/
theorem evalEdges_single [DecidableEq E] (G : Canon.TriangleGluing E F) (z : E → Aˣ) (e : E)
    (n : ℤ) : evalEdges (R := R) G z (Canon.BasedQuantumTorus.monomial _ _ (Pi.single e n)) =
      ((z e ^ n : Aˣ) : A) := by
  rw [evalEdges, Canon.BasedQuantumTorus.lift_monomial,
    Finset.prod_eq_single e (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]

/-- For `n = 2` the official monodromy along a route is the monodromy matrix of the word of the
same passages, evaluated at the units on the midpoints of the edges. -/
theorem map_monodromyMatrix [DecidableEq E] (G : Canon.TriangleGluing E F)
    (hG : G.side = lam.side) (w : G.CrossingWord) {l : List (F × Fin 3 × Option Bool × ℤ)}
    (hl : l.map passage = w.steps) (x : lam.smallVertices 2 → Aˣ) :
    (G.monodromyMatrix R w).map (evalEdges G fun e => x (edgeVertex lam e)) =
      lam.monodromy 2 x l := by
  rw [← AlgHom.mapMatrix_apply, Canon.TriangleGluing.monodromyMatrix, map_list_prod,
    IdealTriangulation.monodromy, ← hl, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  obtain ⟨f, a, turn, t⟩ := s
  simp only [Function.comp_apply, map_mul]
  congr 1
  · rw [crossingMatrix_two, AlgHom.mapMatrix_apply, Canon.TriangleGluing.shearMatrix,
      Matrix.diagonal_map (map_zero _)]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    fin_cases i <;> simp [passage, evalEdges_single, hG]
  · obtain _ | _ | _ := turn <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [passage, Canon.TriangleGluing.passageMatrix, IdealTriangulation.passageMatrix,
        IdealTriangulation.uTurnMatrix, turnMatrix_two, Canon.turnMatrix, zpow_add_one,
        cast_neg_one_zpow]

end Published3.Links
