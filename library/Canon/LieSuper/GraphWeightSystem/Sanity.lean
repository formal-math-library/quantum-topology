import Canon.LieSuper.GraphWeightSystem
import Canon.LieSuper.DiagramTensor.Sanity

/-!
# Tests of the weight system on trivalent graphs

The number of a trivalent graph is computed in any homogeneous basis; for a Lie algebra it is the
contraction of the structure tensors at the vertices with the inverse of the form at the edges,
and with an orthonormal basis the sum over the colourings of the edges of the products of the
structure constants, with either sign of the structure tensor. It changes its sign with the
cyclic order at a vertex, it satisfies IHX, it vanishes on a graph with a loop, and it is `1` on
the empty graph. For the rotation algebra with the dot product the theta graph gives `-6`, and
`6` with the other cyclic order at one vertex; with `c` times the dot product it gives `-6 / c`,
and with the Killing form the dimension `3`. For a Lie superalgebra with zero bracket every graph
with a vertex gives `0`, and for a form that is not invariant the map is zero.
-/

namespace LieSuperalgebraB

namespace GraphWeightSystemSanity

open Jacobi Jacobi.Diagram LieSuperalgebraB.Witness LieSuperalgebraB.TensorCoeffSanity
  LieSuperalgebraB.DiagramTensorSanity

section General

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- Value. For a metrized Lie superalgebra the number of a trivalent graph with numbered vertices
is the coefficient of its tensor, a diagram without legs, in every homogeneous basis: it does not
depend on the basis. -/
theorem graphWeightSystem_of (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) {n : ℕ} (D : Diagram (Fin n) (Fin 0)) (a : Fin 0 → ι) :
    g.graphWeightSystem k B (Space.of k n D) = g.tensorCoeff B b D a := by
  unfold graphWeightSystem
  rw [LinearMap.comp_apply, LinearMap.proj_apply, diagramTensor_of_isMetrized k h,
    ← sum_tensorCoeff_mul_prod_repr b g.finiteHomogeneousBasis D a, Fintype.sum_unique,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Default value. If the form does not metrize the Lie superalgebra, the weight system is the
zero map. -/
theorem graphWeightSystem_eq_zero_of_not_isMetrized (k : Type*) [CommRing k] [Algebra k K]
    (hB : ¬ g.IsMetrized B) : g.graphWeightSystem k B = 0 := by
  unfold graphWeightSystem
  rw [diagramTensor_eq_zero_of_not_isMetrized k hB, LinearMap.comp_zero]

/-- Value. The empty graph gets the number `1`: the empty product. -/
theorem graphWeightSystem_of_zero (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (D : Diagram (Fin 0) (Fin 0)) : g.graphWeightSystem k B (Space.of k 0 D) = 1 := by
  rw [graphWeightSystem_of k h g.finiteHomogeneousBasis D Fin.elim0]
  simp [tensorCoeff, superStateSum, edgeWeight, koszul]

/-- Property (AS). The number changes its sign when two half-edges at a vertex are exchanged,
which reverses the cyclic order at the vertex. -/
theorem graphWeightSystem_of_swap_slots (k : Type*) [CommRing k] [Algebra k K]
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) {n : ℕ} (D : Diagram (Fin n) (Fin 0))
    (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    g.graphWeightSystem k B
        (Space.of k n (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))) =
      -g.graphWeightSystem k B (Space.of k n D) := by
  rw [Space.of_swap_slots n D v hij, map_neg]

/-- Property (IHX). For an edge that joins the first half-edges of two vertices `v` and `w`, the
number of the graph is the sum of the numbers of the two graphs in which the last half-edge of
`v` has exchanged its place with the second and with the third half-edge of `w`. -/
theorem graphWeightSystem_of_ihx (k : Type*) [CommRing k] [Algebra k K]
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) {n : ℕ} (D : Diagram (Fin n) (Fin 0))
    {v w : Fin n} (hvw : v ≠ w) (h : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    g.graphWeightSystem k B (Space.of k n D) =
      g.graphWeightSystem k B
          (Space.of k n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))) +
        g.graphWeightSystem k B
          (Space.of k n (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))) := by
  rw [Space.of_ihx n D hvw h, map_add]

/-- Property. A graph with a loop, an edge that joins two half-edges of one vertex, gets the
number `0`, when `2` is invertible: exchanging the two half-edges of the loop does not change
the graph and changes the sign of the number. -/
theorem graphWeightSystem_of_loop (k : Type*) [CommRing k] [Algebra k K] (h2 : (2 : K) ≠ 0)
    (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) {n : ℕ} (D : Diagram (Fin n) (Fin 0))
    (v : Fin n) (hv : D.pair (Sum.inl (v, 1)) = Sum.inl (v, 2)) :
    g.graphWeightSystem k B (Space.of k n D) = 0 := by
  have hv' : D.pair (Sum.inl (v, 2)) = Sum.inl (v, 1) := by rw [← hv, D.pair_pair]
  have e : D.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) = D := by
    refine Diagram.ext fun x => ?_
    rw [Diagram.conj, Diagram.map_pair, Equiv.symm_swap]
    by_cases h1 : x = Sum.inl (v, 1)
    · rw [h1, Equiv.swap_apply_left, hv', Equiv.swap_apply_left, hv]
    · by_cases h2 : x = Sum.inl (v, 2)
      · rw [h2, Equiv.swap_apply_right, hv, Equiv.swap_apply_right, hv']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h3
          exact h2 (by rw [← D.pair_pair x, h3, hv])
        · intro h3
          exact h1 (by rw [← D.pair_pair x, h3, hv'])
  have h := graphWeightSystem_of_swap_slots k g B D v (i := 1) (j := 2) (by decide)
  rw [e] at h
  have h3 : (2 : K) * g.graphWeightSystem k B (Space.of k n D) = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h3).resolve_left h2

/-- Value. For a metrized Lie algebra, a Lie superalgebra with a basis of even vectors, the
number of a graph is the contraction that the source describes: the sum, over the labellings of
the half-edges by the vectors of the basis, of the product over the edges of the coefficients of
the inverse of the matrix of the form, times the product over the vertices of the structure
constants `-B([b i, b j], b k)` at the labels of the three half-edges in their cyclic order. No
sign occurs. -/
theorem graphWeightSystem_of_eq_sum (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0) {n : ℕ}
    (D : Diagram (Fin n) (Fin 0)) :
    g.graphWeightSystem k B (Space.of k n D) =
      ∑ s : Fin n × Fin 3 → ι,
        (∏ x : HalfEdge (Fin n) (Fin 0), if rank x < rank (D.pair x) then
          casimirMatrix B b.basis (Sum.elim s Fin.elim0 x) (Sum.elim s Fin.elim0 (D.pair x))
          else 1) *
        ∏ v : Fin n,
          -B (g.bracket (b.basis (s (v, 0))) (b.basis (s (v, 1)))) (b.basis (s (v, 2))) := by
  rw [graphWeightSystem_of k h b D Fin.elim0]
  unfold tensorCoeff superStateSum edgeWeight
  refine Finset.sum_congr rfl fun s _ => ?_
  have hk : koszul K (edgeRank rank D.pair) rank
      (fun x => b.degree (Sum.elim s Fin.elim0 x)) = 1 := by
    unfold koszul
    refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
    rw [if_neg]
    simp [hp]
  rw [hk, one_mul]

/-- Value. For a metrized Lie algebra with an orthonormal basis the number of a graph is the sum,
over the colourings of the edges by the vectors of the basis, of the products of the structure
constants at the vertices, and the sign of the structure constants does not matter: a trivalent
graph has an even number of vertices. -/
theorem graphWeightSystem_of_eq_stateSum (k : Type*) [CommRing k] [Algebra k K]
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) {n : ℕ}
    (D : Diagram (Fin n) (Fin 0)) :
    g.graphWeightSystem k B (Space.of k n D) =
        D.stateSum (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) Fin.elim0 ∧
      g.graphWeightSystem k B (Space.of k n D) =
        D.stateSum (fun i j k => B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) Fin.elim0 := by
  have h1 := graphWeightSystem_of k h b D Fin.elim0
  rw [tensorCoeff_eq_stateSum g B b hp hB] at h1
  refine ⟨h1, ?_⟩
  rw [h1, ClosedWeightSystemSanity.stateSum_neg, Fintype.card_fin]
  have h2 : Even n := by
    have h3 := ClosedWeightSystemSanity.even_card_add_card D
    rwa [Fintype.card_fin, Fintype.card_fin, add_zero] at h3
  rw [h2.neg_one_pow, one_mul]

/-- Value. For a Lie superalgebra with zero bracket every graph with at least one vertex gets
the number `0`. -/
theorem graphWeightSystem_of_eq_zero_of_bracket_eq_zero (k : Type*) [CommRing k] [Algebra k K]
    (h : g.IsMetrized B) (hbr : g.bracket = 0) {n : ℕ} (hn : 0 < n)
    (D : Diagram (Fin n) (Fin 0)) : g.graphWeightSystem k B (Space.of k n D) = 0 := by
  rw [graphWeightSystem_of k h g.finiteHomogeneousBasis D Fin.elim0]
  unfold tensorCoeff superStateSum
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)), mul_zero]
  rw [hbr]
  simp

end General

section Rotation

/-- The theta graph, two vertices joined by three edges, as a diagram with no legs. At the first
vertex the three edges are met in the order `0, 1, 2` and at the second in the order
`0, 2, 1`, as in a drawing of the graph in the plane. -/
def thetaGraph : Diagram (Fin 2) (Fin 0) :=
  theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))

/-- Value. For the rotation algebra, `ℚ³` with the cross product, and the dot product, the theta
graph gets the number `-6`. -/
theorem graphWeightSystem_rotation_theta :
    rotation.graphWeightSystem ℚ dotForm (Space.of ℚ 2 thetaGraph) = -6 := by
  rw [graphWeightSystem_of ℚ MetrizedSanity.rotation_isMetrized_dotForm rotationBasis thetaGraph
    Fin.elim0]
  exact tensorCoeff_rotation_theta _

/-- Value. With the other cyclic order at one of its two vertices the theta graph gets the number
`6` for the rotation algebra with the dot product: the sum of the squares of the `6` non-zero
structure constants. -/
theorem graphWeightSystem_rotation_theta_swap :
    rotation.graphWeightSystem ℚ dotForm
      (Space.of ℚ 2 (thetaGraph.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))))) = 6 := by
  rw [graphWeightSystem_of_swap_slots ℚ rotation dotForm thetaGraph 0 (i := 1) (j := 2)
    (by decide), graphWeightSystem_rotation_theta]
  norm_num

/-- Value. The form is inverted on the edges: for the rotation algebra with `c` times the dot
product, `c ≠ 0`, the theta graph gets the number `-6 / c`, a factor `c` for each of the two
vertices and a factor `c⁻¹` for each of the three edges. -/
theorem graphWeightSystem_rotation_smul_theta (c : ℚ) (hc : c ≠ 0) :
    rotation.graphWeightSystem ℚ (c • dotForm) (Space.of ℚ 2 thetaGraph) = -6 / c := by
  rw [graphWeightSystem_of ℚ
      (ClosedWeightSystemSanity.isMetrized_smul MetrizedSanity.rotation_isMetrized_dotForm hc)
      rotationBasis thetaGraph Fin.elim0,
    tensorCoeff_smul _ _ _ hc]
  have h1 : (Finset.univ.filter fun x : HalfEdge (Fin 2) (Fin 0) =>
      rank x < rank (thetaGraph.pair x)).card = 3 := by decide
  rw [h1]
  have h2 : rotation.tensorCoeff dotForm rotationBasis thetaGraph Fin.elim0 = -6 :=
    tensorCoeff_rotation_theta _
  rw [h2]
  field_simp

/-- Value. For the rotation algebra with its Killing form `Tr(ad x ∘ ad y)`, which is `-2` times
the dot product, the theta graph gets the number `3`, the dimension of the algebra. -/
theorem graphWeightSystem_rotation_killing_theta :
    (∀ x y : Fin 3 → ℚ, ((-2 : ℚ) • dotForm) x y =
      LinearMap.trace ℚ (Fin 3 → ℚ) (rotation.bracket x ∘ₗ rotation.bracket y)) ∧
    rotation.graphWeightSystem ℚ ((-2 : ℚ) • dotForm) (Space.of ℚ 2 thetaGraph) = 3 := by
  refine ⟨fun x y => (trace_bracket_rotation x y).symm, ?_⟩
  rw [graphWeightSystem_rotation_smul_theta (-2) (by norm_num)]
  norm_num

/-- Value. For the rotation algebra with the dot product the empty graph gets the number `1`. -/
theorem graphWeightSystem_rotation_empty (D : Diagram (Fin 0) (Fin 0)) :
    rotation.graphWeightSystem ℚ dotForm (Space.of ℚ 0 D) = 1 :=
  graphWeightSystem_of_zero ℚ MetrizedSanity.rotation_isMetrized_dotForm D

/-- Default value. The form with weights `1, 1, 2` on `ℚ³` is not invariant for the cross
product, and with it the weight system of the rotation algebra is zero, on the empty graph
too. -/
theorem graphWeightSystem_rotation_diagForm :
    rotation.graphWeightSystem ℚ (diagForm ![1, 1, 2]) = 0 :=
  graphWeightSystem_eq_zero_of_not_isMetrized ℚ not_isMetrized_rotation_diagForm

/-- Value. For the odd plane with its symplectic form, a Lie superalgebra with zero bracket, the
theta graph gets the number `0`. -/
theorem graphWeightSystem_oddPlane_theta :
    oddPlane.graphWeightSystem ℚ (pairForm 0 1 (-1) 0) (Space.of ℚ 2 thetaGraph) = 0 :=
  graphWeightSystem_of_eq_zero_of_bracket_eq_zero ℚ oddPlane_isMetrized rfl (by norm_num)
    thetaGraph

end Rotation

end GraphWeightSystemSanity

end LieSuperalgebraB
