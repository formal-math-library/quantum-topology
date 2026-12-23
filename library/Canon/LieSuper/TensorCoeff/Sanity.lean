/-
Tests for the tensor of a numbered Jacobi diagram of a metrized Lie superalgebra.
-/
import Canon.LieSuper.TensorCoeff
import Canon.LieSuper.Metrized.Sanity
import Canon.LieSuper.HomogeneousBasis.Sanity
import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.LieSuper.BasisChange
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.Jacobi.WheelDiagram

/-!
# Tests for the tensor of a numbered diagram of a metrized Lie superalgebra

* Small values of the row of half-edges, of the order edge by edge, of the Koszul sign, of the
  weight of a labelling and of the state sum, over the integers.
* The tensor of a strut is the Casimir tensor.
* For a Lie algebra with an orthonormal basis the signed state sum is the plain state sum of the
  structure constants over the colourings of the edges.
* Values for the rotation algebra `ℚ³` with the dot product: the tripod gives minus the
  alternating tensor, the theta graph gives `-6`.
* Values for the odd plane with a symplectic form: the strut gives the antisymmetric Casimir
  tensor, two crossing chords with odd labels carry the sign `-1`, two parallel ones do not.
* The tensor of the tripod in general, and its values for `gl(1|1)` with the supertrace form: it
  does not change when two odd factors are exchanged.
* The tensor of two chords in general: the product of the Casimir coefficients of the chords,
  with the sign `-1` for two crossing chords when the two vectors that are exchanged are odd.
* For a metrized Lie superalgebra the tensor does not depend on the numbering of the trivalent
  vertices, changes sign when two half-edges at a vertex are exchanged, and satisfies the IHX
  relation along an edge joining two trivalent vertices.
* The tensor does not depend on the basis: the coefficients in two bases of homogeneous vectors
  are related by the change of basis at every leg, and they are the coefficients of the same
  element of the tensor power of the Lie superalgebra.
* For `gl(1|1)` the tensor of the wheel with two spokes, whose two trivalent vertices are joined
  by two edges, has the coefficient `-2` at `E₁₁ ⊗ E₁₁`, and `2` when the two rim half-edges at
  one vertex are exchanged: the rim edges carry odd matrix units.
-/

namespace LieSuperalgebraB.TensorCoeffSanity

open Jacobi Jacobi.Diagram LieSuperalgebraB.Witness LieSuperalgebraB.HomogeneousBasisSanity

section Small

/-- The diagram without trivalent vertices whose two legs are joined by an edge. -/
def strutGraph : Diagram (Fin 0) (Fin 2) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The diagram without trivalent vertices whose four legs are joined in pairs by the involution
`σ`. -/
def chordGraph (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    Diagram (Fin 0) (Fin 4) where
  pair := Equiv.sumCongr (Equiv.refl _) σ
  pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · simpa using h' l

/-- A diagram without trivalent vertices on two legs is the strut. -/
theorem eq_strutGraph (D : Diagram (Fin 0) (Fin 2)) : D = strutGraph := by
  have h : ∀ l : Fin 2, D.pair (Sum.inr l) = Sum.inr (Equiv.swap 0 1 l) := by
    intro l
    have hne := D.pair_ne (Sum.inr l)
    rcases hx : D.pair (Sum.inr l) with ⟨v, _⟩ | l'
    · exact v.elim0
    · rw [hx] at hne
      have hl : l' ≠ l := fun e => hne (by rw [e])
      congr 1
      revert hl
      fin_cases l <;> fin_cases l' <;> simp
  refine Diagram.ext ?_
  rintro (⟨v, _⟩ | l)
  · exact v.elim0
  · rw [h l]
    rfl

/-- Value. In the row of the half-edges of a diagram with one trivalent vertex and three legs,
the half-edges of the vertex take the places `0, 1, 2` and the legs the places `3, 4, 5`. -/
theorem rank_one_three :
    rank (Sum.inl (0, 0) : HalfEdge (Fin 1) (Fin 3)) = 0 ∧
      rank (Sum.inl (0, 2) : HalfEdge (Fin 1) (Fin 3)) = 2 ∧
      rank (Sum.inr 0 : HalfEdge (Fin 1) (Fin 3)) = 3 ∧
      rank (Sum.inr 2 : HalfEdge (Fin 1) (Fin 3)) = 5 := by
  decide

/-- Property. The places of the half-edges in the row are distinct. -/
theorem rank_injective (n m : ℕ) : Function.Injective (rank (n := n) (m := m)) := by
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | k) h <;> simp only [rank] at h
  · have hv : v = w := Fin.ext (by omega)
    have hi : i = j := Fin.ext (by omega)
    rw [hv, hi]
  · omega
  · omega
  · have hl : l = k := Fin.ext (by omega)
    rw [hl]

/-- Value. Reversing the order of three points of odd degree gives the Koszul sign `-1`, one
factor for each of the three pairs; moving the first of three odd points to the end gives `1`. -/
theorem koszul_three :
    koszul ℤ (fun x : Fin 3 => (x : ℕ)) (fun x : Fin 3 => 2 - (x : ℕ)) (fun _ => 1) = -1 ∧
      koszul ℤ (fun x : Fin 3 => (x : ℕ)) (fun x : Fin 3 => ((x + 2 : Fin 3) : ℕ)) (fun _ => 1) =
        1 := by
  decide

/-- Value. Two edges with odd labels that cross in the row have the weight `-1` times the product
of their coefficients; two edges side by side, or one inside the other, carry no sign, and
neither do two crossing edges one of which has even labels. -/
theorem edgeWeight_four :
    edgeWeight (fun _ : Fin 2 => (1 : ZMod 2)) (fun i j : Fin 2 => (i : ℤ) - j)
        (fun x : Fin 4 => (x : ℕ)) (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))
        ![0, 0, 1, 1] = -1 ∧
      edgeWeight (fun _ : Fin 2 => (1 : ZMod 2)) (fun i j : Fin 2 => (i : ℤ) - j)
        (fun x : Fin 4 => (x : ℕ)) (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
        ![0, 1, 0, 1] = 1 ∧
      edgeWeight (fun _ : Fin 2 => (1 : ZMod 2)) (fun i j : Fin 2 => (i : ℤ) - j)
        (fun x : Fin 4 => (x : ℕ)) (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))
        ![0, 0, 1, 1] = 1 ∧
      edgeWeight (fun i : Fin 2 => (i : ZMod 2)) (fun i j : Fin 2 => if i = j then (2 : ℤ) else 0)
        (fun x : Fin 4 => (x : ℕ)) (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))
        ![0, 1, 0, 1] = 4 := by
  decide

/-- Value. The state sum of a strut with odd labels is the coefficient of the edge. -/
theorem superStateSum_strut :
    superStateSum (fun _ : Fin 2 => (1 : ZMod 2)) (fun i j => (i : ℤ) - j) (fun _ _ _ => 0)
      strutGraph ![0, 1] = -1 := by
  decide

end Small

section Strut

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property. The tensor of a strut is the Casimir tensor of the form. -/
theorem tensorCoeff_strutGraph (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (a : Fin 2 → ι) :
    g.tensorCoeff B b strutGraph a = casimirMatrix B b.basis (a 0) (a 1) := by
  unfold tensorCoeff superStateSum
  rw [Fintype.sum_unique, Finset.prod_of_isEmpty, mul_one]
  simp [edgeWeight, koszul, edgeRank, strutGraph, rank, Fintype.prod_sum_type, Fin.prod_univ_two]

end Strut

section Even

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- With all degrees even and the identity matrix on the edges, the weight of a labelling of the
half-edges is `1` if the two ends of every edge have the same label, and `0` otherwise. -/
theorem edgeWeight_zero_one {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (l : HalfEdge (Fin n) (Fin m) → ι) :
    edgeWeight (fun _ => (0 : ZMod 2)) (fun i j => if i = j then (1 : R) else 0) rank D.pair l =
      if D.IsColoring l then 1 else 0 := by
  have hcs : koszul R (edgeRank rank D.pair) rank
      (fun x => (fun _ : ι => (0 : ZMod 2)) (l x)) = 1 := by
    unfold koszul
    refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
    rw [if_neg]
    simp
  unfold edgeWeight
  rw [hcs, one_mul]
  beta_reduce
  split_ifs with hc
  · refine Finset.prod_eq_one fun x _ => ?_
    rw [if_pos (hc x).symm, ite_self]
  · obtain ⟨x, hx⟩ := not_forall.mp hc
    rcases lt_or_gt_of_ne (fun e => D.pair_ne x (rank_injective n m e)) with hlt | hlt
    · refine Finset.prod_eq_zero (Finset.mem_univ (D.pair x)) ?_
      rw [D.pair_pair, if_pos hlt, if_neg hx]
    · refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [if_pos hlt, if_neg (Ne.symm hx)]

/-- Property. With all degrees even and the identity matrix on the edges, the signed state sum
is the plain state sum over the colourings of the edges. -/
theorem superStateSum_zero_one (F : ι → ι → ι → R) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (a : Fin m → ι) :
    superStateSum (fun _ => (0 : ZMod 2)) (fun i j => if i = j then (1 : R) else 0) F D a =
      D.stateSum F a := by
  unfold superStateSum stateSum
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [edgeWeight_zero_one]
    have e : (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm (s, a) =
        Sum.elim s a := rfl
    rw [e]
    by_cases hc : D.IsColoring (Sum.elim s a)
    · rw [if_pos hc, if_pos ⟨hc, fun _ => rfl⟩, one_mul]
      rfl
    · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul]
  · intro c _ hca
    rw [if_neg]
    rintro ⟨_, h⟩
    exact hca (funext h)
  · intro h
    exact absurd (Finset.mem_univ a) h

variable {L : Type*} [AddCommGroup L] [Module R L]

/-- Property. For a Lie algebra (all basis vectors even) with an orthonormal basis, the
coefficients of the tensor of a diagram are the plain state sums of the structure constants
`-B([b i, b j], b k)` over the colourings of the edges: the tensor of a Lie algebra. -/
theorem tensorCoeff_eq_stateSum (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (hp : ∀ i, b.degree i = 0)
    (hB : ∀ i j, B (b.basis i) (b.basis j) = if i = j then 1 else 0) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    g.tensorCoeff B b D a =
      D.stateSum (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) a := by
  have h1 : b.degree = fun _ => 0 := funext hp
  have h2 : casimirMatrix B b.basis = fun i j => if i = j then (1 : R) else 0 := by
    have h3 : LinearMap.BilinForm.toMatrix b.basis B = 1 := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hB, Matrix.one_apply]
    unfold casimirMatrix
    rw [h3, inv_one]
    ext i j
    rw [Matrix.one_apply]
  unfold tensorCoeff
  rw [h1, h2]
  exact superStateSum_zero_one _ D a

end Even

section Rotation

/-- The standard basis of `ℚ³` is orthonormal for the dot product. -/
theorem dotForm_basisFun (i j : Fin 3) :
    dotForm (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) = if i = j then 1 else 0 := by
  rw [dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply, single_dotProduct, one_mul,
    Pi.single_apply]

/-- The structure constants of the rotation algebra in the standard basis: minus the alternating
tensor. -/
theorem structure_rotation (i j k : Fin 3) :
    -dotForm (rotation.bracket (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j))
        (Pi.basisFun ℚ (Fin 3) k) = Int.castRingHom ℚ (-epsilonInt i j k) := by
  rw [rotation_bracket, dotForm_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    dotProduct_single, mul_one, cross_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [epsilonInt]

/-- The coefficients of the tensor of a diagram for the rotation algebra with the dot product, in
the standard basis: the state sum of minus the alternating tensor. -/
theorem tensorCoeff_rotation {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis D a =
      ((D.stateSum (fun i j k => -epsilonInt i j k) a : ℤ) : ℚ) := by
  rw [tensorCoeff_eq_stateSum _ _ _ rotationBasis_degree dotForm_basisFun]
  have h : (fun i j k => -dotForm (rotation.bracket (rotationBasis.basis i)
      (rotationBasis.basis j)) (rotationBasis.basis k)) =
      fun i j k => Int.castRingHom ℚ (-epsilonInt i j k) := by
    funext i j k
    exact structure_rotation i j k
  rw [h, stateSum_ringHom]
  rfl

/-- Value. For the rotation algebra with the dot product, the tensor of the tripod is minus the
alternating tensor: the structure tensor `-B([x, y], z)`. -/
theorem tensorCoeff_rotation_tripod (a : Fin 3 → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis tripod a =
      -(epsilonInt (a 0) (a 1) (a 2) : ℚ) := by
  rw [tensorCoeff_rotation]
  have h : tripod.stateSum (fun i j k => -epsilonInt i j k) a = -epsilonInt (a 0) (a 1) (a 2) := by
    rw [stateSum_eq_sum_comp _ tripod a tripodEdge (by decide) (by decide)]
    have h : ∀ k : Fin 3 → Fin 3, (∀ l, k (tripodEdge (Sum.inr l)) = a l) ↔ k = a := fun k =>
      ⟨fun hk => funext hk, fun hk l => congrFun hk l⟩
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [vertexProd, Fintype.prod_unique]
    rfl
  rw [h, Int.cast_neg]

/-- Value. The coefficient of the tensor of the tripod of the rotation algebra at
`e₀ ⊗ e₁ ⊗ e₂` is `-1`, at `e₁ ⊗ e₀ ⊗ e₂` it is `1`, and at `e₀ ⊗ e₀ ⊗ e₁` it is `0`. -/
theorem tensorCoeff_rotation_tripod_values :
    rotation.tensorCoeff dotForm rotationBasis tripod ![0, 1, 2] = -1 ∧
      rotation.tensorCoeff dotForm rotationBasis tripod ![1, 0, 2] = 1 ∧
      rotation.tensorCoeff dotForm rotationBasis tripod ![0, 0, 1] = 0 := by
  rw [tensorCoeff_rotation_tripod, tensorCoeff_rotation_tripod, tensorCoeff_rotation_tripod]
  simp [epsilonInt]

/-- Value. The state sum of the tripod is the constant at the labels of its three legs, in the
cyclic order of the vertex, for the identity matrix on the edges. For the rotation algebra, with
the dot product on the edges and minus the triple product at the vertex, it is the coefficient
`-1` of the tensor of the tripod at `e₀ ⊗ e₁ ⊗ e₂`. -/
theorem superStateSum_tripod :
    superStateSum (fun _ : Fin 3 => (0 : ZMod 2)) (fun i j => if i = j then (1 : ℤ) else 0)
        (fun i j k => if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0) tripod ![0, 1, 2] = 1 ∧
      superStateSum (fun _ : Fin 3 => (0 : ZMod 2)) (fun i j => if i = j then (1 : ℤ) else 0)
        (fun i j k => if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0) tripod ![1, 0, 2] = 0 ∧
      rotation.tensorCoeff dotForm rotationBasis tripod ![0, 1, 2] = -1 :=
  ⟨by decide, by decide, tensorCoeff_rotation_tripod_values.1⟩

/-- Value. For the rotation algebra with the dot product, the theta graph gives `-6`: minus the
dimension times the value `2` of the Casimir element in the adjoint representation. -/
theorem tensorCoeff_rotation_theta (a : Fin 0 → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis
      (theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))) a = -6 := by
  rw [tensorCoeff_rotation, stateSum_relabelLegs]
  have h : ∀ c : Empty → Fin 3, theta.stateSum (fun i j k => -epsilonInt i j k) c = -6 := by
    intro c
    rw [stateSum_eq_sum_comp _ theta c thetaEdge (by decide) (by decide)]
    simp only [sum_fin_succ_fun, sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
    decide
  rw [h]
  norm_num

/-- Value. For the rotation algebra with the dot product and the standard basis, the tensor of a
strut is the identity matrix. -/
theorem tensorCoeff_rotation_strutGraph (a : Fin 2 → Fin 3) :
    rotation.tensorCoeff dotForm rotationBasis strutGraph a =
      if a 0 = a 1 then 1 else 0 := by
  have h : LinearMap.BilinForm.toMatrix (Pi.basisFun ℚ (Fin 3)) dotForm = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, dotForm_basisFun, Matrix.one_apply]
  rw [tensorCoeff_strutGraph, rotationBasis_basis]
  unfold casimirMatrix
  rw [h, inv_one, Matrix.one_apply]

end Rotation

section OddPlane

/-- The symplectic form `x₁ y₂ - x₂ y₁` metrizes the odd plane, the abelian Lie superalgebra of
dimension `0|2`. -/
theorem oddPlane_isMetrized : oddPlane.IsMetrized (pairForm 0 1 (-1) 0) := by
  have h0 : ∀ x : ℚ × ℚ, x ∈ oddPlane.part 0 → x = 0 := fun x hx => by
    change x ∈ (if (0 : ZMod 2) = 0 then (⊥ : Submodule ℚ (ℚ × ℚ)) else ⊤) at hx
    rwa [if_pos rfl, Submodule.mem_bot] at hx
  refine ⟨pairForm_nondegenerate (by norm_num), ?_, ?_, ?_⟩
  · intro x hx y _
    rw [h0 x hx]
    simp
  · intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rw [h0 x hx]
      simp
    · rcases zmod_two_cases j with rfl | rfl
      · rw [h0 y hy]
        simp
      · have v1 : (1 : ZMod 2).val = 1 := rfl
        rw [v1, pairForm_apply, pairForm_apply]
        ring
  · intro x y z
    rw [oddPlane_bracket]
    simp

/-- The Casimir coefficients of the symplectic form on the odd plane in the standard basis. -/
theorem casimirMatrix_oddPlane :
    casimirMatrix (pairForm 0 1 (-1) 0) (Module.Basis.finTwoProd ℚ) = !![0, -1; 1, 0] := by
  have h : LinearMap.BilinForm.toMatrix (Module.Basis.finTwoProd ℚ) (pairForm 0 1 (-1) 0) =
      !![0, 1; -1, 0] := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [pairForm_apply]
  unfold casimirMatrix
  rw [h]
  exact Matrix.inv_eq_left_inv (by simp [Matrix.one_fin_two])

/-- The coefficient of the tensor of a diagram without trivalent vertices on four legs, for the
odd plane: the weight of the labelling of the legs. -/
theorem tensorCoeff_oddPlane_chordGraph (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l)
    (h' : ∀ l, σ l ≠ l) (a : Fin 4 → Fin 2) :
    oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis (chordGraph σ h h') a =
      edgeWeight (fun _ => (1 : ZMod 2)) (fun i j => (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) i j)
        rank (chordGraph σ h h').pair (Sum.elim (fun x => x.1.elim0) a) := by
  unfold tensorCoeff superStateSum
  rw [oddPlaneBasis_basis, casimirMatrix_oddPlane, Fintype.sum_unique]
  have hp : oddPlaneBasis.degree = fun _ => 1 := rfl
  rw [hp, Finset.prod_of_isEmpty, mul_one]
  congr 1

/-- Value. For the odd plane with its symplectic form, the tensor of a strut is antisymmetric:
the coefficient at `e₀ ⊗ e₁` is `-1` and the coefficient at `e₁ ⊗ e₀` is `1`. -/
theorem tensorCoeff_oddPlane_strutGraph :
    oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis strutGraph ![0, 1] =
        -1 ∧
      oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis strutGraph ![1, 0] =
        1 := by
  rw [tensorCoeff_strutGraph, tensorCoeff_strutGraph, oddPlaneBasis_basis, casimirMatrix_oddPlane]
  simp

/-- Value. For the odd plane with its symplectic form, two crossing chords whose ends carry the
odd basis vectors `e₀, e₀, e₁, e₁` have the tensor coefficient `-1`: the product
`Ω(e₀, e₁) Ω(e₀, e₁) = 1` of the Casimir coefficients times the sign `-1` of the crossing of two
odd edges. -/
theorem tensorCoeff_oddPlane_crossed :
    oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis
      (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)) ![0, 0, 1, 1] =
        -1 := by
  rw [tensorCoeff_oddPlane_chordGraph]
  simp [edgeWeight, koszul, edgeRank, chordGraph, rank, Fintype.prod_sum_type, Fin.prod_univ_four,
    Equiv.swap_apply_def]

/-- Value. For the odd plane with its symplectic form, two parallel chords whose ends carry the
odd basis vectors `e₀, e₁, e₀, e₁` have the tensor coefficient `1`: there is no crossing. -/
theorem tensorCoeff_oddPlane_parallel :
    oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis
      (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)) ![0, 1, 0, 1] =
        1 := by
  rw [tensorCoeff_oddPlane_chordGraph]
  simp [edgeWeight, koszul, edgeRank, chordGraph, rank, Fintype.prod_sum_type, Fin.prod_univ_four,
    Equiv.swap_apply_def]

/-- Value. The weight of an edge with odd labels `0`, `1` at its ends in the row is the
coefficient `Ω 0 1`, with the label of the first end first and without a sign. For the odd plane
it is the coefficient `-1` of the tensor of the strut at `e₀ ⊗ e₁`. -/
theorem edgeWeight_odd_strut :
    edgeWeight (fun _ : Fin 2 => (1 : ZMod 2)) (fun i j : Fin 2 => (i : ℤ) - j)
        (fun x : Fin 2 => (x : ℕ)) (Equiv.swap 0 1) ![0, 1] = -1 ∧
      oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis strutGraph ![0, 1] = -1 :=
  ⟨by decide, tensorCoeff_oddPlane_strutGraph.1⟩

/-- Value. Exchanging two points of odd degree gives the Koszul sign `-1`; there is no sign if
one of them is even, or if the order is not changed. For the odd plane it is the sign `-1` of
the coefficient of the tensor of two crossing chords at `e₀ ⊗ e₀ ⊗ e₁ ⊗ e₁`. -/
theorem koszul_two :
    koszul ℤ (fun x : Fin 2 => (x : ℕ)) (fun x : Fin 2 => 1 - (x : ℕ)) (fun _ => 1) = -1 ∧
      koszul ℤ (fun x : Fin 2 => (x : ℕ)) (fun x : Fin 2 => 1 - (x : ℕ)) ![1, 0] = 1 ∧
      koszul ℤ (fun x : Fin 2 => (x : ℕ)) (fun x : Fin 2 => (x : ℕ)) (fun _ => 1) = 1 ∧
      oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis
        (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)) ![0, 0, 1, 1] =
          -1 :=
  ⟨by decide, by decide, by decide, tensorCoeff_oddPlane_crossed⟩

/-- Value. Written edge by edge, the first end of an edge, at the place `1` of the row, gets the
place `2` and its second end the next place `3`, wherever the second end is in the row. For the
odd plane the two ends of each of two chords side by side stay in their order, and the
coefficient of the tensor at `e₀ ⊗ e₁ ⊗ e₀ ⊗ e₁` is `1`, without a sign. -/
theorem edgeRank_swap :
    edgeRank (fun x : Fin 2 => (x : ℕ) + 1) (Equiv.swap 0 1) 0 = 2 ∧
      edgeRank (fun x : Fin 2 => (x : ℕ) + 1) (Equiv.swap 0 1) 1 = 3 ∧
      edgeRank (fun x : Fin 2 => 5 - 4 * (x : ℕ)) (Equiv.swap 0 1) 0 = 3 ∧
      edgeRank (fun x : Fin 2 => 5 - 4 * (x : ℕ)) (Equiv.swap 0 1) 1 = 2 ∧
      oddPlane.tensorCoeff (pairForm 0 1 (-1) 0) oddPlaneBasis
        (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)) ![0, 1, 0, 1] =
          1 :=
  ⟨by decide, by decide, by decide, by decide, tensorCoeff_oddPlane_parallel⟩

end OddPlane

section Tripod

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labellings of the half-edges of one vertex are the triples of labels. -/
def vertexLabels (ι : Type*) : (Fin 1 × Fin 3 → ι) ≃ (Fin 3 → ι) :=
  Equiv.arrowCongr (Equiv.uniqueProd (Fin 3) (Fin 1)) (Equiv.refl ι)

theorem tripod_pair_inl : ∀ (v : Fin 1) (t : Fin 3), tripod.pair (Sum.inl (v, t)) = Sum.inr t := by
  decide

theorem tripod_pair_inr : ∀ t : Fin 3, tripod.pair (Sum.inr t) = Sum.inl (0, t) := by decide

/-- Property. The tensor of the tripod is minus the tensor of the bracket with its three indices
raised by the Casimir tensor: the sum over the labels `s` of the three half-edges of the vertex of
the Casimir coefficients `Ω (s t) (a t)`, the structure constant `-B([b (s 0), b (s 1)], b (s 2))`
and the sign of bringing the factors from the order edge by edge into the row, a factor `-1` for
each of the pairs `(a 0, s 1)`, `(a 0, s 2)`, `(a 1, s 2)` of odd vectors. -/
theorem tensorCoeff_tripod (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (a : Fin 3 → ι) :
    g.tensorCoeff B b tripod a = ∑ s : Fin 3 → ι,
      ((if b.degree (a 0) = 1 ∧ b.degree (s 1) = 1 then -1 else 1) *
        (if b.degree (a 0) = 1 ∧ b.degree (s 2) = 1 then -1 else 1) *
        (if b.degree (a 1) = 1 ∧ b.degree (s 2) = 1 then -1 else 1)) *
      (casimirMatrix B b.basis (s 0) (a 0) * casimirMatrix B b.basis (s 1) (a 1) *
        casimirMatrix B b.basis (s 2) (a 2)) *
      -B (g.bracket (b.basis (s 0)) (b.basis (s 1))) (b.basis (s 2)) := by
  unfold tensorCoeff superStateSum
  refine Fintype.sum_equiv (vertexLabels ι) _ _ fun s => ?_
  have e : ∀ t, vertexLabels ι s t = s (0, t) := fun t => rfl
  rw [Fin.prod_univ_one, e, e, e]
  congr 1
  unfold edgeWeight koszul edgeRank
  by_cases h01 : b.degree (a 0) = 1 ∧ b.degree (s (0, 1)) = 1 <;>
  by_cases h02 : b.degree (a 0) = 1 ∧ b.degree (s (0, 2)) = 1 <;>
  by_cases h12 : b.degree (a 1) = 1 ∧ b.degree (s (0, 2)) = 1 <;>
  simp [Fintype.prod_sum_type, Fin.prod_univ_three, Fintype.prod_prod_type, rank,
    tripod_pair_inl, tripod_pair_inr, h01, h02, h12]

/-- Property. If the Casimir tensor pairs each basis vector `bⱼ` with one basis vector
`b (σ j)`, with the coefficient `c j`, the tensor of the tripod has one term: minus the structure
constant of the bracket at the paired vectors, times the three coefficients and the sign `-1` for
every two odd vectors among the three. -/
theorem tensorCoeff_tripod_of_monomial (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (σ : ι → ι) (c : ι → R)
    (hΩ : ∀ i j, casimirMatrix B b.basis i j = if i = σ j then c j else 0) (a : Fin 3 → ι) :
    g.tensorCoeff B b tripod a =
      ((if b.degree (a 0) = 1 ∧ b.degree (σ (a 1)) = 1 then -1 else 1) *
        (if b.degree (a 0) = 1 ∧ b.degree (σ (a 2)) = 1 then -1 else 1) *
        (if b.degree (a 1) = 1 ∧ b.degree (σ (a 2)) = 1 then -1 else 1)) *
      (c (a 0) * c (a 1) * c (a 2)) *
      -B (g.bracket (b.basis (σ (a 0))) (b.basis (σ (a 1)))) (b.basis (σ (a 2))) := by
  rw [tensorCoeff_tripod, Finset.sum_eq_single (fun t => σ (a t))]
  · simp [hΩ]
  · intro s _ hs
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hs
    have h0 : casimirMatrix B b.basis (s 0) (a 0) * casimirMatrix B b.basis (s 1) (a 1) *
        casimirMatrix B b.basis (s 2) (a 2) = 0 := by
      have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
      rcases ht3 with rfl | rfl | rfl
      · rw [hΩ (s 0), if_neg ht, zero_mul, zero_mul]
      · rw [hΩ (s 1), if_neg ht, mul_zero, zero_mul]
      · rw [hΩ (s 2), if_neg ht, mul_zero]
    rw [h0, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Tripod

section Gl11

open LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity Matrix

/-- The Casimir coefficients of the supertrace form of `gl(1|1)` in the basis of the matrix
units: `E₁₁ ⊗ E₁₁ - E₂₂ ⊗ E₂₂ + E₂₁ ⊗ E₁₂ - E₁₂ ⊗ E₂₁`. -/
theorem casimirMatrix_gl11 (x y : Fin 2 × Fin 2) :
    casimirMatrix strForm (stdBasis ℚ (Fin 2) (Fin 2)) x y =
      if x = (y.2, y.1) then (if y.1 = 0 then 1 else -1) else 0 := by
  have h : (LinearMap.BilinForm.toMatrix (stdBasis ℚ (Fin 2) (Fin 2)) strForm)⁻¹ =
      Matrix.of fun x y : Fin 2 × Fin 2 =>
        if x = (y.2, y.1) then (if y.1 = 0 then (1 : ℚ) else -1) else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [LinearMap.BilinForm.toMatrix_apply, stdBasis_eq_single, strForm_apply,
      Matrix.of_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  unfold casimirMatrix
  rw [h]
  rfl

/-- Value. For `gl(1|1)` with the supertrace form, in the basis of the matrix units, the tensor of
the tripod has the coefficient `-1` at `E₁₂ ⊗ E₂₁ ⊗ E₁₁` and at `E₂₁ ⊗ E₁₂ ⊗ E₁₁`: it does not
change when two odd factors are exchanged. It has the coefficient `-1` at `E₁₁ ⊗ E₁₂ ⊗ E₂₁`, a
cyclic rotation of the first, and `1` at `E₁₂ ⊗ E₁₁ ⊗ E₂₁`: it changes sign when an even and an
odd factor are exchanged. -/
theorem tensorCoeff_gl11_tripod :
    gl11.tensorCoeff strForm gl11Basis tripod ![(0, 1), (1, 0), (0, 0)] = -1 ∧
      gl11.tensorCoeff strForm gl11Basis tripod ![(1, 0), (0, 1), (0, 0)] =
        -1 ∧
      gl11.tensorCoeff strForm gl11Basis tripod ![(0, 0), (0, 1), (1, 0)] =
        -1 ∧
      gl11.tensorCoeff strForm gl11Basis tripod ![(0, 1), (0, 0), (1, 0)] =
        1 := by
  have key : ∀ a : Fin 3 → Fin 2 × Fin 2,
      gl11.tensorCoeff strForm gl11Basis tripod a = _ :=
    tensorCoeff_tripod_of_monomial gl11 strForm gl11Basis Prod.swap
      (fun y => if y.1 = 0 then 1 else -1) casimirMatrix_gl11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [key] <;>
    simp [gl11Basis_degree, gl11Basis_basis, stdBasis_eq_single, strForm_apply, gl11_bracket_apply]

end Gl11

section Chords

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the tensor of a diagram without trivalent vertices on four legs: the
weight of the labelling of the legs. -/
theorem tensorCoeff_chordGraph (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l)
    (h' : ∀ l, σ l ≠ l) (a : Fin 4 → ι) :
    g.tensorCoeff B b (chordGraph σ h h') a =
      edgeWeight (b.degree) (casimirMatrix B b.basis) rank (chordGraph σ h h').pair
        (Sum.elim (fun x => x.1.elim0) a) := by
  unfold tensorCoeff superStateSum
  rw [Fintype.sum_unique, Finset.prod_of_isEmpty, mul_one]
  congr 1

/-- Value. The tensor of two crossing chords, whose ends are met in the order `0, 1, 2, 3` with
the chords `0 — 2` and `1 — 3`: the coefficient at `b (a 0) ⊗ b (a 1) ⊗ b (a 2) ⊗ b (a 3)` is the
product of the Casimir coefficients of the two chords, with the sign `-1` when the vectors at the
places `1` and `2`, which are exchanged to bring the ends of each chord together, are both
odd. -/
theorem tensorCoeff_crossed (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (a : Fin 4 → ι) :
    g.tensorCoeff B b (chordGraph (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)) a =
      (if b.degree (a 1) = 1 ∧ b.degree (a 2) = 1 then -1 else 1) *
        (casimirMatrix B b.basis (a 0) (a 2) * casimirMatrix B b.basis (a 1) (a 3)) := by
  rw [tensorCoeff_chordGraph]
  by_cases h1 : b.degree (a 1) = 1 <;> by_cases h2 : b.degree (a 2) = 1 <;>
    simp [edgeWeight, koszul, edgeRank, chordGraph, rank, Fintype.prod_sum_type,
      Fin.prod_univ_four, Equiv.swap_apply_def, h1, h2]

/-- Value. The tensor of two chords side by side, `0 — 1` and `2 — 3`: the product of the
Casimir coefficients of the two chords, without a sign. -/
theorem tensorCoeff_parallel (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (a : Fin 4 → ι) :
    g.tensorCoeff B b (chordGraph (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)) a =
      casimirMatrix B b.basis (a 0) (a 1) * casimirMatrix B b.basis (a 2) (a 3) := by
  rw [tensorCoeff_chordGraph]
  simp [edgeWeight, koszul, edgeRank, chordGraph, rank, Fintype.prod_sum_type,
    Fin.prod_univ_four, Equiv.swap_apply_def]

end Chords

section Metrized

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property. For a metrized Lie superalgebra the coefficients of the tensor of a diagram do not
depend on the numbering of its trivalent vertices. -/
theorem tensorCoeff_relabel_of_isMetrized {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (f : Equiv.Perm (Fin n)) :
    g.tensorCoeff B b (D.relabel f) = g.tensorCoeff B b D :=
  tensorCoeff_relabel h b (h.isUnit_det_toMatrix b.basis) D f

/-- Property. For a metrized Lie superalgebra the tensor of a diagram changes sign when two
half-edges at a trivalent vertex are exchanged: the tensor of the bracket is antisymmetric in the
graded sense, also for odd elements. -/
theorem tensorCoeff_swap_slots_of_isMetrized {g : LieSuperalgebraB K L}
    {B : LinearMap.BilinForm K L} (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (v : Fin n) {i j : Fin 3} (hij : i ≠ j) :
    g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) =
      -g.tensorCoeff B b D :=
  tensorCoeff_swap_slots h b (h.isUnit_det_toMatrix b.basis) D v hij

/-- Property. For a metrized Lie superalgebra the tensors of diagrams satisfy the IHX relation:
for an edge joining the half-edges `0` of two trivalent vertices `v` and `w`, the tensor of the
diagram is the sum of the tensors of the two diagrams in which the half-edge `2` of `v` has
exchanged its partner with the half-edge `1`, respectively `2`, of `w`. This is the Jacobi
identity of the bracket, contracted along the edge with the signs of the odd vectors. -/
theorem tensorCoeff_ihx_of_isMetrized {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) {v w : Fin n} (hvw : v ≠ w)
    (hD : D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    g.tensorCoeff B b D =
      g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) +
        g.tensorCoeff B b (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) :=
  tensorCoeff_ihx h b (h.isUnit_det_toMatrix b.basis) D hvw hD

end Metrized

section BasisChange

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- Property. The coefficients in two bases `b`, `b'` of homogeneous vectors of a Lie
superalgebra, for any bilinear form, are related by the change of basis: the coefficients in
`b'`, each multiplied at every leg by the coordinate in `b` of the vector of `b'`, sum up to the
coefficient in `b`. -/
theorem tensorCoeff_change_of_basis (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι')
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    ∑ a' : Fin m → ι', g.tensorCoeff B b' D a' * ∏ l : Fin m, b.basis.repr (b'.basis (a' l)) (a l) =
      g.tensorCoeff B b D a :=
  sum_tensorCoeff_mul_prod_repr b b' D a

/-- Property. The tensor of a diagram does not depend on the basis: for two bases `b`, `b'` of
homogeneous vectors of a Lie superalgebra and any bilinear form, the coefficients in `b` and in
`b'` are the coefficients of one and the same element of the `m`-th tensor power,
`∑ T(a) • b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))`. -/
theorem sum_tensorCoeff_smul_tprod (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι')
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    ∑ a' : Fin m → ι',
        g.tensorCoeff B b' D a' • PiTensorProduct.tprod R (fun l => b'.basis (a' l)) =
      ∑ a : Fin m → ι,
        g.tensorCoeff B b D a • PiTensorProduct.tprod R (fun l => b.basis (a l)) := by
  have h1 : ∀ a' : Fin m → ι', PiTensorProduct.tprod R (fun l => b'.basis (a' l)) =
      ∑ a : Fin m → ι, (∏ l : Fin m, b.basis.repr (b'.basis (a' l)) (a l)) •
        PiTensorProduct.tprod R (fun l => b.basis (a l)) := by
    intro a'
    calc PiTensorProduct.tprod R (fun l => b'.basis (a' l))
        = PiTensorProduct.tprod R (fun l => ∑ j, b.basis.repr (b'.basis (a' l)) j • b.basis j) := by
          congr 1
          funext l
          exact (b.basis.sum_repr (b'.basis (a' l))).symm
      _ = ∑ a : Fin m → ι, PiTensorProduct.tprod R
            (fun l => b.basis.repr (b'.basis (a' l)) (a l) • b.basis (a l)) :=
          MultilinearMap.map_sum _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [MultilinearMap.map_smul_univ]
  simp_rw [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, tensorCoeff_change_of_basis g B b b' D a]

end BasisChange

section IntCast

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The state sum of integral data in a ring is the image of the integral state sum. -/
theorem superStateSum_intCast (p : ι → ZMod 2) (Ω : ι → ι → ℤ) (F : ι → ι → ι → ℤ) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    superStateSum p (fun i j => ((Ω i j : ℤ) : R)) (fun i j k => ((F i j k : ℤ) : R)) D a =
      ((superStateSum p Ω F D a : ℤ) : R) := by
  unfold superStateSum edgeWeight koszul
  push_cast
  rfl

end IntCast

section Gl11Wheel

open LieSuperalgebraB.Sanity LieSuperalgebraB.FormSanity Matrix

/-- The Casimir coefficients of the supertrace form of `gl(1|1)`, as integers. -/
def gl11Casimir (x y : Fin 2 × Fin 2) : ℤ :=
  if x = (y.2, y.1) then (if y.1 = 0 then 1 else -1) else 0

/-- The entries of a matrix unit, as integers. -/
def unitEntry (x : Fin 2 × Fin 2) (a b : Fin 2) : ℤ :=
  if x.1 = a ∧ x.2 = b then 1 else 0

/-- The structure constants `-sTr([E_x, E_y] E_z)` of `gl(1|1)` for the matrix units, as
integers. -/
def gl11Structure (x y z : Fin 2 × Fin 2) : ℤ :=
  -((unitEntry x 0 1 * unitEntry y 1 0 + unitEntry y 0 1 * unitEntry x 1 0) * unitEntry z 0 0 +
    (unitEntry x 0 0 * unitEntry y 0 1 - unitEntry y 0 0 * unitEntry x 0 1 +
      unitEntry x 0 1 * unitEntry y 1 1 - unitEntry y 0 1 * unitEntry x 1 1) * unitEntry z 1 0 -
    (unitEntry x 1 0 * unitEntry y 0 0 - unitEntry y 1 0 * unitEntry x 0 0 +
      unitEntry x 1 1 * unitEntry y 1 0 - unitEntry y 1 1 * unitEntry x 1 0) * unitEntry z 0 1 -
    (unitEntry x 1 0 * unitEntry y 0 1 + unitEntry y 1 0 * unitEntry x 0 1) * unitEntry z 1 1)

/-- The entries of a matrix unit of `gl(1|1)`. -/
theorem stdBasis_apply_gl11 (x : Fin 2 × Fin 2) (a b : Fin 2) :
    stdBasis ℚ (Fin 2) (Fin 2) x a b = ((unitEntry x a b : ℤ) : ℚ) := by
  obtain ⟨i, j⟩ := x
  rw [stdBasis_eq_single, Matrix.single_apply]
  unfold unitEntry
  push_cast
  rfl

/-- The structure constants of `gl(1|1)` with the supertrace form in the basis of the matrix
units. -/
theorem structure_gl11 (x y z : Fin 2 × Fin 2) :
    -strForm (gl11.bracket (stdBasis ℚ (Fin 2) (Fin 2) x) (stdBasis ℚ (Fin 2) (Fin 2) y))
        (stdBasis ℚ (Fin 2) (Fin 2) z) = ((gl11Structure x y z : ℤ) : ℚ) := by
  rw [gl11_bracket_apply, strForm_apply]
  simp only [stdBasis_apply_gl11, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  unfold gl11Structure
  push_cast
  ring

/-- The tensor of a diagram for `gl(1|1)` with the supertrace form, in the basis of the matrix
units: the integral state sum of the Casimir coefficients and the structure constants. -/
theorem tensorCoeff_gl11 {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → Fin 2 × Fin 2) :
    gl11.tensorCoeff strForm gl11Basis D a =
      ((superStateSum (fun x : Fin 2 × Fin 2 => if x.1 = x.2 then (0 : ZMod 2) else 1)
        gl11Casimir gl11Structure D a : ℤ) : ℚ) := by
  rw [← superStateSum_intCast]
  unfold tensorCoeff
  congr 1
  · funext x y
    rw [gl11Basis_basis, casimirMatrix_gl11]
    unfold gl11Casimir
    push_cast
    rfl
  · funext x y z
    exact structure_gl11 x y z

/-- The weight of a labelling of the half-edges by matrix units vanishes unless, on every edge,
the label of the first end is the transpose of the label of the second end. -/
theorem edgeWeight_gl11Casimir_eq_zero {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (p : Fin 2 × Fin 2 → ZMod 2) (l : HalfEdge (Fin n) (Fin m) → Fin 2 × Fin 2)
    (x : HalfEdge (Fin n) (Fin m)) (hx : rank x < rank (D.pair x))
    (h : l x ≠ ((l (D.pair x)).2, (l (D.pair x)).1)) :
    edgeWeight p gl11Casimir rank D.pair l = 0 := by
  unfold edgeWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ x), mul_zero]
  rw [if_pos hx]
  unfold gl11Casimir
  rw [if_neg h]

/-- The integral state sum of the wheel with two spokes for `gl(1|1)`, with the label `E₁₁` on
both legs. -/
theorem superStateSum_gl11_wheelGraph_two :
    superStateSum (fun x : Fin 2 × Fin 2 => if x.1 = x.2 then (0 : ZMod 2) else 1)
      gl11Casimir gl11Structure (wheelGraph 2) ![(0, 0), (0, 0)] = -2 := by
  unfold superStateSum
  rw [← Finset.sum_filter_of_ne (p := fun s : Fin 2 × Fin 3 → Fin 2 × Fin 2 =>
    s (0, 0) = (0, 0) ∧ s (1, 0) = (0, 0) ∧ s (0, 1) = ((s (1, 2)).2, (s (1, 2)).1) ∧
      s (0, 2) = ((s (1, 1)).2, (s (1, 1)).1))]
  · decide +kernel
  · intro s _ hs
    by_contra hP
    apply hs
    rw [not_and_or, not_and_or, not_and_or] at hP
    rcases hP with h | h | h | h
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 0)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (1, 0)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 1)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 2)) (by decide) h, zero_mul]

/-- Value. For `gl(1|1)` with the supertrace form, the tensor of the wheel with two spokes has the
coefficient `-2` at `E₁₁ ⊗ E₁₁`: the two trivalent vertices are joined by two edges, which carry
the odd matrix units `E₁₂`, `E₂₁`, and the contraction along them is the supertrace of the
square of the bracket with `E₁₁`, which is the identity on the odd part; the trace would give
`2`. -/
theorem tensorCoeff_gl11_wheelGraph_two :
    gl11.tensorCoeff strForm gl11Basis (wheelGraph 2) ![(0, 0), (0, 0)] =
      -2 := by
  rw [tensorCoeff_gl11, superStateSum_gl11_wheelGraph_two]
  norm_num

/-- The integral state sum of the wheel with two spokes with two half-edges exchanged at one
vertex, for `gl(1|1)`, with the label `E₁₁` on both legs. -/
theorem superStateSum_gl11_wheelGraph_two_swap :
    superStateSum (fun x : Fin 2 × Fin 2 => if x.1 = x.2 then (0 : ZMod 2) else 1)
      gl11Casimir gl11Structure
      ((wheelGraph 2).conj (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2)))) ![(0, 0), (0, 0)] =
        2 := by
  unfold superStateSum
  rw [← Finset.sum_filter_of_ne (p := fun s : Fin 2 × Fin 3 → Fin 2 × Fin 2 =>
    s (0, 0) = (0, 0) ∧ s (1, 0) = (0, 0) ∧ s (0, 1) = ((s (1, 1)).2, (s (1, 1)).1) ∧
      s (0, 2) = ((s (1, 2)).2, (s (1, 2)).1))]
  · decide +kernel
  · intro s _ hs
    by_contra hP
    apply hs
    rw [not_and_or, not_and_or, not_and_or] at hP
    rcases hP with h | h | h | h
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 0)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (1, 0)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 1)) (by decide) h, zero_mul]
    · rw [edgeWeight_gl11Casimir_eq_zero _ _ _ (Sum.inl (0, 2)) (by decide) h, zero_mul]

/-- Value. For `gl(1|1)` with the supertrace form, the tensor of the wheel with two spokes in
which the two rim half-edges at one vertex are exchanged has the coefficient `2` at
`E₁₁ ⊗ E₁₁`, minus the coefficient of the wheel. The rim edges carry odd matrix units, in which
the tensor of the bracket is symmetric; the sign comes from the two odd edges, which now cross
in the row of the half-edges. -/
theorem tensorCoeff_gl11_wheelGraph_two_swap :
    gl11.tensorCoeff strForm gl11Basis
      ((wheelGraph 2).conj (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2)))) ![(0, 0), (0, 0)] =
        2 := by
  rw [tensorCoeff_gl11, superStateSum_gl11_wheelGraph_two_swap]
  norm_num

end Gl11Wheel

end LieSuperalgebraB.TensorCoeffSanity
