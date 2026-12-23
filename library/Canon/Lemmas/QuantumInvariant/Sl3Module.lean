/-
The vector module of quantum `sl₃` in matrix form, for examples of quantum invariants.
-/
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumInvariant.Braiding

/-!
# The vector module of quantum `sl₃` in matrix form

The quantum group of the Cartan datum `A₂` is `Uq K (s ^ 3) (RootDatum.rootLattice (typeA 2))`:
the determinant of the Cartan matrix is `3`, and the parameter is `v = s ^ 3`.

* `QuantumInvariant.vectorRep s hs`: the module of dimension `3`, in the basis `e_0, e_1, e_2`
  with `e_0` the highest weight vector, of highest weight the first fundamental weight.
* Its basis vectors are weight vectors, `e_0` is singular, every vector that is not zero
  generates the module, and `K_{-2ρ}` acts by the diagonal matrix with entries `v⁻²`, `1`, `v²`.
-/

namespace QuantumInvariant

open QuantumGroup CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- The determinant of the Cartan matrix of `A₂` is `3`. -/
theorem index_typeA_two : (typeA 2).index = 3 := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- For `s ^ 6 ≠ 1` the parameter `v = s ^ 3` of quantum `sl₃` has `v - v⁻¹ ≠ 0`. -/
theorem typeA_two_param_sub_inv_ne_zero (hs : (s : K) ^ 6 ≠ 1) :
    ((s ^ (typeA 2).index : Kˣ) : K) - (((s ^ (typeA 2).index)⁻¹ : Kˣ) : K) ≠ 0 := by
  rw [index_typeA_two]
  intro h
  apply hs
  have h2 : ((s ^ (3 : ℤ) : Kˣ) : K) = (((s ^ (3 : ℤ))⁻¹ : Kˣ) : K) := sub_eq_zero.mp h
  have h3 : ((s ^ (3 : ℤ) : Kˣ) : K) * ((s ^ (3 : ℤ) : Kˣ) : K) = 1 := by
    nth_rewrite 2 [h2]
    exact Units.mul_inv _
  have e3 : ((s ^ (3 : ℤ) : Kˣ) : K) = (s : K) ^ 3 := by norm_num
  calc (s : K) ^ 6 = ((s ^ (3 : ℤ) : Kˣ) : K) * ((s ^ (3 : ℤ) : Kˣ) : K) := by
        rw [e3]
        ring
    _ = 1 := h3

/-- The vector module of quantum `sl₃`, the quantum group of the Cartan datum `A₂` with
parameter `v = s ^ 3`, as matrices in the basis `e_0, e_1, e_2`: `E_0 e_1 = e_0`,
`E_1 e_2 = e_1`, `F_0 e_0 = e_1`, `F_1 e_1 = e_2`, and `K_0`, `K_1` act by the diagonal matrices
with entries `v, v⁻¹, 1` and `1, v, v⁻¹`.  It needs `s ^ 6 ≠ 1`. -/
noncomputable def vectorRep (hs : (s : K) ^ 6 ≠ 1) :
    Uq K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) →ₐ[K]
      Matrix (Fin 3) (Fin 3) K :=
  Sl3Vector.rep (s ^ (typeA 2).index) (typeA_two_param_sub_inv_ne_zero s hs)

variable (hs : (s : K) ^ 6 ≠ 1)

/-- `E_i` acts on the vector module by the matrix unit `e_(i, i + 1)`. -/
@[simp]
theorem vectorRep_E (i : Fin 2) :
    vectorRep s hs (Uq.E K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) =
      Sl3Vector.E i :=
  Sl3Vector.rep_E _ _ i

/-- `F_i` acts on the vector module by the matrix unit `e_(i + 1, i)`. -/
@[simp]
theorem vectorRep_F (i : Fin 2) :
    vectorRep s hs (Uq.F K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) =
      Sl3Vector.F i :=
  Sl3Vector.rep_F _ _ i

/-- `K_i` acts on the vector module by the diagonal matrix `Sl3Vector.K v i` with `v = s ^ 3`. -/
@[simp]
theorem vectorRep_K_single (i : Fin 2) :
    vectorRep s hs (Uq.K K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2))
        (Finsupp.single i 1)) = Sl3Vector.K (s ^ (typeA 2).index) i :=
  Sl3Vector.rep_K _ _ i

/-- `K_i⁻¹` acts on the vector module by the diagonal matrix `Sl3Vector.Kinv v i`. -/
theorem vectorRep_K_neg_single (i : Fin 2) :
    vectorRep s hs (Uq.K K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2))
        (-Finsupp.single i 1)) = Sl3Vector.Kinv (s ^ (typeA 2).index) i := by
  have h := congrArg (vectorRep s hs)
    (Uq.K_neg_mul_K (k := K) (q := s ^ (typeA 2).index) (R := RootDatum.rootLattice (typeA 2))
      (Finsupp.single i 1))
  rw [map_mul, map_one, vectorRep_K_single] at h
  calc _ = vectorRep s hs (Uq.K K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2))
        (-Finsupp.single i 1)) * (Sl3Vector.K (s ^ (typeA 2).index) i *
          Sl3Vector.Kinv (s ^ (typeA 2).index) i) := by
        rw [Sl3Vector.K_mul_Kinv, mul_one]
    _ = Sl3Vector.Kinv (s ^ (typeA 2).index) i := by rw [← mul_assoc, h, one_mul]

/-- The sum of the positive roots of `A₂` is `2 α_0 + 2 α_1`. -/
theorem twoRho_typeA_two :
    (typeA 2).twoRho = Finsupp.single 0 2 + Finsupp.single 1 2 := by
  ext i
  rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeA2]
  fin_cases i <;> simp [Finset.sum_insert]

/-- On the vector module of quantum `sl₃`, `K_{-2ρ}` is the diagonal matrix with entries `v⁻²`,
`1`, `v²`, where `v = s ^ 3`. -/
theorem vectorRep_K_neg_twoRho :
    vectorRep s hs
        (Uq.K K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) (-(typeA 2).twoRho)) =
      !![((s ^ (-6 : ℤ) : Kˣ) : K), 0, 0; 0, 1, 0; 0, 0, ((s ^ (6 : ℤ) : Kˣ) : K)] := by
  have h2 : -(typeA 2).twoRho = (-Finsupp.single 0 1 + -Finsupp.single 0 1) +
      (-Finsupp.single 1 1 + -Finsupp.single 1 1) := by
    rw [twoRho_typeA_two]
    ext i
    fin_cases i <;> simp
  rw [h2, ← Uq.K_mul_K, ← Uq.K_mul_K, ← Uq.K_mul_K, map_mul, map_mul, map_mul,
    vectorRep_K_neg_single, vectorRep_K_neg_single, index_typeA_two]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Sl3Vector.Kinv, Matrix.mul_apply, Fin.sum_univ_three, zpow_neg]
  · field_simp
  · field_simp
  · ring

/-- The basis vector `e_a` of the vector module of quantum `sl₃` is a weight vector, of the
weight with coordinates `Sl3Vector.weightCoord a` in the fundamental weights: `(1, 0)`,
`(-1, 1)`, `(0, -1)`. -/
theorem isWeightVector_single_vectorRep (a : Fin 3) :
    IsWeightVector (typeA 2) s (vectorRep s hs) (Sl3Vector.weightCoord a) (Pi.single a 1) := by
  intro i
  have hd : (typeA 2).d i = 1 := rfl
  rw [vectorRep_K_single, hd, Nat.cast_one, one_mul]
  fin_cases i <;> fin_cases a <;> funext b <;> fin_cases b <;>
    simp [Sl3Vector.K, Sl3Vector.weightCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The basis vector `e_0` of the vector module of quantum `sl₃` is singular. -/
theorem isSingular_single_vectorRep :
    IsSingular (typeA 2) s (vectorRep s hs) (Pi.single 0 1) := by
  intro i
  rw [vectorRep_E]
  fin_cases i <;> funext b <;> fin_cases b <;>
    simp [Sl3Vector.E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The vector module of quantum `sl₃` is irreducible: every vector that is not zero is sent
to every vector by some element of the quantum group. -/
theorem exists_vectorRep_mulVec_eq (y : Fin 3 → K) (hy : y ≠ 0) (t : Fin 3 → K) :
    ∃ u, (vectorRep s hs u).mulVec y = t := by
  have hsimple := Sl3Vector.isSimpleModule_vectorModule (q := s ^ (typeA 2).index)
    (hq := typeA_two_param_sub_inv_ne_zero s hs)
  have hy' : RepModule.of (columnRep (Sl3Vector.rep (s ^ (typeA 2).index)
      (typeA_two_param_sub_inv_ne_zero s hs))) y ≠ 0 := fun h =>
    hy ((RepModule.of _).injective (by rw [h, map_zero]))
  obtain ⟨u, hu⟩ := IsSimpleModule.toSpanSingleton_surjective
    (R := Uq K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2))) hy'
    (RepModule.of (columnRep (Sl3Vector.rep (s ^ (typeA 2).index)
      (typeA_two_param_sub_inv_ne_zero s hs))) t)
  refine ⟨u, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, RepModule.smul_of, columnRep_apply] at hu
  exact (RepModule.of _).injective hu

end QuantumInvariant
