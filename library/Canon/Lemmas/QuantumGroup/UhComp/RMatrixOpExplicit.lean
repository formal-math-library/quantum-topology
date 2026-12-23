/-
The factor `Θ⁻¹` of the R-matrix `D Θ⁻¹` of the h-adic quantum group with a parameter for each
component, as an ordered product of `q`-exponentials at root vectors.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix

/-!
# The root factor of the R-matrix `D Θ⁻¹` of `UhComp.ofSeries`, explicitly

For the `h`-adic quantum group `UhComp.ofSeries k C t` with a parameter `t κ` for each component `κ`
of the Dynkin diagram, the second factor of the closed form `D · τ(ν(R̃))` of
`QuantumGroup.UhComp.ofSeries.list_prod_map_classMap_rMatrixOp` is an ordered product of
`q`-exponentials. Here `ν` is the algebra map from the algebra at the parameters `-t` that fixes the
generators and `τ` is the flip.

## Main results

* `QuantumGroup.UhComp.ofSeries.negHomSymm_K`, `QuantumGroup.UhComp.ofSeries.negHomSymm_K_inv`: the
  map `ν` exchanges `K_i` and `K_i⁻¹`.
* `QuantumGroup.UhComp.ofSeries.negHomSymm_rootPartE`,
  `QuantumGroup.UhComp.ofSeries.negHomSymm_rootPartF`: `ν` carries the root vectors of the algebra
  at `-t` to the root vectors at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of
  `UhComp.ofSeries k C t`, formed at the parameter of the component of the letter.
* `QuantumGroup.UhComp.ofSeries.completedTensorComm_map_rootPart`: `τ(ν(R̃))` is the product over
  the positions `r` of the word of `exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, with
  `v_r = e^{d_i t_i h}` for the letter `i` at `r`.
* `QuantumGroup.UhB.isUnit_rMatrixOp`, `QuantumGroup.UhComp.ofSeries.isUnit_rMatrixOp`: the
  R-matrices `D Θ⁻¹` are invertible, along any word.
* `QuantumGroup.UhB.rMatrixOp_zero`, `QuantumGroup.UhComp.ofSeries.rMatrixOp_zero`: at the
  parameters `0` they are `1`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhComp.ofSeries

section NegHom

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The map from the algebra at the parameters `-t` that fixes the generators sends `K_i` to the
inverse of the `K_i` of `UhComp.ofSeries k C t`. -/
theorem negHomSymm_K (i : I) :
    negHomSymm k C t (K k C (fun κ => -t κ) i : ofSeries k C (fun κ => -t κ)) =
      (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) := by
  have h := AlgHom.congr_fun (negHomSymm_comp_classMap k C t (C.component i))
    (UhB.K k C (-t (C.component i)) i : UhB k C (-t (C.component i)))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, UhB.negHomSymm_K, classMap_K_inv_of_mem rfl] at h
  rw [← h]
  exact congrArg (negHomSymm k C t)
    (classMap_K_of_mem (k := k) (C := C) (t := fun κ => -t κ) (i := i) rfl).symm

/-- The map from the algebra at the parameters `-t` that fixes the generators sends the inverse
of `K_i` to the `K_i` of `UhComp.ofSeries k C t`. -/
theorem negHomSymm_K_inv (i : I) :
    negHomSymm k C t
        (((K k C (fun κ => -t κ) i)⁻¹ : (ofSeries k C (fun κ => -t κ))ˣ) :
          ofSeries k C (fun κ => -t κ)) =
      (K k C t i : ofSeries k C t) := by
  have h1 : negHomSymm k C t
        (((K k C (fun κ => -t κ) i)⁻¹ : (ofSeries k C (fun κ => -t κ))ˣ) :
          ofSeries k C (fun κ => -t κ)) *
      negHomSymm k C t (K k C (fun κ => -t κ) i : ofSeries k C (fun κ => -t κ)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [negHomSymm_K] at h1
  rw [← mul_one (negHomSymm k C t _), ← Units.inv_mul (K k C t i), ← mul_assoc, h1, one_mul]

end NegHom

section RootPart

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The map that fixes the generators carries the root vector `E_r` of the algebra at the
parameters `-t` to the root vector at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of
`UhComp.ofSeries k C t`, formed at the parameter of the component of the letter at `r`. -/
theorem negHomSymm_rootPartE (w : List I) (r : Fin w.length) :
    negHomSymm k C t (rootPartE k C (fun κ => -t κ) w r) =
      rootVectorE (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
        (fun i : I => (K k C t i : ofSeries k C t))
        (fun i : I => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r := by
  rw [rootPartE, map_rootVectorE]
  simp only [negHomSymm_E, negHomSymm_F, negHomSymm_K, negHomSymm_K_inv, neg_neg]

/-- The map that fixes the generators carries the root vector `F_r` of the algebra at the
parameters `-t` to the root vector at the generators `E_j`, `F_j`, `K_j`, `K_j⁻¹` of
`UhComp.ofSeries k C t`, formed at the parameter of the component of the letter at `r`. -/
theorem negHomSymm_rootPartF (w : List I) (r : Fin w.length) :
    negHomSymm k C t (rootPartF k C (fun κ => -t κ) w r) =
      rootVectorF (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
        (fun i : I => (K k C t i : ofSeries k C t))
        (fun i : I => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r := by
  rw [rootPartF, map_rootVectorF]
  simp only [negHomSymm_E, negHomSymm_F, negHomSymm_K, negHomSymm_K_inv, neg_neg]

/-- **The factor `Θ⁻¹` of the R-matrix of `UhComp.ofSeries`.**  The root part `R̃` of the algebra at
the parameters `-t`, carried to `UhComp.ofSeries k C t` by the map that fixes the generators and
flipped, is the product, from the first position of the word `w` to the last, of the
`q`-exponentials `exp_{v_r⁻²} ((v_r - v_r⁻¹) • F_r ⊗̂ E_r)`, where `v_r = e^{d_i t_i h}` for the
letter `i` at `r` and `E_r`, `F_r` are the root vectors at the generators `E_j`, `F_j`, `K_j`,
`K_j⁻¹` of `UhComp.ofSeries k C t`, formed at the parameter of the component of `i`. -/
theorem completedTensorComm_map_rootPart (w : List I) :
    Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (rootPart k C (fun κ => -t κ) w)) =
      (List.ofFn fun r : Fin w.length =>
        Hadic.qExp k
          (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorF (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                (fun i => (K k C t i : ofSeries k C t))
                (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r)
              (rootVectorE (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                (fun i => (K k C t i : ofSeries k C t))
                (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r))).prod := by
  have key : ∀ r : Fin w.length,
      Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
        (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
          (Hadic.qExp k
            (((UhB.q k (-(-t (C.component (w.get r)))) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) :
              k⟦X⟧)
            ((((UhB.q k (-(-t (C.component (w.get r)))) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                (((UhB.q k (-(-t (C.component (w.get r)))) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) :
                  k⟦X⟧)) •
              Hadic.tmul k (rootPartE k C (fun κ => -t κ) w r)
                (rootPartF k C (fun κ => -t κ) w r)))) =
        Hadic.qExp k
          (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (t (C.component (w.get r))) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorF (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                (fun i : I => (K k C t i : ofSeries k C t))
                (fun i : I => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r)
              (rootVectorE (UhB.q k (t (C.component (w.get r)))) C (E k C t) (F k C t)
                (fun i : I => (K k C t i : ofSeries k C t))
                (fun i : I => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t)) w r)) := by
    intro r
    rw [Hadic.map_qExp k _ _ (UhB.isUnit_prod_sum_range_q_pow k (-(-t (C.component (w.get r)))) _)
        (UhB.exists_q_pow_sub_inv_smul_eq k (-(-t (C.component (w.get r)))) _ _), map_smul,
      Hadic.completedTensorMap_tmul,
      Hadic.map_qExp k _ _ (UhB.isUnit_prod_sum_range_q_pow k (-(-t (C.component (w.get r)))) _)
        (UhB.exists_q_pow_sub_inv_smul_eq k (-(-t (C.component (w.get r)))) _ _), map_smul,
      Hadic.completedTensorComm_tmul, negHomSymm_rootPartE, negHomSymm_rootPartF, neg_neg]
  rw [rootPart, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext key))

end RootPart

end UhComp.ofSeries

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The R-matrix `D Θ⁻¹` of `UhB k C t` along any word is invertible: the diagonal part is an
exponential and `Θ⁻¹` is the image of the invertible root part of the algebra at `-t`. -/
theorem isUnit_rMatrixOp (t : k⟦X⟧) (hC : C.IsFiniteType) (w : List I) :
    IsUnit (rMatrixOp k C t hC w) := by
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi]
  exact (isUnit_cartan k C t t).mul (((rMatrix.isUnit_quasi k C (-t) w).map _).map _)

/-- At `t = 0`, where `v = 1` and the algebra is the enveloping algebra over `k⟦h⟧`, the
R-matrix `D Θ⁻¹` along every word is `1`. -/
theorem rMatrixOp_zero (hC : C.IsFiniteType) (w : List I) : rMatrixOp k C 0 hC w = 1 := by
  have hq : q k (0 : k⟦X⟧) = 1 := by
    ext1
    rw [q_val, mul_zero, exp_subst_zero, Units.val_one]
  have hquasi : rMatrix.quasi k C (-(0 : k⟦X⟧)) w = 1 := by
    unfold rMatrix.quasi
    simp only [neg_zero, hq, one_pow, Units.val_one, inv_one, sub_self, zero_smul,
      Hadic.qExp_zero]
    simp
  have hcartan : rMatrix.cartan k C (0 : k⟦X⟧) 0 = 1 := by
    unfold rMatrix.cartan
    rw [mul_zero, zero_smul, Hadic.exp_zero]
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, hquasi, hcartan, map_one, map_one,
    mul_one]

end UhB

namespace UhComp.ofSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The universal R-matrix of `UhComp.ofSeries k C t` along any word is invertible. -/
theorem isUnit_rMatrixOp (hC : C.IsFiniteType) (w : List I) :
    IsUnit (rMatrixOp.ofSeries k C t hC w) := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  rw [rMatrixOp_eq_list_prod k C t hC w Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)]
  refine List.prod_isUnit fun m hm => ?_
  obtain ⟨κ, -, rfl⟩ := List.mem_map.1 hm
  exact (UhB.isUnit_rMatrixOp k C (t κ) hC w).map _

/-- When all parameters are `0` the universal R-matrix of `UhComp.ofSeries` along every word is `1`.
-/
theorem rMatrixOp_zero (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp.ofSeries k C (fun _ => 0) hC w = 1 :=
  (rMatrixOp_const k C 0 hC w).trans (UhB.rMatrixOp_zero k C hC w)

end UhComp.ofSeries

end QuantumGroup
