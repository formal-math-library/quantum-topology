/-
The natural representation of quantum `sl₂` with divided powers by two by two matrices.
-/
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep

/-!
# Two by two matrices for quantum `sl₂` with divided powers

The generic quantum group of `sl₂` acts on the column vectors of length two over `ℚ(q)` by
`E v₁ = v₀`, `F v₀ = v₁`, `K v₀ = q v₀`, `K v₁ = q⁻¹ v₁`.  The matrices of the divided powers and
of the `K_μ` have entries in `ℤ[q, q⁻¹]`, so that they can be specialised at every unit `ζ` of
every commutative ring `B`.

* `Published3.RestrictedSl2.genericMatrix`: the representation over `ℚ(q)`.
* `Published3.RestrictedSl2.naturalMatrix B ζ`: its specialisation at `ζ`, with its values
  `naturalMatrix_E`, `naturalMatrix_F` and `naturalMatrix_K`.
* `Published3.RestrictedSl2.naturalAction B ζ`: the action on column vectors, with the values
  `naturalAction_E_zero`, `naturalAction_E_one`, `naturalAction_F_zero`, `naturalAction_F_one` and
  `naturalAction_K` on the basis vectors.
-/

noncomputable section

namespace Published3.RestrictedSl2

open QuantumGroup WeightData TensorProduct

/-- The natural representation of the generic quantum group of `sl₂` by matrices over `ℚ(q)`: the
matrix of `E` is `(0 1; 0 0)`, that of `F` is `(0 0; 1 0)` and that of `K` is `(q 0; 0 q⁻¹)`. -/
abbrev genericMatrix :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[RatFunc ℚ]
      Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  Sl2Weyl.rootLatticeRep (genericParameter ℚ) 1
    (genericParameter_pow_sub_inv_ne_zero ℚ (d := 1) one_ne_zero)

/-- The matrix of the divided power `E^(r)` has entries in `ℤ[q, q⁻¹]`. -/
theorem genericMatrix_dividedPower_E (i : Fin 1) (r : ℕ) :
    genericMatrix (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1)) i)
        r) =
      (Sl2Weyl.EDiv (laurentUnit ℤ ℚ) 1 r).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [Sl2Weyl.map_EDiv, Sl2Weyl.EDiv_one_eq]
  exact (Sl2Weyl.rep_dividedPower_E _ _ _ 1 _ _ i r
      (qFactorial_genericParameter_pow_ne_zero ℚ ((CartanDatum.typeA 1).d_pos default).ne' r)).trans
    (Sl2Weyl.EDiv_one_eq _ r)

/-- The matrix of the divided power `F^(r)` has entries in `ℤ[q, q⁻¹]`. -/
theorem genericMatrix_dividedPower_F (i : Fin 1) (r : ℕ) :
    genericMatrix (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 1).d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1)) i)
        r) =
      (Sl2Weyl.FDiv (laurentUnit ℤ ℚ) 1 r).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [Sl2Weyl.map_FDiv, Sl2Weyl.FDiv_one_eq]
  exact (Sl2Weyl.rep_dividedPower_F _ _ _ 1 _ _ i r
      (qFactorial_genericParameter_pow_ne_zero ℚ ((CartanDatum.typeA 1).d_pos default).ne' r)).trans
    (Sl2Weyl.FDiv_one_eq _ r)

/-- The weights of the basis vectors on the root lattice, in the form used for the matrix of
`K_μ`. -/
theorem rootLatticeWeight_sub (μ : Fin 1 →₀ ℤ) (j : Fin 2) :
    Sl2Weyl.rootLatticeWeight (CartanDatum.typeA 1) 1 μ -
        ((j : ℕ) : ℤ) * (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing default μ =
      (1 - 2 * ((j : ℕ) : ℤ)) * μ 0 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
  have hμ : μ = Finsupp.single 0 (μ 0) :=
    Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  have hp : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 μ = 2 * μ 0 := by
    rw [hμ]
    simp [RootDatum.rootLattice, hd, hc, mul_comm]
  have hw : Sl2Weyl.rootLatticeWeight (CartanDatum.typeA 1) 1 μ = μ 0 := by
    simp [Sl2Weyl.rootLatticeWeight, hd]
  rw [hw, Fin.default_eq_zero, hp]
  ring

/-- The matrix of `K_μ` has entries in `ℤ[q, q⁻¹]`. -/
theorem genericMatrix_K (μ : Fin 1 →₀ ℤ) :
    genericMatrix (Uq.K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) μ) =
      (Matrix.diagonal fun j : Fin 2 =>
        ((laurentUnit ℤ ℚ ^ ((1 - 2 * ((j : ℕ) : ℤ)) * μ 0) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ)).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  refine (Sl2Weyl.rep_K _ _ _ 1 _ _ μ).trans
    ((Sl2Weyl.torus_eq_map _ _ _ 1 (laurentUnit ℤ ℚ) (map_laurentUnit ℤ ℚ) μ).trans ?_)
  simp only [rootLatticeWeight_sub]

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The natural representation of quantum `sl₂` with divided powers, at a unit `ζ` of a commutative
ring `B`, by two by two matrices over `B`: the specialisation of `genericMatrix`. -/
def naturalMatrix : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₐ[B]
    Matrix (Fin 2) (Fin 2) B :=
  RestrictedUq.matrixRep _ genericMatrix
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericMatrix_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericMatrix_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericMatrix_K μ).symm⟩) B ζ

/-- The value of `naturalMatrix` at the image of an element of the integral form. -/
theorem naturalMatrix_one_tmul
    (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (CartanDatum.typeA 1)))
    (N : Matrix (Fin 2) (Fin 2) (laurentSubalgebra ℤ ℚ))
    (h : genericMatrix x = N.map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))) :
    letI := specializationAlgebra B ζ
    naturalMatrix B ζ ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      N.map (algebraMap (laurentSubalgebra ℤ ℚ) B) :=
  RestrictedUq.matrixRep_one_tmul _ genericMatrix _ _ _ B ζ x N h

/-- The divided powers `E^(r)` act by the matrices `nat2E`: the identity, `(0 1; 0 0)`, and `0` for
`r ≥ 2`. -/
theorem naturalMatrix_E (i : Fin 1) (r : ℕ) :
    naturalMatrix B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r) =
      nat2E B r := by
  let := specializationAlgebra B ζ
  refine (naturalMatrix_one_tmul B ζ _ _ (genericMatrix_dividedPower_E i r)).trans ?_
  rw [Sl2Weyl.map_EDiv, Sl2Weyl.EDiv_one_eq]

/-- The divided powers `F^(r)` act by the matrices `nat2F`: the identity, `(0 0; 1 0)`, and `0` for
`r ≥ 2`. -/
theorem naturalMatrix_F (i : Fin 1) (r : ℕ) :
    naturalMatrix B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r) =
      nat2F B r := by
  let := specializationAlgebra B ζ
  refine (naturalMatrix_one_tmul B ζ _ _ (genericMatrix_dividedPower_F i r)).trans ?_
  rw [Sl2Weyl.map_FDiv, Sl2Weyl.FDiv_one_eq]

/-- The element `K_μ` acts by the diagonal matrix with entries `ζ ^ μ₀` and `ζ ^ (-μ₀)`, where `μ₀`
is the coefficient of the simple root in `μ`. -/
theorem naturalMatrix_K (μ : Fin 1 →₀ ℤ) :
    naturalMatrix B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ) =
      Matrix.diagonal fun j : Fin 2 => ((ζ ^ ((1 - 2 * ((j : ℕ) : ℤ)) * μ 0) : Bˣ) : B) := by
  let := specializationAlgebra B ζ
  refine (naturalMatrix_one_tmul B ζ _ _ (genericMatrix_K μ)).trans ?_
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  exact (map_val_zpow (laurentUnit ℤ ℚ) (algebraMap (laurentSubalgebra ℤ ℚ) B) _).trans
    (congrArg (fun u : Bˣ => ((u ^ ((1 - 2 * ((j : ℕ) : ℤ)) * μ 0) : Bˣ) : B))
      (map_specialization_laurentUnit B ζ))

/-- The action of quantum `sl₂` with divided powers on the column vectors of length two, given by
the matrices `naturalMatrix`. -/
def naturalAction : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ →ₐ[B]
    Module.End B (Fin 2 → B) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) B ≃ₐ[B] _).toAlgHom.comp (naturalMatrix B ζ)

/-- An element acts on column vectors by its matrix. -/
theorem naturalAction_apply (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ)
    (v : Fin 2 → B) : naturalAction B ζ u v = (naturalMatrix B ζ u).mulVec v :=
  rfl

/-- The divided powers `E^(r)` on `v₀`. -/
theorem naturalAction_E_zero (i : Fin 1) (r : ℕ) :
    naturalAction B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r)
      (Pi.single 0 1) = if r = 0 then Pi.single 0 1 else 0 := by
  rw [naturalAction_apply, naturalMatrix_E]
  rcases r with _ | _ | r <;> ext j <;> fin_cases j <;> simp [nat2E, Matrix.single]

/-- The divided powers `E^(r)` on `v₁`. -/
theorem naturalAction_E_one (i : Fin 1) (r : ℕ) :
    naturalAction B ζ (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r)
      (Pi.single 1 1) = if r = 0 then Pi.single 1 1 else if r = 1 then Pi.single 0 1 else 0 := by
  rw [naturalAction_apply, naturalMatrix_E]
  rcases r with _ | _ | r <;> ext j <;> fin_cases j <;> simp [nat2E, Matrix.single]

/-- The divided powers `F^(r)` on `v₀`. -/
theorem naturalAction_F_zero (i : Fin 1) (r : ℕ) :
    naturalAction B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r)
      (Pi.single 0 1) = if r = 0 then Pi.single 0 1 else if r = 1 then Pi.single 1 1 else 0 := by
  rw [naturalAction_apply, naturalMatrix_F]
  rcases r with _ | _ | r <;> ext j <;> fin_cases j <;> simp [nat2F, Matrix.single]

/-- The divided powers `F^(r)` on `v₁`. -/
theorem naturalAction_F_one (i : Fin 1) (r : ℕ) :
    naturalAction B ζ (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ i r)
      (Pi.single 1 1) = if r = 0 then Pi.single 1 1 else 0 := by
  rw [naturalAction_apply, naturalMatrix_F]
  rcases r with _ | _ | r <;> ext j <;> fin_cases j <;> simp [nat2F, Matrix.single]

/-- The element `K_μ` multiplies `v_j` by `ζ ^ ((1 - 2 j) μ₀)`. -/
theorem naturalAction_K (μ : Fin 1 →₀ ℤ) (j : Fin 2) :
    naturalAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ)
      (Pi.single j 1) = ((ζ ^ ((1 - 2 * ((j : ℕ) : ℤ)) * μ 0) : Bˣ) : B) • Pi.single j 1 := by
  rw [naturalAction_apply, naturalMatrix_K, Matrix.mulVec_single_one]
  ext l
  by_cases h : l = j
  · subst h
    simp
  · simp [h]

/-- The powers of `K_μ` multiply `v_j` by the powers of its eigenvalue. -/
theorem naturalAction_K_pow (μ : Fin 1 →₀ ℤ) (n : ℕ) (j : Fin 2) :
    naturalAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ μ ^ n)
      (Pi.single j 1) =
        ((ζ ^ ((1 - 2 * ((j : ℕ) : ℤ)) * μ 0) : Bˣ) : B) ^ n • Pi.single j 1 := by
  induction n with
  | zero => rw [pow_zero, map_one, pow_zero, one_smul, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, naturalAction_K, map_smul, ih, smul_smul,
      mul_comm, ← pow_succ]

end Published3.RestrictedSl2
