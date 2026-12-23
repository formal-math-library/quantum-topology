/-
The dual of the vector module of the restricted quantum group of type `A₂`.
-/
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.QuantumGroup.WeightDataDual

/-!
# The dual of the vector module of the restricted quantum group of type `A₂`

The second fundamental representation of quantum `sl₃`, the dual of the vector representation, is
the vector representation with the two simple roots exchanged (`Sl3Vector.dualRep`).  Like the
vector representation it sends Lusztig's integral form to matrices over `ℤ[X, X⁻¹]`, so it
specialises to a representation of the restricted quantum group at every unit `ζ` of every
commutative ring `B`:

* `Sl3Vector.restrictedDualRep B ζ`, `Sl3Vector.restrictedDualAction B ζ`: the matrix
  representation and the action on column vectors, with the values `restrictedDualRep_E`,
  `restrictedDualRep_F` (the matrices `WeightData.dual3E`, `WeightData.dual3F`),
  `restrictedDualRep_K` and `restrictedDualRep_kBinomial`; every generator acts as the
  generator of the other index acts on the vector module (`restrictedDualAction_E`,
  `restrictedDualAction_F`, `restrictedDualAction_K`);
* `Sl3Vector.weightSpace_restrictedDualAction`, `Sl3Vector.weightProj_restrictedDualAction`: its
  weight spaces are those of the vector module with the coordinates of the weight exchanged, and
  its weight projections are the coordinate projections `WeightData.dual3W`.
-/

namespace QuantumGroup

namespace Sl3Vector

open Matrix WeightData

section Generic

variable {k : Type*} [Field k] (q : kˣ) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)

/-- The Cartan matrix of type `A₂` is invariant under the exchange of the two indices. -/
theorem cartan_rev (i j : Fin 2) :
    CartanMatrix.A 2 i.rev j.rev = (CartanDatum.typeA 2).cartan i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The dual of the vector representation of quantum `𝔰𝔩₃`, the second fundamental
representation: the vector representation with the two simple roots exchanged, `E_i ↦
Sl3Vector.E i.rev`, `F_i ↦ Sl3Vector.F i.rev` and `K_i ↦ Sl3Vector.K q i.rev`. -/
noncomputable def dualRep :
    Uq k q (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
  Uq.liftRootLattice (fun i => E i.rev) (fun i => F i.rev)
    (fun i => ⟨K q i.rev, Kinv q i.rev, K_mul_Kinv q i.rev, Kinv_mul_K q i.rev⟩)
    (fun i j => Units.ext (K_mul_K_comm q i.rev j.rev))
    (fun i j => by
      rw [show q ^ (CartanDatum.typeA 2).d i = q from pow_one q]
      show K q i.rev * E j.rev * Kinv q i.rev = _
      rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one, cartan_rev])
    (fun i j => by
      rw [show q ^ (CartanDatum.typeA 2).d i = q from pow_one q]
      show K q i.rev * F j.rev * Kinv q i.rev = _
      rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one, cartan_rev])
    (fun i => by
      rw [show q ^ (CartanDatum.typeA 2).d i = q from pow_one q]
      show _ = _ • (K q i.rev - Kinv q i.rev)
      rw [← commutator, smul_smul, inv_mul_cancel₀ hq, one_smul])
    (fun i j hij => E_mul_F_of_ne (Fin.rev_injective.ne hij))
    (fun i j hij => by
      have hn : (CartanDatum.typeA 2).serreExp i j = 2 := by
        revert i j
        decide
      rw [hn]
      exact qSerre_two_eq_zero _ _ _ (E_mul_E_self i.rev) (E_mul_E_mul_E i.rev j.rev))
    (fun i j hij => by
      have hn : (CartanDatum.typeA 2).serreExp i j = 2 := by
        revert i j
        decide
      rw [hn]
      exact qSerre_two_eq_zero _ _ _ (F_mul_F_self i.rev) (F_mul_F_mul_F i.rev j.rev))

/-- The dual of the vector representation sends `E_i` to the matrix `Sl3Vector.E i.rev`. -/
@[simp]
theorem dualRep_E (i : Fin 2) : dualRep q hq (Uq.E k q _ i) = E i.rev :=
  Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i

/-- The dual of the vector representation sends `F_i` to the matrix `Sl3Vector.F i.rev`. -/
@[simp]
theorem dualRep_F (i : Fin 2) : dualRep q hq (Uq.F k q _ i) = F i.rev :=
  Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i

/-- The dual of the vector representation sends `K_i` to the matrix `Sl3Vector.K q i.rev`. -/
@[simp]
theorem dualRep_K (i : Fin 2) : dualRep q hq (Uq.K k q _ (Finsupp.single i 1)) = K q i.rev :=
  Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i

/-- The dual of the vector representation sends `K_μ` to the diagonal matrix of `K_μ'` in the
vector representation, where `μ'` is `μ` with its two coordinates exchanged. -/
theorem dualRep_K_eq_torus (μ : Fin 2 →₀ ℤ) :
    dualRep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) μ) =
      torus q (Finsupp.mapDomain Fin.rev μ) := by
  have hμ : μ ∈ AddSubgroup.closure (Set.range fun i : Fin 2 => Finsupp.single i (1 : ℤ)) := by
    rw [addSubgroup_closure_range_single_one]
    trivial
  induction hμ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [dualRep_K, Finsupp.mapDomain_single, torus_single]
  | zero => rw [Uq.K_zero, map_one, Finsupp.mapDomain_zero, torus_zero]
  | add x y _ _ hx hy => rw [← Uq.K_mul_K, map_mul, hx, hy, Finsupp.mapDomain_add, torus_add]
  | neg x _ hx =>
    have hneg : Finsupp.mapDomain Fin.rev (-x) = -Finsupp.mapDomain Fin.rev x :=
      map_neg (Finsupp.mapDomain.addMonoidHom Fin.rev) x
    have h1 : dualRep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x)) *
        torus q (Finsupp.mapDomain Fin.rev x) = 1 := by
      rw [← hx, ← map_mul, Uq.K_neg_mul_K, map_one]
    have h2 : torus q (Finsupp.mapDomain Fin.rev x) * torus q (-Finsupp.mapDomain Fin.rev x) =
        1 := by
      rw [← torus_add, add_neg_cancel, torus_zero]
    rw [hneg]
    calc dualRep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x))
        = dualRep q hq (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (-x)) *
            (torus q (Finsupp.mapDomain Fin.rev x) *
              torus q (-Finsupp.mapDomain Fin.rev x)) := by rw [h2, mul_one]
      _ = torus q (-Finsupp.mapDomain Fin.rev x) := by rw [← mul_assoc, h1, one_mul]

/-- The dual of the vector representation sends the binomial element `[K_i; c choose t]` to the
diagonal matrix of the Gaussian binomial coefficients `[⟨weight of y_j, α_i^∨⟩ + c choose t]`,
when `q` is not a root of unity: the weights are those of the vector representation with the two
coordinates exchanged. -/
theorem dualRep_kBinom (hv : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) (c : ℤ) (t : ℕ) :
    dualRep q hq (kBinom (q ^ (CartanDatum.typeA 2).d i)
        (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2))
          ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
        (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA 2))
          (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) c t) =
      Matrix.diagonal fun j =>
        qBinomialInt (q ^ (CartanDatum.typeA 2).d i) (weightCoord j i.rev + c) t := by
  have hd : q ^ (CartanDatum.typeA 2).d i = q := pow_one q
  have hr : (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := rfl
  have hneg : Finsupp.mapDomain Fin.rev (-Finsupp.single i (1 : ℤ)) =
      -Finsupp.single i.rev 1 := by
    rw [← Finsupp.single_neg, Finsupp.mapDomain_single, Finsupp.single_neg]
  rw [map_kBinom, dualRep_K_eq_torus, dualRep_K_eq_torus, hd, hr, hneg,
    Finsupp.mapDomain_single, torus, torus]
  simp only [torusExp_neg, torusExp_single]
  exact kBinom_diagonal hv (fun j => weightCoord j i.rev) c t

end Generic

section Restricted

/-- The dual of the vector representation of the generic quantum group of type `A₂`. -/
noncomputable abbrev genericDualRep :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) →ₐ[RatFunc ℚ]
      Matrix (Fin 3) (Fin 3) (RatFunc ℚ) :=
  dualRep (genericParameter ℚ) genericParameter_sub_inv_ne_zero

/-- The generic dual representation sends the divided power `E_i^(m)` to the matrix `dual3E`
over `ℤ[X, X⁻¹]`. -/
theorem genericDualRep_dividedPower_E (i : Fin 2) (m : ℕ) :
    genericDualRep (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)
        m) =
      (dual3E (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, dualRep_E, dividedPower_E, dual3E, map_nat3E]

/-- The generic dual representation sends the divided power `F_i^(m)` to the matrix `dual3F`
over `ℤ[X, X⁻¹]`. -/
theorem genericDualRep_dividedPower_F (i : Fin 2) (m : ℕ) :
    genericDualRep (dividedPowerB (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2)) i)
        m) =
      (dual3F (laurentSubalgebra ℤ ℚ) i m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, dualRep_F, dividedPower_F, dual3F, map_nat3F]

/-- The generic dual representation sends `K_μ` to a diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem genericDualRep_K (μ : Fin 2 →₀ ℤ) :
    genericDualRep (Uq.K (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 2)) μ) =
      (torus (laurentUnit ℤ ℚ) (Finsupp.mapDomain Fin.rev μ)).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [dualRep_K_eq_torus, map_torus, map_laurentUnit]

/-- The generic dual representation sends the binomial element `[K_i; c choose t]` to a
diagonal matrix over `ℤ[X, X⁻¹]`. -/
theorem genericDualRep_kBinom (i : Fin 2) (c : ℤ) (t : ℕ) :
    genericDualRep (kBinom (genericParameter ℚ ^ (CartanDatum.typeA 2).d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2))
          ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 2))
          (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) c t) =
      (Matrix.diagonal fun j => qBinomialInt (laurentUnit ℤ ℚ ^ (CartanDatum.typeA 2).d i)
        (weightCoord j i.rev + c) t).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [dualRep_kBinom _ _ (fun n hn => genericParameter_pow_ne_one ℚ hn),
    Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  rw [map_qBinomialInt, map_pow, map_laurentUnit]

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The dual of the vector representation of the restricted quantum group of type `A₂` at a unit
`ζ` of a commutative ring `B`, in matrices of size three over `B`: the specialisation of the dual
of the vector representation of the generic quantum group. -/
noncomputable def restrictedDualRep :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ →ₐ[B]
      Matrix (Fin 3) (Fin 3) B :=
  RestrictedUq.matrixRep _ genericDualRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericDualRep_K μ).symm⟩) B ζ

/-- The dual of the vector representation sends the divided power `E_i^(m)` to the matrix
`dual3E`. -/
theorem restrictedDualRep_E (i : Fin 2) (m : ℕ) :
    restrictedDualRep B ζ
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      dual3E B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericDualRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericDualRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, m, rfl⟩))⟩ (dual3E (laurentSubalgebra ℤ ℚ) i m)
    (genericDualRep_dividedPower_E i m)
  rw [dual3E, map_nat3E] at h
  exact h

/-- The dual of the vector representation sends the divided power `F_i^(m)` to the matrix
`dual3F`. -/
theorem restrictedDualRep_F (i : Fin 2) (m : ℕ) :
    restrictedDualRep B ζ
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      dual3F B i m := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericDualRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericDualRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, m, rfl⟩))⟩ (dual3F (laurentSubalgebra ℤ ℚ) i m)
    (genericDualRep_dividedPower_F i m)
  rw [dual3F, map_nat3F] at h
  exact h

/-- The dual of the vector representation sends `K_μ` to the diagonal matrix
`diag (ζ ^ μ₁, ζ ^ (μ₀ - μ₁), ζ ^ (-μ₀))`. -/
theorem restrictedDualRep_K (μ : Fin 2 →₀ ℤ) :
    restrictedDualRep B ζ
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ μ) =
      torus ζ (Finsupp.mapDomain Fin.rev μ) := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericDualRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericDualRep_K μ).symm⟩) B ζ
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩
    (torus (laurentUnit ℤ ℚ) (Finsupp.mapDomain Fin.rev μ)) (genericDualRep_K μ)
  rw [map_torus, map_specialization_laurentUnit B ζ] at h
  exact h

/-- The dual of the vector representation sends the binomial element `[K_i; c choose t]` to the
diagonal matrix of the Gaussian binomial coefficients `[⟨weight of y_j, α_i^∨⟩ + c choose t]` at
`ζ`. -/
theorem restrictedDualRep_kBinomial (i : Fin 2) (c : ℤ) (t : ℕ) :
    restrictedDualRep B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i c t) =
      Matrix.diagonal fun j =>
        qBinomialInt (ζ ^ (CartanDatum.typeA 2).d i) (weightCoord j i.rev + c) t := by
  have h := RestrictedUq.matrixRep_one_tmul _ genericDualRep
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_E i m).symm⟩)
    (fun i m => mem_integralMatrices.mpr ⟨_, (genericDualRep_dividedPower_F i m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericDualRep_K μ).symm⟩) B ζ
    ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA 2)) ℤ i
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl ((CartanDatum.typeA 2).d_pos i).ne') c
      t⟩ _ (genericDualRep_kBinom i c t)
  rw [Matrix.diagonal_map (map_zero _)] at h
  refine h.trans ?_
  congr 1
  funext j
  rw [map_qBinomialInt, map_pow, map_specialization_laurentUnit B ζ]

end Restricted

section Module

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The dual of the vector module of the restricted quantum group of type `A₂` at a unit `ζ` of a
commutative ring `B`, the second fundamental module: the action on the column vectors of length
three, with basis `y₀, y₁, y₂` of weights `(0, 1)`, `(1, -1)`, `(-1, 0)`. -/
noncomputable def restrictedDualAction :
    RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ →ₐ[B]
      Module.End B (Fin 3 → B) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) B ≃ₐ[B] Module.End B (Fin 3 → B)).toAlgHom.comp
    (restrictedDualRep B ζ)

/-- The action of the dual of the vector module is the multiplication of columns by the matrices
of the dual of the vector representation. -/
theorem restrictedDualAction_apply
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ) :
    restrictedDualAction B ζ u = Matrix.toLin' (restrictedDualRep B ζ u) :=
  rfl

/-- On the dual of the vector module the divided power `E_i^(m)` acts as `E_j^(m)` on the vector
module, `j` the other index. -/
theorem restrictedDualAction_E (i : Fin 2) (m : ℕ) :
    restrictedDualAction B ζ
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      restrictedAction B ζ
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i.rev m) := by
  rw [restrictedDualAction_apply, restrictedAction_apply, restrictedDualRep_E, restrictedRep_E,
    dual3E]

/-- On the dual of the vector module the divided power `F_i^(m)` acts as `F_j^(m)` on the vector
module, `j` the other index. -/
theorem restrictedDualAction_F (i : Fin 2) (m : ℕ) :
    restrictedDualAction B ζ
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i m) =
      restrictedAction B ζ
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i.rev m) := by
  rw [restrictedDualAction_apply, restrictedAction_apply, restrictedDualRep_F, restrictedRep_F,
    dual3F]

/-- On the dual of the vector module `K_μ` acts as `K_μ'` on the vector module, where `μ'` is
`μ` with its two coordinates exchanged. -/
theorem restrictedDualAction_K (μ : Fin 2 →₀ ℤ) :
    restrictedDualAction B ζ
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ μ) =
      restrictedAction B ζ
        (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
          (Finsupp.mapDomain Fin.rev μ)) := by
  rw [restrictedDualAction_apply, restrictedAction_apply, restrictedDualRep_K, restrictedRep_K]

/-- On the dual of the vector module `K_{α_i}` acts as `K_{α_j}` on the vector module, `j` the
other index. -/
theorem restrictedDualAction_K_root (i : Fin 2) :
    restrictedDualAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) =
      restrictedAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i.rev)) := by
  have hr : ∀ i : Fin 2,
      (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := fun _ => rfl
  rw [restrictedDualAction_apply, restrictedAction_apply, restrictedDualRep_K, restrictedRep_K,
    hr, hr, Finsupp.mapDomain_single]

/-- On the dual of the vector module `K_{α_i}⁻¹` acts as `K_{α_j}⁻¹` on the vector module, `j`
the other index. -/
theorem restrictedDualAction_K_neg_root (i : Fin 2) :
    restrictedDualAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)) =
      restrictedAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ
        (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i.rev)) := by
  have hr : ∀ i : Fin 2,
      (RootDatum.rootLattice (CartanDatum.typeA 2)).root i = Finsupp.single i 1 := fun _ => rfl
  rw [restrictedDualAction_K, hr, hr, ← Finsupp.single_neg, Finsupp.mapDomain_single,
    Finsupp.single_neg]

/-- The exponents of `K_μ` on the dual of the vector module of quantum `sl₃`: those of the vector
module, reversed and with the opposite sign. -/
theorem torusExp_mapDomain_rev (μ : Fin 2 →₀ ℤ) (a : Fin 3) :
    torusExp (Finsupp.mapDomain Fin.rev μ) a = -torusExp μ a.rev := by
  have h0 : (Finsupp.mapDomain Fin.rev μ) 0 = μ 1 :=
    Finsupp.mapDomain_apply Fin.rev_injective μ 1
  have h1 : (Finsupp.mapDomain Fin.rev μ) 1 = μ 0 :=
    Finsupp.mapDomain_apply Fin.rev_injective μ 0
  fin_cases a <;> simp [torusExp, h0, h1]

/-- `K_μ` multiplies the basis vector `e_a` of the dual of the vector module of quantum `sl₃` by
the inverse of its eigenvalue on the basis vector `e_{2 - a}` of the vector module. -/
theorem restrictedDualAction_K_single (μ : Fin 2 →₀ ℤ) (a : Fin 3) :
    restrictedDualAction B ζ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ μ)
        (Pi.single a 1) =
      (((ζ ^ torusExp μ a.rev)⁻¹ : Bˣ) : B) • Pi.single a 1 := by
  rw [restrictedDualAction_K, restrictedAction_K_single, torusExp_mapDomain_rev, zpow_neg]

/-- On the dual of the vector module the binomial element `[K_i; c choose t]` acts as
`[K_j; c choose t]` on the vector module, `j` the other index. -/
theorem restrictedDualAction_kBinomial (i : Fin 2) (c : ℤ) (t : ℕ) :
    restrictedDualAction B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i c t) =
      restrictedAction B ζ
        (RestrictedUq.kBinomial (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ i.rev c t) := by
  rw [restrictedDualAction_apply, restrictedAction_apply, restrictedDualRep_kBinomial,
    restrictedRep_kBinomial]
  rfl

/-- The weight spaces of the dual of the vector module are those of the vector module, with the
two coordinates of the weight exchanged. -/
theorem weightSpace_restrictedDualAction (x : Fin 2 → ℤ) :
    RestrictedUq.weightSpace (restrictedDualAction B ζ) x =
      RestrictedUq.weightSpace (restrictedAction B ζ) (x ∘ Fin.rev) := by
  ext v
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h i.rev
    rw [restrictedDualAction_K_root, Fin.rev_rev] at h1
    refine ⟨h1, fun t => ?_⟩
    have h3 := h2 t
    rw [restrictedDualAction_kBinomial, Fin.rev_rev] at h3
    exact h3
  · intro h i
    obtain ⟨h1, h2⟩ := h i.rev
    have e : (x ∘ Fin.rev) i.rev = x i := by rw [Function.comp_apply, Fin.rev_rev]
    have hd : (CartanDatum.typeA 2).d i.rev = (CartanDatum.typeA 2).d i := rfl
    refine ⟨?_, fun t => ?_⟩
    · rw [restrictedDualAction_K_root]
      rw [e, hd] at h1
      exact h1
    · rw [restrictedDualAction_kBinomial]
      have h3 := h2 t
      rw [e, hd] at h3
      exact h3

/-- The coordinate projection `dual3W` maps into the weight space of the dual. -/
theorem toLin'_dual3W_mem_weightSpace (y : Fin 2 → ℤ) (w : Fin 3 → B) :
    Matrix.toLin' (dual3W B y) w ∈ RestrictedUq.weightSpace (restrictedDualAction B ζ) y := by
  rw [weightSpace_restrictedDualAction]
  exact toLin'_nat3W_mem_weightSpace B ζ (y ∘ Fin.rev) w

/-- The coordinate projection `dual3W` fixes the weight space of the dual. -/
theorem toLin'_dual3W_of_mem_weightSpace (y : Fin 2 → ℤ) (w : Fin 3 → B)
    (hw : w ∈ RestrictedUq.weightSpace (restrictedDualAction B ζ) y) :
    Matrix.toLin' (dual3W B y) w = w := by
  rw [weightSpace_restrictedDualAction] at hw
  exact toLin'_nat3W_of_mem_weightSpace B ζ (y ∘ Fin.rev) w hw

/-- Exchanging the two coordinates of a weight is injective. -/
theorem comp_rev_injective : Function.Injective fun y : Fin 2 → ℤ => y ∘ Fin.rev := by
  intro y z h
  funext j
  simpa using congrFun h j.rev

/-- The coordinate projections `dual3W` of different weights are orthogonal. -/
theorem toLin'_dual3W_toLin'_dual3W_of_ne (y z : Fin 2 → ℤ) (h : z ≠ y) (w : Fin 3 → B) :
    Matrix.toLin' (dual3W B y) (Matrix.toLin' (dual3W B z) w) = 0 :=
  toLin'_nat3W_toLin'_nat3W_of_ne B (y ∘ Fin.rev) (z ∘ Fin.rev)
    (fun hc => h (comp_rev_injective hc)) w

/-- The coordinate projections `dual3W` of the three weights of the dual add up to the
identity. -/
theorem sum_toLin'_dual3W (w : Fin 3 → B) :
    ∑ z ∈ nat3Weights.image (fun y : Fin 2 → ℤ => y ∘ Fin.rev),
      Matrix.toLin' (dual3W B z) w = w := by
  rw [Finset.sum_image fun _ _ _ _ h => comp_rev_injective h]
  have hrev : ∀ μ : Fin 2 → ℤ, (μ ∘ Fin.rev) ∘ Fin.rev = μ := fun μ => by
    funext j
    simp
  simp only [dual3W, hrev]
  exact sum_toLin'_nat3W B w

/-- Every weight space of the dual of the vector module is complementary to the span of the
others. -/
theorem isCompl_weightSpace_dual (y : Fin 2 → ℤ) :
    IsCompl (RestrictedUq.weightSpace (restrictedDualAction B ζ) y)
      (⨆ z : {z : Fin 2 → ℤ // z ≠ y},
        RestrictedUq.weightSpace (restrictedDualAction B ζ) z) :=
  isCompl_iSup_of_projections
    (fun y => RestrictedUq.weightSpace (restrictedDualAction B ζ) y)
    (fun y => Matrix.toLin' (dual3W B y)) (nat3Weights.image fun y : Fin 2 → ℤ => y ∘ Fin.rev)
    (toLin'_dual3W_mem_weightSpace B ζ) (toLin'_dual3W_of_mem_weightSpace B ζ)
    (toLin'_dual3W_toLin'_dual3W_of_ne B) (sum_toLin'_dual3W B) y

/-- The weight projections of the dual of the vector module are the coordinate projections
`dual3W`. -/
theorem weightProj_restrictedDualAction (y : Fin 2 → ℤ) :
    RestrictedUq.weightProj (restrictedDualAction B ζ) y = Matrix.toLin' (dual3W B y) := by
  rw [RestrictedUq.weightProj, dif_pos (isCompl_weightSpace_dual B ζ y)]
  exact projection_eq_of_projections
    (fun y => RestrictedUq.weightSpace (restrictedDualAction B ζ) y)
    (fun y => Matrix.toLin' (dual3W B y)) (nat3Weights.image fun y : Fin 2 → ℤ => y ∘ Fin.rev)
    (toLin'_dual3W_mem_weightSpace B ζ) (toLin'_dual3W_of_mem_weightSpace B ζ)
    (toLin'_dual3W_toLin'_dual3W_of_ne B) (sum_toLin'_dual3W B) y _

end Module

end Sl3Vector

end QuantumGroup
