/-
Matrix representations of the generic quantum group with entries in the Laurent polynomials, and
their specialisations: matrix representations of the restricted quantum group.
-/
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.Tilting.IntegralLattice

/-!
# Specialisation of integral matrix representations

Let `φ` be a matrix representation of the generic quantum group over `ℚ(X)` that sends the
divided powers `E_i^(m)`, `F_i^(m)` and the `K_μ` to matrices with entries in `A = ℤ[X, X⁻¹]`.

* `QuantumGroup.Uq.integralRep`: the induced algebra map from Lusztig's integral form to the
  matrices over `A` (for any subring `A` of a field and the integral form over `A`).
* `QuantumGroup.baseChangeMatrix`: the base change `B ⊗_A S → M_n(B)` of a matrix representation
  `S → M_n(A)`.
* `QuantumGroup.RestrictedUq.matrixRep`: the specialisation of `φ` at a unit `ζ` of a commutative
  ring `B`, a matrix representation over `B` of the restricted quantum group at `ζ`; it sends
  `1 ⊗ x` to the image in `B` of the matrix over `A` of `x`
  (`QuantumGroup.RestrictedUq.matrixRep_one_tmul`).
-/

namespace QuantumGroup

open TensorProduct

section Integral

variable {A : Type*} [CommRing A] {k : Type*} [Field k] [Algebra A k] {q : kˣ}
variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {n : Type*} [Fintype n] [DecidableEq n]

variable (A k n) in
/-- The square matrices over `k` whose entries come from `A`. -/
abbrev integralMatrices : Subalgebra A (Matrix n n k) :=
  (AlgHom.mapMatrix (Algebra.ofId A k) : Matrix n n A →ₐ[A] Matrix n n k).range

theorem mem_integralMatrices {M : Matrix n n k} :
    M ∈ integralMatrices A k n ↔ ∃ N : Matrix n n A, N.map (algebraMap A k) = M :=
  Iff.rfl

/-- A matrix representation of the quantum group that sends the divided powers and the `K_μ` to
matrices with entries from `A` sends the whole integral form over `A` to such matrices. -/
theorem Uq.map_mem_integralMatrices (φ : Uq k q R →ₐ[k] Matrix n n k)
    (hE : ∀ i m, φ (dividedPowerB (q ^ C.d i) (Uq.E k q R i) m) ∈ integralMatrices A k n)
    (hF : ∀ i m, φ (dividedPowerB (q ^ C.d i) (Uq.F k q R i) m) ∈ integralMatrices A k n)
    (hK : ∀ μ, φ (Uq.K k q R μ) ∈ integralMatrices A k n)
    {x : Uq k q R} (hx : x ∈ Uq.lusztigFormOver A q R) : φ x ∈ integralMatrices A k n := by
  have h : Uq.lusztigFormOver A q R ≤ (integralMatrices A k n).comap (φ.restrictScalars A) := by
    refine Algebra.adjoin_le ?_
    rintro y ((⟨i, m, rfl⟩ | ⟨i, m, rfl⟩) | ⟨μ, rfl⟩)
    · exact hE i m
    · exact hF i m
    · exact hK μ
  exact h hx

section Rep

variable (hinj : Function.Injective (algebraMap A k)) (φ : Uq k q R →ₐ[k] Matrix n n k)
    (hE : ∀ i m, φ (dividedPowerB (q ^ C.d i) (Uq.E k q R i) m) ∈ integralMatrices A k n)
    (hF : ∀ i m, φ (dividedPowerB (q ^ C.d i) (Uq.F k q R i) m) ∈ integralMatrices A k n)
    (hK : ∀ μ, φ (Uq.K k q R μ) ∈ integralMatrices A k n)

/-- A matrix representation of the quantum group that sends the divided powers and the `K_μ` to
matrices with entries from a subring `A` of the field, restricted to the integral form over `A`:
an algebra map from the integral form to the matrices over `A`. -/
noncomputable def Uq.integralRep : Uq.lusztigFormOver A q R →ₐ[A] Matrix n n A :=
  (AlgEquiv.ofInjective (AlgHom.mapMatrix (Algebra.ofId A k) : Matrix n n A →ₐ[A] Matrix n n k)
      (Matrix.map_injective hinj)).symm.toAlgHom.comp
    (((φ.restrictScalars A).comp (Uq.lusztigFormOver A q R).val).codRestrict
      (integralMatrices A k n) fun x => Uq.map_mem_integralMatrices φ hE hF hK x.2)

/-- The integral form of a matrix representation gives back the representation. -/
theorem Uq.map_integralRep (x : Uq.lusztigFormOver A q R) :
    (Uq.integralRep hinj φ hE hF hK x).map (algebraMap A k) = φ x := by
  have h := AlgEquiv.apply_symm_apply
    (AlgEquiv.ofInjective (AlgHom.mapMatrix (Algebra.ofId A k) : Matrix n n A →ₐ[A] Matrix n n k)
      (Matrix.map_injective hinj))
    ((((φ.restrictScalars A).comp (Uq.lusztigFormOver A q R).val).codRestrict
      (integralMatrices A k n) fun x => Uq.map_mem_integralMatrices φ hE hF hK x.2) x)
  exact congrArg Subtype.val h

/-- The value of the integral form of a matrix representation at `x` is the matrix over `A`
that maps to the value of the representation. -/
theorem Uq.integralRep_eq {x : Uq.lusztigFormOver A q R} {N : Matrix n n A}
    (h : φ x = N.map (algebraMap A k)) : Uq.integralRep hinj φ hE hF hK x = N :=
  Matrix.map_injective hinj ((Uq.map_integralRep hinj φ hE hF hK x).trans h)

end Rep

end Integral

section BaseChange

variable (A B S : Type*) [CommRing A] [CommRing B] [Algebra A B] [Ring S] [Algebra A S]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- The base change of a matrix representation over `A` of an `A`-algebra `S`: the algebra map
from `B ⊗_A S` to the matrices over `B` that sends `b ⊗ s` to `b` times the image of the matrix
of `s`. -/
noncomputable def baseChangeMatrix (g : S →ₐ[A] Matrix n n A) : B ⊗[A] S →ₐ[B] Matrix n n B :=
  Algebra.TensorProduct.lift (Algebra.ofId B (Matrix n n B))
    ((AlgHom.mapMatrix (Algebra.ofId A B)).comp g)
    (fun b _ => Algebra.commute_algebraMap_left b _)

variable {A B S}

/-- The base change of a matrix representation sends `b ⊗ s` to `b` times the image of the
matrix of `s`. -/
theorem baseChangeMatrix_tmul (g : S →ₐ[A] Matrix n n A) (b : B) (s : S) :
    baseChangeMatrix A B S g (b ⊗ₜ[A] s) = b • (g s).map (algebraMap A B) := by
  have h := Algebra.TensorProduct.lift_tmul (Algebra.ofId B (Matrix n n B))
    ((AlgHom.mapMatrix (Algebra.ofId A B)).comp g)
    (fun b _ => Algebra.commute_algebraMap_left b _) b s
  refine h.trans ?_
  rw [Algebra.ofId_apply, AlgHom.comp_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  rfl

end BaseChange

section Restricted

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable {n : Type*} [Fintype n] [DecidableEq n]
variable (φ : Uq (RatFunc ℚ) (genericParameter ℚ) R →ₐ[RatFunc ℚ] Matrix n n (RatFunc ℚ))
  (hE : ∀ i m, φ (dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) m) ∈
      integralMatrices (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) n)
  (hF : ∀ i m, φ (dividedPowerB (genericParameter ℚ ^ C.d i)
    (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) m) ∈
      integralMatrices (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) n)
  (hK : ∀ μ, φ (Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) ∈
    integralMatrices (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) n)
variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The specialisation at a unit `ζ` of a commutative ring `B` of a matrix representation of the
generic quantum group that sends the divided powers and the `K_μ` to matrices over
`ℤ[X, X⁻¹]`: a matrix representation over `B` of the restricted quantum group at `ζ`. -/
noncomputable def RestrictedUq.matrixRep : RestrictedUq R B ζ →ₐ[B] Matrix n n B :=
  letI := specializationAlgebra B ζ
  (baseChangeMatrix (laurentSubalgebra ℤ ℚ) B (Uq.lusztigForm ℤ ℚ R)
    (Uq.integralRep (algebraMap_laurentSubalgebra_injective ℤ ℚ) φ hE hF hK) :
    B ⊗[laurentSubalgebra ℤ ℚ] (Uq.lusztigForm ℤ ℚ R) →ₐ[B] Matrix n n B)

/-- The specialised representation sends `1 ⊗ x` to the image in `B` of the matrix over
`ℤ[X, X⁻¹]` of `x`. -/
theorem RestrictedUq.matrixRep_one_tmul (x : Uq.lusztigForm ℤ ℚ R)
    (N : Matrix n n (laurentSubalgebra ℤ ℚ))
    (h : φ x = N.map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))) :
    letI := specializationAlgebra B ζ
    RestrictedUq.matrixRep R φ hE hF hK B ζ ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x) =
      N.map (algebraMap (laurentSubalgebra ℤ ℚ) B) := by
  let := specializationAlgebra B ζ
  have h1 := baseChangeMatrix_tmul (B := B)
    (Uq.integralRep (algebraMap_laurentSubalgebra_injective ℤ ℚ) φ hE hF hK) 1 x
  rw [one_smul, Uq.integralRep_eq (algebraMap_laurentSubalgebra_injective ℤ ℚ) φ hE hF hK h] at h1
  exact h1

end Restricted

end QuantumGroup
