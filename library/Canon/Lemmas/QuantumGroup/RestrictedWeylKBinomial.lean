/-
Lusztig's binomial elements on the Weyl modules of the restricted quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.Sl2Lattice

/-!
# The binomial elements `[K; c choose t]` on the Weyl modules of restricted quantum `sl₂`

On the Weyl module of highest weight `n` the binomial element `[K; c choose t]` acts on the
vector `e_j` of weight `n - 2 j` by the Gaussian binomial coefficient `[n - 2 j + c choose t]`
with integer upper argument `m = n - 2 j + c`: it is `[m choose t]` for `m ≥ 0` and
`(-1) ^ t [t - m - 1 choose t]` for `m < 0`.  This holds over the field for a parameter that is
not a root of unity (`Sl2Weyl.rep_kBinom`), hence over the coefficient ring
(`Sl2Weyl.integralRep_kBinom`), in every base change (`Sl2Weyl.baseChangeRep_kBinom`) and so in
the restricted quantum group at every parameter (`RestrictedUq.weylRep_kBinomial`).
-/

namespace QuantumGroup

namespace Sl2Weyl

open TensorProduct

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {wt : Λ →+ ℤ} {n : ℕ}
variable {hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0}
  {hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)}
variable {R₀ : Type*} [CommRing R₀] [Algebra R₀ k] {T : Subalgebra R₀ k}
  {hq : (q : k) ∈ T} {hq' : ((q⁻¹ : kˣ) : k) ∈ T}

/-- Over the coefficient ring, the binomial element `[K; c choose t]` acts on the Weyl module by
the diagonal matrix of the Gaussian binomial coefficients `[n - 2 j + c choose t]`, with integer
upper argument, when `q` is not a root of unity. -/
theorem integralRep_kBinom (hq1 : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : ℤ) (t : ℕ) (h) :
    integralRep q R wt n hv hwt T hq hq'
        ⟨kBinom (q ^ C.d default) (Uq.K k q R (R.root default))
          (Uq.K k q R (-R.root default)) c t, h⟩ =
      Matrix.diagonal fun j : Fin (n + 1) =>
        if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial (unitOfMem q T hq hq' ^ C.d default)
            ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t * qBinomial (unitOfMem q T hq hq' ^ C.d default)
          ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t := by
  apply matrixIncl_injective T
  rw [matrixIncl_integralRep, rep_kBinom hq1, matrixIncl_eq_map,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  split_ifs
  · exact (coe_qBinomial_unitOfMem q T hq hq' _ _ _).symm
  · rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    exact (coe_qBinomial_unitOfMem q T hq hq' _ _ _).symm

variable {B : Type*} [CommRing B] [Algebra T B]

/-- In the base change of the Weyl module, `1 ⊗ [K; c choose t]` acts by the diagonal matrix of
the Gaussian binomial coefficients `[n - 2 j + c choose t]`, with integer upper argument, at the
image of `q_i`. -/
theorem baseChangeRep_kBinom (hq1 : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : ℤ) (t : ℕ) (h) :
    baseChangeRep q R wt n hv hwt T hq hq' B
        (1 ⊗ₜ ⟨kBinom (q ^ C.d default) (Uq.K k q R (R.root default))
          (Uq.K k q R (-R.root default)) c t, h⟩) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial (Units.map ((algebraMap T B : T →+* B) : T →* B) (unitOfMem q T hq hq') ^
            C.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t *
          qBinomial (Units.map ((algebraMap T B : T →+* B) : T →* B) (unitOfMem q T hq hq') ^
            C.d default) ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t := by
  rw [baseChangeRep_one_tmul, integralRep_kBinom hq1, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  split_ifs
  · rw [map_qBinomial, map_pow]
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, map_pow]

end Sl2Weyl

namespace RestrictedUq

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- On the Weyl module of highest weight `n` at `ζ` the binomial element `[K_α; c choose t]`
acts on the vector `e_j` of weight `m = n - 2 j` by the Gaussian binomial coefficient
`[m + c choose t]` at `ζ`, with integer upper argument: `[m + c choose t]` for `m + c ≥ 0` and
`(-1) ^ t [t - (m + c) - 1 choose t]` for `m + c < 0`. -/
theorem weylRep_kBinomial (n : ℕ) (c : ℤ) (t : ℕ) :
    weylRep B ζ n (kBinomial (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ 0 c t) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t * qBinomial ζ ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t := by
  let _ := specializationAlgebra B ζ
  have h := Sl2Weyl.baseChangeRep_kBinom (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B)
    (fun m hm h1 => hm (Int.natCast_inj.mp (ratFuncX_zpow_eq_one (m : ℤ)
      (by rw [zpow_natCast]; exact h1)))) c t
    (Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) ℤ 0
      (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl
        ((CartanDatum.typeA 1).d_pos 0).ne') c t)
  rw [map_unitOfMem_genericParameter B ζ] at h
  refine h.trans ?_
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  simp only [hd, pow_one]

end RestrictedUq

end QuantumGroup
