/-
Change of the ground field of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer

/-!
# Change of the ground field of `U_q(𝔤)`

A homomorphism of fields `σ : K₀ → K` that sends a unit `q₀` to `q` induces a ring homomorphism
`U_{q₀}(𝔤)_{K₀} → U_q(𝔤)_K` that is semilinear over `σ` and preserves the generators: the
defining relations over `K₀` at `q₀` are carried by `σ` to those over `K` at `q`.

## Main definitions

* `QuantumGroup.Uq.fieldChange σ q₀ q R hq`: the ring homomorphism.

## Main statements

* `QuantumGroup.Uq.fieldChange_E`, `QuantumGroup.Uq.fieldChange_F`, `QuantumGroup.Uq.fieldChange_K`:
  it preserves the generators.
* `QuantumGroup.Uq.fieldChange_smul`: it is semilinear over `σ`.
-/

namespace QuantumGroup

namespace Uq

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {K₀ K : Type*} [Field K₀] [Field K]
  (σ : K₀ →+* K) (q₀ : K₀ˣ) (q : Kˣ) (R : LatticeDatum C Λ)

/-- The ring homomorphism from the quantum group over a field `K₀` at `q₀` to the quantum group
over a field `K` at `q` induced by a homomorphism of fields `σ : K₀ → K` with `σ q₀ = q`: it
sends the generators `E i`, `F i`, `K μ` to the generators of the same names. -/
noncomputable def fieldChange (hq : Units.map (σ : K₀ →* K) q₀ = q) : Uq K₀ q₀ R →+* Uq K q R :=
  letI : Algebra K₀ K := σ.toAlgebra
  have hsmul : ∀ (r : K₀) (x : Uq K q R), r • x = σ r • x := fun r x =>
    (algebraMap_smul K r x).symm
  have hpow : ∀ n : ℤ, σ ((q₀ ^ n : K₀ˣ) : K₀) = ((q ^ n : Kˣ) : K) := fun n => by
    rw [← hq, ← map_zpow]
    rfl
  have hpow' : ∀ d : ℕ, Units.map (algebraMap K₀ K).toMonoidHom (q₀ ^ d) = q ^ d := fun d => by
    rw [← hq, map_pow]
    rfl
  (Uq.lift (k := K₀) (q := q₀) (R := R) (B := Uq K q R) (E K q R) (F K q R) (Uq.K K q R)
    K_zero K_mul_K
    (fun μ i => by rw [hsmul, hpow, K_mul_E])
    (fun μ i => by rw [hsmul, hpow, K_mul_F])
    (fun i => by
      have h1 : σ ((q₀ ^ C.d i : K₀ˣ) : K₀) = ((q ^ C.d i : Kˣ) : K) := by
        rw [← hq, ← map_pow]
        rfl
      have h2 : σ (((q₀ ^ C.d i)⁻¹ : K₀ˣ) : K₀) = (((q ^ C.d i)⁻¹ : Kˣ) : K) := by
        rw [← hq, ← map_pow, ← map_inv]
        rfl
      rw [hsmul, map_inv₀, map_sub, h1, h2, E_mul_F_sub])
    (fun i j hij => E_mul_F_comm hij)
    (fun i j hij => by rw [← qSerre_units_map (K := K), hpow', qSerre_E hij])
    (fun i j hij => by rw [← qSerre_units_map (K := K), hpow', qSerre_F hij])).toRingHom

variable {σ q₀ q R}

/-- The change of the ground field sends `E i` to `E i`. -/
@[simp]
theorem fieldChange_E (hq : Units.map (σ : K₀ →* K) q₀ = q) (i : I) :
    fieldChange σ q₀ q R hq (E K₀ q₀ R i) = E K q R i := by
  let : Algebra K₀ K := σ.toAlgebra
  exact lift_E ..

/-- The change of the ground field sends `F i` to `F i`. -/
@[simp]
theorem fieldChange_F (hq : Units.map (σ : K₀ →* K) q₀ = q) (i : I) :
    fieldChange σ q₀ q R hq (F K₀ q₀ R i) = F K q R i := by
  let : Algebra K₀ K := σ.toAlgebra
  exact lift_F ..

/-- The change of the ground field sends `K μ` to `K μ`. -/
@[simp]
theorem fieldChange_K (hq : Units.map (σ : K₀ →* K) q₀ = q) (μ : Λ) :
    fieldChange σ q₀ q R hq (Uq.K K₀ q₀ R μ) = Uq.K K q R μ := by
  let : Algebra K₀ K := σ.toAlgebra
  exact lift_K ..

/-- The change of the ground field is semilinear over the homomorphism of fields. -/
theorem fieldChange_smul (hq : Units.map (σ : K₀ →* K) q₀ = q) (r : K₀) (x : Uq K₀ q₀ R) :
    fieldChange σ q₀ q R hq (r • x) = σ r • fieldChange σ q₀ q R hq x := by
  let : Algebra K₀ K := σ.toAlgebra
  have h : ∀ (φ : Uq K₀ q₀ R →ₐ[K₀] Uq K q R), φ (r • x) = σ r • φ x := fun φ => by
    rw [map_smul]
    exact (algebraMap_smul K r (φ x)).symm
  exact h _

end Uq

end QuantumGroup
