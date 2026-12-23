/-
Twists of the quantum group by sign characters of the lattice.
-/
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# Twists of `U_q(𝔤)` by sign characters

Let `s : Λ →+ ℤ` be an additive map on the lattice of a root datum.  The relations of
`QuantumGroup.Uq k q R` are preserved when `K_μ` is replaced by `(-1) ^ s μ • K_μ` and `E_i` by
`(-1) ^ s α_i • E_i`, the `F_i` being kept: this defines an algebra map `Uq.signAlgHom k q R s`
of `U_q(𝔤)` into itself.  Pulling a module back along it multiplies the action of the torus by
the sign character `μ ↦ (-1) ^ s μ`: a highest weight module of type `1` becomes one of another
type.

## Main definitions

* `QuantumGroup.Uq.signAlgHom`: the twist.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The twist of `U_q(𝔤)` by the sign character `μ ↦ (-1) ^ s μ` of the lattice, for an additive
map `s : Λ →+ ℤ`: the algebra map with `E_i ↦ (-1) ^ s α_i • E_i`, `F_i ↦ F_i` and
`K_μ ↦ (-1) ^ s μ • K_μ`. -/
noncomputable def signAlgHom (s : Λ →+ ℤ) : Uq k q R →ₐ[k] Uq k q R :=
  lift (fun i => (-1 : k) ^ s (R.root i) • E k q R i) (F k q R)
    (fun μ => (-1 : k) ^ s μ • K k q R μ)
    (by rw [map_zero, zpow_zero, one_smul, K_zero])
    (fun μ ν => by
      rw [smul_mul_smul_comm, K_mul_K, map_add, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)])
    (fun μ i => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, K_mul_E, smul_comm, mul_comm])
    (fun μ i => by rw [smul_mul_assoc, mul_smul_comm, K_mul_F, smul_comm])
    (fun i => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, E_mul_F_sub, map_neg, zpow_neg,
        ← inv_zpow, inv_neg_one, ← smul_sub, smul_comm])
    (fun i j hij => by rw [smul_mul_assoc, mul_smul_comm, E_mul_F_comm hij])
    (fun i j hij => by rw [qSerre_smul_smul, qSerre_E hij, smul_zero])
    (fun i j hij => qSerre_F hij)

variable {k q R}

/-- The twist multiplies `E_i` by the sign of the simple root `α_i`. -/
@[simp]
theorem signAlgHom_E (s : Λ →+ ℤ) (i : I) :
    signAlgHom k q R s (E k q R i) = (-1 : k) ^ s (R.root i) • E k q R i :=
  lift_E ..

/-- The twist fixes `F_i`. -/
@[simp]
theorem signAlgHom_F (s : Λ →+ ℤ) (i : I) : signAlgHom k q R s (F k q R i) = F k q R i :=
  lift_F ..

/-- The twist multiplies `K_μ` by the sign of `μ`. -/
@[simp]
theorem signAlgHom_K (s : Λ →+ ℤ) (μ : Λ) :
    signAlgHom k q R s (K k q R μ) = (-1 : k) ^ s μ • K k q R μ :=
  lift_K ..

end Uq

end QuantumGroup
