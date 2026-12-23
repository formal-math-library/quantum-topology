/-
The algebra maps of a quantum group that rescale the Chevalley generators.
-/
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# Rescaling the Chevalley generators of a quantum group

The Drinfeld–Jimbo relations are homogeneous for the grading by the root lattice.  So for every
family of units `c i` there is an algebra map of the quantum group with `E_i ↦ c_i E_i`,
`F_i ↦ c_i⁻¹ F_i` and `K_μ ↦ K_μ`, and these maps compose like the families.

## Main definitions and results

* `Published3.QuantumGroup.rescaleHom`: the algebra map.
* `Published3.QuantumGroup.rescaleHom_comp`: composition.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

/-- The algebra map of the quantum group with `E_i ↦ c_i E_i`, `F_i ↦ c_i⁻¹ F_i` and `K_μ ↦ K_μ`,
for a family of units `c i` of the ground field. -/
def rescaleHom (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)
    (c : I → kˣ) : Uq k q R →ₐ[k] Uq k q R :=
  lift (fun i => (c i : k) • E k q R i) (fun i => ((c i)⁻¹ : k) • F k q R i) (K k q R) K_zero
    K_mul_K
    (fun μ i => by rw [mul_smul_comm, K_mul_E, smul_mul_assoc, smul_comm])
    (fun μ i => by rw [mul_smul_comm, K_mul_F, smul_mul_assoc, smul_comm])
    (fun i => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((c i : k)⁻¹),
        mul_inv_cancel₀ (c i).ne_zero, one_smul, one_smul, E_mul_F_sub])
    (fun i j hij => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((c j : k)⁻¹), E_mul_F_comm hij])
    (fun i j hij => by rw [qSerre_smul_smul, qSerre_E hij, smul_zero])
    (fun i j hij => by rw [qSerre_smul_smul, qSerre_F hij, smul_zero])

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} (c c' : I → kˣ)

/-- The rescaling sends `E_i` to `c_i E_i`. -/
@[simp]
theorem rescaleHom_E (i : I) : rescaleHom k q R c (E k q R i) = (c i : k) • E k q R i :=
  lift_E ..

/-- The rescaling sends `F_i` to `c_i⁻¹ F_i`. -/
@[simp]
theorem rescaleHom_F (i : I) : rescaleHom k q R c (F k q R i) = ((c i)⁻¹ : k) • F k q R i :=
  lift_F ..

/-- The rescaling fixes `K_μ`. -/
@[simp]
theorem rescaleHom_K (μ : Λ) : rescaleHom k q R c (K k q R μ) = K k q R μ :=
  lift_K ..

/-- The rescaling by `c` after that by `c'` is the rescaling by `c c'`. -/
theorem rescaleHom_comp :
    (rescaleHom k q R c).comp (rescaleHom k q R c') = rescaleHom k q R (c * c') := by
  refine hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_)
  · rw [AlgHom.comp_apply, rescaleHom_E, map_smul, rescaleHom_E, rescaleHom_E, smul_smul,
      mul_comm, Pi.mul_apply, Units.val_mul]
  · rw [AlgHom.comp_apply, rescaleHom_F, map_smul, rescaleHom_F, rescaleHom_F, smul_smul,
      mul_comm, Pi.mul_apply, Units.val_mul, mul_inv]
  · simp

/-- The rescaling by the family `1` is the identity. -/
theorem rescaleHom_one : rescaleHom k q R (1 : I → kˣ) = AlgHom.id k (Uq k q R) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_) <;> simp

/-- The rescalings by `c` and by `c⁻¹` are inverse to each other. -/
theorem rescaleHom_comp_inv :
    (rescaleHom k q R c).comp (rescaleHom k q R c⁻¹) = AlgHom.id k (Uq k q R) := by
  rw [rescaleHom_comp, mul_inv_cancel, rescaleHom_one]

/-- The rescalings by `c⁻¹` and by `c` are inverse to each other. -/
theorem rescaleHom_inv_comp :
    (rescaleHom k q R c⁻¹).comp (rescaleHom k q R c) = AlgHom.id k (Uq k q R) := by
  rw [rescaleHom_comp, inv_mul_cancel, rescaleHom_one]

end Published3.QuantumGroup

end
