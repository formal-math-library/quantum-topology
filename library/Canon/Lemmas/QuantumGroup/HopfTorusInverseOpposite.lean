/-
The co-opposite of the coproduct of the quantum group with the torus inverted.
-/
import Canon.QuantumGroup.CoOpposite
import Canon.Lemmas.QuantumGroup.HopfTorusInverse

/-!
# The coproduct of `U_q(𝔤)` with `Δ E_i = E_i ⊗ 1 + K_{-α_i} ⊗ E_i`

The coproduct `Uq.comulInv` of `Canon.Lemmas.QuantumGroup.HopfTorusInverse`, followed by the
exchange of the two tensor factors, is a fourth comultiplication on `QuantumGroup.Uq k q R`:

* `Δ E_i = E_i ⊗ 1 + K_{-α_i} ⊗ E_i`, `Δ F_i = F_i ⊗ K_{α_i} + 1 ⊗ F_i`, `Δ K_λ = K_λ ⊗ K_λ`;
* `S E_i = -K_{α_i} E_i`, `S F_i = -F_i K_{-α_i}`, `S K_λ = K_{-λ}`;

the counit is the same.  It is that of `Uq.bialgebraCop` with `K_{α_i}` and `K_{-α_i}`
exchanged.

## Main results

* `Uq.comulInvOp`, `Uq.antipodeInvOp`: this comultiplication and its antipode, with their
  values on the generators.
* `Uq.bialgebraInvOp`: the bialgebra structure.
* `Uq.antipodeInvOp_left`, `Uq.antipodeInvOp_right`: the two antipode identities.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The algebra map from `U_q(𝔤)` to its opposite algebra with the values `-K_{α_i} E_i`,
`-F_i K_{-α_i}` and `K_{-λ}` on the generators: the antipode `Uq.antipodeInv` conjugated by
the Chevalley involution. -/
noncomputable def antipodeInvOp : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  (AlgHom.op (chevalleyHom k q R)).comp ((antipodeInv k q R).comp (chevalleyHom k q R))

/-- The comultiplication with `Δ E_i = E_i ⊗ 1 + K_{-α_i} ⊗ E_i` and
`Δ F_i = F_i ⊗ K_{α_i} + 1 ⊗ F_i`: `Uq.comulInv` followed by the exchange of the two tensor
factors. -/
noncomputable def comulInvOp : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)).toAlgHom.comp (comulInv k q R)

/-- The value of `antipodeInvOp` on `E_i`. -/
theorem antipodeInvOp_E (i : I) :
    antipodeInvOp k q R (E k q R i) = MulOpposite.op (-(K k q R (R.root i) * E k q R i)) := by
  simp [antipodeInvOp]

/-- The value of `antipodeInvOp` on `F_i`. -/
theorem antipodeInvOp_F (i : I) :
    antipodeInvOp k q R (F k q R i) = MulOpposite.op (-(F k q R i * K k q R (-R.root i))) := by
  simp [antipodeInvOp]

/-- The value of `antipodeInvOp` on `K_λ`. -/
theorem antipodeInvOp_K (μ : Λ) :
    antipodeInvOp k q R (K k q R μ) = MulOpposite.op (K k q R (-μ)) := by
  simp [antipodeInvOp]

/-- The value of `comulInvOp` on `E_i`. -/
theorem comulInvOp_E (i : I) :
    comulInvOp k q R (E k q R i) =
      E k q R i ⊗ₜ[k] 1 + K k q R (-R.root i) ⊗ₜ[k] E k q R i := by
  simp [comulInvOp, add_comm]

/-- The value of `comulInvOp` on `F_i`. -/
theorem comulInvOp_F (i : I) :
    comulInvOp k q R (F k q R i) =
      F k q R i ⊗ₜ[k] K k q R (R.root i) + 1 ⊗ₜ[k] F k q R i := by
  simp [comulInvOp, add_comm]

/-- The value of `comulInvOp` on `K_λ`. -/
theorem comulInvOp_K (μ : Λ) :
    comulInvOp k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ := by
  simp [comulInvOp]

/-- The comultiplication `comulInvOp` is coassociative. -/
theorem comulInvOp_coassoc :
    (Algebra.TensorProduct.assoc k k k (Uq k q R) (Uq k q R) (Uq k q R)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulInvOp k q R) (.id k (Uq k q R))).comp
          (comulInvOp k q R)) =
      (Algebra.TensorProduct.map (.id k (Uq k q R)) (comulInvOp k q R)).comp
        (comulInvOp k q R) := by
  apply hom_ext <;> intro <;>
    simp [comulInvOp_E, comulInvOp_F, comulInvOp_K, TensorProduct.tmul_add,
      TensorProduct.add_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit is a left unit for `comulInvOp`. -/
theorem counit_rTensor_comulInvOp :
    (Algebra.TensorProduct.map (counit k q R) (.id k (Uq k q R))).comp (comulInvOp k q R) =
      (Algebra.TensorProduct.lid k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp [comulInvOp_E, comulInvOp_F, comulInvOp_K]

/-- The counit is a right unit for `comulInvOp`. -/
theorem counit_lTensor_comulInvOp :
    (Algebra.TensorProduct.map (.id k (Uq k q R)) (counit k q R)).comp (comulInvOp k q R) =
      (Algebra.TensorProduct.rid k k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp [comulInvOp_E, comulInvOp_F, comulInvOp_K]

/-- The bialgebra structure with comultiplication `comulInvOp`: that of `Uq.bialgebraCop` with
`K_{α_i}` and `K_{-α_i}` exchanged. -/
@[reducible]
noncomputable def bialgebraInvOp : Bialgebra k (Uq k q R) :=
  Bialgebra.ofAlgHom (comulInvOp k q R) (counit k q R) (comulInvOp_coassoc k q R)
    (counit_rTensor_comulInvOp k q R) (counit_lTensor_comulInvOp k q R)

/-- The identity `∑ S(a₁) a₂ = ε(a)` for `antipodeInvOp` and `comulInvOp`. -/
theorem antipodeInvOp_left (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeInvOp k q R)).rTensor _ (comulInvOp k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_left_algebraMap _ _ _ r
  | E i => simp [comulInvOp_E, antipodeInvOp_E, antipodeInvOp_K]
  | F i => simp [comulInvOp_F, antipodeInvOp_F, mul_assoc, K_neg_mul_K]
  | K μ => simp [comulInvOp_K, antipodeInvOp_K, K_neg_mul_K]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_left_mul _ _ _ hx hy

/-- The identity `∑ a₁ S(a₂) = ε(a)` for `antipodeInvOp` and `comulInvOp`. -/
theorem antipodeInvOp_right (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeInvOp k q R)).lTensor _ (comulInvOp k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_right_algebraMap _ _ _ r
  | E i => simp [comulInvOp_E, antipodeInvOp_E, ← mul_assoc, K_neg_mul_K]
  | F i => simp [comulInvOp_F, antipodeInvOp_F, antipodeInvOp_K]
  | K μ => simp [comulInvOp_K, antipodeInvOp_K, K_mul_K_neg]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_right_mul _ _ _ hx hy

end Uq

end QuantumGroup
