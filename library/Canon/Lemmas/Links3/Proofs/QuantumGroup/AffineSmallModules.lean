import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Published3.QuantumGroup.AffineCounit
import Canon.Published3.QuantumGroup.EvaluationModule

/-!
# Small modules of quantum affine algebras

The trivial modules and the two-dimensional evaluation module of the quantum affine algebra of `𝔰𝔩₂`
have official versions. The trivial module on the complex numbers is the official one; the
evaluation module with the parameter `a` is the official one with the parameter `a⁻¹`.

## Main results

* `Published3.Links.QuantumAffine.counit_generator`, `trivialRep_eq`, `trivialEndOn_apply`: the
  trivial modules.
* `Published3.Links.QuantumAffine.evaluationRep_generator`, `evaluationRep_inv`,
  `toLinAlgEquiv'_evaluationRep_inv`: the evaluation module.
-/

namespace Published3.Links.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine Published3.QuantumAffine

section Trivial

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The values of the trivial module on Drinfeld's generators are those of the official counit. -/
theorem counitGen_eq : (counitGen : Gen I → ℂ) = trivialGen := by
  funext g
  rcases g with g | g | g | g <;> rfl

/-- The official counit takes the values of the trivial module on Drinfeld's generators. -/
theorem counit_generator (g : Gen I) : counit C q (mk C q (FreeAlgebra.ι ℂ g)) = trivialGen g := by
  rw [counit, lift_mk, FreeAlgebra.lift_ι_apply, counitGen_eq]

/-- The trivial homomorphism to the numbers is the official counit. -/
theorem counit_eq : counit C q = trivialHom C q := by
  refine algHom_ext fun g => ?_
  rw [counit, trivialHom, lift_mk, lift_mk, counitGen_eq]

/-- **The trivial module** on the complex numbers is the official one. -/
theorem trivialRep_eq : trivialRep (counit C q) = trivialEndOn C q ℂ := by
  rw [trivialRep, counit_eq, trivialEndOn]
  rfl

/-- On any space the trivial module has the scalars of the official one. -/
theorem trivialEndOn_apply (M : Type*) [AddCommGroup M] [Module ℂ M]
    (z : QuantumGroup.QuantumAffine C q) (m : M) :
    trivialEndOn C q M z m = trivialRep (counit C q) z 1 • m := by
  rw [trivialRep, counit_eq]
  exact congrArg (fun c : ℂ => c • m) (mul_one (trivialHom C q z)).symm

end Trivial

section Evaluation

/-- The conditions on `q` under which the two modules are defined agree. -/
theorem sub_inv_ne_zero_iff (v : ℂˣ) : (v : ℂ) - (v⁻¹ : ℂˣ) ≠ 0 ↔ v ^ 2 ≠ 1 := by
  rw [Ne, sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one, ← pow_two]

variable (C : CartanDatum (Fin 1)) (q a : ℂˣ)

/-- The matrices of Drinfeld's generators on the evaluation module are the official ones with the
inverse parameter. -/
theorem evaluationGen_inv : evaluationGen (qPow C q 0) a⁻¹ = evalGen C q a := by
  funext g
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · simp [evaluationGen, evalGen]
  · refine congrArg (· • Matrix.diagonal _) ?_
    rw [inv_zpow', neg_neg, div_eq_inv_mul, ← mul_assoc, mul_right_comm]
  · rfl
  · rfl

/-- Drinfeld's generators act on the official evaluation module with the parameter `a⁻¹` by the
matrices of the evaluation module with the parameter `a`. -/
theorem evaluationRep_generator (hq : qPow C q 0 ^ 2 ≠ 1) (g : Gen (Fin 1)) :
    evaluationRep C q a⁻¹ hq (mk C q (FreeAlgebra.ι ℂ g)) = evalGen C q a g := by
  rw [evaluationRep, lift_mk, FreeAlgebra.lift_ι_apply, evaluationGen_inv]

/-- **The evaluation module** with parameter `a` is the official one with the parameter `a⁻¹`. -/
theorem evaluationRep_inv (hq : qPow C q 0 ^ 2 ≠ 1) :
    evaluationRep C q a⁻¹ hq = evalRep C q a ((sub_inv_ne_zero_iff _).2 hq) := by
  refine algHom_ext fun g => ?_
  rw [evaluationRep, evalRep, lift_mk, lift_mk, evaluationGen_inv]

/-- The action of the evaluation module on `ℂ ^ 2` is given by the official matrices. -/
theorem toLinAlgEquiv'_evaluationRep_inv (hq : qPow C q 0 ^ 2 ≠ 1)
    (z : QuantumGroup.QuantumAffine C q) :
    Matrix.toLinAlgEquiv' (evaluationRep C q a⁻¹ hq z) =
      evalEnd C q a ((sub_inv_ne_zero_iff _).2 hq) z := by
  rw [evaluationRep_inv]
  rfl

end Evaluation

end Published3.Links.QuantumAffine
