import Canon.Bridge.Proofs.QuantumGroup.TwistedShapovalov
import Canon.QuantumGroup.Shapovalov

/-!
# The q-Shapovalov form of an integrable highest weight module

`Canon.QuantumGroup.shapovalovForm` is the `q`-Shapovalov form of the highest weight module
`Canon.QuantumGroup.HighestWeightModule` of a Cartan datum. Along the isomorphism of this module
with the official module `QuantumGroup.IntegrableModule` it is the official form
`QuantumGroup.IntegrableModule.shapovalov`: both forms have the value `1` at the highest weight
vector and the same adjoints of the generators, which determines them.
-/

noncomputable section

namespace Published3.Links.ShapovalovForm

open QuantumGroup IntegrableModule

section Carrier

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The form `Canon.QuantumGroup.shapovalovForm` on the space of the official module. -/
def transported : Carrier C n →ₛₗ[ratFuncBar] Carrier C n →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun x := (Canon.QuantumGroup.shapovalovForm C.toOther n
    ((RootForm.ofOther C n).symm x)).comp (RootForm.ofOther C n).symm.toLinearMap
  map_add' x y := by
    rw [map_add, map_add, LinearMap.add_comp]
  map_smul' c x := by
    rw [map_smul, map_smulₛₗ, LinearMap.smul_comp]
    rfl

/-- The values of `transported`. -/
theorem transported_ofOther (v w : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    transported C n (RootForm.ofOther C n v) (RootForm.ofOther C n w) =
      Canon.QuantumGroup.shapovalovForm C.toOther n v w := by
  change Canon.QuantumGroup.shapovalovForm C.toOther n
    ((RootForm.ofOther C n).symm (RootForm.ofOther C n v))
    ((RootForm.ofOther C n).symm (RootForm.ofOther C n w)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The form `transported` has the defining properties of the official form. -/
theorem isShapovalov_transported : Carrier.IsShapovalov C n (transported C n) := by
  refine ⟨?_, fun i x y => ?_, fun i x y => ?_, fun i x y => ?_⟩
  · change transported C n (RootForm.vector C n) (RootForm.vector C n) = 1
    rw [← RootForm.ofOther_vector, transported_ofOther,
      Canon.QuantumGroup.shapovalovForm_highestWeightVector]
  all_goals
    obtain ⟨v, rfl⟩ := (RootForm.ofOther C n).surjective x
    obtain ⟨w, rfl⟩ := (RootForm.ofOther C n).surjective y
  · rw [← RootForm.ofOther_F_smul, ← RootForm.ofOther_E_smul, ← RootForm.ofOther_K_smul,
      ← map_smul, transported_ofOther, transported_ofOther,
      Canon.QuantumGroup.shapovalovForm_smul]
    simp [smul_assoc, mul_smul]
  · rw [← RootForm.ofOther_E_smul, ← RootForm.ofOther_F_smul, ← RootForm.ofOther_K_neg_smul,
      ← map_smul, transported_ofOther, transported_ofOther,
      Canon.QuantumGroup.shapovalovForm_smul]
    simp [smul_assoc, mul_smul]
  · rw [← RootForm.ofOther_K_smul, ← RootForm.ofOther_K_neg_smul, transported_ofOther,
      transported_ofOther, Canon.QuantumGroup.shapovalovForm_smul]
    simp [Canon.QuantumGroup.Ki_eq]

end Carrier

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The isomorphism of the two highest weight modules. -/
def moduleEquiv : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam) ≃ₗ[RatFunc ℚ]
    IntegrableModule W lam hlam :=
  RootForm.ofOther C (labels W lam)

/-- **The q-Shapovalov form.** Along the isomorphism of the two highest weight modules, the form
`Canon.QuantumGroup.shapovalovForm` is the official `q`-Shapovalov form. -/
theorem shapovalov_moduleEquiv
    (v w : Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)) :
    shapovalov W lam hlam (moduleEquiv W lam hlam v) (moduleEquiv W lam hlam w) =
      Canon.QuantumGroup.shapovalovForm C.toOther (labels W lam) v w := by
  have h := (existsUnique_isShapovalov W lam hlam).choose_spec.2.2 _
    (isShapovalov_transported C (labels W lam))
  exact (congrArg (fun B : IntegrableModule W lam hlam →ₛₗ[ratFuncBar]
    IntegrableModule W lam hlam →ₗ[RatFunc ℚ] RatFunc ℚ =>
      B (moduleEquiv W lam hlam v) (moduleEquiv W lam hlam w)) h.symm).trans
    (transported_ofOther C (labels W lam) v w)

end Published3.Links.ShapovalovForm
