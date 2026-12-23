/-
The linear maps between tensor powers given by combinations of Temperley–Lieb diagrams.
-/
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix
import Canon.TemperleyLieb.Category
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Combinations of Temperley–Lieb diagrams on tensor powers

* `Published3.TemperleyLieb.tensorMap`: the action of a formal combination of crossingless diagrams
  on tensor powers.
-/

noncomputable section

namespace Published3.TemperleyLieb

open TemperleyLiebB

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (E : GL ι R)

/-- The map `V^⊗m → V^⊗n` given by a formal linear combination of crossingless diagrams: the same
combination of the maps with the matrices `tensorMatrix E d`. Vectors are functions of words. -/
def tensorMap {m n : ℕ} : (Diagram m n →₀ R) →ₗ[R] ((Fin m → ι) → R) →ₗ[R] (Fin n → ι) → R :=
  Finsupp.linearCombination R fun d => Matrix.toLin' (tensorMatrix E d)

/-- The map of one diagram. -/
theorem tensorMap_single {m n : ℕ} (d : Diagram m n) (r : R) :
    tensorMap E (Finsupp.single d r) = r • Matrix.toLin' (tensorMatrix E d) :=
  Finsupp.linearCombination_single R r d

/-- The map of the identity diagram. -/
theorem tensorMap_id (n : ℕ) : tensorMap E (Finsupp.single (Diagram.id n) 1) = LinearMap.id := by
  rw [tensorMap_single, tensorMatrix_id, Matrix.toLin'_one, one_smul]

/-- The map of a composite is the composite of the maps. -/
theorem tensorMap_compose {l m n : ℕ} (f : Diagram l m →₀ R) (g : Diagram m n →₀ R) :
    tensorMap E (compose (loopValue E) f g) = tensorMap E g ∘ₗ tensorMap E f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, LinearMap.comp_add]
  | single a r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂, LinearMap.add_comp]
    | single b s =>
      rw [compose_single_single, tensorMap_single, tensorMap_single, tensorMap_single,
        LinearMap.smul_comp, LinearMap.comp_smul, ← Matrix.toLin'_mul, tensorMatrix_mul, map_smul,
        smul_smul, smul_smul, mul_comm r s, mul_assoc]

end Published3.TemperleyLieb
