import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Braided
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Ribbon
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# Traces in the ribbon category of modules over a ribbon Hopf algebra

The categorical trace of an endomorphism is the trace of its composite with the action of the
balanced element, and the Hopf link of two modules is the pairing of their balanced characters
through the monodromy.
-/

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  {R : H ⊗[k] H} {v : H}

/-- An endomorphism of the trivial module is its value at `1`. -/
lemma endScalar_unit [HasScalarEnd_o k (𝟙_ (FinDimModule k H))]
    (g : 𝟙_ (FinDimModule k H) ⟶ 𝟙_ (FinDimModule k H)) :
    endScalar k g = g.hom.hom.hom (1 : k) := by
  conv_rhs => rw [← endScalar_smul_id (k := k) g]
  exact (mul_one (endScalar k g)).symm

/-- The braiding followed by the evaluation against the dual module acts by the Drinfeld
element of the braiding element. -/
lemma contractLeft_braidingMap_dualModule (X : FinDimModule k H) (z : H ⊗[k] H) (x : X)
    (φ : Module.Dual k X) :
    contractLeft k X (braidingMap X (dualModule X) z (x ⊗ₜ[k] φ)) =
      φ (X.action (drinfeldElement z) x) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, drinfeldElement]
    exact map_zero (contractLeft k X)
  | tmul a b =>
    refine Eq.trans (?_ : _ = φ (X.action (HopfAlgebra.antipode k b * a) x)) rfl
    show φ (X.action (HopfAlgebra.antipode k b) (X.action a x)) = _
    rw [map_mul, Module.End.mul_apply]
  | add z w hz hw =>
    simp only [drinfeldElement, map_add, LinearMap.add_apply] at hz hw ⊢
    exact (map_add (contractLeft k X) _ _).trans (congrArg₂ (· + ·) hz hw)

variable (hv : IsRibbonElement R v)

/-- The categorical trace is the trace of the composite with the balanced element. -/
theorem catTrace_apply_one (X : FinDimModule k H) (f : X ⟶ X) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    (catTrace f).hom.hom.hom (1 : k) =
      LinearMap.trace k X (X.action (balancedElement hv) ∘ₗ f.hom.hom.hom) := by
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  rw [RibbonCategory.catTrace_eq]
  show contractLeft k X (braidingMap X (dualModule X) R
    ((X.action (ribbonInv hv) ∘ₗ f.hom.hom.hom).rTensor (Module.Dual k X)
      (coevaluation k X 1))) = _
  classical
  let b := Module.Basis.ofVectorSpace k X
  rw [coevaluation_apply_one, LinearMap.trace_eq_matrix_trace k b]
  refine (congrArg (contractLeft k X) ((congrArg (braidingMap X (dualModule X) R)
    (map_sum _ _ _)).trans (map_sum _ _ _))).trans ((map_sum _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (contractLeft_braidingMap_dualModule X R _ _).trans ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, balancedElement, map_mul]
  rfl

/-- The balanced character of a module. -/
def balancedCharacter (X : FinDimModule k H) : Module.Dual k H :=
  LinearMap.trace k X ∘ₗ X.action.toLinearMap ∘ₗ LinearMap.mulLeft k (balancedElement hv)

/-- The quantum dimension is the balanced character at the unit. -/
theorem qdim_eq (X : FinDimModule k H) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ∀ [HasScalarEnd_o k (𝟙_ (FinDimModule k H))], qdim k X = balancedCharacter hv X 1 := by
  intro _
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  rw [qdim, endScalar_unit]
  refine (congrArg (fun m : End (𝟙_ (FinDimModule k H)) => m.hom.hom.hom (1 : k))
    (show catDim X = catTrace (𝟙 X) from (catTrace_id X).symm)).trans ?_
  rw [catTrace_apply_one hv]
  show _ = LinearMap.trace k X (X.action (balancedElement hv * 1))
  rw [mul_one]
  rfl

/-- The trace of a tensor of two actions is the product of the two characters. -/
lemma trace_pairAction (X Y : FinDimModule k H) (z : H ⊗[k] H) :
    LinearMap.trace k (X ⊗[k] Y) (pairAction X Y z) =
      TensorProduct.lid k k (TensorProduct.map (LinearMap.trace k X ∘ₗ X.action.toLinearMap)
        (LinearMap.trace k Y ∘ₗ Y.action.toLinearMap) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    show LinearMap.trace k (X ⊗[k] Y) (TensorProduct.map (X.action a) (Y.action b)) = _
    rw [LinearMap.trace_tensorProduct']
    simp
  | add z w hz hw => simp [hz, hw]

/-- The Hopf link of two modules pairs the balanced characters through the Drinfeld map. -/
theorem hopfLinkScalar_eq (X Y : FinDimModule k H) :
    letI := braidedCategory hv.isUniversalRMatrix
    letI := rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := ribbonCategory hv
    ∀ [HasScalarEnd_o k (𝟙_ (FinDimModule k H))],
      hopfLinkScalar k X Y =
        balancedCharacter hv Y (drinfeldMap R (balancedCharacter hv X)) := by
  intro _
  let := braidedCategory hv.isUniversalRMatrix
  let := rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := ribbonCategory hv
  rw [hopfLinkScalar, endScalar_unit, catTrace_apply_one hv]
  have e : (((β_ X Y).hom ≫ (β_ Y X).hom).hom.hom.hom :
      X ⊗[k] Y →ₗ[k] X ⊗[k] Y) = pairAction X Y (monodromy R) :=
    LinearMap.ext fun t => braidingMap_braidingMap X Y R R t
  refine (congrArg (LinearMap.trace k (X ⊗[k] Y)) (congrArg₂ (fun a b => a ∘ₗ b)
    (tensorAction_eq_pairAction X Y (balancedElement hv)) e)).trans ?_
  rw [← Module.End.mul_eq_comp, ← map_mul, trace_pairAction,
    (isPivotalElement_balancedElement hv).isGroupLikeElem.comul_eq_tmul_self]
  show _ = balancedCharacter hv Y (TensorProduct.lid k H
    ((balancedCharacter hv X).rTensor H (monodromy R)))
  generalize monodromy R = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [balancedCharacter, map_smul]
  | add z w hz hw => simp [mul_add, hz, hw]

end

end Canon.FinDimModule
