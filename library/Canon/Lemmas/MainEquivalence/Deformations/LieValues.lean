import Canon.Lemmas.MainEquivalence.Deformations.RepresentationDerivations

/-!
# The values of a natural derivation in the Lie algebra

A linear form on the coefficients turns a natural derivation of representations into the action of a
vector of the Lie algebra.  The derivation reaches the Lie algebra if all vectors are of this kind.

## Main definitions and results

* `SatakeTheory.MainEquivalence.NaturalDerivation.ReachesLieAlgebra`
* `SatakeTheory.MainEquivalence.NaturalDerivation.reachesLieAlgebra_of_faithful`: one faithful
  representation suffices.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory FDComod HopfAlgebra MonoidalCategory

namespace SatakeTheory.MainEquivalence.NaturalDerivation

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {Q : FDComod k A}
  (w : NaturalDerivation (𝟭 (FDComod k A)) Q)

/-- A natural derivation of representations **reaches the Lie algebra** if each vector of the Lie
algebra acts as the derivation, followed by a linear form on the coefficients. -/
def ReachesLieAlgebra : Prop :=
  ∀ ξ : PointDerivation k A, ∃ φ : Module.Dual k Q, ∀ (V : FDComod k A) (v : V),
    TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap (w.app V) v)) = V.lieAction ξ v

/-- A linear form on the coefficients gives a vector of the Lie algebra. -/
theorem exists_lieAction_eq (φ : Module.Dual k Q) :
    ∃ ξ : PointDerivation k A, ∀ (V : FDComod k A) (v : V),
      TensorProduct.rid k V (φ.lTensor V (Hom.toLinearMap (w.app V) v)) = V.lieAction ξ v := by
  obtain ⟨q, hq⟩ := exists_lieOrbit_eq w
  refine ⟨TensorProduct.lid k _ (φ.rTensor _ q), fun V v => ?_⟩
  have h₁ (y : V ⊗[k] Q) : TensorProduct.rid k V (φ.lTensor V y) =
      TensorProduct.lid k V (φ.rTensor V (TensorProduct.comm k V Q y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v s => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [h₁, hq]
  clear hq
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul s η => simp [lieOrbit]
  | add z w hz hw => simp only [map_add, hz, hw, LinearMap.add_apply]

variable {w} in
/-- A natural derivation reaches the Lie algebra if it does so in one faithful representation. -/
theorem reachesLieAlgebra_of_faithful {V₀ : FDComod k A} (hV₀ : Function.Injective V₀.lieAction)
    (h : ∀ ξ : PointDerivation k A, ∃ φ : Module.Dual k Q, ∀ v : V₀,
      TensorProduct.rid k V₀ (φ.lTensor V₀ (Hom.toLinearMap (w.app V₀) v)) = V₀.lieAction ξ v) :
    w.ReachesLieAlgebra := fun ξ => by
  obtain ⟨φ, hφ⟩ := h ξ
  obtain ⟨ξ', hξ'⟩ := w.exists_lieAction_eq φ
  obtain rfl : ξ' = ξ := hV₀ (LinearMap.ext fun v => (hξ' V₀ v).symm.trans (hφ v))
  exact ⟨φ, hξ'⟩

end SatakeTheory.MainEquivalence.NaturalDerivation
