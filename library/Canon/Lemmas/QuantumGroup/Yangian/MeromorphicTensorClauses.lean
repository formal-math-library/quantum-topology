/-
The clauses of a meromorphic tensor structure, by name.
-/
import Canon.QuantumGroup.Yangian.MeromorphicTensor

/-!
# The clauses of a meromorphic tensor structure

Each clause of `QuantumGroup.Yangian.IsMeromorphicTensorStructureOn` under a name, so that it is
used as `h.meromorphic`, `h.natural`, `h.isUnit`, `h.intertwines` or `h.hexagon`.
-/

noncomputable section

open CategoryTheory Filter TensorProduct
open scoped ModuleCat

namespace QuantumGroup.Yangian.IsMeromorphicTensorStructureOn

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ} {c : Bool → I → ℂ}
  {P : ObjectProperty (ModuleCat.{0} (Yangian C ħ))}
  {J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)}
  (h : IsMeromorphicTensorStructureOn C ħ q c P J)

include h

/-- The parameter of the functor is not rational. -/
theorem irrational :
    ∀ (r : ℚ), ħ ≠ r :=
  h.1

/-- The parameter of the quantum loop algebra is `exp(πiħ)`. -/
theorem q_eq :
    (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ) :=
  h.2.1

/-- The constants of the functor. -/
theorem const :
    ∀ (i : I), c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2 :=
  h.2.2.1

/-- The class lies in the domain of the functor. -/
theorem domain :
    ∀ (V : ModuleCat.{0} (Yangian C ħ)), P V → IsNonCongruentModule C ħ V :=
  h.2.2.2.1

/-- The coefficients are meromorphic. -/
theorem meromorphic :
    ∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
    MeromorphicOn (fun s => φ (J V W s t)) Set.univ :=
  h.2.2.2.2.1

/-- The operators are natural. -/
theorem natural :
    ∀ (V V' W W' : ModuleCat.{0} (Yangian C ħ)), P V → P V' → P W → P W' →
    ∀ (f : V ⟶ V') (g : W ⟶ W'),
    ∀ᶠ s in codiscrete ℂ, ∀ t : V ⊗[ℂ] W,
      J V' W' s (TensorProduct.map (f.hom.restrictScalars ℂ) (g.hom.restrictScalars ℂ) t) =
        TensorProduct.map (f.hom.restrictScalars ℂ) (g.hom.restrictScalars ℂ) (J V W s t) :=
  h.2.2.2.2.2.1

/-- The operators are invertible at generic shifts. -/
theorem isUnit :
    ∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ᶠ s in codiscrete ℂ, IsUnit (J V W s) :=
  h.2.2.2.2.2.2.1

/-- The operators intertwine the two actions of the quantum loop algebra. -/
theorem intertwines :
    ∀ (V W : ModuleCat.{0} (Yangian C ħ)), P V → P W →
    ∀ᶠ s in codiscrete ℂ, ∀ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U)
      (GV GW GU T : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW)
      (gU : U ≃ₗ[ℂ] GU) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
      IsDrinfeldTensor C ħ s e → P U → IsGTLAction (q := q) C ħ c gV →
      IsGTLAction (q := q) C ħ c gW → IsGTLAction (q := q) C ħ c gU →
      QuantumAffine.IsDrinfeldTensor C q
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)) t →
      ∀ (a : QuantumAffine C q) (x : T),
        gU (e (J V W s ((TensorProduct.congr gV gW).symm (t.symm (a • x))))) =
          a • gU (e (J V W s ((TensorProduct.congr gV gW).symm (t.symm x)))) :=
  h.2.2.2.2.2.2.2.1

/-- The hexagon identity. -/
theorem hexagon :
    ∀ (U V W : ModuleCat.{0} (Yangian C ħ)), P U → P V → P W →
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (UV VW : ModuleCat.{0} (Yangian C ħ)) (e₁ : U ⊗[ℂ] V ≃ₗ[ℂ] UV)
        (e₂ : V ⊗[ℂ] W ≃ₗ[ℂ] VW),
        IsDrinfeldTensor C ħ s₁ e₁ → IsDrinfeldTensor C ħ s₂ e₂ → P UV → P VW →
        ∀ x : (U ⊗[ℂ] V) ⊗[ℂ] W,
          TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)).symm (J UV W s₂
                (TensorProduct.congr e₁ (LinearEquiv.refl ℂ W)
                  (LinearMap.rTensor W (J U V s₁) x)))) =
            (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂).symm (J U VW (s₁ + s₂)
              (TensorProduct.congr (LinearEquiv.refl ℂ U) e₂
                (LinearMap.lTensor U (J V W s₂) (TensorProduct.assoc ℂ U V W x)))) :=
  h.2.2.2.2.2.2.2.2

end QuantumGroup.Yangian.IsMeromorphicTensorStructureOn

end
