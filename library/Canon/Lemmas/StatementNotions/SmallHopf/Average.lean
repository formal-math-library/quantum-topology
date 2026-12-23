/-
The average of an endomorphism of a representation of a Hopf algebra under an integral.
-/
import Canon.ChainFactorization.MatrixGenerators
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.StatementNotions.TwistedTrace.Reflection

/-!
# Averages of endomorphisms

Let `t` be a right integral in a finite-dimensional Hopf algebra.  For an endomorphism `y` of a
representation the average `∑ S(t₁) y t₂` commutes with the action, and it is natural.

* `StatementNotions.SmallHopf.commute_conjMap`
* `StatementNotions.SmallHopf.comp_conjMap`
-/

open Coalgebra TensorProduct ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

variable {k H V W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **The average under a right integral commutes with the action.** -/
theorem commute_conjMap [Module.Finite k H] (ρ : H →ₐ[k] Module.End k V) {t : H}
    (ht : Hopf.IsRightIntegral k t) (y : Module.End k V) (h : H) :
    Commute (conjMap ρ t y) (ρ h) := by
  obtain ⟨h, rfl⟩ := (Hopf.antipode_bijective k H).2 h
  have hL (X : H ⊗[k] H) : TensorProduct.lift (conjPair ρ) (X * h ⊗ₜ 1) y =
      ρ (HopfAlgebra.antipode k h) * TensorProduct.lift (conjPair ρ) X y := by
    induction X with
    | zero => simp
    | tmul a b => simp [conjPair, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
    | add X Y hX hY => simp only [add_mul, map_add, LinearMap.add_apply, hX, hY, mul_add]
  have hR (a : H) (X : H ⊗[k] H) : TensorProduct.lift (conjPair ρ) (X * 1 ⊗ₜ a) y =
      TensorProduct.lift (conjPair ρ) X y * ρ a := by
    induction X with
    | zero => simp
    | tmul a b => simp [conjPair, mul_assoc]
    | add X Y hX hY => simp only [add_mul, map_add, LinearMap.add_apply, hX, hY]
  exact (hR _ _).symm.trans ((congrArg (fun X => TensorProduct.lift (conjPair ρ) X y)
    (TwistedTrace.mul_map_tmul_one (AlgHom.id k (H ⊗[k] H)) (fun h => by
      rw [AlgHom.id_apply, ← Bialgebra.comul_mul, ht h, map_smul]) h).symm).trans (hL _))

/-- The average is natural. -/
theorem comp_conjMap {ρ : H →ₐ[k] Module.End k V} {σ : H →ₐ[k] Module.End k W} {p : V →ₗ[k] W}
    (hp : ∀ h, p ∘ₗ ρ h = σ h ∘ₗ p) {y : Module.End k V} {z : Module.End k W}
    (hyz : p ∘ₗ y = z ∘ₗ p) (h : H) : p ∘ₗ conjMap ρ h y = conjMap σ h z ∘ₗ p := by
  rw [conjMap_apply ρ _ _ _ (ℛ k h).eq, conjMap_apply σ _ _ _ (ℛ k h).eq]
  refine LinearMap.ext fun v => ?_
  have hp' (h : H) (v : V) : p (ρ h v) = σ h (p v) := LinearMap.congr_fun (hp h) v
  have hyz' (v : V) : p (y v) = z (p v) := LinearMap.congr_fun hyz v
  simp [hp', hyz']

end StatementNotions.SmallHopf

end
