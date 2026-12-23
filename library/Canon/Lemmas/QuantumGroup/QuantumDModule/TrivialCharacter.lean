/-
Characters of the elliptic double of a cocommutative Hopf algebra with trivial R-matrix.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion

/-!
# Characters at a pair of group-like elements

With `R = 1` the matrices `ρ_W g` of a group-like element form a fusion family
(`isFusionFamily_groupLike`) and any two are crossed, so every pair of group-like elements gives a
character of the elliptic double (`exists_algHom_groupLike`).
-/

universe u v

open TensorProduct

noncomputable section

namespace Hopf.RibbonCompletion

open Sanity

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] [Coalgebra.IsCocomm k U]
  {g h : U}

/-- The matrices of a group-like element form a fusion family. -/
theorem isFusionFamily_groupLike (hg : IsGroupLikeElem k g) :
    (trivialCompletion k U).IsFusionFamily fun W _ => W.ρ g ⊗ₜ[k] (1 : k) where
  trivial := by
    show _ = (1 : Module.End k k ⊗[k] k)
    rw [Algebra.TensorProduct.one_def]
    refine congrArg (· ⊗ₜ[k] (1 : k)) (LinearMap.ext fun c => ?_)
    simp [FDRep.trivial, trivialRep, hg.counit_eq_one]
  natural V W _ _ f hf := by
    simp only [LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[k] (1 : k)) (hf g)
  fusion V W _ _ := by
    rw [(trivialCompletion_values V W).1, ← Algebra.TensorProduct.one_def, mul_one, one_mul]
    change (_ ⊗ₜ[k] (1 : k)) * (_ ⊗ₜ[k] (1 : k)) = _ ⊗ₜ[k] (1 : k)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    refine congrArg (· ⊗ₜ[k] (1 : k)) (TensorProduct.ext' fun x y => ?_)
    simp [FDRep.tensor, tensorRep, hg.comul_eq_tmul_self]
    rfl

/-- Every pair of group-like elements gives a character of the elliptic double. -/
theorem exists_algHom_groupLike (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h) :
    ∃ χ : (trivialCompletion k U).EllipticDouble →ₐ[k] k, ∀ W : FDRep k U,
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) χ
          (EllipticDouble.matA _ W trivial) = W.ρ g ⊗ₜ[k] 1 ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) χ
          (EllipticDouble.matB _ W trivial) = W.ρ h ⊗ₜ[k] 1 := by
  obtain ⟨χ, hχ⟩ := EllipticDouble.exists_algHom (isFusionFamily_groupLike hg)
    (isFusionFamily_groupLike hh) fun V W hV hW => by
      have e : ((trivialCompletion k U).rMatrixSwap V W hV hW)⁻¹.val = 1 := by
        rw [show (trivialCompletion k U).rMatrixSwap V W hV hW = 1 from
          Units.ext (trivialCompletion_values V W).2.1]
        rfl
      rw [(trivialCompletion_values V W).1, (trivialCompletion_values V W).2.1, e]
      simp only [← Algebra.TensorProduct.one_def, one_mul, mul_one]
      change (_ ⊗ₜ[k] (1 : k)) * (_ ⊗ₜ[k] (1 : k)) = (_ ⊗ₜ[k] (1 : k)) * (_ ⊗ₜ[k] (1 : k))
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
      exact congrArg (· ⊗ₜ[k] ((1 : k) * 1)) (TensorProduct.ext' fun x y => rfl)
  exact ⟨χ, fun W => hχ W trivial⟩

end Hopf.RibbonCompletion

end
