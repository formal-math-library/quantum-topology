import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Systems of signs for the roots of a chain

Signs for the runs of steps of a chain, the sign of a run being the product of those of an earlier
and of a later part, change the square roots of its relative determinants.

## Main definitions

* `SatakeTheory.IsSignSystem`: the systems of signs;
* `SatakeTheory.signMap`: the automorphism of a chain with roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace SatakeTheory

/-- Signs for the runs of steps of an operation, multiplicative for parts of runs. -/
structure IsSignSystem {ρ : FactorisationOperation.{w}} {R : Type u} [CommRing R]
    (ε : RootSet ρ → R) : Prop where
  mul_self (D : RootSet ρ) : ε D * ε D = 1
  mul_eq {D₁ D₂ D₃ : RootSet ρ} (h : RootSet.IsSplit D₁ D₂ D₃) : ε D₁ * ε D₂ = ε D₃

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The change of the roots of a chain by a system of signs. -/
def signMap (A : RootedChainPoint.{u, w} k H X) {ε : RootSet A.chain.operation → A.chain.algebra}
    (hε : IsSignSystem ε) : A ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {_ D'} h := ε D' • (RootedChainPoint.Hom.id A).root h
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    exact top_unique fun x _ => Submodule.subset_span ⟨ε D • x, (smul_smul _ _ _).trans
      ((congrArg (· • x) (hε.mul_self D)).trans (one_smul _ x))⟩
  root_square {D D'} h x y := by
    have e (a b : A.root D') : (ε D' • a) ⊗ₜ[A.chain.algebra] (ε D' • b) = a ⊗ₜ b := by
      rw [TensorProduct.smul_tmul_smul, hε.mul_self, one_smul]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D')
      (e _ _))) ((RootedChainPoint.Hom.id A).root_square h x y)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y := by
    have e (a : A.root E₁) (b : A.root E₂) :
        A.mul h' ((ε E₁ • a) ⊗ₜ[A.chain.algebra] (ε E₂ • b)) = ε E₃ • A.mul h' (a ⊗ₜ b) := by
      rw [TensorProduct.smul_tmul_smul, hε.mul_eq h', map_smul]
    exact (congrArg (ε E₃ • ·) ((RootedChainPoint.Hom.id A).root_mul h₁ h₂ h₃ h h' x y)).trans
      (e _ _).symm

end SatakeTheory

end
