import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.Fibre.WindowTransportLevels
import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionMembers
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SinglePlace
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionFamilies
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# The Satake equivalence for a self-dual realisation

The representations of the dual group are equivalent to the Satake category of a self-dual
realisation, as monoidal categories, and simple ones go to intersection cohomology.  The products of
the Satake category are given by universal pairings on the graphs.

## Main results

* `SatakeTheory.exists_satakeEquivalence`: the equivalence.
* `SatakeTheory.isHighestWeight_zero`: the weight of a trivial line.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry LanglandsStatement
  LanglandsSatake LanglandsSatake.PairingWindows
open ClassicalLanglands (pushforwardDModule)
open CategoryTheory.Abelian (Ext)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient
  smooth_graphAmbient smooth_graphAmbient_prod

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]

omit [CharZero k] in
/-- The weight of a line on which the group acts trivially is zero. -/
theorem isHighestWeight_zero {B : HopfAlgebra.BorelTorus k A Λ} {V : FDComod.{u, u} k A}
    (hV : Module.finrank k V = 1) (hV' : ∀ v, V.coact v = v ⊗ₜ[k] 1) : B.IsHighestWeight V 0 := by
  refine ⟨⊤, ⟨(finrank_top k V).trans hV, fun v _ => ?_⟩, fun v _ => ?_⟩
  · exact ⟨(⟨v, Submodule.mem_top⟩ : (⊤ : Submodule k V)) ⊗ₜ[k] Ideal.Quotient.mk B.borel 1,
      (congrArg (LinearMap.lTensor V (Ideal.Quotient.mkₐ k B.borel).toLinearMap) (hV' v)).symm⟩
  · rw [FDComod.mem_weightSpace, hV']
    exact congrArg (v ⊗ₜ[k] ·) (map_one B.torus)

variable [ConnectedSpace (PrimeSpectrum A)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}

/-- **The Satake equivalence** with the representations of the dual group. -/
theorem exists_satakeEquivalence (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) :
    ∃ (ρ : MatrixRealisation k H) (_ : IsSelfDual ρ)
      (_ : IsSemisimpleCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Monoidal)
      (_ : S.IsEquivalence) (_ : S.Additive) (_ : S.Linear k),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
        MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)) ∧
      ρ.HasConvolutionMembers P.toBorelTorus ∧
      (∃ (ψ : ∀ (A B : ρ.SatakeCategory P.toBorelTorus) (a b c n : ℕ),
          Ext ((modulePullback (graphComp ρ a b c)).obj
            ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c)))
              (liftPair ρ P.toBorelTorus A B a b c) n)
        (psi : PsiFamily (systemMult ρ) (windowObj ρ P.toBorelTorus)),
        IsUniversalPairing ρ P.toBorelTorus ψ ∧ IsEvenFamily psi ∧
        IsNaturalFamily (windowHom ρ P.toBorelTorus) psi ∧
        IsAssociativeFamily (windowHom ρ P.toBorelTorus) (isAssociativeMult_systemMult ρ) psi ∧
        ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
          psi A B a b c ≍ ψ A B a b c) ∧
      ∀ l : Module.Dual ℤ Λ, ∀ V : FDComod k A, Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have h := exists_isSelfDual_place (k := k) (H := H)
  obtain ⟨ρ, j, hρ, hj⟩ := h
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  have h := fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  choose d γ hγ using h
  have : Algebra.Smooth k (Localization.Away (Polynomial.X : Polynomial k)) :=
    (LanglandsSatake.exists_lineRoots 0 0 one_ne_zero).1
  have h := exists_convolution_families_cohomology hH P.toBorelTorus ρ γ hγ
  obtain ⟨M, hlin, -, hmem, hM, μ, hwt, hder, hswap⟩ := h
  have h := exists_pinnedEquivalence_cohomology hH hA hdual ρ j γ hγ
    (cohomologyCupMap_ne_zero_of_place hH P.toBorelTorus ρ hγ hj)
    (hwt _ fun _ _ => rfl) hder hswap
  obtain ⟨_, hbr, ⟨S, _, β, hp, hI⟩, -⟩ := h
  exact ⟨ρ, hρ, isSemisimpleCategory_of_monoidal_cohomology hH P.toBorelTorus ρ γ hγ
    (hwt _ fun _ _ => rfl) hder hswap, M, S, inferInstance, hp.isEquivalence, hp.additive,
    hp.linear, hlin, hmem.hasConvolutionMembers, hM,
    fun l V hV hl => hI l (isDominant_of_isHighestWeight hH hA hdual hl) V hV hl⟩

end SatakeTheory

end
