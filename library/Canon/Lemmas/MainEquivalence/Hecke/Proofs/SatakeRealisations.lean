import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeEquivalence
import Canon.MainEquivalence.RestrictedRealisation

/-!
# The Satake equivalence for a given realisation

The representations of the dual group are equivalent to the Satake category of every matrix
realisation by one representation.  Realisations of this kind restrict to closed subgroups.

## Main results

* `SatakeTheory.MainEquivalence.exists_satakeEquivalence_of_place`: the equivalence.
* `SatakeTheory.MainEquivalence.isSelfDual_restrict`: restrictions of self-dual realisations.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry LanglandsStatement
  LanglandsSatake LanglandsSatake.PairingWindows
open CategoryTheory.Abelian (Ext)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Restrictions of self-dual realisations are self-dual. -/
theorem isSelfDual_restrict {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L]
    [HopfAlgebra k L] {φ : H →ₐc[k] L} (hφ : Function.Surjective φ) {ρ : MatrixRealisation k H}
    (h : IsSelfDual ρ) : IsSelfDual (ρ.restrict hφ) := fun j =>
  (h j).imp fun _ h a b => (congrArg φ (h a b)).trans (Hopf.bialgHom_antipode φ _)

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient
  smooth_graphAmbient smooth_graphAmbient_prod

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  [ConnectedSpace (PrimeSpectrum A)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}

/-- **The Satake equivalence** for a given realisation by one representation. -/
theorem exists_satakeEquivalence_of_place (hH : HopfAlgebra.IsReductive k H)
    (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
    {j : Fin ρ.count} (hj : ∀ i, i = j) :
    ∃ (_ : IsSemisimpleCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Monoidal)
      (_ : S.IsEquivalence) (_ : S.Additive) (_ : S.Linear k),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus),
        MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)) ∧
      ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) ∧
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
  exact ⟨isSemisimpleCategory_of_monoidal_cohomology hH P.toBorelTorus ρ γ hγ
    (hwt _ fun _ _ => rfl) hder hswap, M, S, inferInstance, hp.isEquivalence, hp.additive,
    hp.linear, hlin, hmem, hM,
    fun l V hV hl => hI l (isDominant_of_isHighestWeight hH hA hdual hl) V hV hl⟩

end SatakeTheory.MainEquivalence

end
