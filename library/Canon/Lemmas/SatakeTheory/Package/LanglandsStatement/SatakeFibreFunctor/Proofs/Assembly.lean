import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.Lemmas.CategoryTheory.FibreFunctor.NeutralCriterion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CohomologyLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.Assembly
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightSupports

/-!
# The fibre functor from its geometric inputs

The formal part of the fibre functor theorem. For one realisation and one family of classes,
given a monoidal structure by convolution, a monoidal structure on exact faithful cohomology,
morphisms lifting the exchange of factors, few weights of the objects `IC`, and at some place of
the realisation a cup that does not kill their lowest weights, the category is
semisimple, hence every object is a sum of objects `IC`, the symmetry exists and is unique, and the
category is neutral Tannakian. The theorem follows once these inputs are there for every
realisation with the adjoint representation and every family of fundamental classes.

## Main results

* `LanglandsSatake.fibreFunctor_clauses`: the clauses for one realisation.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open LanglandsStatement _root_.LanglandsStatement

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- The clauses of the fibre functor theorem for one realisation and one family of classes, from
the monoidal structures, the exactness of cohomology, the exchange and the weights of the objects
`IC`; semisimplicity is a consequence. -/
theorem fibreFunctor_clauses {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    (j : Fin ρ.count)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n))
    [∀ A, _root_.Module.Finite k ((ρ.cohomology P γ).obj A)]
    [(ρ.cohomology P γ).Faithful] [PreservesFiniteLimits (ρ.cohomology P γ)]
    [PreservesFiniteColimits (ρ.cohomology P γ)]
    (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P γ A l)
    (hsupp : ∀ (m l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant m →
      ρ.IsIntersectionCohomologySystem P m A → wt.part A l ≠ ⊥ →
        P.grassmannianPoint l ∈ closure (P.arcOrbit m))
    (htop : ∀ (m : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant m →
      ρ.IsIntersectionCohomologySystem P m A → wt.part A m ≠ ⊥)
    (hone : ∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
      ρ.IsIntersectionCohomologySystem P c A → Module.finrank k (wt.part A c) ≤ 1)
    (htwo : ∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant l →
      (∃ α ∈ P.positiveRoots, l α ≠ 0) → ρ.IsIntersectionCohomologySystem P l A →
        ∃ a b, a ≠ b ∧ wt.part A a ≠ ⊥ ∧ wt.part A b ≠ ⊥)
    (hc : ∀ i, ρ.CommutesWithCup γ (fun n => ρ.determinantClass i n))
    (hcup : ∀ (i : Fin ρ.count) (A : ρ.SatakeCategory P) (a : X →+ ℤ), ∀ v ∈ wt.part A a,
      ((ρ.cohomologyCupMap P (hc i)).app A).hom v ∈
        ⨆ (b : X →+ ℤ) (_ : b P.twoRho = a P.twoRho + 2), wt.part A b)
    (hne : ∀ (μ y : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant μ → P.IsDominant (-y) →
      P.grassmannianPoint y ∈ P.arcOrbit μ → (∃ β ∈ P.simpleRoots, y β < 0) →
        ρ.IsIntersectionCohomologySystem P μ A →
          ∃ i, ∃ v ∈ wt.part A y, ((ρ.cohomologyCupMap P (hc i)).app A).hom v ≠ 0)
    (M : MonoidalCategory (ρ.SatakeCategory P))
    (hlin : ∃ _ : MonoidalPreadditive (ρ.SatakeCategory P),
      MonoidalLinear k (ρ.SatakeCategory P))
    (hconv : ρ.IsConvolutionProduct P (fun A B => A ⊗ B))
    (μ : (ρ.cohomology P γ).Monoidal)
    (hdeg : (ρ.cohomologyGrading P γ).IsMonoidal) (hwtmon : wt.IsMonoidal)
    (hder : ∀ i, (ρ.cohomology P γ).IsMonoidalDerivation (ρ.cohomologyCupMap P (hc i)))
    (hswap : ∀ A B : ρ.SatakeCategory P, ∃ s : A ⊗ B ⟶ B ⊗ A,
      Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map s =
        (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
          Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) :
    ∃ (_ : HasFiniteProducts (ρ.SatakeCategory P)) (_ : HasKernels (ρ.SatakeCategory P))
      (_ : HasCokernels (ρ.SatakeCategory P)) (_ : IsNormalMonoCategory (ρ.SatakeCategory P))
      (_ : IsNormalEpiCategory (ρ.SatakeCategory P)),
    letI : Abelian (ρ.SatakeCategory P) := {}
    (∀ l, P.IsDominant l → ∃ A, ρ.IsIntersectionCohomologySystem P l A) ∧
    (∀ A, ρ.IsSumOfIntersectionCohomology P A) ∧
    (∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      ρ.IsSatakeModule P n A → ∀ l : X →+ ℤ,
        Function.Bijective ((ρ.weightFunctorToClosure P n l).app A).hom ∧
          Set.BijOn ((deRhamRestriction (ρ.latticeAmbient n k)
            (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app A).hom
            (ρ.weightSubspace P n l A) Set.univ) ∧
    (ρ.cohomology P γ).Faithful ∧ PreservesFiniteLimits (ρ.cohomology P γ) ∧
    PreservesFiniteColimits (ρ.cohomology P γ) ∧
    ∃ (M : MonoidalCategory (ρ.SatakeCategory P))
      (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (wt : (ρ.cohomology P γ).Grading (X →+ ℤ)),
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart P γ A l) ∧
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory P), MonoidalLinear k (ρ.SatakeCategory P)) ∧
      ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      ∃ μ : (ρ.cohomology P γ).Monoidal,
        (ρ.cohomologyGrading P γ).IsMonoidal ∧ wt.IsMonoidal ∧
        (ρ.cohomology P γ).IsMonoidalDerivation (ρ.cohomologyCupMap P hc) ∧
        ∃ (S : SymmetricCategory (ρ.SatakeCategory P))
          (hS : ∀ A B : ρ.SatakeCategory P,
            Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
              (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A),
          (∀ S' : SymmetricCategory (ρ.SatakeCategory P),
            (letI := S'; ∀ A B : ρ.SatakeCategory P,
              Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B ≫ (ρ.cohomology P γ).map (β_ A B).hom =
                (β_ ((ρ.cohomology P γ).obj A) ((ρ.cohomology P γ).obj B)).hom ≫
                  Functor.LaxMonoidal.μ (ρ.cohomology P γ) B A) → S' = S) ∧
          letI : (ρ.cohomology P γ).Braided := { μ with braided := hS }
          Functor.IsNeutralTannakian k (ρ.cohomology P γ) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hnepi, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let A₁ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hnepi
      has_finite_products := hfp }
  have := additive_cohomology ρ P γ
  have := linear_cohomology ρ P γ
  have hcentral : ∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
      ρ.IsIntersectionCohomologySystem P c A →
        Module.finrank k ((ρ.cohomology P γ).obj A) = 1 ∧ wt.part A c ≠ ⊥ := fun c A hcc hA => by
    have hd := (isDominant_neg_of_orthogonal P hcc).1
    have hne := htop c A hd hA
    have htop' : wt.part A c = ⊤ := eq_top_iff.2 <| (wt.iSup_eq_top A).ge.trans <|
      iSup_le fun a => by
        by_cases ha : wt.part A a = ⊥
        · exact ha ▸ bot_le
        · rw [eq_of_grassmannianPoint_mem_central hG P ρ hcc (hsupp c a A hd hA ha)]
    have hle := hone c A hcc hA
    have hge := Submodule.one_le_finrank_iff.2 hne
    rw [htop', finrank_top] at hle hge
    exact ⟨le_antisymm hle hge, hne⟩
  have := isSemisimpleCategory_satakeCategory hG P ρ (ρ.cohomology P γ) wt hwtmon
      (fun i => ρ.cohomologyCupMap P (hc i)) hder hcup hsupp htop hone htwo hne hswap
  refine ⟨hfp, inferInstance, inferInstance, hnm,
    hnepi, fun l hl =>
      MatrixRealisation.exists_isIntersectionCohomologySystem hG P ρ hl,
    isSumOfIntersectionCohomology_of_isSemisimpleCategory hG,
    fun n A hA l => by
      rw [weightSubspace_eq_closureWeights hG hA l]
      exact weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l,
    inferInstance, inferInstance, inferInstance, M, hc j, wt,
    fun A l => (hwt A l).trans (cohomologyWeightPart_eq_closureWeightPart hG γ A l).symm,
    hlin, hconv, μ, hdeg, hwtmon, hder j, ?_⟩
  obtain ⟨⟨B, hB, huniq⟩, hsymm⟩ :=
    FibreFunctor.existsUnique_symmetric_braiding (ρ.cohomology P γ) hswap
  let S : SymmetricCategory (ρ.SatakeCategory P) :=
    { toBraidedCategory := B, symmetry := hsymm B hB }
  refine ⟨S, hB, fun S' hS' => ?_, ?_⟩
  · have h := huniq S'.toBraidedCategory hS'
    cases S'
    subst h
    rfl
  · let _ : (ρ.cohomology P γ).Braided := { μ with braided := hB }
    exact FibreFunctor.isNeutralTannakian_of_invertible_lines (ρ.cohomology P γ) fun L hL =>
      exists_tensor_inverse_of_faithful hG P ρ (ρ.cohomology P γ) wt hcentral htwo hwtmon L hL

end SatakePackage.LanglandsSatake

end
