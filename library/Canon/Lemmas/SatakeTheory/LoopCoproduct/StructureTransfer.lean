/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Coproducts
import Canon.Lemmas.SatakeTheory.CohomologyNotions.WeightBridge
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionCohomology
import Canon.Lemmas.SatakeTheory.LoopCoproduct.StructureIndependence
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# Coproducts do not depend on the monoidal structure

The coproducts of `H*(Gr)` are read off on the cohomology of convolutions, for a monoidal structure
of the Satake category and of cohomology. Let such a structure identify the Satake category with the
representations of the dual group, so that weights and the principal nilpotent correspond. Then
classes on the affine Grassmannian become functionals on the functions of the dual group, the same
ones for all these structures, and coproducts are dual to products of functions. So all of them have
the same coproducts, and the same primitive classes.

## Main results

* `SatakeTheory.exists_forall_isCoproduct_iff`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra WithConv LanglandsSatake
  CategoryTheory.FibreFunctor FurtherNotions.PrimitiveClass
open scoped DirectSum TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {O : Type u}
  [CommRing O] [HopfAlgebra k O] [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O)
  {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} (hj : ρ.IsAdjointRepresentation j)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hGd hdual hj hγ in
/-- **All monoidal structures have the same coproducts.** One algebra map from `H*(Gr)` to the
functionals on the functions of the dual group reads the coproducts for every monoidal structure
that makes the Satake category that of the representations of the dual group. -/
theorem exists_forall_isCoproduct_iff :
    ∃ φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k),
      ∀ [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
        [BraidedCategory (ρ.SatakeCategory P.toBorelTorus)]
        [(ρ.cohomology P.toBorelTorus γ).Monoidal]
        (S : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Braided]
        (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule),
        ρ.IsConvolutionProduct P.toBorelTorus (fun A B => A ⊗ B) →
        IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
          (fun A (l : Module.Dual ℤ X) =>
            ρ.cohomologyWeightPart P.toBorelTorus γ A l.toAddMonoidHom)
          (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)) Pd.torus
          Pd.principalNilpotent S β →
        ∀ (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ),
          IsCoproduct ρ γ P.toBorelTorus y t ↔
            ∀ c c' : O, valueAt (A := TotalCohomology ρ γ) φ (c * c') y =
              LinearMap.mul' k k (TensorProduct.map (valueAt (A := TotalCohomology ρ γ) φ c)
                (valueAt (A := TotalCohomology ρ γ) φ c') t) := by
  obtain ⟨S₀, β₀, _, hw, hc⟩ : ∃ (S₀ : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus)
      (β₀ : S₀ ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule), S₀.IsEquivalence ∧
      (∀ V (l : Module.Dual ℤ X), ((weightGrading ρ P.toBorelTorus γ hG hγ).part (S₀.obj V)
        l.toAddMonoidHom).map (β₀.hom.app V).hom = FDComod.weightSpace Pd.torus V l) ∧
      ∀ V, (ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)).app
          (S₀.obj V) ≫ β₀.hom.app V =
        β₀.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V Pd.principalNilpotent) := by
    obtain ⟨_, -, -, _, -, hwtmon, hder, hswap, -⟩ :=
      exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ
    obtain ⟨_, -, ⟨S₀, _, β₀, h, -⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
      γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
      (hwtmon _ fun _ _ => rfl) hder hswap
    exact ⟨S₀, β₀, h.isEquivalence, h.map_weight, h.map_endomorphism⟩
  obtain ⟨act, hact⟩ := exists_forall_isActionOf (P := P.toBorelTorus) hG hγ
  obtain ⟨φ, hφ⟩ := exists_functionals hγ hact β₀
  refine ⟨φ, ?_⟩
  intro _ _ _ S _ β hconv hS y t
  have := hS.isEquivalence
  have := hS.isMonoidal
  refine isCoproduct_iff (S := S) (β := β) hγ hconv hact (fun y V => (hφ y V).trans ?_) y t
  refine conjEnd_eq_of_pinned _ β₀ β hGd Pd
    (W := fun A l => (weightGrading ρ P.toBorelTorus γ hG hγ).part A l.toAddMonoidHom)
    (fun f l v hv => (weightGrading ρ P.toBorelTorus γ hG hγ).map_mem f hv) hw (fun V l => ?_) hc
    hS.map_endomorphism (act y) V
  refine Eq.trans (congrArg (Submodule.map _) ?_) (hS.map_weight V l)
  exact (ρ.cohomologyWeightPart_eq_closureWeightPart P.toBorelTorus hG γ _ _).symm

end SatakeTheory

end
