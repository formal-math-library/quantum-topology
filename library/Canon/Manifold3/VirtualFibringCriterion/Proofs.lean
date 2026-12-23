/-
Proof of Agol's criterion for virtual fibring.
-/
import Canon.Bridge.Proofs.EquivariantSphere.IrreducibleCovering
import Canon.Manifold3.VirtualFibringCriterion.Proofs.CoverReduction
import Canon.Manifold3.VirtualFibringCriterion.Proofs.FirstCohomology
import Canon.Manifold3.VirtualFibringCriterion.Statements

/-!
# The virtual fibring criterion, proved

The proof replaces the decomposition of sutured manifolds by Kielak's criterion in an elementary
form: the group has a rational chain and lies in a division ring with independent cosets, first
cohomology with coefficients in modules over the division ring vanishes, so on a subgroup of finite
index characters with finitely generated kernel are dense, and Stallings' theorem makes them
fibred.

* `Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved`
-/

open scoped Manifold ContDiff

namespace Manifold3

-- With the imports of the proof the C⋆-algebra structure of `ℂ` would be found before the normed
-- field, and the type would differ from that of the statement.
attribute [local instance high] NormedField.toNormedCommRing

/-- **Virtual fibring criterion** (Agol), proved.

Route: the published proof applies Gabai's sutured manifold hierarchies to a class in an RFRS
chain.  Here right-angled Artin groups are RFRS by
`SimpleGraph.RightAngledArtinGroup.hasRationalChain`; the division ring is that of Malcev–Neumann
series (`VirtualFibring.exists_cosetIndependent_of_injective`); first cohomology vanishes by
`Manifold3.exists_eq_smul_sub_fundamentalGroup`; Kielak's criterion is
`VirtualFibring.exists_normal_fg_ker`; finite covers are irreducible by
`Manifold3.isIrreducible_of_isCoveringMap_of_infinite`; classes with finitely generated kernel are
fibred by Stallings' theorem (`Manifold3.isSmoothlyFibred_and_isFibredOverCircle_of_fg_ker`).
Departures: no hierarchies; all classes are treated in one cover; the hypothesis that the manifold
is not a solid torus is not used, as a solid torus is itself fibred. -/
theorem exists_finite_covering_isFibredOverCircle_and_isQuasiFibred_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (_hsolid : ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    (hbd : HasToroidalBoundary M) (x₀ : M) (hinf : Infinite (FundamentalGroup M x₀))
    (hraag : ∃ H : Subgroup (FundamentalGroup M x₀), H.FiniteIndex ∧
      ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)) (f : H →* Γ.RightAngledArtinGroup),
        Function.Injective f) :
    (∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        IsFibredOverCircle M') ∧
    ∀ v : RealFirstCohomology M x₀, v ≠ 0 →
      ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
        (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
        ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
          IsQuasiFibred (v.comp (MonoidHom.toAdditive (FundamentalGroup.mapOfEq p hy))) :=
  exists_finite_covering_fibred_of_vanishing o hbd x₀ hinf hraag
    (fun _ _ _ _ _ _ _ _ _ hp _ _ _ => isIrreducible_of_isCoveringMap_of_infinite o hirr hinf hp)
    fun _ _ _ _ _ _ _ _ oN hN hNbd _ _ hchain _ _ _ J hι hJ V _ _ d hd =>
      exists_eq_smul_sub_fundamentalGroup hN ⟨oN⟩ hNbd hchain hι J hJ V d hd

end Manifold3
