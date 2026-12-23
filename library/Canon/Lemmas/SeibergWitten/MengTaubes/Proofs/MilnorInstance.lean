/-
The Meng-Taubes theorem from the monopole counts on data.
-/
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.Instance
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.MilnorTorsionFromCounts
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ReadFromCounts

/-!
# The Milnor torsion from the counts on data

The Seiberg-Witten invariants are the coefficients of the Milnor torsion, from the braid
system of the monopole counts on data and the reading of the data of a closed piece.

## Main results

* `SeibergWitten.MengTaubes.milnorTorsion_of_data`: the theorem.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial algebraMap Topology
open AlgebraicTopology Set Metric Module GroupRing Knot SingularHomology Filter AddMonoidAlgebra
open Braid Braid.BraidGroup Kirby.CrossingCircle

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

open OnData

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

/-- **The theorem of Meng and Taubes from the rules of the monopoles on data.** -/
theorem milnorTorsion_of_data
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M) :
    (2 ≤ bettiNumber 1 M →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ S n, IsInvariant o S n ↔ n = SW S) ∧
        (Function.support SW).Finite ∧
        ∃ m : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
          {m' : MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) |
            Topology.CWComplex.IsMilnorTorsion (X := M)
              (m' : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
            MonoidAlgebra.mapDomain (fun h => h⁻¹) m' = m'} = {m, -m} ∧
          ∃ ε : ℤˣ, ∀ c, ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
              (_ : IsHalfChernClass o S c), SW S =
            ε * m.coeff (Multiplicative.ofAdd c)) ∧
    (bettiNumber 1 M = 1 →
      ∀ (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
        (c₀ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), α c₀ = 1 →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace (𝓡∂ 3) x),
          (∃ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α ∧
            ∀ S, IsLimitInvariant g o φ S (SW S)) ∧
          ∀ φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α →
            ∀ S n, IsLimitInvariant g o φ S n → n = SW S) ∧
        (∀ j : ℤ,
          {S | SW S ≠ 0 ∧ IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))}.Finite) ∧
        ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
          (ε : ℤˣ) (m : ℤ),
          Topology.CWComplex.IsMilnorTorsion (X := M)
            (a : FractionRing (MonoidAlgebra ℤ (Multiplicative
            ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
            AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))) ∧
          ∀ j : ℤ,
            ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
                (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))),
              SW S : ℤ) : ℚ) =
              ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
                (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀)))) := by
  obtain ⟨B, hB, hunknot, hexterior, hglue, hpants, hinv⟩ :=
    exists_braidSystem
  have hb₀ := exists_cableBands B hglue hpants hinv hexterior
  have hK : comparison.Restricts :=
    Comparison.ofDegree_restricts_of_exists_data exists_data exists_fillSign
  have hrule := hasClosedSignRule_chosenSign
  refine milnorTorsion_of_monopoleCounts hK
    _ B hB hunknot hb₀ M o hb (fun hb₂ P hP Φ hΦ => ?_) fun hb₁ P hP Φ hΦ α c₀ hc₀ => ?_
  · obtain ⟨m₀, SW, -, hinv, hcls, -, hread⟩ :=
      exists_invariants_reading exists_data hrule hP hΦ hb₂
    exact ⟨SW, P.manifold.homologyEquiv Φ.toHomeomorph m₀, hinv, hcls,
      fun ψ _ d _ => hread d⟩
  · let β₀ := QuotientAddGroup.lift (AddCommGroup.torsion _) α fun g hg =>
      AddMonoidHom.mem_ker.2 ((isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder hg))
    obtain ⟨m₀, SW, -, hSW, -, -, hread⟩ :=
      exists_stretchedCounts_reading exists_data hrule hP hΦ hb₁ β₀ hc₀
    refine ⟨SW, P.manifold.homologyEquiv Φ.toHomeomorph m₀, hSW, fun β hβ d hd => ?_⟩
    have hββ : β = β₀ := AddMonoidHom.ext fun q => by
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact hβ g
    subst hββ
    exact (hread d hd).1

end SeibergWitten.MengTaubes

end
