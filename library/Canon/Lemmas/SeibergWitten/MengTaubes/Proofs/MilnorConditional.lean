/-
The Meng-Taubes theorem from counts of data and a comparison with the torsion.
-/
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.GroupRing.Expansion
import Canon.Lemmas.SeibergWitten.Chambers.LimitInvariant
import Canon.Lemmas.SeibergWitten.MengTaubes.Proofs.ClassExists
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatchCone

/-!
# The Meng-Taubes theorem from its inputs

The theorem follows from the counts of one datum in each structure and their comparison with a
Milnor torsion: along an open cone of classes when `b₁ ≥ 2`, and in the chamber of the generator
when `b₁ = 1`, where the limit of large perturbations is the count in that chamber.

## Main results

* `SeibergWitten.MengTaubes.milnorTorsion_of_counts`: the theorem from these inputs.
-/

universe u

open scoped Manifold ContDiff algebraMap
open AlgebraicTopology Set Module GroupRing

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide

/-- **The Meng-Taubes theorem from one count for each structure.** -/
theorem milnorTorsion_of_counts
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Topology.CWComplex (Set.univ : Set M)] [Topology.CWComplex.Finite (Set.univ : Set M)]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 1 ≤ bettiNumber 1 M)
    (h₂ : 2 ≤ bettiNumber 1 M → ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
      (∀ S, IsInvariant o S (SW S)) ∧ (Function.support SW).Finite ∧
      ∃ y : MonoidAlgebra ℤ (Multiplicative ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
        Topology.CWComplex.IsMilnorTorsion (X := M) (y : FractionRing _) ∧
      ∃ U : Set (((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+ ℤ),
        IsOpenCone U ∧ U.Nonempty ∧ ∀ ψ ∈ U,
          (IsFiniteBelow ψ fun c =>
            ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) ∧
          ∃ P : LaurentSeries ℤ, P ≠ 0 ∧ ∃ (k : ℤ) (σ : ℤˣ),
            P * doubledSeries (mapSeries ψ fun c =>
                ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S c), SW S) =
              HahnSeries.single k (σ : ℤ) * (P * doubledSeries
                (mapSeries ψ fun c => y.coeff (Multiplicative.ofAdd (-c)))))
    (h₁ : bettiNumber 1 M = 1 → ∀ (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) (c₀ :
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)), α c₀ = 1 →
      ∃ SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ,
        (∀ S, HasStretchedCount o S c₀ (SW S)) ∧
        (∀ j : ℤ, {S | SW S ≠ 0 ∧
          IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))}.Finite) ∧
        ∃ (a : GroupRing.expansionSubalgebra (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))) (ε : ℤˣ) (m : ℤ),
          Topology.CWComplex.IsMilnorTorsion (X := M) (a : FractionRing _) ∧
          ∀ j : ℤ, ((∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M)
                (_ : IsHalfChernClass o S (QuotientAddGroup.mk (j • c₀))), SW S : ℤ) : ℚ) =
            ε * GroupRing.tExpansion (Multiplicative.ofAdd (QuotientAddGroup.mk c₀)) a
              (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀)))) :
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
                (Multiplicative.ofAdd (QuotientAddGroup.mk ((j - m) • c₀))))  := by
  classical
  refine ⟨fun hb₂ => ?_, fun hb₁ α c₀ hc₀ => ?_⟩
  · obtain ⟨SW, hSW, hsupp, y, hy, U, hU, hne, hψ⟩ := h₂ hb₂
    have hiff : ∀ S n, IsInvariant o S n ↔ n = SW S := fun S n => by
      obtain ⟨-, -, η, g, e, he, u, hu, hg, ho, -, hS, hη, hn⟩ := hSW S
      exact isInvariant_iff_eq_of_count hb₂ g hu hg ho hS hη hn n
    have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
    have hconj : ∀ S, SW S.conj = SW S := fun S =>
      ((hiff S (SW S.conj)).1 ((isInvariant_conj_iff o S _).1 ((hiff S.conj _).2 rfl)))
    exact ⟨SW, hiff, hsupp, exists_symmetric_milnorTorsion_of_cone SW hconj hy hU hne
      (fun ψ h => (hψ ψ h).1) fun ψ h => (hψ ψ h).2⟩
  · obtain ⟨SW, hSW, hfin, hsum⟩ := h₁ hb₁ α c₀ hc₀
    have ht : ¬ IsOfFinAddOrder c₀ := fun h => by
      obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
      have := congrArg α hn0
      simp [hc₀, hn.ne'] at this
    have hαt : 0 < α c₀ := by simp [hc₀]
    refine ⟨SW, fun g => ⟨?_, fun φ hφ S n hn => ?_⟩, hfin, hsum⟩
    · obtain ⟨S₀, -⟩ := exists_isHalfChernClass o (QuotientAddGroup.mk c₀)
      obtain ⟨e₀, he₀, -, -, -, ho₀, -⟩ := hSW S₀
      obtain ⟨e, he, hg, ho⟩ := exists_orthonormal_frame_orientation g o he₀ ho₀
      obtain ⟨φ, hw, hφ, hcl⟩ := Chambers.exists_circleMap_mapPerturbation_mem he g hg o ho α
      refine ⟨φ, hw, fun S => (hSW S).isLimitInvariant hb₁ ht hw hαt hφ
        fun {e'} he' hg' ho' r k => ?_⟩
      exact closedTwoForms_eq_of_frames he he' k ▸ hcl r k
    · have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      exact (hSW S).eq_of_isLimitInvariant hb₁ ht hφ hαt
        (contMDiff_coe_sphere.comp φ.contMDiff) hn

end SeibergWitten.MengTaubes

end
