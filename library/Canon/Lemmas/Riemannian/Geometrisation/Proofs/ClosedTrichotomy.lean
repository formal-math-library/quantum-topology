/-
Closed irreducible 3-manifolds are hyperbolic, Seifert fibred or have an incompressible torus.
-/
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.LongTimeArgument
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus

/-!
# Closed manifolds: hyperbolic, Seifert fibred or with a torus

A closed orientable irreducible 3-manifold with infinite fundamental group is hyperbolic, is
Seifert fibred, or has a two-sided torus injective on fundamental groups, given almost geometric
metrics of every level from the flow with surgery and the hyperbolisation of Haken manifolds
bounded by tori.  This is the input of the existence of torus decompositions.

Route: a manifold that is neither Seifert fibred nor has such a torus is hyperbolic by the
long-time argument, in which a cusped limit loses volume.

## Main results

* `Geometrisation.exists_hyperbolic_or_seifertFibration_or_torus`: for one manifold.
* `Geometrisation.hyperbolic_or_seifertFibration_or_torus_of_supply`: for all of them at once.
-/

open Bundle Set MeasureTheory Filter Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsIrreducible IsPi1Injective SeifertFibration)

noncomputable section

namespace Geometrisation

open Riemannian

/-- A collared torus that is injective on fundamental groups at one point spans a torus that is
injective on them. -/
private theorem isPi1Injective_range_of_injective {M : Type} [TopologicalSpace M]
    {c : Canon.Torus × ℝ → M} (hc : IsOpenEmbedding c)
    (hinj : Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, M)) (1, 1))) :
    IsPi1Injective (range fun p => c (p, 0)) := by
  let f : C(Canon.Torus, M) := ⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩
  have hall : ∀ a, Injective (FundamentalGroup.map f a) := fun a g g' hgg => by
    let p : Path a ((1, 1) : Canon.Torus) := PathConnectedSpace.somePath _ _
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
    apply hinj
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath f p,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath f p, hgg]
  exact Canon.isPi1Injective_range (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) fun a l hl =>
    Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ _).1 (hall a) _
      (Path.Homotopic.Quotient.eq.2 hl))

/-- **Closed irreducible manifolds.**  A closed orientable irreducible 3-manifold with infinite
fundamental group is hyperbolic, is Seifert fibred or has a two-sided torus injective on
fundamental groups. -/
theorem exists_hyperbolic_or_seifertFibration_or_torus {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hor : Manifold.IsOrientableB (𝓡 3) M) (hirr : IsIrreducible M) (x : M)
    [Infinite (FundamentalGroup M x)]
    {θ rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hθ : ∀ j, 0 < θ j) (hrbar : ∀ j, 0 < rbar j)
    (hsupply : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g θ rbar K k)
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    (∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : M => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
    Nonempty (SeifertFibration M) ∨
    ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧
      IsPi1Injective (range fun p => c (p, 0)) := by
  rcases isEmpty_or_nonempty (SeifertFibration M) with hsf | hsf
  swap
  · exact .inr (.inl hsf)
  by_cases hnt : ∀ (c : Canon.Torus × ℝ → M) (hc : IsOpenEmbedding c), ¬ Injective
      (FundamentalGroup.map (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ :
        C(Canon.Torus, M)) (1, 1))
  · exact .inl (exists_hyperbolic_of_supply hor hirr x hsf hnt hθ hrbar hsupply hhyp)
  · push Not at hnt
    obtain ⟨c, hc, hinj⟩ := hnt
    exact .inr (.inr ⟨c, hc, isPi1Injective_range_of_injective hc hinj⟩)

/-- **The trichotomy for all closed manifolds**: the input of torus decompositions, from the
supply of almost geometric metrics and Haken hyperbolisation. -/
theorem hyperbolic_or_seifertFibration_or_torus_of_supply
    (hsupply : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M], Manifold.IsOrientableB (𝓡 3) M → IsIrreducible M → ∀ x : M,
      Infinite (FundamentalGroup M x) →
      ∃ (θ rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ), (∀ j, 0 < θ j) ∧ (∀ j, 0 < rbar j) ∧
        ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
        ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
          (Riemannian.volumeMeasure g).real univ ≤
            (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
          IsAlmostGeometric g θ rbar K k)
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤)
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (hor : Manifold.IsOrientableB (𝓡 3) N) (hirr : IsIrreducible N) (x : N)
    (hinf : Infinite (FundamentalGroup N x)) :
    (∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun p : N => TangentSpace (𝓡 3) p),
      Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
    Nonempty (SeifertFibration N) ∨
    ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
      IsPi1Injective (range fun p => c (p, 0)) := by
  borelize N
  obtain ⟨θ, rbar, K, hθ, hrbar, hs⟩ := hsupply N hor hirr x hinf
  exact exists_hyperbolic_or_seifertFibration_or_torus hor hirr x hθ hrbar hs hhyp

end Geometrisation

end
