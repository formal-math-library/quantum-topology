/-
The signature of a closed oriented smooth manifold is that of the topological manifold.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.TopManifold.Closed
import Canon.TopManifold.Signature

/-!
# The signature of a smooth manifold and of its topological manifold

The signature of a smooth manifold of dimension `4k` is defined for an orientation of its tangent
spaces and allows a boundary; the signature of a closed topological manifold is defined for a cycle
that generates the local homology at every point.  A fundamental cycle of an orientation of the
tangent spaces is such a cycle, and with it the two signatures of a closed smooth manifold are the
same integer.

## Main results

* `SharedLemmasB.SmoothSignature.isFundamentalCycle`: the fundamental cycles.
* `SharedLemmasB.SmoothSignature.isSignature_iff`: the signatures.
-/

open AlgebraicTopology Module CategoryTheory
open scoped Manifold

noncomputable section

namespace SharedLemmasB.SmoothSignature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [CompactSpace W]

/-- A closed manifold is a closed topological manifold of the dimension of its model. -/
theorem isClosedManifold (J : ModelWithCorners ℝ E H) [BoundarylessManifold J W] {n : ℕ}
    (hn : finrank ℝ E = n) : TopManifold.IsClosedManifold n W := by
  have e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hn, finrank_euclideanSpace_fin])
  exact TopManifold.isClosedManifold_of_compactSpace fun x =>
    ⟨((chartAt H x).trans (Manifold.interiorModel J)).transHomeomorph e.toHomeomorph,
      mem_chart_source H x, Manifold.chartAt_mem_source_interiorModel J W x⟩

variable {J : ModelWithCorners ℝ E H} [IsManifold J 1 W] [BoundarylessManifold J W]
  {o : Manifold.Orientation J W}

omit [CompactSpace W] in
/-- **A fundamental cycle of an orientation of the tangent spaces** of a manifold without boundary
has no boundary and generates the local homology at every point. -/
theorem isFundamentalCycle {n : ℕ} {z : singularChain W n}
    (hz : Manifold.IsFundamentalCycle o z) : TopManifold.IsFundamentalCycle z := by
  refine ⟨hz.boundary_eq_zero, fun x c hc => ?_⟩
  have hx : J.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  cases n with
  | zero =>
    obtain ⟨a, b, t₀, τ, w, u, s, -, hor, -, hp, hτ, hu, hw⟩ := hz.2.2 x hx
    have hs : s * s = 1 := by rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    have hx₀ : SingularSimplex.toMap τ t₀ = x :=
      (hτ t₀).2.trans (by rw [hp]; exact extChartAt_to_inv x)
    -- the other simplices of the chain lie off the point
    have hc' : c - Finsupp.single τ (c τ) ∈ singularChainsIn W {x}ᶜ 0 := by
      refine (mem_singularChainsIn_iff _).2 fun σ hσ t hxt => ?_
      have hστ : σ = τ := SingularSimplex.ext_toMap fun t' => by
        rw [Subsingleton.elim t' t₀, hx₀, ← Set.mem_singleton_iff.1 hxt, Subsingleton.elim t t₀]
      rw [hστ, Finsupp.mem_support_iff] at hσ
      exact hσ (by simp)
    refine ⟨c τ * s, -((c τ * s) • w), c - Finsupp.single τ (c τ) - (c τ * s) • u,
      Submodule.sub_mem _ hc' (Submodule.smul_mem _ _ hu), ?_⟩
    have h1 : (c τ * s) • Finsupp.single τ s = Finsupp.single τ (c τ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_assoc, hs, mul_one]
    rw [map_neg, map_smul, hw, ← h1]
    module
  | succ d => exact Manifold.IsLocalCycleAt.exists_homologousRel_zsmul hz.1 hx (hz.2.2 x hx) hc

/-- **The signature of a closed oriented smooth manifold is that of the topological manifold** with
any fundamental cycle of the orientation. -/
theorem isSignature_iff {k : ℕ} (hW : TopManifold.IsClosedManifold (2 * k + 2 * k) W)
    {z : singularChain W (2 * k + 2 * k)} (hz : Manifold.IsFundamentalCycle o z) {s : ℤ} :
    Manifold.IsSignature k o s ↔ s = manifoldSignature hW z (isFundamentalCycle hz) := by
  have h : Manifold.IsSignature k o (manifoldSignature hW z (isFundamentalCycle hz)) := by
    have key : ∀ S : Set W, S = ∅ → ∃ Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ S (2 * k)),
        (∀ φ : relativeCocycles ℝ W ℝ S (2 * k), Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) ∧
        manifoldSignature hW z (isFundamentalCycle hz) = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := by
      rintro _ rfl
      exact ⟨middleIntersectionForm _, middleIntersectionForm_mk _, rfl⟩
    obtain ⟨Q, hQ, hs⟩ := key (J.boundary W) ModelWithCorners.Boundaryless.boundary_eq_empty
    exact Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨z, Q, hz, hQ, hs⟩
  exact ⟨fun hs => hs.eq_of_compactSpace h, fun hs => hs ▸ h⟩

end SharedLemmasB.SmoothSignature

end
