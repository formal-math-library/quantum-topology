/-
The signature of a manifold which can be deformed into its boundary.
-/
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Signature zero by deformation into the boundary

If an oriented manifold `W` can be deformed into its boundary, every class of `H^{2k}(W, ∂W; ℝ)`
becomes zero in `H^{2k}(W; ℝ)`, so the intersection form of every fundamental cycle vanishes.

## Main results

* `Manifold.IsSignature.eq_zero_of_homotopy`: such a manifold has no signature but zero.
-/

open scoped Manifold
open Module AlgebraicTopology CategoryTheory Simplicial Opposite

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ} {s : ℤ}

/-- If the boundary of the chain `z` is carried by `S`, the cup square on `z` of a relative
cocycle which is an absolute coboundary vanishes. -/
theorem linearCombination_cochainCup_self_eq_zero_of_coboundary {X : Type u} [TopologicalSpace X]
    {S : Set X} {m : ℕ} {z : singularChain X (m + m)}
    (hz : singularChainBoundary X (m + m) z ∈ singularChainsIn X S (m + m - 1))
    (φ : relativeCocycles ℝ X ℝ S m) (hcob : φ.1 ∈ singularCoboundariesB ℝ X ℝ m) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) m m φ.1 φ.1) z = 0 := by
  cases m with
  | zero =>
    rw [mem_singularCoboundaries_zero.1 hcob, map_zero, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ p =>
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 hcob
    have key := IntersectionForm.linearCombination_cochainCupAux_coboundary_left
      (N := p + 1 + (p + 1)) (by omega) hz χ φ.2.2 fun σ hσ => by
        rw [cochainCupAux_apply, IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _
          fun t => by
            rw [IntersectionForm.toMap_map]
            exact hσ _, map_zero]
    rw [hχ] at key
    exact key

/-- **A manifold which can be deformed into its boundary has no signature but zero.** -/
theorem IsSignature.eq_zero_of_homotopy (h : IsSignature k o s) (r : C(W, W))
    (hr : ∀ x, r x ∈ J.boundary W) (F : (ContinuousMap.id W).Homotopy r) : s = 0 := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  suffices hQ0 : Q = 0 by
    rw [hQ0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
    simp
  ext x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hcob : φ.1 ∈ singularCoboundariesB ℝ W ℝ (2 * k) := by
    have key := singularCochainMap_sub_mem_singularCoboundaries ℝ ℝ (2 * k) F ⟨φ.1, φ.2.2⟩
    have h0 : singularCochainMap ℝ ℝ (2 * k) r φ.1 = 0 := by
      funext σ
      rw [singularCochainMap_apply]
      exact IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _ fun t => hr _
    rwa [singularCochainMap_id, LinearMap.id_apply, h0, sub_zero] at key
  rw [hQ, zero_apply]
  exact linearCombination_cochainCup_self_eq_zero_of_coboundary hz.2.1 φ hcob

end Manifold
