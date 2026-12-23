/-
The signature of a four-manifold whose two-cycles are torsion.
-/
import Canon.Lemmas.Manifold.SignatureDeform
import Canon.Lemmas.Duality.UniversalCoefficient

/-!
# Signature zero when the second homology is torsion

If every two-cycle of an oriented four-manifold has a nonzero multiple that bounds, every real
two-cocycle kills the cycles, so it is a coboundary and its cup square with itself vanishes on
each fundamental cycle when the cocycle is relative to the boundary.

## Main results

* `Manifold.isSignature_zero_of_torsion_cycles`: the signature is zero.
-/

open scoped Manifold
open Module AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W}

/-- **A four-manifold with torsion two-cycles has no signature but zero.** -/
theorem IsSignature.eq_zero_of_torsion_cycles {s : ℤ} (h : IsSignature 1 o s)
    (htors : ∀ c : singularChain W 2, singularChainBoundary W 2 c = 0 →
      ∃ (j : ℤ) (B : singularChain W 3), j ≠ 0 ∧ singularChainBoundary W 3 B = j • c) :
    s = 0 := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 h
  suffices hQ0 : Q = 0 by
    rw [hQ0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero]
    simp
  ext x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [hQ, zero_apply]
  refine linearCombination_cochainCup_self_eq_zero_of_coboundary hz.2.1 φ ?_
  suffices hker : ∀ c, singularChainBoundary W 2 c = 0 → Finsupp.linearCombination ℤ φ.1 c = 0 by
    obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (S := (∅ : Set W))
      (Module.Baer.of_divisible ℝ) (m := 1) (φ := φ.1) fun c hc => hker c
        (eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set W))) hc hc)
    exact mem_singularCoboundaries_succ.2 ⟨χ, hχ⟩
  intro c hc
  obtain ⟨j, B, hj, hB⟩ := htors c hc
  have h1 := (congrArg (Finsupp.linearCombination ℤ φ.1) hB).symm.trans
    (IntersectionForm.linearCombination_singularChainBoundary_real 2 φ.1 B)
  rw [mem_singularCocycles.1 φ.2.2, Finsupp.linearCombination_zero, LinearMap.zero_apply,
    map_zsmul] at h1
  exact (smul_eq_zero.1 h1).resolve_left hj

/-- **A four-manifold with a fundamental cycle and torsion two-cycles has signature zero.** -/
theorem isSignature_zero_of_torsion_cycles {z : singularChain W (2 * 1 + 2 * 1)}
    (hz : IsFundamentalCycle o z)
    (htors : ∀ c : singularChain W 2, singularChainBoundary W 2 c = 0 →
      ∃ (j : ℤ) (B : singularChain W 3), j ≠ 0 ∧ singularChainBoundary W 3 B = j • c) :
    IsSignature 1 o 0 := by
  obtain ⟨s, hs⟩ := exists_isSignature_of_isFundamentalCycle hz
  rwa [hs.eq_zero_of_torsion_cycles htors] at hs

end Manifold
