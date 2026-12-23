/-
Points that normalise the Lie algebra of a torus, as elements of the Weyl group of the root datum.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.WeylGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Normalisers of the torus

Let a torus of a connected affine group have a root decomposition. A point whose adjoint action
preserves the Lie algebra of the torus acts on it as an element of the Weyl group of the root datum
(`StatementNotions.CommutingPairs.exists_weylGroup_adjoint`).
-/

open AffineGroup
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι Λ Y} {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (F : RootDecomposition φ₀ R)

include F in
/-- The Weyl group of a torus comes from the Weyl group of its root datum. -/
theorem exists_weylGroup_torusVector [ConnectedSpace (PrimeSpectrum H)] (σ : torusWeylGroup φ₀) :
    ∃ w ∈ Subgroup.closure (Set.range R.reflection), ∀ l : Λ →+ ℂ,
      σ • torusVector ℂ Λ l = torusVector ℂ Λ (l.comp (w : Λ →+ Λ)) := by
  induction (F.closure_rootReflections_eq_top ▸ Subgroup.mem_top σ : σ ∈ Subgroup.closure _)
    using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨i, h, h2, hσ⟩ := hσ
    have hσ (x) : σ • x = x - characterDifferential (R.root i) x • h := hσ x
    have h1 : σ ≠ 1 := fun h1 => by
      have h3 := hσ h
      rw [h1, one_smul, h2, eq_comm, sub_eq_self] at h3
      rw [(smul_eq_zero.1 h3).resolve_left two_ne_zero, map_zero] at h2
      exact two_ne_zero h2.symm
    obtain ⟨j, hj⟩ := F.exists_eq_rootReflection h1 (a := characterDifferential (R.root i))
      fun x hx => by rw [hσ, hx, zero_smul, sub_zero]
    refine ⟨R.reflection j, Subgroup.subset_closure ⟨j, rfl⟩, fun l => ?_⟩
    rw [hj, characterDifferential_torusVector, ← map_smul, ← map_sub]
    congr 1
    ext m
    simp [RootPairing.reflection_apply, corootMap_apply, mul_comm]
  | one => exact ⟨1, one_mem _, fun l => one_smul _ _⟩
  | mul σ τ _ _ hσ hτ =>
    obtain ⟨w, hw, hσ⟩ := hσ
    obtain ⟨v, hv, hτ⟩ := hτ
    exact ⟨v * w, mul_mem hv hw, fun l => by rw [mul_smul, hτ, hσ]; rfl⟩
  | inv σ _ h =>
    obtain ⟨w, hw, h⟩ := h
    refine ⟨w⁻¹, inv_mem hw, fun l => ?_⟩
    rw [inv_smul_eq_iff, h]
    congr 1
    ext m
    exact congrArg l (w.symm_apply_apply m).symm

include F in
/-- A point that normalises the Lie algebra of the torus acts on it as an element of the Weyl
group. -/
theorem exists_weylGroup_adjoint [ConnectedSpace (PrimeSpectrum H)] {z : Points ℂ H ℂ}
    (hz : ∀ x, PointDerivation.adjoint z.hom (PointDerivation.map φ₀ x) ∈
      (PointDerivation.map φ₀).range) :
    ∃ w ∈ Subgroup.closure (Set.range R.reflection), ∀ l : Λ →+ ℂ,
      PointDerivation.adjoint z.hom (torusLie φ₀ l) = torusLie φ₀ (l.comp (w : Λ →+ Λ)) := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_torusWeylGroup_of_adjoint_mem F.surjective
    (g := WithConv.toConv z.hom) hz
  obtain ⟨w, hw, h'⟩ := exists_weylGroup_torusVector F ⟨σ, hσ⟩
  refine ⟨w, hw, fun l => ?_⟩
  rw [← map_torusVector, ← map_torusVector, ← h']
  exact (h _).symm

end StatementNotions.CommutingPairs
