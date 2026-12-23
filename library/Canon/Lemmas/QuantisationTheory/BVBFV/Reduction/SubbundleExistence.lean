/-
The order on the spaces of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.SubbundleComplement
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.EmbeddingLaws
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.MendedClasses

/-!
# The order on the spaces of residual fields

One space of residual fields is a smaller one than another exactly if it is a BV subbundle of it
with an acyclic complement.

## Main results

* `QuantisationTheory.BVBFV.exists_isResidualReduction_iff_isBVSubbundle`
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]

/-- **The order on the spaces of residual fields.**  `W'` is a smaller space of residual fields
inside `W` for some matrix if and only if a matrix makes it a BV subbundle of `W` such that `W` is
the odd symplectic product of the image and an acyclic complement: the classes can be mended. -/
theorem exists_isResidualReduction_iff_isBVSubbundle [Nonempty ι] :
    (∃ M, IsResidualReduction W W' M) ↔
      ∃ (M : Bool → W'.Res → W.Res → ℝ) (Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g)
        (C : ∀ g, Submodule ℝ (residualPart W ι g)),
        (∀ g x, (Φ g x).1 = x.1 ᵥ* reductionMatrix W W' ι M) ∧
        IsBVSubbundle (residualForm W ι) (residualForm W' ι) Φ ∧
        IsSymplecticProduct (residualForm W ι) (fun g => LinearMap.range (Φ g)) C ∧
        IsAcyclic (fieldDifferential W ι) C ∧
        ∀ g x, fieldDifferential W ι g (Φ g x) = Φ (g - 1) (fieldDifferential W' ι g x) := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨Φ, C, π, hΦ, hsub, hprod, hC, -, -, -, hd⟩ :=
      (isResidualReduction_iff_isBVSubbundle (ι := ι)).1 hM
    exact ⟨M, Φ, C, hΦ, hsub, hprod, hC, fun g x => (hd g x).1⟩
  · rintro ⟨M, Φ, C, hΦ, hsub, -, -, hd⟩
    have hform : ∀ g h, ∀ x ∈ residualPart W' ι g, ∀ y ∈ residualPart W' ι h,
        coordinatePairing n W.deg (x ᵥ* reductionMatrix W W' ι M)
          (y ᵥ* reductionMatrix W W' ι M) = coordinatePairing n W'.deg x y :=
      fun g h x hx y hy => by
        rw [← hΦ g ⟨x, hx⟩, ← hΦ h ⟨y, hy⟩]
        exact hsub.1 g h ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨h1, h2, h3, h4⟩ := reduction_laws_of_vecMul
      (fun g x hx => hΦ g ⟨x, hx⟩ ▸ (Φ g ⟨x, hx⟩).2) hform fun g x hx => by
        rw [← hΦ g ⟨x, hx⟩]
        exact (congrArg Subtype.val (hd g ⟨x, hx⟩)).trans (hΦ _ _)
    obtain ⟨T, S, -, h⟩ := exists_isResidualReduction_mul h1 h2 h3 h4
    exact ⟨_, h⟩

end QuantisationTheory.BVBFV
