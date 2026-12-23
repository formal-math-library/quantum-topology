import Canon.Lemmas.LanglandsStatement.Satake.AmbientCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.IrreducibleProduct
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Grassmannians are irreducible

The Plücker coordinate ring over a field is a domain, so the Grassmannian is irreducible; its
charts are affine spaces, so it stays irreducible over every larger field.

## Main results

* `Grassmannian.irreducibleSpace_scheme`, `Grassmannian.geometricallyIrreducible_toBase`.
-/

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

noncomputable section

namespace Grassmannian

variable {k : Type u} [Field k] {ι : Type u} {d : ℕ} {J : Fin d → ι}

/-- The minors of different columns do not vanish. -/
theorem coordinate_ne_zero (hJ : Function.Injective J) : coordinate (k := k) J ≠ 0 := fun h => by
  have := isUnit_eval_normalMatrix (k := k) hJ
  rw [h, map_zero] at this
  exact not_isUnit_zero this

/-- The Grassmannian over a field is irreducible. -/
theorem irreducibleSpace_scheme (hJ : Function.Injective J) : IrreducibleSpace (scheme k ι d) := by
  let 𝒜 := grading k ι d
  have hbot : ¬HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥ := fun h =>
    coordinate_ne_zero hJ (Ideal.mem_bot.1
      (show coordinate J ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal from
        h (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (coordinate_mem_grading J))))
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, by simpa using Ideal.isPrime_bot, hbot⟩
  show IrreducibleSpace (ProjectiveSpectrum 𝒜)
  have h : closure {η} = Set.univ := Set.eq_univ_of_forall fun x =>
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
      (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← h]
  exact isIrreducible_singleton.closure

/-- An affine space is geometrically irreducible. -/
theorem geometricallyIrreducible_mvPolynomial (σ : Type u) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)))) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k))) =
      (AffineSpace.SpecIso σ (.of k)).inv ≫ 𝔸(σ; Spec (.of k)) ↘ Spec (.of k) :=
    (AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of k)).symm
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [h, MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible)]
  infer_instance

variable (k ι) in
/-- **The Grassmannian over a field is geometrically irreducible.** -/
theorem geometricallyIrreducible_toBase [Fintype ι] (d : Fin (Fintype.card ι + 1)) :
    GeometricallyIrreducible (toBase k ι d) := by
  obtain ⟨J, hJ⟩ : ∃ J : Fin d → ι, Function.Injective J := by
    obtain ⟨J⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := ι)
      (by simpa using Nat.le_of_lt_succ d.2)
    exact ⟨J, J.injective⟩
  have := irreducibleSpace_scheme (k := k) hJ
  have := isIso_normalMatrix_liftPoint k hJ
  let i := chartPoint (k := k) (normalMatrix k J) J (isUnit_det_normalMatrix k hJ)
  have : IsOpenImmersion i := by
    dsimp only [i]
    unfold chartPoint point
    infer_instance
  have : GeometricallyIrreducible (i ≫ toBase k ι d) := by
    rw [show i ≫ toBase k ι d = _ from point_toBase _ _ _ _]
    exact geometricallyIrreducible_mvPolynomial _
  exact geometricallyIrreducible_of_isOpenImmersion i _

end Grassmannian

end
