import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.CovectorDensity
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice

/-!
# Isolated covectors of crystals with constant characteristic variety

A crystal with constant characteristic variety has the covectors over the constants and their
limits.  So a chart isolates all of them if it isolates those over the constants.

## Main result

* `SatakeTheory.MainEquivalence.isolates_of_isConstantCovectorOf`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End F}

/-- **A chart isolates all covectors** of a crystal if it isolates those over the constants. -/
theorem isolates_of_isConstantCovectorOf (hY : Y.HasFibreProducts)
    (hα : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → ξ.IsIsotropic) {a : Y.obj} {n : ℕ}
    (S : SliceChart Y a n) {c : Fin n → k} {I : Finset (Fin n)}
    (h : ∀ ⦃x : Y.obj⦄ (ξ : Covector x), IsConstantCovectorOf α ξ → S.Isolates c I ξ)
    {x : Y.obj} {ξ : Covector x} (hξ : IsCovectorOf α ξ) : S.Isolates c I ξ := by
  intro g h₁ h₂ h₃ l
  have := S.smooth
  have key (f : MvPolynomial (Fin n) (Y.p.obj S.point))
      (hf : ∀ ⦃y : Y.obj⦄ (g' : S.point ⟶ y) (ζ : Covector y),
        (∀ l, (Y.p.map g').hom (S.coordinates.coord l) = 0 ∧
          (S.weight l ≤ 0 → ζ.coordinates S.coordinates g' l = 0)) →
            f.eval₂ (Y.p.map g').hom.toRingHom (ζ.coordinates S.coordinates g') = 0) :
      f.eval₂ (Y.p.map g).hom.toRingHom (ξ.coordinates S.coordinates g) = 0 := by
    by_contra hne
    obtain ⟨y, g', ζ, hζ, hf', hrel⟩ :=
      exists_isConstantCovectorOf hY hα S.hasInfinitesimalLifting S.coordinates g hξ hne
    refine hf' (hf g' ζ (h ζ hζ g' (fun l hl ↦ ?_) (fun l hl ↦ ?_) fun l hl hl' ↦ ?_))
    · simpa using hrel (.C (S.coordinates.coord l)) (by simpa using h₁ l hl)
    · simpa [sub_eq_zero] using hrel (.X l - .C (algebraMap k _ (c l))) (by simp [h₂ l hl])
    · simpa using hrel (.X l) (by simpa using h₃ l hl hl')
  exact ⟨by simpa using key (.C (S.coordinates.coord l)) fun y g' ζ H ↦ by simpa using (H l).1,
    fun hl ↦ by simpa using key (.X l) fun y g' ζ H ↦ by simpa using (H l).2 hl⟩

end SatakeTheory.MainEquivalence

end
