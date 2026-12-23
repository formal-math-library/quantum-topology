import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Matrix functions

Let the composites of `R ⟶ W ⟶ Z` and `R ⟶ T ⟶ Z` be equal, and let `E` be a sheaf on `Z`.  A vector
of `E` on `W` and a covector of `E` on `T` give a function on `R`.  If `R` parametrises isomorphisms
of two torsors, `E` comes from a representation and the vector and the covector from points, these
are the matrix coefficients of the isomorphisms.

## Main definitions and results

* `MainEquivalence.matrixFunction h u w`: the function of a vector `u` and a covector `w`.
* `MainEquivalence.map_matrixFunction`: restriction.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral Functor.LaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R R' W Z T : Prestack k} {r : R ⟶ W} {v : W ⟶ Z}
  {s : R ⟶ T} {q : T ⟶ Z}

/-- **The matrix function** of a vector `u` and a covector `w` of a sheaf, along a square. -/
def matrixFunction (h : r ≫ v = s ≫ q) {E : sheafColours Z} (u : 𝟙_ _ ⟶ (colourPullback v).obj E)
    (w : (colourPullback q).obj E ⟶ 𝟙_ _) : 𝟙_ (sheafColours R) ⟶ 𝟙_ _ :=
  ε (colourPullback r) ≫ (colourPullback r).map u ≫ restrictFunctions h.symm w

/-- Matrix functions restrict to matrix functions. -/
theorem map_matrixFunction {ρ : R ⟶ R'} {r' : R' ⟶ W} {s' : R' ⟶ T} (h : r' ≫ v = s' ≫ q)
    {E : sheafColours Z} (u : 𝟙_ _ ⟶ (colourPullback v).obj E)
    (w : (colourPullback q).obj E ⟶ 𝟙_ _) (hr : ρ ≫ r' = r) (hs : ρ ≫ s' = s)
    (h' : r ≫ v = s ≫ q) :
    ε (colourPullback ρ) ≫ (colourPullback ρ).map (matrixFunction h u w) ≫
      Functor.OplaxMonoidal.η (colourPullback ρ) = matrixFunction h' u w := by
  subst hr hs
  obtain ⟨e, he, he'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp ρ r'
  obtain ⟨d, hd, hd'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp ρ s'
  have h₁ : ε (colourPullback ρ) ≫ (colourPullback ρ).map (ε (colourPullback r')) ≫
      e.hom.app (𝟙_ _) = ε (colourPullback (ρ ≫ r')) := by
    simpa using NatTrans.IsMonoidal.unit (τ := e.hom)
  have h₂ : d.hom.app (𝟙_ _) ≫ Functor.OplaxMonoidal.η (colourPullback (ρ ≫ s')) =
      (colourPullback ρ).map (Functor.OplaxMonoidal.η (colourPullback s')) ≫
        Functor.OplaxMonoidal.η (colourPullback ρ) := by
    rw [← cancel_epi (ε (colourPullback s' ⋙ colourPullback ρ)),
      NatTrans.IsMonoidal.unit_assoc (τ := d.hom), Functor.Monoidal.ε_η]
    exact (Functor.Monoidal.ε_η (colourPullback s' ⋙ colourPullback ρ)).symm
  have h₃ := e.hom.naturality u
  have h₄ := d.hom.naturality w
  obtain ⟨p, hp⟩ := he' ((colourPullback v).obj E)
  obtain ⟨p', hp'⟩ := hd' ((colourPullback q).obj E)
  dsimp only [Functor.comp_map] at h₃ h₄
  simp only [matrixFunction, restrictFunctions, Functor.map_comp, Category.assoc, ← h₁, ← h₂]
  rw [reassoc_of% h₄, ← reassoc_of% h₃, hp, hp', eqToHom_map]
  simp only [eqToHom_trans_assoc]

end MainEquivalence

end
