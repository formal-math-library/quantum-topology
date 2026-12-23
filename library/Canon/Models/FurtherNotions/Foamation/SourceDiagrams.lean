/-
The foams of the diagrams of the source.
-/
import Canon.Lemmas.FurtherNotions.Foamation.GeneratorFoams
import Canon.Models.FurtherTheory.FoamCategories.LaudaQueffelecRoseComparison

/-!
# The foams of the diagrams of Lauda, Queffelec and Rose

In the 2-category `U_Q(sl_m)` of Lauda, Queffelec and Rose the bubbles of degree zero are `1`, in
`FoamCat.Sl2.CategorifiedSl` they are signs.  The isomorphism between the two
(`FurtherTheory.LaudaQueffelecRose.completedFunctor_isIsomorphism`) changes the sign of some
generating diagrams, and with it each diagram of the source goes to the foam that is drawn for it.

## Main result

* `FurtherNotions.Foamation.diagramFoam_ofDiagrams`
-/

open FoamCat.Sl2 FurtherTheory.LaudaQueffelecRose PresentedBicategory

namespace FurtherNotions.Foamation

variable {m : ℕ}

/-- **The foam of a generating diagram of the source.**  The diagram `ofDiagrams` of the library
corresponds to it under the isomorphism with the 2-category of the source, and its foam is the one
that the source draws. -/
theorem diagramFoam_ofDiagrams (g : SlGen m) (y : Option (Labels m)) :
    subst (toDiagrams ℤ) (ofDiagrams ℤ (toGenerator g)) =
        FreeAlgebra.ι ℤ ([], toGenerator g, []) ∧
      diagramFoam true y (ofDiagrams ℤ (toGenerator g)) = drawnFoam true g y := by
  have h : ofDiagrams ℤ (toGenerator g) =
      ((sign ℤ g)⁻¹ : ℤˣ).1 • (FreeAlgebra.ι ℤ ([], g, []) : SlCell m) := by
    have h : undraw ℤ (toGenerator g) = FreeAlgebra.ι ℤ ([], g, []) := by
      rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;> rfl
    rw [ofDiagrams, h]
    exact rescale_ι ..
  constructor
  · rw [h, map_smul, subst_ι, whisk_nil]
    exact (smul_smul _ _ _).trans (by rw [Units.inv_mul, one_smul, draw])
  · rw [← diagramFoam_smul_gen, h]
    congr 2
    rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ <;>
      simp [sign, FurtherTheory.UnitBubbles.scale, KacMoody.bubbleScale, sourceSign]

end FurtherNotions.Foamation
