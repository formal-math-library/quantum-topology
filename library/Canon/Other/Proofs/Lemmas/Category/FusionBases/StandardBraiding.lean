import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Standard

/-!
# The braiding in the standard bases

In the category of a system of 6j-symbols the braiding given by scalars on the fusion rules has
these scalars in the standard bases.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FusionBases

universe v u

variable {k : Type v} [Field k] {L : Type u} (S : FusionSymbols k L)

/-- The standard bases carry the scalars that define the braiding. -/
theorem hasBraiding_standard (hcomm : ∀ x y, S.fusion x y = S.fusion y x)
    (R : L → L → L → kˣ) (h : S.Hexagon R) (h' : S.Hexagon fun x y z => (R y x z)⁻¹) :
    letI := FusionSymbols.braidedCategory hcomm R h h'
    (standard S).HasBraiding R := by
  classical
  intro x y z hz
  change standardIncl S x y z ≫ (FusionSymbols.braidIso hcomm R (GradedVect.single x)
    (GradedVect.single y)).hom = (R x y z : k) • standardIncl S y x z
  ext s b
  rw [FusionSymbols.matrix_comp_braid, GradedVect.matrix_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [standardIncl, GradedVect.matrix_homMk]
  obtain ⟨⟨u, w⟩, q, hq⟩ := b
  change (if q = z then (1 : k) else 0) * (R x y q : k) = (R x y z : k) * if q = z then 1 else 0
  split_ifs with e
  · subst e; ring
  · ring

end Canon.FusionBases
