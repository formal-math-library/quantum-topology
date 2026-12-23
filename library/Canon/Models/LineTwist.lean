import Canon.Models.ScaledIdentity
import Canon.Models.ConjugationFunctor
import Canon.Models.VectFdCalabiYau

namespace LineTwist

open CategoryTheory ScaledIdentity

/-- The automorphism `2 · 𝟙` of each object of dimension `1` of `Vect^fd_ℚ`, and `𝟙` of the
others.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
noncomputable def lineTwist (X : FGModuleCat.{0} ℚ) : X ≅ X :=
  if Module.finrank ℚ X = 1 then (scaledIdIso (C := FGModuleCat.{0} ℚ) (2 : ℚ) two_ne_zero).app X
  else Iso.refl X

/-- On an object of dimension `1`, `lineTwist` is `2 · 𝟙`.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
theorem lineTwist_of_finrank_eq_one {X : FGModuleCat.{0} ℚ} (h : Module.finrank ℚ X = 1) :
    lineTwist X = (scaledIdIso (C := FGModuleCat.{0} ℚ) (2 : ℚ) two_ne_zero).app X := by
  rw [lineTwist, if_pos h]

/-- On an object whose dimension is not `1`, `lineTwist` is the identity.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
theorem lineTwist_of_finrank_ne_one {X : FGModuleCat.{0} ℚ} (h : Module.finrank ℚ X ≠ 1) :
    lineTwist X = Iso.refl X := by
  rw [lineTwist, if_neg h]

open VectFdCalabiYau in
/-- The vector `(1, 0)` of `ℚ²` as a morphism from the line `ℚ` to `ℚ²`.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
noncomputable abbrev lineToPlane : (fdUnit : FGModuleCat.{0} ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ) :=
  fdPt (X := FGModuleCat.of ℚ (ℚ × ℚ)) ((1, 0) : ℚ × ℚ)

open VectFdCalabiYau in
/-- The morphism `(1, 0) : ℚ → ℚ²` is not zero.
See more: none printed; our model, serving qt-def-bigroupoid-of-calabi-yau-objects.
-/
theorem lineToPlane_ne_zero : lineToPlane ≠ 0 := by
  intro h
  have h1 := congrArg (fun g => fdHomLin g (ULift.up (1 : ℚ))) h
  simp only [fdHomLin_fdPt, map_zero, LinearMap.zero_apply] at h1
  have h2 := congrArg Prod.fst h1
  norm_num at h2

end LineTwist
