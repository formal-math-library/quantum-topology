import Canon.Lemmas.Soergel.Yified.YHomology
import Canon.Published3.Soergel.LabelledYification

/-!
# Strict curved differentials with labelled strands

The obstruction theory of y-ifications has its own curvature for labelled strands, and it writes the
strict curved differential of a twisted action as a pair of maps, on the complex and on its
Hochschild cohomology.  The curvature and both maps are the official ones, where the official second
map is taken on the Hochschild cohomology in all variables.  In some of the variables the second map
is put together from the differential and the homotopies in the same way.
-/

namespace Published3.Links.StrictLift

open _root_.Soergel
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)}

/-- **The curvature** of the proofs is the official one. -/
theorem yCurvature_eq (lab : Fin n → ι) (σ : Equiv.Perm (Fin n)) (M : BimoduleComplex k n) :
    BimoduleComplex.yCurvature lab σ M = Published3.Soergel.yCurvature M σ lab :=
  rfl

/-- **The strict differential.** The pair of the proofs consists of the official curved differential
and of the official endomorphism of Hochschild cohomology. -/
theorem strictLift_univ (T : TwistedAction M σ) (lab : Fin n → ι) :
    T.strictLift Finset.univ lab = (Published3.Soergel.labelledDifferential T lab,
      Published3.Soergel.labelledHochschildDifferential T lab) :=
  rfl

/-- For Hochschild cohomology in some of the variables the curved differential is still the official
one, and the second map is `HH(d) + ∑ i, HH(ξ i) y (lab i)` for the maps that `d` and `ξ i` induce
on it. -/
theorem strictLift_eq (T : TwistedAction M σ) (S : Finset (Fin n)) (lab : Fin n → ι) :
    T.strictLift S lab = (Published3.Soergel.labelledDifferential T lab,
      extensionDifferential lab (M.hochschildDifferential S) (T.hochschildXi S)) :=
  rfl

end Published3.Links.StrictLift
