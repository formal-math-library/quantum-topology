/-
A 2–3 move does not change the space.
-/
import Canon.Lemmas.Links3.ThreeDIndex.BipyramidSpaces
import Canon.RelativeModular.Spherical.HTriangulation

/-!
# A 2–3 move does not change the space

## Main results

* `TuraevViro.GluedTetrahedra.TwoThreeMove.exists_homeomorph_keep`
-/

namespace TuraevViro.GluedTetrahedra.TwoThreeMove

/-- **A 2–3 move between ideal triangulations does not change the space**: the two spaces are
homeomorphic, by a map that is the identity on the tetrahedra that are kept. -/
theorem exists_homeomorph_keep {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')
    (hT : ∀ t a, T.ideal t a) :
    ∃ h : M ≃ₜ M', ∀ t x hx hx',
      h (T.tetrahedronMap t.1 ⟨x, hx⟩) = T'.tetrahedronMap (m.keep t).1 ⟨x, hx'⟩ :=
  ⟨(T.homeo.symm.trans (SpineCalculus.TwoThree.spaceHomeomorph m hT)).trans T'.homeo,
    fun t x hx hx' => congrArg T'.homeo ((congrArg _ (T.homeo.symm_apply_apply _)).trans
      (SpineCalculus.TwoThree.spaceHomeomorph_keep m hT t x hx hx'))⟩

end TuraevViro.GluedTetrahedra.TwoThreeMove
