/-
The disc and the pair of pants in the open-closed cobordism category.
-/
import Canon.Lemmas.SharedLemmasB.ClosedGenerators
import Canon.Lemmas.SharedLemmasB.ClosedPart.Monoidal

/-!
# The generators with closed ends

The inclusion of the bordism category of closed curves into the open-closed cobordism category takes
the disc, the reversed disc and the pair of pants to the cobordisms with these names.

## Main results

* `SharedLemmasB.ClosedPart.map_disc`, `SharedLemmasB.ClosedPart.map_cap`,
  `SharedLemmasB.ClosedPart.map_pants`: the values of the inclusion.
-/

open BordismB CategoryTheory Manifold MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.ClosedPart

/-- The disc is the disc. -/
theorem disc_equiv :
    ((cobordism disc).relabelIn emptyCurve preserves_emptyCurve).Equiv OpenClosedBordism.disc := by
  obtain ⟨ψ, h, -, hj⟩ := isSameSurface_disc
  exact ⟨(toQuarter disc.carrier).symm.trans ψ,
    (preserves_toQuarter disc.orientation).diffeomorph_symm.diffeomorph_trans h,
    fun x => isEmptyElim x, fun y => hj ((toCurve circle).symm y)⟩

/-- The reversed disc is the reversed disc. -/
theorem cap_equiv :
    ((cobordism cap).relabelOut emptyCurve.symm preserves_emptyCurve.diffeomorph_symm).Equiv
      OpenClosedBordism.cap := by
  obtain ⟨ψ, h, hi, -⟩ := isSameSurface_cap
  exact ⟨(toQuarter cap.carrier).symm.trans ψ,
    (preserves_toQuarter cap.orientation).diffeomorph_symm.diffeomorph_trans h,
    fun x => hi ((toCurve circle).symm x), fun y => isEmptyElim y⟩

/-- The pair of pants is the pair of pants. -/
theorem pants_equiv :
    ((cobordism pants).relabelIn (sumCurve circle circle) (preserves_sumCurve _ _)).Equiv
      OpenClosedBordism.pants := by
  obtain ⟨ψ, h, hi, hj⟩ := isSameSurface_pants
  refine ⟨(toQuarter pants.carrier).symm.trans ψ,
    (preserves_toQuarter pants.orientation).diffeomorph_symm.diffeomorph_trans h, ?_,
    fun y => hj ((toCurve circle).symm y)⟩
  rintro (x | x)
  · exact hi (Sum.inl ((toCurve circle).symm x))
  · exact hi (Sum.inr ((toCurve circle).symm x))

/-- The inclusion takes the disc to the disc. -/
theorem map_disc :
    ε inclusion ≫ inclusion.map (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) =
      OpenClosedBordism.Hom.mk OpenClosedBordism.disc :=
  (OpenClosedBordism.Hom.ofDiffeo_comp_mk (cobordism disc) emptyCurve preserves_emptyCurve).trans
    (OpenClosedBordism.Hom.mk_eq_mk_iff.2 disc_equiv)

/-- The inclusion takes the reversed disc to the reversed disc. -/
theorem map_cap :
    inclusion.map (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫ η inclusion =
      OpenClosedBordism.Hom.mk OpenClosedBordism.cap :=
  (OpenClosedBordism.Hom.mk_comp_ofDiffeo (cobordism cap) emptyCurve.symm _).trans
    (OpenClosedBordism.Hom.mk_eq_mk_iff.2 cap_equiv)

/-- The inclusion takes the pair of pants to the pair of pants. -/
theorem map_pants :
    μ inclusion circle circle ≫ inclusion.map (Hom.mk pants : circle ⊗ circle ⟶ circle) =
      OpenClosedBordism.Hom.mk OpenClosedBordism.pants :=
  (OpenClosedBordism.Hom.ofDiffeo_comp_mk (cobordism pants) (sumCurve circle circle)
    (preserves_sumCurve _ _)).trans (OpenClosedBordism.Hom.mk_eq_mk_iff.2 pants_equiv)

end SharedLemmasB.ClosedPart
