import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.EndsLift

/-!
# Diagrams on several points from their collages at the points

A diagram of the Morita 3-category on several points with given collages at the points gives, as a
constant string, a family of given strings of length `0` at the points, up to isomorphism.

Original citation: Segal, Categories and cohomology theories.
See more: Mandell, An inverse K-theory functor, arXiv:1002.3622, §3; Sagave, Spectra of units for
periodic ring spectra, arXiv:1111.6731, §3, Definitions 3.3 and 3.5 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type} [Field k]

/-- A diagram on several points with the collages of given strings at the points restricts to
strings isomorphic to these. -/
theorem moritaStrings.nonempty_restrPoint_iso {m a : ℕ}
    (L : (moritaCondition k).Obj m (Fin ((⦋a⦌ : SimplexCategory).len + 1)))
    (x : Fin m → (moritaStrings k).cat 1 a 0) (i : Fin m)
    (h : L.1.collage ((SegalGamma.colour (SegalGamma.proj m i)).toFun (fullColour 1)) =
      ((x i).1 0).1.collage (fullColour 1)) :
    Nonempty (((moritaStrings k).restrPoint i a 0).obj (LevelCondition.constString L) ≅ x i) := by
  obtain ⟨e⟩ := LevelCondition.nonempty_iso_constString (C := moritaCondition k) (x i)
  refine ⟨eqToIso ((LevelCondition.restrictStrings_constString L _ _ _).trans
    (congrArg LevelCondition.constString ?_)) ≪≫ e⟩
  refine Subtype.ext ((L.2.2 _).trans ?_)
  rw [h]
  exact (congrArg Subtype.val (moritaCondition.eq_ofCollage ((x i).1 0))).symm

end Canon

end
