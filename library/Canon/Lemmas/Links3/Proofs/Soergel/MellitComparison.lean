import Canon.Published3.Soergel.MellitComparison

/-!
# Mellit's triply graded homology and the usual one

The two isomorphisms with which the proofs compute Mellit's triply graded homology are the official
ones.
-/

open Soergel BimoduleComplex

namespace Published3.Links.MellitComparison

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- **Mellit's triply graded homology as the homology of Hochschild cohomology**: the isomorphism of
the proofs is the inverse of the official one. -/
theorem mellitHHHHomologyEquiv_eq (a j b : ℤ) :
    mellitHHHHomologyEquiv M a j b = (Published3.Soergel.mellitHomology M a j b).symm := by
  refine LinearEquiv.ext fun y => ?_
  rw [LinearEquiv.eq_symm_apply]
  obtain ⟨x, rfl⟩ := (mellitHHHHomologyEquiv M a j b).symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

/-- **Mellit's triply graded homology in the first variables**: the isomorphism of the proofs is the
official one. -/
theorem mellitHHHEquiv_eq
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    mellitHHHEquiv M hM a j b = Published3.Soergel.mellitFirstVariables M hM a j b := by
  have h (z) : mellitHHHEquiv M hM a j b ((mellitHHHHomologyEquiv M a j b).symm z) =
      Published3.Soergel.firstValuesHomology M hM a j b z := by
    refine (congrArg (subquotientEquiv _ _ _ _ _ _ (map_range_of_comm _ _ _ _
      (M.hochschildMap_mellitHochschildCohomologyEquiv hM a j (b - 1) b (sub_add_cancel b 1))))
        ((mellitHHHHomologyEquiv M a j b).apply_symm_apply z)).trans ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg (Submodule.mkQ _) (Subtype.ext
      (LinearMap.congr_fun (Published3.Soergel.firstValues_eq_mellitEval M) φ).symm)
  refine LinearEquiv.ext fun y => ?_
  refine (congrArg (mellitHHHEquiv M hM a j b)
    ((mellitHHHHomologyEquiv M a j b).symm_apply_apply y).symm).trans ((h _).trans ?_)
  rw [mellitHHHHomologyEquiv_eq]
  rfl

end Published3.Links.MellitComparison
