/-
The Rouquier complex of a braid word tensored with a complex of bimodules.
-/
import Canon.Lemmas.Links3.Proofs.Soergel.RouquierModel

/-!
# The functors of the letters of a braid word

For a braid word `w` and a complex `Z` of graded bimodules, `Soergel.BimoduleComplex.modelOn w Z`
applies one functor on complexes for every letter of `w`, written out on pairs and triples of
elements.  It is isomorphic to the tensor product of the official Rouquier complex
`Soergel.rouquierEH k n w` with `Z`.

## Main results

* `Published3.Links.RouquierModel.exists_equiv_modelOn`: the isomorphism of complexes of graded
  bimodules.
-/

noncomputable section

open Soergel BimoduleComplex

namespace Published3.Links.RouquierModel

variable {k : Type} [CommRing k] {n : ℕ}

/-- The tensor product of complexes is associative up to isomorphism. -/
theorem isomorphic_assoc (M N P : BimoduleComplex k n) :
    Isomorphic ((M.tensor N).tensor P) (M.tensor (N.tensor P)) :=
  ⟨assocEquiv M N P, assocEquiv_isBimodHom M N P, assocEquiv_d M N P⟩

/-- The polynomial ring is a left unit for the tensor product up to isomorphism. -/
theorem isomorphic_leftUnit (Z : BimoduleComplex k n) : Isomorphic ((regular k n).tensor Z) Z := by
  refine ⟨(leftUnitEquiv Z).symm, IsBimodHom.symm _ (leftUnitEquiv_isBimodHom Z), fun m => ?_⟩
  rw [LinearEquiv.symm_apply_eq, leftUnitEquiv_d, LinearEquiv.apply_symm_apply]

/-- **The functors of the letters of a braid word `w`**, applied to a complex `Z`, give the tensor
product of the official Rouquier complex of `w` with `Z`: there is a linear equivalence which is a
map of bimodules, preserves both degrees and commutes with the differentials. -/
theorem exists_equiv_modelOn (w : List (Fin (n - 1) × Bool)) (Z : BimoduleComplex k n) :
    ∃ e : ((rouquierEH k n w).tensor Z).carrier ≃ₗ[k] (modelOn w Z).carrier,
      IsBimodHom ((rouquierEH k n w).tensor Z) (modelOn w Z) 0 0 e.toLinearMap ∧
        ∀ m, e (((rouquierEH k n w).tensor Z).d m) = (modelOn w Z).d (e m) := by
  change Isomorphic _ _
  induction w with
  | nil => exact isomorphic_leftUnit Z
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact ((isomorphic_assoc _ _ _).trans (ih.tensor _)).trans (isomorphic_negativeEH_tensor i _)
    · exact ((isomorphic_assoc _ _ _).trans (ih.tensor _)).trans (isomorphic_positiveEH_tensor i _)

end Published3.Links.RouquierModel
