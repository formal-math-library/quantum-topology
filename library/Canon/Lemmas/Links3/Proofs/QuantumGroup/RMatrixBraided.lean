import Canon.Lemmas.Links3.Proofs.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Braiding

/-!
# Classes of modules braided by the R-matrix

`Canon.LusztigSpecialisation.rMatrixBraided` makes a class of finite-dimensional modules of type one
that is closed under tensor products a braided category.  The braiding of two modules is the
official one, `QuantumGroup.RestrictedUq.braiding`.

## Main results

* `Published3.Links.RMatrixBraided.rMatrixBraided_braiding`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published3.Links.RMatrixBraided

open QuantumGroup RestrictedUq
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation
  (IsTypeOne rMatrixBraided isRMatrixCommutor_rMatrixBraided subMap)

universe u

/-- **The braiding of a class of modules.** Let `w` be a reduced word of the longest element for a
Cartan datum with a symmetrizer `1`, as all simple data have.  At the parameter `s ^ D`, where `D`
is the determinant of the Cartan matrix, the category `rMatrixBraided` has the official braiding. -/
theorem rMatrixBraided_braiding {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {k : Type u} [Field k] [CharZero k] [Algebra ℚ k] {w : List I} {s : kˣ}
    (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (P : ObjectProperty (FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))))
    [P.IsMonoidal] (hP : ∀ X, P X → IsTypeOne C.toOther (s ^ C.index) X)
    (X Y : P.FullSubcategory) :
    letI := rMatrixBraided (C.isFiniteType_toOther hw.isFiniteType) (C.isLongestWord_toOther hw)
      (zpow_index_div_pow_weightDenominator C s hw.isFiniteType hd) P hP
    subMap (β_ X Y).hom =
      braiding C s (otherRep C (s ^ C.index) X.obj) (otherRep C (s ^ C.index) Y.obj) w :=
  (isRMatrixCommutor_iff_eq_braiding hd hw X.obj Y.obj (hP _ X.property) (hP _ Y.property)).1
    (isRMatrixCommutor_rMatrixBraided _ _ _ P hP X Y)

end Published3.Links.RMatrixBraided

end
