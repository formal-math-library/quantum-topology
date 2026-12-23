import Canon.Lemmas.MatrixFactorization.FreeDescentHomology
import Canon.Lemmas.OblomkovRozansky.QuotientDescent
import Canon.Lemmas.OblomkovRozansky.QuotientPullback

/-!
# The sections of a pullback that the Borel group fixes

A quasi-coherent sheaf on the free flag Hilbert scheme is the part that `B` fixes of its pullback to
the stable triples (`QuotientComplex.forall_pullbackRep_eq_iff`).
-/

noncomputable section

open FurtherTheory MatrixFactorization

namespace OblomkovRozansky

theorem toScaling_borelElement {n : ℕ} (b : borelSubgroup n) : toScaling (borelElement b) = 1 :=
  Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl)

namespace QuotientComplex

open QuotientSheaf FreeTriple

variable {n : ℕ} (M : QuotientComplex n) {J : ChartSet n}

instance : IsScalarTower ℂ (locusFunctions J.1) (M.Pullback J) :=
  IsScalarTower.to₁₃₄ ℂ (functions n) (locusFunctions J.1) (M.Pullback J)

/-- The action of `B × T_sc` on the pullback is semilinear over the functions on the intersection of
charts. -/
theorem pullbackRep_locus_smul (h : EquivGroup Unit n 1) (a : locusFunctions J.1)
    (z : M.Pullback J) :
    M.pullbackRep J h (a • z) = locusTranslate J.1 h a • M.pullbackRep J h z := by
  induction z using Pullback.induction with
  | zero => simp only [smul_zero, map_zero]
  | mk b m => exact congrArg (Pullback.mk · _) (map_mul (locusTranslate J.1 h) a b)
  | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']

variable (J) in
/-- A section as a section of the pullback. -/
def toPullback : M.sections J →ₗ[quotientFunctions J.1] M.Pullback J :=
  TensorProduct.mk (quotientFunctions J.1) (locusFunctions J.1) (M.sections J) 1

theorem toPullback_apply (m : M.sections J) : M.toPullback J m = Pullback.mk 1 m :=
  rfl

/-- The pullback is the base change to the functions on the intersection of charts. -/
theorem isBaseChange_toPullback : IsBaseChange (locusFunctions J.1) (M.toPullback J) :=
  TensorProduct.isBaseChange (quotientFunctions J.1) (M.sections J) (locusFunctions J.1)

theorem injective_toPullback : Function.Injective (M.toPullback J) := by
  obtain ⟨j, hj⟩ := J.2
  exact FreeDescent.injective_of_isBaseChange (isEquivariantPoint_borelPoint hj)
    (isSemilinear_borel isRationalRep_locusRep fun g a b => map_mul (locusTranslate J.1 g) a b)
    forall_locusRep_eq_iff M.isBaseChange_toPullback fun _ _ h =>
      Subtype.ext (congrArg (fun a : locusFunctions J.1 => a.1) h)

/-- **The sections of the pullback that `B` fixes are the sections.** -/
theorem forall_pullbackRep_eq_iff (z : M.Pullback J) :
    (∀ b, M.pullbackRep J (borelElement b) z = z) ↔ z ∈ Set.range (M.toPullback J) := by
  obtain ⟨j, hj⟩ := J.2
  refine FreeDescent.forall_eq_iff_of_isBaseChange (isEquivariantPoint_borelPoint hj)
    (isSemilinear_borel isRationalRep_locusRep fun g a b => map_mul (locusTranslate J.1 g) a b)
    (isSemilinear_borel M.isRationalRep_pullbackRep M.pullbackRep_locus_smul)
    forall_locusRep_eq_iff M.isBaseChange_toPullback (fun b m => ?_) z
  refine (M.pullbackRep_mk (borelElement b) 1 m).trans ?_
  rw [map_one, toPullback_apply]
  exact congrArg (Pullback.mk 1) ((congrArg (M.rep J · m) (toScaling_borelElement b)).trans
    (LinearMap.congr_fun (map_one (M.rep J)) m))

end QuotientComplex

end OblomkovRozansky
