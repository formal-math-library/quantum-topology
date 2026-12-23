/-
The lift of the sheaf of a turn to deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingLiftSheaf
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Dots.TurnFlat

/-!
# The lift of the sheaf of a turn

On the product of two deformations in the direction `capInsert i a c` the product of the dual of
the line bundle of the step after `i` and the line bundle of the step at `i`, restricted to the
deformed component of the crossing over the correspondence of the cap, lifts the sheaf `Q` of that
component: setting the parameters to zero is onto its direct image and kills only the multiples of
the parameter, which kills only these, and the two parameters act alike.

## Main definitions and results

* `KernelCalculus.CautisKamnitzer.deformedTurnSheaf`: the lift.
* `KernelCalculus.CautisKamnitzer.deformedTurnSheafImage`, with its kernel
* `KernelCalculus.CautisKamnitzer.smulExact_tot_deformedTurnSheaf`: flatness.
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N n : ℕ} (hn₂ : n + 2 < N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1)) (a : ℂ)
  (c : Fin n → ℂ)

/-- The deformed pair of a turn. -/
@[reducible] def turnPair : GradedRingDiagram (ChartSet (n + 2) × ChartSet (n + 2)) :=
  deformedPair hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w

/-- **The ideals of the deformed component.** -/
@[reducible] def deformedTurnIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Ideal ((turnPair hn₂ d w i a c).ring U) :=
  deformedFamilyIdeal hn₂ hn₂ (capInsert i a c) (capInsert i a c)
    (deformedTurnRelation N n i a) U

/-- Restriction keeps them. -/
theorem res_mem_deformedTurnIdeal (U V : ChartSet (n + 2) × ChartSet (n + 2)) (h : U ≤ V)
    (x : (turnPair hn₂ d w i a c).ring U) (hx : x ∈ deformedTurnIdeal hn₂ d w i a c U) :
    GradedRingDiagram.res (turnPair hn₂ d w i a c) h x ∈ deformedTurnIdeal hn₂ d w i a c V :=
  res_mem_deformedFamilyIdeal hn₂ hn₂ (capInsert i a c) (capInsert i a c)
    (isEquivariantRelation_deformedTurn N n i a (Nat.le_of_lt_succ i.2)) h hx

/-- They contain the weight components of their elements. -/
theorem hasComponents_deformedTurnIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (deformedTurnIdeal hn₂ d w i a c U) :=
  hasComponents_deformedFamilyIdeal hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w
    (isEquivariantRelation_deformedTurn N n i a (Nat.le_of_lt_succ i.2)) U

/-- Its special fibre is the component. -/
theorem map_productReduce_deformedTurnIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    (deformedTurnIdeal hn₂ d w i a c U).map
        (productReduce hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U) =
      locusIdeal hn₂.le hn₂.le (capCrossRel N (n + 2) i) U :=
  (deformedTurnFamily_flat hn₂ (Nat.le_of_lt_succ i.2) a c U).1

/-- The two parameters agree on it. -/
theorem productEps_sub_mem_deformedTurnIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    productEps hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U -
        productEps' hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U ∈
      deformedTurnIdeal hn₂ d w i a c U :=
  epsLeft_sub_epsRight_mem

/-- **The lift of the sheaf of a turn.** -/
def deformedTurnSheaf : (turnPair hn₂ d w i a c).Modules :=
  (deformedRestrict hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w
    (deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (deformedTurnIdeal hn₂ d w i a c) (res_mem_deformedTurnIdeal hn₂ d w i a c)).toModule

/-- **Setting the parameters to zero**, onto the direct image of the sheaf of the component. -/
def deformedTurnSheafImage :
    deformedTurnSheaf hn₂ d w i a c ⟶
      (deformedProductImage hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w).directImage.obj
        (capComponentSheaf hn₂.le d w i) :=
  deformedRestrictImage hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (map_productReduce_deformedTurnIdeal hn₂ d w i a c)

/-- It is onto. -/
theorem surjective_deformedTurnSheafImage (B : (turnPair hn₂ d w i a c).Site) :
    Function.Surjective ((deformedTurnSheafImage hn₂ d w i a c).hom.app B) :=
  surjective_deformedRestrictImage hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (map_productReduce_deformedTurnIdeal hn₂ d w i a c)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (hasComponents_deformedTurnIdeal hn₂ d w i a c) B

/-- It kills only the multiples of the parameter. -/
theorem exists_map_eq_of_deformedTurnSheafImage_eq_zero
    (U : ChartSet (n + 2) × ChartSet (n + 2)) {j j' : ℤ} (hj : j' + -d = j)
    (x : (deformedTurnSheaf hn₂ d w i a c).obj.obj
      (⟨U, j⟩ : (turnPair hn₂ d w i a c).Site))
    (hx : (deformedTurnSheafImage hn₂ d w i a c).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, (deformedTurnSheaf hn₂ d w i a c).obj.map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : (turnPair hn₂ d w i a c).Site)) le_rfl
        (productEps_mem_piece hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U hj)) y = x :=
  exists_map_eq_of_deformedRestrictImage_eq_zero hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w
    _ _ _ (pullback_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (map_productReduce_deformedTurnIdeal hn₂ d w i a c)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (hasComponents_deformedTurnIdeal hn₂ d w i a c)
    (productEps_sub_mem_deformedTurnIdeal hn₂ d w i a c) U hj x hx

/-- **The lift is flat**: the parameter kills only its multiples. -/
theorem smulExact_tot_deformedTurnSheaf (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    Function.Exact
      (fun z : Tot (deformedTurnSheaf hn₂ d w i a c) U =>
        productEps hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U • z)
      fun z => productEps hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U • z :=
  smulExact_tot_deformedRestrict hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (map_productReduce_deformedTurnIdeal hn₂ d w i a c)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (hasComponents_deformedTurnIdeal hn₂ d w i a c)
    (fun U g hg => (deformedTurnFamily_flat hn₂ (Nat.le_of_lt_succ i.2) a c U).2 g hg) U

/-- The two parameters act alike. -/
theorem productEps_smul_eq_deformedTurnSheaf (U : ChartSet (n + 2) × ChartSet (n + 2))
    (z : Tot (deformedTurnSheaf hn₂ d w i a c) U) :
    productEps hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U • z =
      productEps' hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w U • z :=
  productEps_smul_eq hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w _ _ _
    (pullback_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (map_productReduce_deformedTurnIdeal hn₂ d w i a c)
    (exists_isTrivialisedBy_deformedStepTwist hn₂ d w (capInsert i a c) i (capInsert i a c))
    (hasComponents_deformedTurnIdeal hn₂ d w i a c)
    (productEps_sub_mem_deformedTurnIdeal hn₂ d w i a c) U z

end KernelCalculus.CautisKamnitzer

end
