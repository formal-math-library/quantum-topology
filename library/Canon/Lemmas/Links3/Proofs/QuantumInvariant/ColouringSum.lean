import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Lemmas.Links3.Proofs.Tangle.Evaluation
import Canon.Other.Proofs.QuantumInvariant.RTInvariant
import Canon.Published3.QuantumInvariant.SurgeryFormula

/-!
# The sum over the colourings of a link diagram

The surgery formula of Reshetikhin and Turaev adds the values of a link diagram over all colourings
of its components by simple objects. The sum of the proofs, `Canon.colouringSum`, is the official
one.

## Main results

* `Published3.Links.SurgeryFormula.colouringSum_eq`
-/

universe w v u

open CategoryTheory MonoidalCategory
open Canon.SlicedTangle (NoCoupon noCouponMap)

namespace Published3.Links.SurgeryFormula

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Finite (Canon.SimpleClass C)]

/-- **The sum over all colourings.** For a link diagram whose strands are labelled by the components
of the link, the weighted sum over the colourings is the official one, for the twist of the ribbon
category. -/
theorem colouringSum_eq {m : ℕ} (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (hd : d.IsComponentLabelled) : Canon.colouringSum k C d hd =
      colouringSum k (TensorCat.otherTwist C) (slicedTangleEquiv d) := by
  let _ : Fintype (TensorCat.SimpleClass C) := .ofEquiv _ TensorCat.otherSimpleClassEquiv
  rw [colouringSum, finsum_eq_sum_of_fintype, Canon.colouringSum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => TensorCat.otherSimpleClassEquiv) _ _
    fun f => congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · exact TensorCat.qdim_eq_ribbonScalarDim k (TensorCat.isRibbon_otherTwist C) _
  · refine (TensorCat.otherEndScalar_eq k _).trans (congrArg (TensorCat.endScalar k) ?_)
    refine (Evaluation.eval_eq _ _ d).trans ?_
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact congrArg (fun G => (slicedTangleEquiv d).evaluation _ _ G) (Subsingleton.elim _ _)

end Published3.Links.SurgeryFormula
