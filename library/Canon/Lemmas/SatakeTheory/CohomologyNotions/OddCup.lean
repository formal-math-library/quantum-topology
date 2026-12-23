import Canon.Lemmas.SatakeTheory.CohomologyNotions.CupPureDimension
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OddClasses

/-!
# Cup products with classes of degree one

In pure dimension the cup product with a class is composition with it. On affine space without a
coordinate hyperplane this gives examples in odd degree: the cup product with the class of `dx / x`
is not zero on the class of the identity, and in dimension at least two it is not zero on a second
class of degree one.

* `SatakeTheory.pointPushforwardCup_pushforwardClass`: cup products in pure dimension.
* `SatakeTheory.exists_cup_id_ne_zero`, `SatakeTheory.exists_odd_cup_ne_zero`: the examples.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open scoped DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section Pure

variable (X : Over (Spec (CommRingCat.of k))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
  [Smooth X.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- `Ext^m(O, M)` as a part of the total pushforward, in degree `m - d`. -/
def pushforwardClass (m : ℕ) : Ext (structureModule X) M m →ₗ[k] (totalPointPushforward X).obj M :=
  DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) ((m : ℤ) - d) ∘ₗ
    (pointPushforwardEquiv X d M (show (m : ℤ) = d + ((m : ℤ) - d) by omega)).symm.toLinearMap

/-- Different classes stay different. -/
theorem pushforwardClass_injective (m : ℕ) :
    Function.Injective (pushforwardClass X d M m) := fun _ _ h =>
  (pointPushforwardEquiv X d M _).symm.injective
    (DirectSum.of_injective (β := fun e => ((pointPushforward X e).obj M : Type u)) _ h)

/-- **In pure dimension the cup product with a class is the Yoneda product with it.** -/
theorem pointPushforwardCup_pushforwardClass {a m n : ℕ}
    (c : Ext (structureModule X) (structureModule X) a) (x : Ext (structureModule X) M m)
    (h : a + m = n) :
    ((pointPushforwardCup X c).app M).hom (pushforwardClass X d M m x) =
      pushforwardClass X d M n (c.comp x h) := by
  refine (pointPushforwardCup_lof X d M c (by omega) h x).trans ?_
  have key : ∀ (e₁ e₂ : ℤ) (_ : e₁ = e₂) (h₁ : (n : ℤ) = d + e₁) (h₂ : (n : ℤ) = d + e₂),
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e₁
          ((pointPushforwardEquiv X d M h₁).symm (c.comp x h)) =
        DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e₂
          ((pointPushforwardEquiv X d M h₂).symm (c.comp x h)) := by
    rintro e₁ _ rfl _ _
    rfl
  exact key _ _ (by omega) _ _

/-- The cup product with a class takes the class of the identity to it. -/
theorem pointPushforwardCup_pushforwardClass_id {a : ℕ}
    (c : Ext (structureModule X) (structureModule X) a) :
    ((pointPushforwardCup X c).app _).hom
        (pushforwardClass X d (structureModule X) 0 (Ext.mk₀ (𝟙 _))) =
      pushforwardClass X d (structureModule X) a c := by
  rw [pointPushforwardCup_pushforwardClass X d _ c _ (add_zero a), Ext.comp_mk₀_id]

end Pure

/-- **A class of degree one with non-zero cup product with the class of the identity**, on the
punctured space. -/
theorem exists_cup_id_ne_zero (n : ℕ) :
    ∃ c : Ext (structureModule (puncturedSpace k n)) (structureModule (puncturedSpace k n)) 1,
      ((pointPushforwardCup (puncturedSpace k n) c).app _).hom
        (pushforwardClass (puncturedSpace k n) (n + 1) _ 0 (Ext.mk₀ (𝟙 _))) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ext_one_puncturedSpace_ne_zero k n
  refine ⟨c, fun h => hc (pushforwardClass_injective _ (n + 1) _ 1 (Eq.trans ?_ (map_zero _).symm))⟩
  exact (pointPushforwardCup_pushforwardClass_id _ _ c).symm.trans h

/-- **Two classes of degree one whose cup product is not zero**, on the punctured space of dimension
at least two. -/
theorem exists_odd_cup_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ (c : Ext (structureModule (puncturedSpace k n)) (structureModule (puncturedSpace k n)) 1)
      (M : SheafOfModules.{u} (differentialOperatorSheaf (puncturedSpace k n)))
      (x : Ext (structureModule (puncturedSpace k n)) M 1),
      ((pointPushforwardCup (puncturedSpace k n) c).app M).hom
        (pushforwardClass (puncturedSpace k n) (n + 1) M 1 x) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_comp_extClass_puncturedSpace_ne_zero k n hn
  refine ⟨c, _, (augmentationSequence_shortExact (puncturedSpace k n)).extClass, fun h => hc ?_⟩
  refine pushforwardClass_injective _ (n + 1) _ 2 (Eq.trans ?_ (map_zero _).symm)
  exact (pointPushforwardCup_pushforwardClass _ _ _ c _ (rfl : 1 + 1 = 2)).symm.trans h

end SatakeTheory
