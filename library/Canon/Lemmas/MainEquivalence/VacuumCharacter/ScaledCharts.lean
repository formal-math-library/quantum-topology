import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points

/-!
# Charts with a scaled section

The section of a torus bundle on the second of two charts can be multiplied by a constant point of
the torus. The transition of the torus bundle changes by this point, and the transitions of the
bundles with this torus bundle stay.

## Main definitions and results

* `BunUnipotent.TwoCharts.scale`: the charts with the scaled section.
* `BunUnipotent.TwoCharts.isTransition_of_scale`: the transitions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open AlgebraicGeometry.SplitTorus HopfAlgebra BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace BunUnipotent

open Cospan

variable {k M : Type u} [Field k] [AddCommGroup M]

/-- Points of a split torus multiply. -/
theorem charPoint_mul {A : CommAlgCat.{u} k}
    (s t : Multiplicative M →* A) : charPoint (s * t) = charPoint s * charPoint t := by
  have h : toConv (AddMonoidAlgebra.lift k A M s) * toConv (AddMonoidAlgebra.lift k A M t) =
      toConv (AddMonoidAlgebra.lift k A M (s * t)) :=
    WithConv.ext (algHom_ext_single fun y ↦ by simp [AlgHom.convMul_apply])
  have e := algHomEquivSpec_mul (k := k) (toConv (AddMonoidAlgebra.lift k A M s))
    (toConv (AddMonoidAlgebra.lift k A M t))
  rw [h] at e
  exact e

variable {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (scheme k M) C} {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts M C F R₀ R₁ R a₀ a₁) (s : Multiplicative M →* k)

/-- A constant point of the torus. -/
abbrev constPoint (R : CommAlgCat.{u} k) : affineBase R ⟶ scheme k M :=
  charPoint ((algebraMap k R : k →* R).comp s)

theorem affineMap_constPoint {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    affineMap f ≫ constPoint s R = constPoint s R' := by
  refine (affineMap_charPoint f _).trans (congrArg charPoint (MonoidHom.ext fun z ↦ ?_))
  exact f.hom.commutes _

/-- **The section on the second chart multiplied by a constant point of the torus.** -/
def TwoCharts.scale : TwoCharts M C F R₀ R₁ R a₀ a₁ where
  chart₀ := c.chart₀
  chart₁ := c.chart₁
  isPullback := c.isPullback
  isOpenPair := c.isOpenPair
  sect₀ := c.sect₀
  sect₁ := lift c.sect₁ (constPoint s R₁) ≫ F.act
  point := c.point * (algebraMap k R : k →* R).comp s
  sect₀_proj := c.sect₀_proj
  sect₁_proj := by
    rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc, c.sect₁_proj]
  transition := by
    rw [comp_lift_assoc, affineMap_constPoint, c.transition, charPoint_mul]
    exact (F.action.act_mul _ _ _).symm

variable {Q N : Over (Spec (CommRingCat.of k))} [GrpObj Q] {π : Q ⟶ scheme k M} {i : scheme k M ⟶ Q}
  {j : N ⟶ Q} [IsMonHom i] (hi : i ≫ π = 𝟙 _) {A : CommAlgCat.{u} k}
  {E : SchemeTorsor Q (C ⊗ affineBase A)} {h : E.tot ⟶ F.tot} {e₀ : (c.frame A).piece₀ ⟶ E.tot}
  {e₁ : (c.frame A).piece₁ ⟶ E.tot} {g : (c.frame A).overlap ⟶ N}

include hi in
/-- **The transitions over the scaled charts** are transitions over the charts. -/
theorem TwoCharts.isTransition_of_scale
    (ht : ((c.scale s).frame A).IsTransition π i j E h e₀ e₁ g) :
    (c.frame A).IsTransition π i j E h e₀ (lift e₁ ((constPoint s _)⁻¹ ≫ i) ≫ E.act) g where
  equivariant := ht.equivariant
  proj := ht.proj
  lift₀_proj := ht.lift₀_proj
  lift₁_proj := by
    rw [Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc]
    exact ht.lift₁_proj
  lift₀_map := ht.lift₀_map
  lift₁_map := by
    rw [Category.assoc, ht.lift_act, Category.assoc, hi, Category.comp_id, ht.lift₁_map]
    have e : ((c.scale s).frame A).sect₁ =
        lift (c.frame A).sect₁ (constPoint s ((chartFunctor R₁).obj A)) ≫ F.act := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.act) ?_)
      rw [comp_lift, affineMap_constPoint]
    rw [e, ← F.action.act_mul, mul_inv_cancel]
    exact F.action.act_one_point _
  transition := by
    have e : ((c.scale s).frame A).point =
        (c.frame A).point * constPoint s ((chartFunctor R).obj A) := by
      refine (congrArg (affineMap (chartLeft R A) ≫ ·) (charPoint_mul _ _)).trans ?_
      rw [MonObj.comp_mul, affineMap_constPoint]
    have e' : (c.frame A).res₁ ≫ (constPoint s ((chartFunctor R₁).obj A))⁻¹ ≫ i =
        (constPoint s ((chartFunctor R).obj A) ≫ i)⁻¹ := by
      rw [GrpObj.inv_comp, GrpObj.comp_inv, ← Category.assoc]
      exact congrArg (fun z ↦ (z ≫ i)⁻¹) (affineMap_constPoint s _)
    rw [comp_lift_assoc, e']
    refine (congrArg (fun z ↦ lift z _ ≫ E.act) ht.transition).trans ?_
    rw [← E.action.act_mul, e, MonObj.mul_comp, ← mul_assoc, mul_inv_cancel_right]

end BunUnipotent
