import Canon.Lemmas.SatakeTheory.CohomologyNotions.GysinPureDimension
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor

/-!
# Composites of Gysin maps

Classes `γ` along `f : X ⟶ Y` and `δ` along `g : Y ⟶ Z` have a product `δ · g_* γ` along `f ≫ g`.
In pure dimension its Gysin map is the composite of those of `γ` and `δ`, so products of fundamental
classes are fundamental.

## Main results

* `SatakeTheory.gysinMap_gysinProduct`: the composite.
* `SatakeTheory.isFundamentalClass_gysinProduct`: fundamental classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}

/-- The comparison in pure dimension is natural in the module. -/
theorem pointPushforwardEquiv_map (d : ℕ) [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N) {e : ℤ} {m : ℕ}
    (hm : (m : ℤ) = d + e) (y : (pointPushforward X e).obj M) :
    pointPushforwardEquiv X d N hm (((pointPushforward X e).map f).hom y) =
      (pointPushforwardEquiv X d M hm y).comp (Ext.mk₀ f) (add_zero m) :=
  (Ext.comp_assoc_of_third_deg_zero _ (y d ⟨m, hm⟩) (Ext.mk₀ f) (zero_add m)).symm

variable [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z}
  [PreservesFiniteLimits (pushforwardDModule f)] [PreservesFiniteColimits (pushforwardDModule f)]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [PreservesFiniteLimits (pushforwardDModule (f ≫ g))]
  [PreservesFiniteColimits (pushforwardDModule (f ≫ g))]
  (φ : pushforwardDModule f ⋙ pushforwardDModule g ≅ pushforwardDModule (f ≫ g)) {b c : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule f).obj (structureModule X)) b)
  (δ : Ext (structureModule Z) ((pushforwardDModule g).obj (structureModule Y)) c)

/-- The product of classes along `f` and `g`, a class along `f ≫ g`. -/
def gysinProduct :
    Ext (structureModule Z) ((pushforwardDModule (f ≫ g)).obj (structureModule X)) (b + c) :=
  (δ.comp (γ.mapExactFunctor (pushforwardDModule g)) (add_comm c b)).comp
    (Ext.mk₀ (φ.hom.app (structureModule X))) (add_zero (b + c))

/-- **The Gysin map of a product is the composite of the Gysin maps.** -/
theorem gysinMap_gysinProduct (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + b) Y.hom] [SmoothOfRelativeDimension (d + b + c) Z.hom] {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (x : (pointPushforward X e).obj M) :
    ((gysinMap (gysinProduct φ γ δ) e).app M).hom x =
      ((pointPushforward Z e).map (φ.hom.app M)).hom
        (((gysinMap δ e).app ((pushforwardDModule f).obj M)).hom
          (((gysinMap γ e).app M).hom x)) := by
  by_cases he : e < -d
  · have := subsingleton_pointPushforward_of_lt_neg X d M he
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d + e := ⟨(d + e).toNat, by omega⟩
  obtain ⟨x, rfl⟩ := (pointPushforwardEquiv X d M hm).symm.surjective x
  have hn : ((b + m : ℕ) : ℤ) = (d + b : ℕ) + e := by push_cast; omega
  have hl : ((b + c + m : ℕ) : ℤ) = (d + b + c : ℕ) + e := by push_cast; omega
  have key : ∀ {D : ℕ} [SmoothOfRelativeDimension D Z.hom], D = d + (b + c) →
      ∀ hl : ((b + c + m : ℕ) : ℤ) = D + e, pointPushforwardEquiv Z D _ hl
        (((gysinMap (gysinProduct φ γ δ) e).app M).hom
          ((pointPushforwardEquiv X d M hm).symm x)) =
        (gysinProduct φ γ δ).comp (x.mapExactFunctor (pushforwardDModule (f ≫ g))) rfl := by
    rintro D _ rfl hl
    exact pointPushforwardEquiv_gysinMap (gysinProduct φ γ δ) d hm hl rfl x
  refine (pointPushforwardEquiv Z (d + b + c) _ hl).injective ((key (by omega) hl).trans ?_)
  rw [pointPushforwardEquiv_map]
  obtain ⟨y, hy⟩ := (pointPushforwardEquiv Y (d + b) _ hn).symm.surjective
    (((gysinMap γ e).app M).hom ((pointPushforwardEquiv X d M hm).symm x))
  have hy' : y = γ.comp (x.mapExactFunctor (pushforwardDModule f)) rfl := by
    rw [← pointPushforwardEquiv_gysinMap γ d hm hn rfl x, ← hy, LinearEquiv.apply_symm_apply]
  rw [← hy]
  refine Eq.trans ?_ (congrArg (fun z => Ext.comp z (Ext.mk₀ (φ.hom.app M)) (add_zero _))
    (pointPushforwardEquiv_gysinMap δ (d + b) hn hl (by omega) y)).symm
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  rw [hy', Ext.mapExactFunctor_comp,
    ← StatementNotions.EtaleCohomology.mapExactFunctor_functor_comp, gysinProduct,
    Ext.comp_assoc_of_second_deg_zero,
    ← StatementNotions.EtaleCohomology.mapExactFunctor_comp_mk₀_app φ.hom x,
    ← Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun z => Ext.comp z (Ext.mk₀ (φ.hom.app M)) (add_zero _))
    (Ext.comp_assoc δ (γ.mapExactFunctor (pushforwardDModule g))
      (x.mapExactFunctor (pushforwardDModule f ⋙ pushforwardDModule g)) (add_comm c b) rfl
      (by omega))

/-- **Products of fundamental classes are fundamental.** -/
theorem isFundamentalClass_gysinProduct {γ δ} (hγ : IsFundamentalClass γ)
    (hδ : IsFundamentalClass δ) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d + b) Y.hom] [SmoothOfRelativeDimension (d + b + c) Z.hom] :
    IsFundamentalClass (gysinProduct φ γ δ (b := b) (c := c)) := fun e M => by
  have h := (ConcreteCategory.bijective_of_isIso ((pointPushforward Z e).map (φ.hom.app M))).comp
    ((hδ e ((pushforwardDModule f).obj M)).comp (hγ e M))
  exact (congrArg Function.Bijective (funext fun x => gysinMap_gysinProduct φ γ δ d x)).mpr h

end SatakeTheory

end
