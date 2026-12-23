import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapOddProjection
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.PointProducts
import Canon.Lemmas.SatakeTheory.PairData.CarriesProducts

/-!
# Moved classes at a generic fibre over a product

When the target of a generic fibre is a product whose classes are products of classes of two
modules, the classes moved by a family by codimension are products of the images of these classes,
read by the Künneth equivalence after one endomorphism.

## Main results

* `SatakeTheory.exists_odd_endomorphism_of_products`: the projection to the odd degrees on a product.
* `SatakeTheory.exists_moved_of_products`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsSatake SatakePackage.LanglandsSatake

open ClassicalLanglands hiding gradedMap

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Odd

universe t w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (E : C₁ ⥤ C₂ ⥤ D) [∀ X, (E.obj X).Additive] [∀ X, (E.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [∀ Y, (E.flip.obj Y).Additive] [∀ Y, (E.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (E.flip.obj Y)] [∀ Y, PreservesFiniteColimits (E.flip.obj Y)]
  {O₁ A : C₁} {O₂ B : C₂} {O : D} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- The projection to the odd degrees on a product whose classes are products of classes. -/
theorem exists_odd_endomorphism_of_products
    (hA : ∃ π : A ⟶ A, ∀ (p : ℕ) (a : Ext.{w} O₁ A p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
    (hB : ∃ π : B ⟶ B, ∀ (q : ℕ) (b : Ext.{w} O₂ B q),
      b.comp (Ext.mk₀ π) (add_zero q) = if Odd q then b else 0)
    (f : V₁ → ∀ n, Ext.{w} O₁ A n) (g : V₂ → ∀ n, Ext.{w} O₂ B n) (v : O ⟶ (E.obj O₁).obj O₂)
    (κ : V₁ ⊗[k] V₂ ≃ₗ[k] ∀ n, Ext.{w} O ((E.obj A).obj B) n)
    (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedPre v (productClasses k E O₁ A O₂ B (f x) (g y))) :
    ∃ π : (E.obj A).obj B ⟶ (E.obj A).obj B, ∀ (p : ℕ) (z : Ext.{w} O ((E.obj A).obj B) p),
      z.comp (Ext.mk₀ π) (add_zero p) = if Odd p then z else 0 := by
  obtain ⟨πA, hA⟩ := hA
  obtain ⟨πB, hB⟩ := hB
  obtain ⟨π, hπ⟩ := exists_odd_endomorphism_products (k := k) E hA hB
  refine ⟨π, comp_mk₀_eq_ite_of_tmul κ fun x y p => ?_⟩
  rw [hκ]
  exact gradedPre_comp_mk₀_eq_ite v (hπ (f x) (g y) p)

end Odd

section Linear

universe t w v₁ v₂ u₁ u₂

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (F : C₁ ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {V : Type*} [AddCommGroup V] [Module k V] {O A : C₁} {O' : D}

/-- Images of classes, out of a further object, depend linearly on the classes. -/
theorem exists_linearMap_gradedMap (i : O' ⟶ F.obj O) (f : V →ₗ[k] ∀ n, Ext.{w} O A n) :
    ∃ f' : V →ₗ[k] ∀ n, Ext.{w} O' (F.obj A) n,
      ∀ x, f' x = gradedPre i (gradedMap F (f x)) :=
  ⟨{  toFun x := gradedPre i (gradedMap F (f x))
      map_add' x y := by rw [map_add, gradedMap_add, gradedPre_add]
      map_smul' r x := by rw [map_smul, gradedMap_smul, gradedPre_smul]; rfl }, fun _ => rfl⟩

end Linear

attribute [local instance] SheafOfModules.hasExt

section General

universe v v'

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {E T₁ Y L L' T : Over (Spec (CommRingCat.of k))} (hE : ∃ V : SmoothVariety k, V.obj = E)
  (hT₁ : ∃ V : SmoothVariety k, V.obj = T₁) (hY : ∃ V : SmoothVariety k, V.obj = Y)
  (hL : ∃ V : SmoothVariety k, V.obj = (L ⨯ L' : Over _)) (hT : ∃ V : SmoothVariety k, V.obj = T)
  (s : E ⟶ T₁) [IsClosedImmersion s.left] (ι : L ⨯ L' ⟶ T) [IsClosedImmersion ι.left]
  (π : T₁ ⨯ Y ⟶ T) (h : E ⨯ Y ⟶ L ⨯ L') (hcomm : prod.map s (𝟙 Y) ≫ π = h ≫ ι)
  (p : E ⟶ L) (r : Y ⟶ L')
  [Smooth E.hom] [Smooth T₁.hom] [Smooth Y.hom] [Smooth L.hom] [Smooth L'.hom]
  [Smooth (L ⨯ L').hom] [Smooth T.hom] [Smooth (E ⨯ Y).hom] [Smooth (T₁ ⨯ Y).hom]
  [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  [PreservesFiniteLimits (pushforwardDModule ι)] [PreservesFiniteColimits (pushforwardDModule ι)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  [PreservesFiniteLimits (modulePullback p)] [PreservesFiniteColimits (modulePullback p)]
  [PreservesFiniteLimits (modulePullback r)] [PreservesFiniteColimits (modulePullback r)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : (E ⨯ Y).left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q (L ⨯ L').hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf L)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf L')}
  {B Z : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  (hM : IsHolonomicDModule ((modulePullback p).obj M)) (hB : IsHolonomicDModule B)
  (hN : IsHolonomicDModule (((externalProduct L L').obj M).obj M'))
  {HA : Type v} {HB : Type v'} [AddCommGroup HA] [Module k HA] [AddCommGroup HB]
  [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{u} (structureModule L) M n)
  (g : HB →ₗ[k] ∀ n, Ext.{u} (structureModule L') M' n)
  (hodd : ∃ o : M ⟶ M, ∀ (j : ℕ) (a : Ext.{u} (structureModule L) M j),
    a.comp (Ext.mk₀ o) (add_zero j) = if Odd j then a else 0)
  (hodd' : ∃ o : M' ⟶ M', ∀ (j : ℕ) (b : Ext.{u} (structureModule L') M' j),
    b.comp (Ext.mk₀ o) (add_zero j) = if Odd j then b else 0)
  (θ : (modulePullback r).obj M' ≅ B) (z₀ : Z ≅ structureModule Y)
  (bottom : HB →ₗ[k] ∀ n, Ext.{u} Z B n)
  (hbottom : ∀ y, bottom y = gradedPre z₀.hom (gradedPre (transferPullbackEvalIso r).inv
    (gradedPost (gradedMap (modulePullback r) (g y)) θ.hom)))
  -- the classes of the first factor at the fibre
  {Γs : ∀ c, Ext.{u} (structureModule T₁) ((pushforwardDModule s).obj (structureModule E)) c}
  (hΓs : ∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule E) M l =>
    gradedComp Γs (gradedMap (pushforwardDModule s) x))
  (hs : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule s).map (dimensionProjection E m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T₁) ((pushforwardDModule s).obj (structureModule E)))
  (source : HA →ₗ[k] ∀ n, Ext.{u} (structureModule T₁)
    ((pushforwardDModule s).obj ((modulePullback p).obj M)) n)
  (hsource : ∀ x, source x = gradedComp Γs (gradedMap (pushforwardDModule s)
    (gradedPre (transferPullbackEvalIso p).inv
      (gradedMap (modulePullback p) (f x)))))
  -- the Künneth equivalence of the target
  (v : structureModule (L ⨯ L') ≅
    ((externalProduct L L').obj (structureModule L)).obj (structureModule L'))
  {G : ∀ c, Ext.{u} (structureModule T) ((pushforwardDModule ι).obj (structureModule (L ⨯ L'))) c}
  (hG : ∀ m : ℕ, gradedPost G ((pushforwardDModule ι).map (dimensionProjection (L ⨯ L') m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T)
      ((pushforwardDModule ι).obj (structureModule (L ⨯ L'))))
  (hGb : ∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule (L ⨯ L')) M l =>
    gradedComp G (gradedMap (pushforwardDModule ι) x))
  (κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule T)
    ((pushforwardDModule ι).obj (((externalProduct L L').obj M).obj M')) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule ι)
    (gradedPre v.hom (productClasses.{u, u} k (externalProduct L L') (structureModule L) M
      (structureModule L') M' (f x) (g y)))))
  (hF : CarriesProducts (modulePullback h) (externalProduct L L') (externalProduct E Y)
    (modulePullback p) (modulePullback r) M v (transferPullbackEvalIso p)
    (transferPullbackEvalIso r) θ)

set_option maxHeartbeats 800000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hE hT₁ hY hL hT hcomm ε q hq hM hB hN hodd hodd' hbottom hF hΓs hs hsource hG hGb hκ in
/-- **Moved classes at a generic fibre over a product are products** of classes of the factors. -/
theorem exists_moved_of_products
    (v₁ : ((externalProduct T₁ Y).obj (structureModule T₁)).obj Z ⟶
      (modulePullback π).obj (structureModule T))
    {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι).obj
        (((externalProduct L L').obj M).obj M'))) (((externalProduct T₁ Y).obj
          ((pushforwardDModule s).obj ((modulePullback p).obj M))).obj B) i}
    (hψ : ψ ∈ codimensionClasses π d _ _) :
    ∃ w : (pushforwardDModule ι).obj (((externalProduct L L').obj M).obj M') ⟶ _, ∀ ζ,
      gradedPre v₁ (gradedComp (gradedMap (modulePullback π) ζ) ψ) =
        TensorProduct.lift ((productClasses.{u, u} k (externalProduct T₁ Y) (structureModule T₁)
          ((pushforwardDModule s).obj ((modulePullback p).obj M)) Z B).compl₂ bottom)
            (source.rTensor HB (κ.symm (gradedPost ζ w))) := by
  have : (modulePullback p).Linear k := linear_transferPullback _
  refine (exists_linearMap_gradedMap (k := k) (modulePullback p)
    (transferPullbackEvalIso p).inv f).elim fun f' hf' => ?_
  refine (exists_linearEquiv_of_gysin (pushforwardDModule ι) G (hGb _) κ).elim fun F hF₀ => ?_
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf L)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf L')
  have hodd₀ := exists_odd_endomorphism_of_products (k := k) (externalProduct L L') hodd hodd' f g
    v.hom F fun x y => (hGb _).1 ((hF₀ _).trans (hκ x y))
  have hg' : ∀ y, ((gradedPreEquiv k z₀.symm).toLinearMap ∘ₗ bottom) y =
      gradedPre (transferPullbackEvalIso r).inv
        (gradedPost (gradedMap (modulePullback r) (g y)) θ.hom) := fun y =>
    (congrArg (gradedPre z₀.inv) (hbottom y)).trans ((gradedPreEquiv k z₀).left_inv _)
  refine exists_moved_eq_lift_productClasses_over hE hT₁ hY hL hT s ι π h hcomm ε q hq hM hB hN f'
    ((gradedPreEquiv k z₀.symm).toLinearMap ∘ₗ bottom) bottom z₀.hom
    (fun y => ((gradedPreEquiv k z₀).right_inv (bottom y)).symm) (hΓs _).2 hs source
    (fun x => (hsource x).trans (congrArg (fun z => gradedComp Γs
      (gradedMap (pushforwardDModule s) z)) (hf' x).symm)) hG (hGb _) κ hκ
    (hF.imp fun u₀ => Exists.imp fun e he => ⟨he.1, he.2.1, fun x y => (he.2.2 _ _).trans ?_⟩)
    hodd₀ v₁ hψ
  exact congrArg₂ (fun a b => productClasses.{u, u} k (externalProduct E Y) (structureModule E)
    ((modulePullback p).obj M) (structureModule Y) B a b) (hf' x).symm (hg' y).symm

end General

end SatakePackage.SatakeTheory

end
