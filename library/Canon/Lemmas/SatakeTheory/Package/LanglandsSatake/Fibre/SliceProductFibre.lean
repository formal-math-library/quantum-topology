import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImage

/-!
# A fibre of the family of pairs from an exchange of cuts

When the products exchange the inverse images and the targets of the cuts and carry the cut class
of a module, a fibre of the family of that module, whose direct image is an inverse image followed
by the target of the cut, gives the fibre of the family of its products: the direct image is that
on products and the classes are the cuts followed by the comparison.  This is the case of the
slice images of D-modules under external products.

## Main definitions

* `LanglandsSatake.ProductFibre.ofExchange`: the fibre of the family of products.
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Exchange

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  {P : C₁₀ ⥤ C₁} {P' : D₀ ⥤ D}
  {P₁ P₂ C : C₁ ⥤ C₁} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C₁} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π₁ : P₁ ⟶ C)
  {Q₁ Q₂ C' : D ⥤ D} [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁]
  [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂]
  [(P' ⋙ C').Additive] [(P' ⋙ C').Linear k] [PreservesFiniteLimits (P' ⋙ C')]
  [PreservesFiniteColimits (P' ⋙ C')]
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π₁' : Q₁ ⟶ C')
  (π : P ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj P')
  (lam : C ⋙ B ≅ B ⋙ (Functor.whiskeringRight C₂ D D).obj C')
  {O X' : C₁} {O₀ X₀' : C₁₀} (F : FactorFibre.{t, w} k O X' O₀ X₀') (eF : F.push ⟶ P ⋙ C)
  {N N' : C₂} (θ₁ : C.obj X' ⟶ F.push.obj X₀')
  (hF : F.cls = (cutClass hP π₁ X').comp (Ext.mk₀ θ₁) (add_zero 1))
  (hcut : ((cutClass hP π₁ X').mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app X').app N)) (add_zero 1) =
    cutClass hQ π₁' ((B.obj X').obj N))
  (hγ : ∀ n, Function.Bijective (gysinClass (P' ⋙ C')
    ((F.γ.mapExactFunctor (B.flip.obj N)).comp (Ext.mk₀
      (((Functor.whiskerRight eF B ≫ (cutExchange π lam).hom).app O₀).app N)) (add_zero 1))
    (N := (B₀.obj X₀').obj N') (m := n) rfl))

/-- **A fibre of the family of products** from the cuts, their targets exchanged by the products. -/
def ProductFibre.ofExchange : ProductFibre.{t, w} k B B₀ F N N' :=
  have e : B.obj (C.obj X') ≅ B.obj X' ⋙ C' := lam.app X'
  have := Functor.additive_of_iso e
  have := preservesFiniteLimits_of_natIso e
  have := preservesFiniteColimits_of_natIso e
  ProductFibre.ofCuts hP π₁ hQ π₁' (P' ⋙ C')
    (Functor.whiskerRight eF B ≫ (cutExchange π lam).hom) hγ θ₁ hF ((lam.hom.app X').app N)
    (cutComparison π lam (θ₁ ≫ eF.app X₀'))
    (by
      refine (app_comp_cutComparison π lam (θ₁ ≫ eF.app X₀') N).trans ?_
      simp)
    (fun n a => by
      rw [Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, hcut])

end Exchange

end SatakePackage.LanglandsSatake

end
