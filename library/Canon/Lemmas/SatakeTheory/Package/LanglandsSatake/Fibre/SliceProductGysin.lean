import Canon.Lemmas.LanglandsSatake.Fibre.CutGysin
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceImage

/-!
# The Gysin map of a fibre of the family of products

Let products exchange the inverse images and the cuts and carry the cut of an inverse image. Then
they carry a class of the fibre, the cut of the inverse image read through a map, to a class of the
same kind on the products, whose Gysin map is bijective when inverse image and following by the cut
are. This is what `ProductFibre.ofExchange` asks.

## Main results

* `LanglandsSatake.mapExactFunctor_cutClass_exchange`
* `LanglandsSatake.bijective_gysinClass_exchange`
-/

universe w w₀ v v₀ v₁ v₁' v₂ u u₀ u₁ u₁' u₂

open CategoryTheory Limits Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w} C₁]
  {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀]
  {B : C₁ ⥤ C₂ ⥤ D} [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} {P : C₁₀ ⥤ C₁} {P' : D₀ ⥤ D}
  {P₁ P₂ C : C₁ ⥤ C₁} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C₁} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π₁ : P₁ ⟶ C)
  {Q₁ Q₂ C' : D ⥤ D}
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π₁' : Q₁ ⟶ C')
  (π : P ⋙ B ≅ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj P')
  (lam : C ⋙ B ≅ B ⋙ (Functor.whiskeringRight C₂ D D).obj C')
  {j : C₁₀ ⥤ C₁} (eF : j ⟶ P ⋙ C) {O : C₁} {O₀ : C₁₀} {N : C₂} (u : O ⟶ P.obj O₀)
  (γ : Ext.{w} O (j.obj O₀) 1)
  (hγ : γ.comp (Ext.mk₀ (eF.app O₀)) (add_zero 1) =
    (Ext.mk₀ u).comp (cutClass hP π₁ (P.obj O₀)) (zero_add 1))
  (hcut : ((cutClass hP π₁ (P.obj O₀)).mapExactFunctor (B.flip.obj N)).comp
      (Ext.mk₀ ((lam.hom.app (P.obj O₀)).app N)) (add_zero 1) =
    cutClass hQ π₁' ((B.obj (P.obj O₀)).obj N))

include hγ hcut in
/-- **Products carry the class of a fibre to the cut of the inverse image.** -/
theorem mapExactFunctor_cutClass_exchange :
    (γ.mapExactFunctor (B.flip.obj N)).comp (Ext.mk₀
        (((Functor.whiskerRight eF B ≫ (cutExchange π lam).hom).app O₀).app N)) (add_zero 1) =
      (Ext.mk₀ ((B.flip.obj N).map u ≫ (π.hom.app O₀).app N)).comp
        (cutClass hQ π₁' (P'.obj ((B₀.obj O₀).obj N))) (zero_add 1) := by
  have h : ((Functor.whiskerRight eF B ≫ (cutExchange π lam).hom).app O₀).app N =
      (B.flip.obj N).map (eF.app O₀) ≫ (lam.hom.app (P.obj O₀)).app N ≫
        C'.map ((π.hom.app O₀).app N) := rfl
  have hn := cutClass_naturality hQ π₁' ((π.hom.app O₀).app N)
  rw [h, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, ← Ext.mapExactFunctor_mk₀,
    ← Ext.mapExactFunctor_comp, hγ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    hcut]
  exact (congrArg (fun y => (Ext.mk₀ ((B.flip.obj N).map u)).comp y (zero_add 1)) hn.symm).trans
    (Ext.mk₀_comp_mk₀_assoc _ _ _)

variable [Abelian D₀] [EnoughInjectives D₀] [HasExt.{w₀} D₀] [P'.Additive]
  [PreservesFiniteLimits P'] [PreservesFiniteColimits P'] [Q₁.Additive] [Q₂.Additive]
  [PreservesFiniteLimits Q₁] [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁]
  [PreservesFiniteColimits Q₂] [(P' ⋙ C').Additive] [PreservesFiniteLimits (P' ⋙ C')]
  [PreservesFiniteColimits (P' ⋙ C')] {M : D₀} {m : ℕ}

include hγ hcut in
/-- **The Gysin map of a fibre of the family of products is bijective** when inverse image and
following by the cut are. -/
theorem bijective_gysinClass_exchange
    (hF : Function.Bijective fun y : Ext.{w₀} ((B₀.obj O₀).obj N) M m =>
      (Ext.mk₀ ((B.flip.obj N).map u ≫ (π.hom.app O₀).app N)).comp (y.mapExactFunctor P')
        (zero_add m))
    (hcut' : Function.Bijective fun x : Ext.{w} ((B.obj O).obj N) (P'.obj M) m =>
      x.comp (cutClass hQ π₁' (P'.obj M)) rfl) :
    Function.Bijective (gysinClass (P' ⋙ C')
      ((γ.mapExactFunctor (B.flip.obj N)).comp (Ext.mk₀
        (((Functor.whiskerRight eF B ≫ (cutExchange π lam).hom).app O₀).app N)) (add_zero 1))
      (N := M) (m := m) rfl) := by
  rw [mapExactFunctor_cutClass_exchange hP π₁ hQ π₁' π lam eF u γ hγ hcut]
  exact bijective_gysinClass_cutClass hQ π₁' P' _ hF hcut'

end SatakePackage.LanglandsSatake

end
