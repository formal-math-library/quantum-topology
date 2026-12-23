import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransitionClass
import Mathlib.Tactic.Clean

/-!
# The Chern class on two affine charts with frames

Let `U`, `V` be affine opens with frames of a line bundle on a smooth scheme and `A` a
quasi-coherent D-module without extensions by the functions on either chart in degree `q + 1`.
If a class `x` of degree `q` is non-zero on an affine open `W ⊆ U ∩ V` where the class of `dlog`
of the change of frame cannot kill it, the Chern class does not kill `x`.

## Main results

* `LanglandsSatake.chernClass_comp_ne_zero_of_charts`: on the scheme.
* `LanglandsSatake.classOfDim_chernClass_comp_ne_zero`: on the part of a dimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Limits Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {L : X.left.Modules} (hL : HasFrames L) {U V : X.left.Opens} (hU : IsAffineOpen U)
  (hV : IsAffineOpen V) {e : Γ(L, U)} {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e')
  (W : X.left.affineOpens) (hW : W.1 ≤ U ⊓ V) (g : Γ(X.left, W.1)ˣ)
  (hg : L.presheaf.map (homOfLE (hW.trans inf_le_right)).op e' =
    (g : Γ(X.left, W.1)) • L.presheaf.map (homOfLE (hW.trans inf_le_left)).op e)
  [IsNoetherianRing (differentialOperatorsOn X U)]
  [IsNoetherianRing (differentialOperatorsOn X V)]
  [IsNoetherianRing (differentialOperatorsOn X W.1)]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op V)))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W.1)))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : isQuasicoherentDModule X A) {q : ℕ}
  (hUA : Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X)) ((sectionsAt U).obj A)
    (1 + q)))
  (hVA : Subsingleton (Ext.{u} ((sectionsAt V).obj (structureModule X)) ((sectionsAt V).obj A)
    (1 + q)))
  (hlow : ∀ i < q, Subsingleton
    (Ext.{u} ((sectionsAt W.1).obj (structureModule X)) ((sectionsAt W.1).obj A) i))
  (hline : ∀ E f r e₂, IsTransitionExtension W g E f r e₂ →
    ∀ z z' : Ext.{u} E ((sectionsAt W.1).obj A) q, z ≠ 0 → ∃ a : k, z' = a • z)

include hL hU hV he he' hW hg hA hUA hVA hlow hline in
/-- **The Chern class does not kill a class detected on the two charts.** -/
theorem chernClass_comp_ne_zero_of_charts (x : Ext.{u} (structureModule X) A q)
    (hx : (Ext.mk₀ (sectionsSupportedInι (structureModule X) W.1)).comp x (zero_add q) ≠ 0) :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (U ⊔ V))).comp
      ((chernClass X L hL).comp x (rfl : 2 + q = 2 + q)) (zero_add (2 + q)) ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := ExtExternal.exists_eq_of_neg_comp_comp_eq_zero
    (shortExact_mayerVietoris U V (structureModule X)) x (i := 𝟙 _)
    (c := (Ext.mk₀ (sectionsSupportedInι (structureModule X) (U ⊔ V))).comp (chernClass X L hL)
      (zero_add 2))
    (a := frameClass hL he he') ((Ext.mk₀_id_comp _).trans (ι_comp_chernClass hL he he'))
    ((Ext.comp_assoc _ _ _ (zero_add 2) rfl (by omega)).trans h0)
  have hsub : ∀ (T : X.left.Opens) (hT : IsAffineOpen T)
      [IsNoetherianRing (differentialOperatorsOn X T)]
      [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op T)))],
      Subsingleton (Ext.{u} ((sectionsAt T).obj (structureModule X)) ((sectionsAt T).obj A)
        (1 + q)) →
      Subsingleton (Ext.{u} (sectionsSupportedIn (structureModule X) T) A (1 + q)) :=
    fun T hT _ _ h => by
      obtain ⟨ε⟩ := nonempty_linearEquiv_ext_supported hT hA
        (Semipurity.isChartModule_structureModule hT) (1 + q)
      exact @Equiv.subsingleton _ _ ε.toEquiv h
  have := hsub U hU hUA
  have := hsub V hV hVA
  refine frameClass_comp_ne_zero hL he he' W hW g hg hA hlow hline x hx ?_
  refine (congrArg (fun z => (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) hW)).comp z
    (zero_add (1 + q))) (hy.symm.trans ((ExtExternal.mk₀_lift_neg_comp _ _ y).trans ?_))).trans
    (Ext.comp_zero _ _ _ _ _)
  rw [Subsingleton.elim ((Ext.mk₀ (biprod.inl : sectionsSupportedIn (structureModule X) U ⟶ _)).comp
      y (zero_add (1 + q))) 0,
    Subsingleton.elim ((Ext.mk₀ (biprod.inr : sectionsSupportedIn (structureModule X) V ⟶ _)).comp
      y (zero_add (1 + q))) 0, Ext.comp_zero, Ext.comp_zero, sub_zero]
  rfl

include hL hU hV he he' hW hg hA hUA hVA hlow hline in
/-- The restriction of the Chern class to the part of dimension `n` does not kill a class detected
on two charts in that part. -/
theorem classOfDim_chernClass_comp_ne_zero {n : ℕ} (hUn : U ≤ dimensionLocus X n)
    (hVn : V ≤ dimensionLocus X n) (x : Ext.{u} (structureModuleOfDim X n) A q)
    (hx : (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X)
      (hW.trans (inf_le_left.trans hUn)))).comp x (zero_add q) ≠ 0) :
    (classOfDim X (chernClass X L hL) n).comp x (rfl : 2 + q = 2 + q) ≠ 0 := zeta% clean% by
  intro h0
  let r := structureModuleRetraction X n
  let ιn := sectionsSupportedInι (structureModule X) (dimensionLocus X n)
  refine chernClass_comp_ne_zero_of_charts hL hU hV he he' W hW g hg hA hUA hVA hlow hline
    ((Ext.mk₀ r).comp x (zero_add q)) ?_ ?_
  · have h : sectionsSupportedInι (structureModule X) W.1 ≫ r =
        sectionsSupportedInOfLE (structureModule X) (hW.trans (inf_le_left.trans hUn)) :=
      (congrArg (· ≫ r) (sectionsSupportedInOfLE_ι (structureModule X)
          (hW.trans (inf_le_left.trans hUn))).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (sectionsSupportedInι_retraction_self n)).trans (Category.comp_id _)))
    rwa [Ext.mk₀_comp_mk₀_assoc, h]
  · have h : sectionsSupportedInι (structureModule X) (U ⊔ V) =
        sectionsSupportedInOfLE (structureModule X) (sup_le hUn hVn) ≫ ιn :=
      (sectionsSupportedInOfLE_ι _ _).symm
    rw [h, ← Ext.mk₀_comp_mk₀_assoc]
    refine (congrArg (fun z => (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X)
      (sup_le hUn hVn))).comp z (zero_add (2 + q))) ?_).trans (Ext.comp_zero _ _ _ _ _)
    refine Eq.trans ?_ h0
    unfold classOfDim
    rw [Ext.comp_assoc _ _ _ (zero_add 2) rfl (by omega),
      Ext.comp_assoc _ _ _ (add_zero 2) (zero_add q) (by omega)]

end SatakePackage.LanglandsSatake

end
