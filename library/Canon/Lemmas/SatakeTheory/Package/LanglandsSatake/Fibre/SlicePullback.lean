import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceFibre

/-!
# Inverse images of slices

An exact inverse image that exchanges inverse images to the family and carries cuts to cuts moves
the direct image of a fibre to that of the fibre above it, and its class, the cut of the inverse
image of the unit, to a class of the same kind.  Two classes of that kind differ by isomorphisms
of their sources, so their Gysin maps are bijective together.  For D-modules this is the inverse
image of slices along a map over the parameters.

## Main definitions

* `LanglandsSatake.cutPullback`: the exchange of the direct images of the fibres.
* `LanglandsSatake.sliceImagePullback`: the same for the slice images of D-modules.

## Main results

* `LanglandsSatake.mapExactFunctor_cutPullback`: the image of the class of a fibre is a cut.
* `LanglandsSatake.exists_iso_precomp_cutPullback`: it is the class of any fibre of that kind.
* `LanglandsSatake.exists_iso_precomp_sliceClass`: the same for slices of D-modules.
* `LanglandsSatake.bijective_gysinClass_of_precomp`: Gysin maps along isomorphisms of sources.
-/

noncomputable section

universe w w₀ w' v v' v₀ v₀' u u' u₀ u₀'

open CategoryTheory Limits Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Precomp

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w₀} D₀]
  (j : D₀ ⥤ D) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {O O' : D} {O₀ O₀' : D₀} {c : ℕ} (γ : Ext.{w} O (j.obj O₀) c)
  (γ' : Ext.{w} O' (j.obj O₀') c) (u : O' ⟶ O) (v : O₀' ⟶ O₀) [IsIso u] [IsIso v]
  (h : γ'.comp (Ext.mk₀ (j.map v)) (add_zero c) = (Ext.mk₀ u).comp γ (zero_add c))

include h in
/-- **Gysin maps of classes that differ by isomorphisms of the sources** are bijective together. -/
theorem bijective_gysinClass_of_precomp {N : D₀} {m n : ℕ} (hn : c + m = n)
    (hb : Function.Bijective (gysinClass j γ' (N := N) (m := m) hn)) :
    Function.Bijective (gysinClass j γ (N := N) (m := m) hn) := by
  have key : (gysinClass j γ (N := N) (m := m) hn : Ext.{w₀} O₀ N m → _) =
      (fun z => (Ext.mk₀ (inv u)).comp z (zero_add n)) ∘ gysinClass j γ' hn ∘
        fun y => (Ext.mk₀ v).comp y (zero_add m) := funext fun y => by
    rw [Function.comp_apply, Function.comp_apply, gysinClass, gysinClass, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc γ' _ _ (add_zero c) (zero_add m) (by omega : c + 0 + m = n), h,
      Ext.comp_assoc (Ext.mk₀ u) _ _ (zero_add c) hn (by omega), Ext.mk₀_comp_mk₀_assoc,
      IsIso.inv_hom_id, Ext.mk₀_id_comp]
  have hl : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X Y Z : C} (f : X ⟶ Y)
      [IsIso f] (n : ℕ), Function.Bijective fun z : Ext.{w} Y Z n =>
        (Ext.mk₀ f).comp z (zero_add n) := fun f _ n =>
    Function.bijective_iff_has_inverse.2 ⟨fun z => (Ext.mk₀ (inv f)).comp z (zero_add n),
      fun z => by simp, fun z => by simp⟩
  have hr : Function.Bijective fun y : Ext.{w₀} O₀ N m => (Ext.mk₀ v).comp y (zero_add m) :=
    Function.bijective_iff_has_inverse.2 ⟨fun z => (Ext.mk₀ (inv v)).comp z (zero_add m),
      fun z => by simp, fun z => by simp⟩
  rw [key]
  exact (hl (inv u) n).comp (hb.comp hr)

end Precomp

section Pullback

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {C₀ : Type u₀} [Category.{v₀} C₀] {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  {D₀ : Type u₀'} [Category.{v₀'} D₀]
  {P₁ P₂ T : C ⥤ C} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π₁ : P₁ ⟶ T)
  {Q₁ Q₂ T' : D ⥤ D} {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π₁' : Q₁ ⟶ T')
  (G : C ⥤ D) {G₀ : C₀ ⥤ D₀} {P : C₀ ⥤ C} {P' : D₀ ⥤ D}
  (μ : P ⋙ G ≅ G₀ ⋙ P') (κ : T ⋙ G ⟶ G ⋙ T') {j : C₀ ⥤ C} (eF : j ⟶ P ⋙ T)

/-- The exchange of the direct images of two fibres. -/
def cutPullback : j ⋙ G ⟶ G₀ ⋙ P' ⋙ T' :=
  Functor.whiskerRight eF G ≫ (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P κ ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight μ.hom T' ≫
      (Functor.associator _ _ _).hom

omit [Abelian C] [HasExt.{w} C] [Abelian D] [HasExt.{w'} D] in
theorem cutPullback_app (M : C₀) : (cutPullback G μ κ eF).app M =
    G.map (eF.app M) ≫ κ.app (P.obj M) ≫ T'.map (μ.hom.app M) := by
  simp [cutPullback]

variable {O : C} {O₀ : C₀} (e : O ⟶ P.obj O₀) (γ : Ext.{w} O (j.obj O₀) 1)
  (hγ : γ.comp (Ext.mk₀ (eF.app O₀)) (add_zero 1) =
    (Ext.mk₀ e).comp (cutClass hP π₁ (P.obj O₀)) (zero_add 1))
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (hκ : ((cutClass hP π₁ (P.obj O₀)).mapExactFunctor G).comp (Ext.mk₀ (κ.app (P.obj O₀)))
      (add_zero 1) = cutClass hQ π₁' (G.obj (P.obj O₀)))

include hγ hκ in
/-- **The image of the class of a fibre is a cut.** -/
theorem mapExactFunctor_cutPullback :
    (γ.mapExactFunctor G).comp (Ext.mk₀ ((cutPullback G μ κ eF).app O₀)) (add_zero 1) =
      (Ext.mk₀ (G.map e ≫ μ.hom.app O₀)).comp
        (cutClass hQ π₁' (P'.obj (G₀.obj O₀))) (zero_add 1) := by
  rw [cutPullback_app, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
    ← Ext.mapExactFunctor_mk₀ G (eF.app O₀),
    ← Ext.comp_assoc_of_third_deg_zero (γ.mapExactFunctor G), ← Ext.mapExactFunctor_comp, hγ,
    Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero ((cutClass hP π₁ (P.obj O₀)).mapExactFunctor _), hκ,
    Ext.mapExactFunctor_mk₀]
  refine (congrArg (fun q => Ext.comp _ q (zero_add 1))
    (cutClass_naturality hQ π₁' (μ.hom.app O₀)).symm).trans ?_
  exact Ext.mk₀_comp_mk₀_assoc _ _ _

include hγ hκ in
/-- **It is the class of a fibre of that kind**, read through isomorphisms of the sources. -/
theorem exists_iso_precomp_cutPullback [IsIso e] {O' : D} {O₀' : D₀} (a : O' ⟶ P'.obj O₀')
    [IsIso a] (v : O₀' ⟶ G₀.obj O₀) [IsIso v] (γ' : Ext.{w'} O' ((P' ⋙ T').obj O₀') 1)
    (hγ' : γ' = (Ext.mk₀ a).comp (cutClass hQ π₁' (P'.obj O₀')) (zero_add 1)) :
    ∃ u : O' ⟶ G.obj O, IsIso u ∧
      γ'.comp (Ext.mk₀ ((P' ⋙ T').map v)) (add_zero 1) =
        (Ext.mk₀ u).comp ((γ.mapExactFunctor G).comp
          (Ext.mk₀ ((cutPullback G μ κ eF).app O₀)) (add_zero 1)) (zero_add 1) := by
  refine ⟨a ≫ P'.map v ≫ inv (G.map e ≫ μ.hom.app O₀), inferInstance, ?_⟩
  rw [mapExactFunctor_cutPullback hP π₁ hQ π₁' G μ κ eF e γ hγ hκ, hγ']
  refine (Ext.comp_assoc (Ext.mk₀ a) _ _ (zero_add 1) (add_zero 1) (by omega)).trans ?_
  refine (congrArg (fun q => (Ext.mk₀ a).comp q (zero_add 1))
    (cutClass_naturality hQ π₁' (P'.map v)).symm).trans ?_
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
  simp

end Pullback

section DModules

open AlgebraicGeometry _root_.AlgebraicGeometry DerivedGeometry _root_.DerivedGeometry
  ClassicalLanglands _root_.ClassicalLanglands LanglandsStatement _root_.LanglandsStatement

universe x

variable {k : Type x} [Field k] [CharZero k] {X X' Z Z' : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth Z'.hom] (p : Z ⟶ X) (p' : Z' ⟶ X') (g : Z' ⟶ Z) (g₀ : X' ⟶ X)
  (μ : modulePullback p ⋙ modulePullback g ≅ modulePullback g₀ ⋙ modulePullback p')
  (s : Γ(Z.left, ⊤))

/-- **Slice images and inverse images along a map over the parameters.** -/
def sliceImagePullback : sliceImage p s ⋙ modulePullback g ⟶
    modulePullback g₀ ⋙ sliceImage p' (g.left.appTop s) :=
  cutPullback (modulePullback g) μ (cutTargetPullback g s) (𝟙 (sliceImage p s))

variable [HasExt.{w} (SheafOfModules.{x} (differentialOperatorSheaf Z))]
  [HasExt.{w'} (SheafOfModules.{x} (differentialOperatorSheaf Z'))]
  [Smooth X.hom] [(modulePullback g).Additive] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]

/-- **The class of a slice pulls back to the class of any slice of the same kind**, read through
isomorphisms of the sources. -/
theorem exists_iso_precomp_sliceClass {O' : SheafOfModules.{x} (differentialOperatorSheaf Z')}
    {O₀' : SheafOfModules.{x} (differentialOperatorSheaf X')}
    (a : O' ⟶ (modulePullback p').obj O₀') [IsIso a]
    (v : O₀' ⟶ (modulePullback g₀).obj (structureModule X)) [IsIso v]
    (γ' : Ext.{w'} O' ((sliceImage p' (g.left.appTop s)).obj O₀') 1)
    (hγ' : γ' = (Ext.mk₀ a).comp (cut (g.left.appTop s) ((modulePullback p').obj O₀'))
      (zero_add 1)) :
    ∃ u : O' ⟶ (modulePullback g).obj (structureModule Z), IsIso u ∧
      γ'.comp (Ext.mk₀ ((sliceImage p' (g.left.appTop s)).map v)) (add_zero 1) =
        (Ext.mk₀ u).comp (((sliceClass p s).mapExactFunctor (modulePullback g)).comp
          (Ext.mk₀ ((sliceImagePullback p p' g g₀ μ s).app (structureModule X))) (add_zero 1))
          (zero_add 1) :=
  exists_iso_precomp_cutPullback (shortExact_localisationSequence s) (cutProjection s)
    (shortExact_localisationSequence (g.left.appTop s)) (cutProjection (g.left.appTop s))
    (modulePullback g) μ (cutTargetPullback g s) (𝟙 (sliceImage p s))
    (transferPullbackEvalIso p).inv (sliceClass p s)
    ((congrArg (fun f => (sliceClass p s).comp (Ext.mk₀ f) (add_zero 1))
      (NatTrans.id_app _ _)).trans ((Ext.comp_mk₀_id _).trans rfl))
    (mapExactFunctor_cut g s _) a v γ' hγ'

end DModules

end SatakePackage.LanglandsSatake

end
