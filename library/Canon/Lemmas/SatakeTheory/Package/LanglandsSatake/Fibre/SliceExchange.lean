import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SlicePullback

/-!
# The exchange of slice images along a map of families

Let `g` be a map of families with retractions `p'` and `p` onto fibres and a map `g₀` of fibres
with `g ≫ p = p' ≫ g₀`.  Inverse image along `g` carries the direct image from the slice at `s` to
that from the slice at `g^* s`, on all modules, and the class of the one to the class of the other
up to isomorphisms of the sources.  So the Gysin maps of the moved class are bijective when those
of a class of the slice of the source are.

## Main definitions

* `LanglandsSatake.sliceImageExchange`: the exchange.
* `LanglandsSatake.slicePushExchange`: the same for functors isomorphic to slice images.

## Main results

* `LanglandsSatake.exists_iso_precomp_sliceImageExchange`
* `LanglandsSatake.bijective_gysinClass_sliceImageExchange`
* `LanglandsSatake.exists_iso_precomp_slicePushExchange`: the class of a slice moves, for any
  module isomorphic to the functions and any direct images isomorphic to slice images.
-/

noncomputable section

universe w w' w₀ u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- The exchange of the direct images of two fibres is invertible when the exchanges are. -/
theorem isIso_cutPullback {C C₀ D D₀ : Type*} [Category* C] [Category* C₀] [Category* D]
    [Category* D₀] {T : C ⥤ C} {T' : D ⥤ D} (G : C ⥤ D) {G₀ : C₀ ⥤ D₀} {P : C₀ ⥤ C} {P' : D₀ ⥤ D}
    (μ : P ⋙ G ≅ G₀ ⋙ P') (κ : T ⋙ G ⟶ G ⋙ T') [IsIso κ] :
    IsIso (cutPullback G μ κ (𝟙 (P ⋙ T))) := by
  unfold cutPullback
  infer_instance

/-- Following a class by a composite of three maps. -/
theorem comp_mk₀_comp_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {A B B₁ B₂ B₃ : C}
    {n : ℕ} (x : Ext.{w} A B n) (f : B ⟶ B₁) (g : B₁ ⟶ B₂) (t : B₂ ⟶ B₃) :
    x.comp (Ext.mk₀ (f ≫ g ≫ t)) (add_zero n) =
      ((x.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n)).comp (Ext.mk₀ t)
        (add_zero n) := by
  simp

/-- A class between maps, the last a composite. -/
theorem mk₀_comp_comp_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {A A' B B₁ B₂ : C} {n : ℕ} (u : A' ⟶ A) (z : Ext.{w} A B n) (f : B ⟶ B₁) (t : B₁ ⟶ B₂) :
    (Ext.mk₀ u).comp (z.comp (Ext.mk₀ (f ≫ t)) (add_zero n)) (zero_add n) =
      ((Ext.mk₀ u).comp (z.comp (Ext.mk₀ f) (add_zero n)) (zero_add n)).comp (Ext.mk₀ t)
        (add_zero n) := by
  simp

/-- The exchange after isomorphisms of the direct images, at a module: that after the map of
direct images, followed by the isomorphism. -/
theorem cutPullback_app_comp {C C₀ D D₀ : Type*} [Category* C] [Category* C₀] [Category* D]
    [Category* D₀] {T : C ⥤ C} {T' : D ⥤ D} (G : C ⥤ D) {G₀ : C₀ ⥤ D₀} {P : C₀ ⥤ C} {P' : D₀ ⥤ D}
    (μ : P ⋙ G ≅ G₀ ⋙ P') (κ : T ⋙ G ⟶ G ⋙ T') {j : C₀ ⥤ C} {j' : D₀ ⥤ D} (e : j ≅ P ⋙ T)
    (e' : j' ≅ P' ⋙ T') (φ : (P ⋙ T) ⋙ G ≅ G₀ ⋙ P' ⋙ T')
    (hφ : φ.hom = cutPullback G μ κ (𝟙 (P ⋙ T))) (M : C₀) :
    (Functor.isoWhiskerRight e G ≪≫ φ ≪≫ Functor.isoWhiskerLeft G₀ e'.symm).hom.app M =
      (cutPullback G μ κ e.hom).app M ≫ e'.inv.app (G₀.obj M) := by
  simp [hφ, cutPullback_app]

variable {k : Type u} [Field k] [CharZero k] {X X' Z Z' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth X'.hom] [Smooth Z.hom] [Smooth Z'.hom]
  {p : Z ⟶ X} {p' : Z' ⟶ X'} {g : Z' ⟶ Z} {g₀ : X' ⟶ X} (h : g ≫ p = p' ≫ g₀)
  {s : Γ(Z.left, ⊤)} {s' : Γ(Z'.left, ⊤)} (hs : g.left.appTop s = s')

/-- The exchange of inverse images of the square of retractions. -/
abbrev retractionExchange :
    modulePullback p ⋙ modulePullback g ≅ modulePullback g₀ ⋙ modulePullback p' :=
  (transferPullbackCompareIso g p (h := g ≫ p) rfl).symm ≪≫
    transferPullbackCompareIso p' g₀ h.symm

theorem isIso_sliceImagePullback :
    IsIso (sliceImagePullback p p' g g₀ (retractionExchange h) s) := by
  have := isIso_cutTargetPullback g s
  exact isIso_cutPullback (modulePullback g) (retractionExchange h) (cutTargetPullback g s)

/-- **Inverse image along a map of families carries slice images to slice images.** -/
def sliceImageExchange :
    sliceImage p s ⋙ modulePullback g ≅ modulePullback g₀ ⋙ sliceImage p' s' :=
  @asIso _ _ _ _ _ (isIso_sliceImagePullback (s := s) h) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (sliceImage p') hs))

theorem sliceImageExchange_hom_eq :
    (sliceImageExchange h (rfl : g.left.appTop s = _)).hom =
      sliceImagePullback p p' g g₀ (retractionExchange h) s := by
  ext M : 2
  exact Category.comp_id _

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z'))]
  [(modulePullback g).Additive] [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]
  {O' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  (a : O' ⟶ (modulePullback p').obj O₀') [IsIso a]
  (v : O₀' ⟶ (modulePullback g₀).obj (structureModule X)) [IsIso v]
  (γ' : Ext.{w'} O' ((sliceImage p' s').obj O₀') 1)
  (hγ' : γ' = (Ext.mk₀ a).comp (cut s' ((modulePullback p').obj O₀')) (zero_add 1))

include hγ' in
/-- **The class of the slice moves to the class of the slice**, read through isomorphisms of the
sources. -/
theorem exists_iso_precomp_sliceImageExchange :
    ∃ u : O' ⟶ (modulePullback g).obj (structureModule Z), IsIso u ∧
      γ'.comp (Ext.mk₀ ((sliceImage p' s').map v)) (add_zero 1) =
        (Ext.mk₀ u).comp (((sliceClass p s).mapExactFunctor (modulePullback g)).comp
          (Ext.mk₀ ((sliceImageExchange h hs).hom.app (structureModule X))) (add_zero 1))
          (zero_add 1) := by
  subst hs
  rw [sliceImageExchange_hom_eq]
  exact exists_iso_precomp_sliceClass p p' g g₀ (retractionExchange h) s a v γ' hγ'

variable [HasExt.{w₀} (SheafOfModules.{u} (differentialOperatorSheaf X'))]
  [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
  [PreservesFiniteColimits (sliceImage p' s')]

include v hγ' in
/-- **The moved class has bijective Gysin maps** where the class of the slice of the source has. -/
theorem bijective_gysinClass_sliceImageExchange
    {N : SheafOfModules.{u} (differentialOperatorSheaf X')} {m n : ℕ} (hn : 1 + m = n)
    (hb : Function.Bijective (gysinClass (sliceImage p' s') γ' (N := N) (m := m) hn)) :
    Function.Bijective (gysinClass (sliceImage p' s')
      (O₀ := (modulePullback g₀).obj (structureModule X))
      (((sliceClass p s).mapExactFunctor (modulePullback g)).comp
        (Ext.mk₀ ((sliceImageExchange h hs).hom.app (structureModule X))) (add_zero 1))
      (N := N) (m := m) hn) := by
  obtain ⟨u, _, huv⟩ := exists_iso_precomp_sliceImageExchange h hs a v γ' hγ'
  exact bijective_gysinClass_of_precomp (sliceImage p' s') _ γ' u v huv hn hb

section Push

variable {j : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {j' : SheafOfModules.{u} (differentialOperatorSheaf X') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z')}
  (e : j ≅ sliceImage p s) (e' : j' ≅ sliceImage p' s')

/-- **The exchange of direct images isomorphic to slice images.** -/
def slicePushExchange : j ⋙ modulePullback g ≅ modulePullback g₀ ⋙ j' :=
  Functor.isoWhiskerRight e _ ≪≫ sliceImageExchange h hs ≪≫
    Functor.isoWhiskerLeft _ e'.symm

variable {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {O'' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  {O₀'' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  (a₁ : O ⟶ (modulePullback p).obj O₀) [IsIso a₁]
  (γ : Ext.{w} O (j.obj O₀) 1)
  (hγ : γ.comp (Ext.mk₀ (e.hom.app O₀)) (add_zero 1) =
    (Ext.mk₀ a₁).comp (cut s ((modulePullback p).obj O₀)) (zero_add 1))
  (a₂ : O'' ⟶ (modulePullback p').obj O₀'') [IsIso a₂]
  (γ'' : Ext.{w'} O'' (j'.obj O₀'') 1)
  (hγ'' : γ''.comp (Ext.mk₀ (e'.hom.app O₀'')) (add_zero 1) =
    (Ext.mk₀ a₂).comp (cut s' ((modulePullback p').obj O₀'')) (zero_add 1))
  (v₀ : O₀'' ⟶ (modulePullback g₀).obj O₀) [IsIso v₀]

omit [HasExt.{w₀} (SheafOfModules.{u} (differentialOperatorSheaf X'))]
  [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
  [PreservesFiniteColimits (sliceImage p' s')] in
include hγ hγ'' in
/-- **The class of a slice moves to the class of the slice**, read through isomorphisms of the
sources and of the direct images. -/
theorem exists_iso_precomp_slicePushExchange :
    ∃ u : O'' ⟶ (modulePullback g).obj O, IsIso u ∧
      γ''.comp (Ext.mk₀ (j'.map v₀)) (add_zero 1) =
        (Ext.mk₀ u).comp ((γ.mapExactFunctor (modulePullback g)).comp
          (Ext.mk₀ ((slicePushExchange h hs e e').hom.app O₀)) (add_zero 1)) (zero_add 1) := by
  subst hs
  obtain ⟨u, hu, huv⟩ := exists_iso_precomp_cutPullback (shortExact_localisationSequence s)
    (cutProjection s) (shortExact_localisationSequence (g.left.appTop s))
    (cutProjection (g.left.appTop s)) (modulePullback g) (retractionExchange h)
    (cutTargetPullback g s) e.hom a₁ γ hγ (mapExactFunctor_cut g s _) a₂ v₀
    (γ''.comp (Ext.mk₀ (e'.hom.app O₀'')) (add_zero 1)) hγ''
  refine ⟨u, hu, ?_⟩
  let τ := e'.inv.app ((modulePullback g₀).obj O₀)
  let κ := cutPullback (modulePullback g) (retractionExchange h) (cutTargetPullback g s) e.hom
  have happ : (slicePushExchange h rfl e e').hom.app O₀ = κ.app O₀ ≫ τ :=
    cutPullback_app_comp (modulePullback g) (retractionExchange h) (cutTargetPullback g s) e e' _
      (sliceImageExchange_hom_eq h) O₀
  have hnat : e'.hom.app O₀'' ≫ (sliceImage p' (g.left.appTop s)).map v₀ ≫ τ = j'.map v₀ :=
    (congrArg (e'.hom.app O₀'' ≫ ·) (e'.inv.naturality v₀)).trans
      (e'.hom_inv_id_app_assoc _ _)
  have h' := congrArg (fun x => Ext.comp x (Ext.mk₀ τ) (add_zero 1)) huv
  rw [happ, ← hnat]
  exact (comp_mk₀_comp_comp γ'' _ _ τ).trans
    (h'.trans (mk₀_comp_comp_comp u (γ.mapExactFunctor (modulePullback g)) _ τ).symm)

variable [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']

omit [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
  [PreservesFiniteColimits (sliceImage p' s')] in
include a₁ hγ a₂ hγ'' v₀ in
/-- **The moved class has bijective Gysin maps** where the class of the slice there has. -/
theorem bijective_gysinClass_slicePushExchange
    {N : SheafOfModules.{u} (differentialOperatorSheaf X')} {m n : ℕ} (hn : 1 + m = n)
    (hb : Function.Bijective (gysinClass j' γ'' (N := N) (m := m) hn)) :
    Function.Bijective (gysinClass j' (O₀ := (modulePullback g₀).obj O₀)
      ((γ.mapExactFunctor (modulePullback g)).comp
        (Ext.mk₀ ((slicePushExchange h hs e e').hom.app O₀)) (add_zero 1))
      (N := N) (m := m) hn) := by
  obtain ⟨u, _, huv⟩ :=
    exists_iso_precomp_slicePushExchange h hs e e' a₁ γ hγ a₂ γ'' hγ'' v₀
  exact bijective_gysinClass_of_precomp j' _ γ'' u v₀ huv hn hb

end Push

end SatakePackage.LanglandsSatake

end
