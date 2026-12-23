import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapTranslationSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits

/-!
# The exchange of slices read on graphs from the origin

An exchange of the direct images from two slices gives one for functors that are these after a
further functor, compatibly with classes.  Over the line the translation by `0` is the identity, so
the translation by the coordinate fixes the direct image from the slice at the origin read on the
graphs from level `0`, which are the lattices.

## Main results

* `LanglandsSatake.exists_exchange_of_comp`: the transfer of an exchange.
* `LanglandsSatake.exists_window_slice_exchange`: the exchange on graphs at the origin.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement Abelian

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Formal

variable {C₀ : Type*} [Category C₀] [Abelian C₀] [EnoughInjectives C₀] [HasExt.{u} C₀]
  {C₁ : Type*} [Category C₁] [Abelian C₁] [EnoughInjectives C₁] [HasExt.{u} C₁]
  {D : Type*} [Category D] [Abelian D] [HasExt.{u} D]
  (K : C₀ ⥤ C₁) (j j' : C₁ ⥤ D) (j₀ j₀' : C₀ ⥤ D) (T : D ⥤ D) (t : C₁ ⥤ C₁) (t₀ : C₀ ⥤ C₀)
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  [j₀.Additive] [PreservesFiniteLimits j₀] [PreservesFiniteColimits j₀]
  [j₀'.Additive] [PreservesFiniteLimits j₀'] [PreservesFiniteColimits j₀']
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [t.Additive] [PreservesFiniteLimits t] [PreservesFiniteColimits t]
  [t₀.Additive] [PreservesFiniteLimits t₀] [PreservesFiniteColimits t₀]
  (η : j₀' ≅ K ⋙ j') (ζ : K ⋙ t ⋙ j ≅ t₀ ⋙ j₀) (Q₀ : ObjectProperty C₀) (Q : ObjectProperty C₁)
  (hK : ∀ {M}, Q₀ M → Q (K.obj M))
  (γ : ∀ M, Q M → (T.obj (j'.obj M) ≅ j.obj (t.obj M)))
  (hγ : ∀ {M N} (hM : Q M) (hN : Q N) (n : ℕ) (y : Ext M N n),
    ((y.mapExactFunctor j').mapExactFunctor T).comp (Ext.mk₀ (γ N hN).hom) (add_zero n) =
      (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor t).mapExactFunctor j) (zero_add n))

include η ζ hK hγ in
/-- **An exchange passes to functors that are the exchanged ones after a further functor**,
compatibly with classes. -/
theorem exists_exchange_of_comp :
    ∃ γ₀ : ∀ M, Q₀ M → (T.obj (j₀'.obj M) ≅ j₀.obj (t₀.obj M)),
      ∀ {M N} (hM : Q₀ M) (hN : Q₀ N) (n : ℕ) (y : Ext M N n),
        ((y.mapExactFunctor j₀').mapExactFunctor T).comp (Ext.mk₀ (γ₀ N hN).hom) (add_zero n) =
          (Ext.mk₀ (γ₀ M hM).hom).comp ((y.mapExactFunctor t₀).mapExactFunctor j₀)
            (zero_add n) := by
  have := comp_preservesFiniteLimits j' T
  have := comp_preservesFiniteColimits j' T
  have := comp_preservesFiniteLimits t j
  have := comp_preservesFiniteColimits t j
  refine ⟨fun M hM => T.mapIso (η.app M) ≪≫ γ _ (hK hM) ≪≫ ζ.app M,
    fun {M N} hM hN n y => ?_⟩
  have h₁ := ExtAction.mapExactFunctor_square j₀' T K (j' ⋙ T)
    (Functor.whiskerRight η.hom T ≫ (Functor.associator K j' T).hom) y
  have h₂ := ExtAction.mapExactFunctor_square K (t ⋙ j) t₀ j₀ ζ.hom y
  rw [ExtAction.mapExactFunctor_comp_functor j' T] at h₁
  rw [ExtAction.mapExactFunctor_comp_functor t j] at h₂
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id] at h₁
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc_of_third_deg_zero, h₁, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (γ _ (hK hN)).hom), hγ (hK hM) (hK hN) n _,
    Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (γ _ (hK hM)).hom)]
  erw [h₂]
  rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero]
  simp only [Ext.mk₀_comp_mk₀, Category.assoc]

end Formal

/-- Functors isomorphic to the identity may be inserted in a composite. -/
def compIdentityIso {E₀ E₁ E : Type*} [Category E₀] [Category E₁] [Category E] {K' : E₀ ⥤ E₁}
    {l : E₁ ⥤ E} {l₀ : E₀ ⥤ E} {a : E₁ ⥤ E₁} {a₀ : E₀ ⥤ E₀} (ea : a ≅ 𝟭 _) (ea₀ : a₀ ≅ 𝟭 _)
    (e : l₀ ≅ K' ⋙ l) : K' ⋙ a ⋙ l ≅ a₀ ⋙ l₀ :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight ea _ ≪≫ Functor.leftUnitor _) ≪≫
    e.symm ≪≫ (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ea₀.symm _

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b : ℕ)
  [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) [Algebra.Smooth k k[X]]
  [Smooth (ρ.latticeAmbient b k).hom] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  [Smooth (graphAmbient ρ 0 b).hom]
  (q : ρ.latticeAmbient b k ⟶ graphAmbient ρ 0 b) [IsIso q.left]

/-- The direct image from the slice at the origin read through `q`. -/
abbrev originSliceImage :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X])) :=
  sliceImage (prod.fst ≫ q) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))

omit [IsAlgClosed k] [IsIso q.left] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The direct image at the origin is that from the slice after the inverse image along `q`. -/
theorem nonempty_originSliceImage_iso {c : k} (hc : c = 0) :
    Nonempty (originSliceImage ρ b q ≅ modulePullback q ⋙ lineSliceImage ρ b c) := by
  subst hc
  have e : parameterFunction (ρ.latticeAmbient b k) (X - C 0 : k[X]) =
      parameterFunction (ρ.latticeAmbient b k) (X : k[X]) := by simp
  rw [lineSliceImage, originSliceImage, e]
  exact ⟨Functor.isoWhiskerRight (transferPullbackCompIso prod.fst q).symm _ ≪≫
    Functor.associator _ _ _⟩

variable [(lineSliceImage ρ b 0).Additive] [PreservesFiniteLimits (lineSliceImage ρ b 0)]
  [PreservesFiniteColimits (lineSliceImage ρ b 0)]
  [(originSliceImage ρ b q).Additive] [PreservesFiniteLimits (originSliceImage ρ b q)]
  [PreservesFiniteColimits (originSliceImage ρ b q)]
  [(modulePullback (lineProductTranslation ρ b)).Additive]
  [PreservesFiniteLimits (modulePullback (lineProductTranslation ρ b))]
  [PreservesFiniteColimits (modulePullback (lineProductTranslation ρ b))]
  [(modulePullback (𝟙 (ρ.latticeAmbient b k))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (ρ.latticeAmbient b k)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (ρ.latticeAmbient b k)))]
  [(modulePullback (𝟙 (graphAmbient ρ 0 b))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (graphAmbient ρ 0 b)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (graphAmbient ρ 0 b)))]

include I in
/-- **The translation exchanges the slice at the origin with itself on graphs.** -/
theorem exists_window_slice_exchange :
    ∃ γ : ∀ M, IsHolonomicDModule M →
        ((modulePullback (lineProductTranslation ρ b)).obj ((originSliceImage ρ b q).obj M) ≅
        (originSliceImage ρ b q).obj ((modulePullback (𝟙 (graphAmbient ρ 0 b))).obj M)),
      ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
        (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
        ((y.mapExactFunctor (originSliceImage ρ b q)).mapExactFunctor
            (modulePullback (lineProductTranslation ρ b))).comp
            (Ext.mk₀ (γ N hN).hom) (add_zero n) =
          (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor
            (modulePullback (𝟙 (graphAmbient ρ 0 b)))).mapExactFunctor (originSliceImage ρ b q))
            (zero_add n) := by
  have h0 : latticeTranslation ρ b 0 = 𝟙 _ := latticeTranslation_zero ρ b
  have : (modulePullback (latticeTranslation ρ b 0)).Additive := by rw [h0]; infer_instance
  have : PreservesFiniteLimits (modulePullback (latticeTranslation ρ b 0)) := by
    rw [h0]; infer_instance
  have : PreservesFiniteColimits (modulePullback (latticeTranslation ρ b 0)) := by
    rw [h0]; infer_instance
  have : (lineSliceImage ρ b (-0)).Additive := by rw [neg_zero]; infer_instance
  have : PreservesFiniteLimits (lineSliceImage ρ b (-0)) := by rw [neg_zero]; infer_instance
  have : PreservesFiniteColimits (lineSliceImage ρ b (-0)) := by rw [neg_zero]; infer_instance
  have := isEquivalence_modulePullback_of_isIso q
  have : (modulePullback q).Additive := Functor.additive_of_preserves_binary_products _
  have := enoughInjectives_differentialOperatorSheaf (ρ.latticeAmbient b k)
  have := enoughInjectives_differentialOperatorSheaf (graphAmbient ρ 0 b)
  have h := exists_translation_slice_exchange ρ b I 0
  obtain ⟨η⟩ := nonempty_originSliceImage_iso ρ b q (neg_zero (G := k))
  obtain ⟨e⟩ := nonempty_originSliceImage_iso ρ b q (rfl : (0 : k) = 0)
  let ea : modulePullback (latticeTranslation ρ b 0) ≅ 𝟭 _ :=
    transferPullbackCongr h0 ≪≫ transferPullbackIdIso _
  let ea₀ : modulePullback (𝟙 (graphAmbient ρ 0 b)) ≅ 𝟭 _ := transferPullbackIdIso _
  let ζ := compIdentityIso ea ea₀ e
  refine h.elim fun γ hγ => ?_
  refine exists_exchange_of_comp (modulePullback q) (lineSliceImage ρ b 0)
    (lineSliceImage ρ b (-0)) (originSliceImage ρ b q) (originSliceImage ρ b q)
    (modulePullback (lineProductTranslation ρ b)) (modulePullback (latticeTranslation ρ b 0))
    (modulePullback (𝟙 (graphAmbient ρ 0 b))) η ζ IsHolonomicDModule IsHolonomicDModule ?_ γ hγ
  exact fun hM => isHolonomicDModule_transferPullback q hM

end SatakePackage.LanglandsSatake

end
