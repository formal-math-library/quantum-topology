import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.AcyclicTargets
import Canon.Lemmas.WeightDuality.MapsExactness

/-!
# Values of right derived functors of two complexes

Let `H` be a functor of two complexes `K` and `L`, such as the complex `Hom(K, L)` of the sheaves of
maps. Its right derived functor has the value `H K L`, if `H` keeps the quasi-isomorphisms from `L`
to complexes of injective objects. This holds, if the members of `L` have no higher extensions of
those of `K` and of their restrictions.

## Main results

* `WeightDuality.isIso_rightDerived_app_of_quasiIso`
* `WeightDuality.isIso_rightDerived_app_of_extAcyclic`
-/

open CategoryTheory DerivedCategory HomotopicalAlgebra Limits Opposite
open FurtherNotions.WebsterWilliamson WebsterWilliamson

universe w

noncomputable section

namespace WeightDuality

section Sheaves

variable {B V P : Type*} [Category* B] [Category* V] [Category* P] [Abelian B] [Abelian V]
  [Abelian P] {ι : B ⥤ V} [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι]
  [PreservesFiniteColimits ι] {R : V ⥤ P} [R.Additive] [R.Full] [R.Faithful] {L : P ⥤ V}
  [L.Additive] [PreservesFiniteLimits L] (adj : L ⊣ R)

include adj

/-- The functor to the complexes of a reflective subcategory reflects quasi-isomorphisms, if the
reflection is exact. -/
theorem quasiIso_of_reflectiveComplexes {D : Type*} [Category* D] {H : D ⥤ CochainComplex B ℤ}
    {M : D ⥤ CochainComplex P ℤ}
    (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ M) {X Y : D} {f : X ⟶ Y}
    (h : QuasiIso (M.map f)) : QuasiIso (H.map f) := by
  have : PreservesColimitsOfSize.{0, 0} L := adj.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits L := PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} L
  let i : M ⋙ L.mapHomologicalComplex _ ≅ H ⋙ ι.mapHomologicalComplex _ :=
    Functor.isoWhiskerRight e.symm _ ≪≫ Functor.isoWhiskerLeft (H ⋙ ι.mapHomologicalComplex _)
      (Functor.mapHomologicalComplexCompIso (asIso adj.counit) _ ≪≫
        Functor.mapHomologicalComplexIdIso V _)
  have h₁ : QuasiIso ((ι.mapHomologicalComplex _).map (H.map f)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (((Functor.mapArrowFunctor _ _).mapIso i).app (Arrow.mk f))).1
      (inferInstanceAs (QuasiIso ((L.mapHomologicalComplex _).map (M.map f))))
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ ι).1 h₁

end Sheaves

variable {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
  {RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B}
  (α : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶ derivedPairs A ⋙ RF)
  (hα : ∀ P, (∀ n, Injective (P.2.obj.X n)) → IsIso (α.app P))

include hα

open CochainComplex.Plus.modelCategoryQuillen in
/-- A right derived functor does not change the value at two complexes, if the functor keeps the
quasi-isomorphisms from the second one to complexes of injective objects. -/
theorem isIso_rightDerived_app_of_quasiIso {K L : CochainComplex.Plus A}
    (h : ∀ {I : CochainComplex.Plus A} (r : L ⟶ I), QuasiIso r.hom → (∀ n, Injective (I.obj.X n)) →
      QuasiIso (H.map (Prod.mkHom (𝟙 (op K.obj)) r.hom))) : IsIso (α.app (op K, L)) := by
  obtain ⟨R⟩ := (inferInstance :
    (FibrantObject.localizerMorphism (CochainComplex.Plus A)).HasRightResolutions) L
  let r : L ⟶ R.X₁.obj := R.w
  have hr : CochainComplex.Plus.quasiIso A r := R.hw
  have hI (n) : Injective (R.X₁.obj.obj.X n) := inferInstance
  have h₁ : QuasiIso (H.map (Prod.mkHom (𝟙 (op K.obj)) r.hom)) := h r hr hI
  have h₂ : IsIso (α.app (op K, R.X₁.obj)) := hα (op K, R.X₁.obj) hI
  let f : (op K, L) ⟶ (op K, R.X₁.obj) := Prod.mkHom (𝟙 (op K)) r
  have h₃ : IsIso ((derivedPairs A).map f) :=
    Localization.inverts (derivedPairs A) (quasiIsoPairs A) f ⟨MorphismProperty.id_mem _ _, hr⟩
  have h₄ : Q.map (H.map (Prod.mkHom (𝟙 (op K.obj)) r.hom)) ≫ α.app (op K, R.X₁.obj) =
      α.app (op K, L) ≫ RF.map ((derivedPairs A).map f) := α.naturality f
  exact IsIso.of_isIso_fac_right h₄.symm

omit hα

/-- Let `H` be the complex of sheaves of the maps from `E X K` to `L`. The right derived functor does
not change its value, if `K` is bounded and the members of `L` have no higher extensions of those of
the complexes `E X K`. -/
theorem isIso_rightDerived_app_of_extAcyclic {C : Type 1} [Category.{0} C] {O : Type} [CommRing O]
    [Linear O A] [LocallySmall.{0} A] [HasExt.{w} A] [LocallySmall.{0} (Plus A)] {E : C ⥤ A ⥤ A}
    [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
    [∀ X, PreservesFiniteColimits (E.obj X)] {V : Type*} [Category* V] [Abelian V] {ι : B ⥤ V}
    [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]
    {R : V ⥤ Cᵒᵖ ⥤ ModuleCat.{0} O} [R.Additive] [R.Full] [R.Faithful] {L : _ ⥤ V} [L.Additive]
    [PreservesFiniteLimits L] (adj : L ⊣ R)
    (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ mapsFunctor O E)
    (hα : ∀ P, (∀ n, Injective (P.2.obj.X n)) → IsIso (α.app P))
    {Φ : ObjectProperty A} (hΦ : ∀ X, ∃ (V : A) (p : V ⟶ X), Epi p ∧ Φ V)
    {K M : CochainComplex.Plus A} (a b : ℤ) [K.obj.IsStrictlyGE a] [K.obj.IsStrictlyLE b]
    (hK : ∀ X i, Φ ((E.obj X).obj (K.obj.X i))) (hM : ∀ i, extAcyclic Φ (M.obj.X i)) :
    IsIso (α.app (op K, M)) :=
  isIso_rightDerived_app_of_quasiIso α hα fun r _ hI ↦ quasiIso_of_reflectiveComplexes adj e
    (quasiIso_mapsComplexMap hΦ a b hK hM (fun i _ _ _ x ↦
      have := hI i
      x.eq_zero_of_injective) r)

end WeightDuality
