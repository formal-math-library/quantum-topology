import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.PointTriangle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeClasses

/-!
# The unit on a connected de Rham prestack

For a smooth separated scheme of finite type whose only horizontal functions are the constants, the
unit of the sheaves on the de Rham prestack has no maps from its shift, its non-zero endomorphisms
are invertible and it is not zero.  These are the conditions asked of the test prestack of a kernel.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.unit_conditions_deRham`: on sheaves.
* `LanglandsSpectral.RankOne.unit_conditions_colours`: on monoidal homotopy categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack AlgebraicGeometry CategoryTheory.Abelian
  InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours ClassicalLanglands.hasExt_differentialOperatorSheaf

/-- A fully faithful functor commuting with shifts detects and keeps the absence of maps from the
shift, invertibility of non-zero endomorphisms, and being non-zero. -/
theorem hom_conditions_iff {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    [F.CommShift ℤ] {u : C} {v : D} (i : F.obj u ≅ v) :
    ((∀ f : v⟦(1 : ℤ)⟧ ⟶ v, f = 0) ∧ (∀ f : v ⟶ v, f ≠ 0 → IsIso f) ∧ ¬IsZero v) ↔
      (∀ f : u⟦(1 : ℤ)⟧ ⟶ u, f = 0) ∧ (∀ f : u ⟶ u, f ≠ 0 → IsIso f) ∧ ¬IsZero u := by
  let e := (F.commShiftIso (1 : ℤ)).app u ≪≫ (shiftFunctor D (1 : ℤ)).mapIso i
  refine and_congr ⟨fun h f => F.map_injective ?_, fun h f => ?_⟩
    (and_congr ⟨fun h f hf => ?_, fun h f hf => ?_⟩
      (not_congr ⟨fun h => ?_, fun h => ?_⟩))
  · rw [F.map_zero, ← cancel_mono i.hom, ← cancel_epi e.inv, zero_comp, comp_zero]
    exact h _
  · obtain ⟨g, hg⟩ := F.map_surjective (e.hom ≫ f ≫ i.inv)
    rw [h g, F.map_zero] at hg
    rw [← cancel_epi e.hom, ← cancel_mono i.inv, Category.assoc, ← hg, comp_zero, zero_comp]
  · have : IsIso (i.inv ≫ F.map f ≫ i.hom) := h _ fun h' => hf (F.map_injective (by
      rw [F.map_zero, ← cancel_epi i.inv, ← cancel_mono i.hom, Category.assoc, h', comp_zero,
        zero_comp]))
    have := IsIso.of_isIso_comp_left i.inv (F.map f ≫ i.hom)
    have := IsIso.of_isIso_comp_right (F.map f) i.hom
    exact isIso_of_fully_faithful F f
  · obtain ⟨g, hg⟩ := F.map_surjective (i.hom ≫ f ≫ i.inv)
    have := h g fun h' => hf (by
      rw [h', F.map_zero] at hg
      rw [← cancel_epi i.hom, ← cancel_mono i.inv, Category.assoc, ← hg, comp_zero, zero_comp])
    have : IsIso (i.hom ≫ f ≫ i.inv) := hg ▸ inferInstance
    have := IsIso.of_isIso_comp_left i.hom (f ≫ i.inv)
    exact IsIso.of_isIso_comp_right f i.inv
  · rw [IsZero.iff_id_eq_zero]
    exact F.map_injective ((h.of_iso i).eq_of_src _ _)
  · exact (F.map_isZero h).of_iso i.symm

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom]

/-- Maps from the unit into its desuspension vanish on the de Rham prestack of a smooth scheme. -/
theorem eq_zero_of_unit_shift_neg_deRham {P : Prestack k}
    {e : (classicalPoints P.obj).left ⟶ schemePointsNerve X} (he : IsUnderlyingScheme P.obj X e)
    (f : unitSheaf (deRham P) ⟶ (unitSheaf (deRham P))⟦(-1 : ℤ)⟧) : f = 0 := by
  obtain ⟨F, η, hη⟩ := exists_schemeStacks k (smoothSeparatedFiniteType k).ι
  obtain ⟨Φ, Λ, hΛ, hloc⟩ := exists_crystalComparison_localization η hη
  let X' : (smoothSeparatedFiniteType k).FullSubcategory := ⟨X, ‹_›, ‹_›, ‹_›⟩
  obtain ⟨LX, hLX⟩ := hloc X'
  obtain ⟨_, K, ⟨eK⟩, hu⟩ :=
    exists_isUnitObject_of_isCompatibleLocalization (fun _ h => h.1) hΛ X' hLX
  obtain ⟨c, hc⟩ := exists_isPointwiseEquivalence_deRham_schemeStack (W := F.obj X')
    (isEquivalence_toAnimated k) he (η.app X') (hη X')
  obtain ⟨v, hv, hsub⟩ := exists_subsingleton_hom_unit (Y := P) hc hLX.1 eK
    (SymmetricMonoidalInfinityCategory.IsUnitObject.isUnitVertex hu) rfl
    (isUnitVertex_structureSheaf (deRham P)) (show (-1 : ℤ) < 0 by norm_num)
  obtain ⟨i⟩ := nonempty_iso_of_isShiftedField hv
    (isShiftedField_shift isShiftedField_structureSheaf (-1))
  obtain ⟨j⟩ := RK1.nonempty_iso_hoPullback_shift (deRhamMap (toPoint P)) (-1)
  rw [← cancel_mono (j.inv ≫ (hoPullback (deRhamMap (toPoint P))).map i.inv), zero_comp]
  exact hsub.elim _ _

/-- **The unit on the de Rham prestack of a connected scheme** has no maps from its shift, only
invertible non-zero endomorphisms, and is not zero. -/
theorem unit_conditions_deRham (hk : Function.Bijective fun a : k => a • 𝟙 (structureModule X))
    {P : Prestack k} {e : (classicalPoints P.obj).left ⟶ schemePointsNerve X}
    (he : IsUnderlyingScheme P.obj X e) :
    (∀ f : (unitSheaf (deRham P))⟦(1 : ℤ)⟧ ⟶ unitSheaf (deRham P), f = 0) ∧
      (∀ f : unitSheaf (deRham P) ⟶ unitSheaf (deRham P), f ≠ 0 → IsIso f) ∧
        ¬IsZero (unitSheaf (deRham P)) := by
  let t := deRhamMap (toPoint P)
  have := RK1.additive_hoPullback t
  obtain ⟨u, hu, β, hβ, τ, hτ⟩ := exists_classes_equiv_deRham X he 0
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_end hu
  obtain ⟨i⟩ := nonempty_iso_of_isShiftedField (k := k) isShiftedField_structureSheaf hu
  let f₀ := (eqToIso (hoPullback_obj_unitSheaf t).symm ≪≫ (hoPullback t).mapIso i)
  obtain ⟨c₀, hc₀⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β f₀.hom))
  -- the unit is not zero
  have h0 : c₀ ≠ 0 := fun h0 => by
    have hz : f₀.hom = 0 := hβ.1 ((Ext.linearEquiv₀ (R := k)).injective (hc₀.symm.trans (by
      rw [h0]; simp)))
    have hu0 : IsZero (unitSheaf (deRham P)) :=
      (IsZero.iff_id_eq_zero _).2 (f₀.hom_inv_id.symm.trans (by rw [hz, zero_comp]))
    obtain ⟨g, hg⟩ := hβ.2 ((Ext.linearEquiv₀ (R := k)).symm ((1 : k) • 𝟙 (structureModule X)))
    rw [hu0.eq_of_src g 0, map_zero] at hg
    exact one_ne_zero (hk.1 (((Ext.linearEquiv₀ (R := k)).apply_symm_apply _).symm.trans
      ((congrArg (Ext.linearEquiv₀ (R := k)) hg.symm).trans (by simp))))
  refine ⟨fun f => ?_, fun f hf => ?_, fun h => h0 (hk.1 (hc₀.trans ?_))⟩
  · let adj := (shiftEquiv (hoFunctor.obj (QCoh (deRham P) : SSet.{u + 1})) (1 : ℤ)).toAdjunction
    refine (adj.homEquiv _ _).injective ?_
    exact (eq_zero_of_unit_shift_neg_deRham X he _).trans
      (eq_zero_of_unit_shift_neg_deRham X he _).symm
  · obtain ⟨c, hc⟩ := hk.2 (Ext.linearEquiv₀ (R := k) (β (f ≫ f₀.hom)))
    have hc' : c ≠ 0 := fun hc' => hf (by
      rw [← cancel_mono f₀.hom, zero_comp]
      exact hβ.1 ((Ext.linearEquiv₀ (R := k)).injective (hc.symm.trans (by rw [hc']; simp))))
    let a := τ.symm (c / c₀)
    have hw : f₀.hom ≫ (hoPullback t).map (σ a) = f ≫ f₀.hom := by
      refine hβ.1 ((Ext.linearEquiv₀ (R := k)).injective ?_)
      rw [hτ a (σ a) (hσ a), map_smul]
      refine (congrArg (τ a • ·) hc₀.symm).trans (Eq.trans ?_ hc)
      rw [smul_smul, τ.apply_symm_apply, div_mul_cancel₀ c h0]
    have : IsIso (σ a : u ⟶ u) := (isUnit_iff_isIso (σ a : u ⟶ u)).1
      ((IsUnit.mk0 a (by simp [a, h0, hc'])).map σ)
    have : IsIso (f ≫ f₀.hom) := hw ▸ inferInstance
    exact IsIso.of_isIso_comp_right f f₀.hom
  · rw [h.eq_of_src f₀.hom 0, map_zero]
    simp

/-- **The conditions on a test prestack**, on monoidal homotopy categories. -/
theorem unit_conditions_colours [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hk : Function.Bijective fun a : k => a • 𝟙 (structureModule X))
    {P : Prestack k} {e : (classicalPoints P.obj).left ⟶ schemePointsNerve X}
    (he : IsUnderlyingScheme P.obj X e) {A : Prestack k} (ψ : deRham P ⟶ A)
    (hψ : InfinityCat.IsEquivalence (underlyingPullback ψ)) :
    (∀ f : (𝟙_ (ColoursQCoh hm A))⟦(1 : ℤ)⟧ ⟶ 𝟙_ _, f = 0) ∧
      (∀ f : 𝟙_ (ColoursQCoh hm A) ⟶ 𝟙_ _, f ≠ 0 → IsIso f) ∧
        ¬IsZero (𝟙_ (ColoursQCoh hm A)) := by
  let L : hoFunctor.obj (QCoh A : SSet.{u + 1}) ⥤ ColoursQCoh hm A := hoToColours hm A
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let : L.CommShift ℤ := (chosenColours hm A).commShift
  have : L.IsTriangulated := (chosenColours hm A).isTriangulated
  obtain ⟨uA⟩ := nonempty_objColour_structureSheaf_iso hm A
  have := isEquivalence_hoFunctor_map hψ
  obtain ⟨_, _⟩ := RK1.exists_isTriangulated_hoPullback ψ
  exact (hom_conditions_iff L uA).2 ((hom_conditions_iff (hoPullback ψ)
    (eqToIso (hoPullback_obj_unitSheaf ψ))).1 (unit_conditions_deRham X hk he))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
