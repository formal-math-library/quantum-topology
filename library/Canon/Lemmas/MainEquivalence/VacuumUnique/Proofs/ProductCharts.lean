import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MapsInStages
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# The coefficient of a product from charts of the factors

Let coefficients of half-twisted crystals for two lines be maps from invertible sheaves on charts of
the roots of these lines.  Let a coefficient for the product of the two lines be maps from the
exterior product of the two sheaves, on the product of the two charts.  Then it is the coefficient
for one factor after the maps from the sheaf on the chart for the other one.

## Main results

* `MainEquivalence.VacuumUnique.hasPushforward_toPoint`: sections of sheaves.
* `MainEquivalence.VacuumUnique.IsMapsAlong.areNaturallyEquivalent_of_product`: maps from an
  exterior product.
* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_comp_of_timesRoot`,
  `MainEquivalence.VacuumUnique.areNaturallyEquivalent_comp_of_rootTimes`: the two factors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k]

section Compose

attribute [local instance] TwoCells.homCategoryQCat

/-- Pullback along a composite has a right adjoint. -/
theorem HasPushforward.comp {W B B' : Prestack k} {p : W ⟶ B} (hp : HasPushforward p) {q : B ⟶ B'}
    (hq : HasPushforward q) : HasPushforward (p ≫ q) := by
  obtain ⟨G, ⟨adj⟩⟩ := hp
  obtain ⟨G', ⟨adj'⟩⟩ := hq
  have e : sheafArrow (underlyingPullback (p ≫ q)) =
      sheafArrow (underlyingPullback q) ≫ sheafArrow (underlyingPullback p) :=
    congrArg sheafArrow (Prestack.underlyingPullback_comp p q)
  exact ⟨G ≫ G', e ▸ adj'.nonempty_comp adj⟩

/-- Pullback along an equivalence has a right adjoint. -/
theorem hasPushforward_of_isEquivalence {W B : Prestack k} {p : W ⟶ B}
    (hp : InfinityCat.IsEquivalence (underlyingPullback p)) : HasPushforward p := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_qcoh W
  have := quasicategory_qcoh B
  obtain ⟨R, ⟨a⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := sheafArrow (underlyingPullback p)) hp
  exact ⟨R, (Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩⟩

end Compose

/-- Products of invertible sheaves are invertible. -/
theorem exists_isTensorWith_structureSheaf [Quasicategory (DGAlgebra k)] {Z : Prestack k}
    {a a' b b' y : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h₁ : IsTensorWith a' (SSet.const a : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)))
    (h₂ : IsTensorWith b' (SSet.const b : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)))
    (h : IsTensorWith a (SSet.const b : Δ[0] ⟶ QCoh Z) (SSet.const y)) :
    ∃ x, IsTensorWith x (SSet.const y : Δ[0] ⟶ QCoh Z) (SSet.const (structureSheaf Z)) := by
  have := quasicategory_qcoh Z
  have hZ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z
  obtain ⟨U, hU⟩ := exists_isTensorWith hZ a' (SSet.const y : Δ[0] ⟶ QCoh Z)
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ b' (SSet.const a' : Δ[0] ⟶ QCoh Z)
  obtain ⟨x, rfl⟩ := exists_eq_const T
  exact ⟨x, IsTensorWith.assoc hZ (hU.congr hZ (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) (h₁.areNaturallyEquivalent_cancel hZ
      (isUnitVertex_structureSheaf Z) h hU)) h₂ hT⟩

/-- Sheaves on a prestack with compact units have sections. -/
theorem hasPushforward_toPoint [Quasicategory (DGAlgebra k)] {Z : Prestack k}
    (hZ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra Z)) : HasPushforward (toPoint Z) := by
  refine hasPushforward_of_hasCompactUnits (q₁ := 𝟙 Z) (W := point k) ?_ hZ
  have hp : toPoint (point k) = 𝟙 _ := by ext1; ext1; rfl
  rw [hp, dgPointsMap_id, dgPointsMap_id]
  exact IsPullback.of_id_fst

section Charts

variable [Quasicategory (DGAlgebra k)] {Z Z₁ Z₂ : ClassicalPrestack k}
  (hZ₁ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z₁.deRham))
  (hZ₂ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z₂.deRham))
  {f₁ : Z.toBasedCategory ⥤ᵇ Z₁.toBasedCategory} {f₂ : Z.toBasedCategory ⥤ᵇ Z₂.toBasedCategory}
  (hf : IsPointEquivalence (prodLift f₁ f₂)) {x₁ ε₁ : (QCoh Z₁.deRham : SSet.{u + 1}) _⦋0⦌}
  (h₁ : IsTensorWith x₁ (SSet.const ε₁ : Δ[0] ⟶ QCoh Z₁.deRham)
    (SSet.const (structureSheaf Z₁.deRham))) {x₂ ε₂ : (QCoh Z₂.deRham : SSet.{u + 1}) _⦋0⦌}
  (h₂ : IsTensorWith x₂ (SSet.const ε₂ : Δ[0] ⟶ QCoh Z₂.deRham)
    (SSet.const (structureSheaf Z₂.deRham))) {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
  (hε : IsTensorWith ((underlyingPullback (deRhamMap f₁)).app _ ε₁)
    (SSet.const ((underlyingPullback (deRhamMap f₂)).app _ ε₂) : Δ[0] ⟶ QCoh Z.deRham)
    (SSet.const ε))

include hZ₁ hZ₂ hf h₁ h₂ hε

/-- Maps from an exterior product, computed after an equivalence with the product. -/
theorem IsMapsAlong.areNaturallyEquivalent_of_product {Y : SSet.{u + 1}}
    {Q₀ : Y ⟶ QCoh (Z₁.prod Z₂).deRham} {Q : Y ⟶ QCoh Z.deRham} {c₀ c : Y ⟶ QCoh (point k)}
    (hQ : AreNaturallyEquivalent (Q₀ ≫ underlyingPullback (deRhamMap (prodLift f₁ f₂))) Q)
    {z : (QCoh (Z₁.prod Z₂).deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsTensorWith ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ ε₁)
      (SSet.const ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ ε₂) :
        Δ[0] ⟶ QCoh (Z₁.prod Z₂).deRham) (SSet.const z))
    (h₀ : IsMapsAlong (toPoint _) z Q₀ c₀) (h : IsMapsAlong (toPoint _) ε Q c) :
    AreNaturallyEquivalent c₀ c := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hF : InfinityCat.IsEquivalence (underlyingPullback (deRhamMap (prodLift f₁ f₂))) :=
    ClassicalPrestack.isEquivalence_pullback_deRhamMap _ fun R _ => hf.isEquivalence_fibre R
  have hP : HasPushforward (toPoint (Z₁.prod Z₂).deRham) := by
    rw [← comp_toPoint_eq (deRhamMap (prodFst Z₁ Z₂))]
    exact (hasPushforward_of_hasCompactUnits (isPullback_dgPointsMap_toPoint
      (LanglandsTheory.isIso_deRhamProdComparison Z₁ Z₂)).flip hZ₂).comp (hasPushforward_toPoint hZ₁)
  obtain ⟨x, hx⟩ := exists_isTensorWith_structureSheaf
    (isTensorWith_pullback_unit h₁ (deRhamMap (prodFst Z₁ Z₂)))
    (isTensorWith_pullback_unit h₂ (deRhamMap (prodSnd Z₁ Z₂))) hz
  have key := h₀.comp_equivalence hF hP hx
  rw [comp_toPoint_eq] at key
  refine key.areNaturallyEquivalent ?_ (isTensorWith_pullback_unit hx _) ?_ h hQ
  · rw [← comp_toPoint_eq (deRhamMap (prodLift f₁ f₂))]
    exact (hasPushforward_of_isEquivalence hF).comp hP
  · have hZ := isSymmetricMonoidal_qcohProj hm Z.deRham
    have e₁ : (underlyingPullback (deRhamMap (prodLift f₁ f₂))).app _
        ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ ε₁) =
          (underlyingPullback (deRhamMap f₁)).app _ ε₁ := by
      rw [← NatTrans.comp_app_apply, ← Prestack.underlyingPullback_comp,
        LanglandsTheory.deRhamMap_comp_eq]
      rfl
    have e₂ : (underlyingPullback (deRhamMap (prodLift f₁ f₂))).app _
        ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ ε₂) =
          (underlyingPullback (deRhamMap f₂)).app _ ε₂ := by
      rw [← NatTrans.comp_app_apply, ← Prestack.underlyingPullback_comp,
        LanglandsTheory.deRhamMap_comp_eq]
      rfl
    have h' := hz.pullback hm (deRhamMap (prodLift f₁ f₂))
    rw [e₁, const_comp, const_comp, e₂] at h'
    have := hε.unique hZ h' (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    have e := nonempty_hoObj_iso_of_areNaturallyEquivalent this (stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero, const_app_zero] at e

variable {X Y W : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  {ρ₁ : Z₁.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  {ρ₂ : Z₂.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
  {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory}
  (hρ : AreNaturallyEquivalent (underlyingPullback (deRhamMap
    ((prodLift (f₁.comp ρ₁) (f₂.comp ρ₂)).comp (exteriorRoots φ))))
    (underlyingPullback (deRhamMap ρ)))
  {c : (halfTwisted L₀ : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hc : IsMapsAlong (toPoint _) ε ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap ρ)) c)

include hρ hc

/-- **The coefficient of a product**, first for the second factor, from charts. -/
theorem areNaturallyEquivalent_comp_of_timesRoot
    {c₁ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc₁ : IsMapsAlong (toPoint _) ε₁ ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap ρ₁)) c₁)
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) Z₂))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) Z₂))).app _ ε₂)
      ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (timesRoot φ ρ₂)))
      (κ ≫ (halfTwisted L).ι)) : AreNaturallyEquivalent (κ ≫ c₁) c := by
  have hZ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Z₁.prod Z₂).deRham
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ
    ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ ε₁)
    (SSet.const ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ ε₂) : Δ[0] ⟶ _)
  obtain ⟨z, rfl⟩ := exists_eq_const T
  have key := isMapsAlong_comp_left (hasPushforward_toPoint hZ₁) h₁ hc₁ κ
  rw [← Category.assoc] at key
  have h₀ := IsMapsAlong.stages h₁ h₂ hZ₂ (hasPushforward_toPoint hZ₁) hκ key (hT.comm hZ)
  refine IsMapsAlong.areNaturallyEquivalent_of_product hZ₁ hZ₂ hf h₁ h₂ hε ?_ hT h₀ hc
  rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
    ← Prestack.underlyingPullback_comp, LanglandsTheory.deRhamMap_comp_eq,
    LanglandsTheory.deRhamMap_comp_eq]
  exact hρ.comp_left _

/-- **The coefficient of a product**, first for the first factor, from charts. -/
theorem areNaturallyEquivalent_comp_of_rootTimes
    {c₂ : (halfTwisted M : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hc₂ : IsMapsAlong (toPoint _) ε₂ ((halfTwisted M).ι ≫ underlyingPullback (deRhamMap ρ₂)) c₂)
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted M}
    (hκ : IsMapsAlong (deRhamMap (prodSnd Z₁ (squareRootGerbe M)))
      ((underlyingPullback (deRhamMap (prodFst Z₁ (squareRootGerbe M)))).app _ ε₁)
      ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (rootTimes φ ρ₁)))
      (κ ≫ (halfTwisted M).ι)) : AreNaturallyEquivalent (κ ≫ c₂) c := by
  have hZ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (Z₁.prod Z₂).deRham
  obtain ⟨T, hT⟩ := exists_isTensorWith hZ
    ((underlyingPullback (deRhamMap (prodFst Z₁ Z₂))).app _ ε₁)
    (SSet.const ((underlyingPullback (deRhamMap (prodSnd Z₁ Z₂))).app _ ε₂) : Δ[0] ⟶ _)
  obtain ⟨z, rfl⟩ := exists_eq_const T
  have key := isMapsAlong_comp_left (hasPushforward_toPoint hZ₂) h₂ hc₂ κ
  rw [← Category.assoc] at key
  have h₀ := IsMapsAlong.stages_right h₁ h₂ hZ₁ (hasPushforward_toPoint hZ₂) hκ key hT
  refine IsMapsAlong.areNaturallyEquivalent_of_product hZ₁ hZ₂ hf h₁ h₂ hε ?_ hT h₀ hc
  rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
    ← Prestack.underlyingPullback_comp, LanglandsTheory.deRhamMap_comp_eq,
    LanglandsTheory.deRhamMap_comp_eq]
  exact hρ.comp_left _

end Charts

end MainEquivalence.VacuumUnique

end
