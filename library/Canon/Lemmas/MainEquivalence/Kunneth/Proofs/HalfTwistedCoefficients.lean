import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorFunctors

/-!
# Coefficients with values in half-twisted crystals

Let `ε` be an invertible sheaf on a space `Z` with compact units, and let `Z` give square roots of a
line.  On the half-twisted crystals for the product with a second line, `ε` gives a coefficient: the
maps from `ε` along the projection from the product with `Z`.  The sign of the roots of the second
line is minus one on its values, so they are half-twisted crystals.

## Main results

* `SatakeTheory.MainEquivalence.hasPushforward_of_hasCompactUnits`: direct images from a product.
* `SatakeTheory.MainEquivalence.exists_isMapsAlong_halfTwisted`: half-twisted values.
* `SatakeTheory.MainEquivalence.exists_factorCoefficient_timesRoot`,
  `SatakeTheory.MainEquivalence.exists_factorCoefficient_rootTimes`: the two factors of a product.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor
open _root_.MainEquivalence.VacuumUnique (IsMapsAlong HasPushforward sheafArrow
  nonempty_adjunction_tensor isTensorWith_pullback_unit)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours additive_sheafToColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- Pullback to a product with a prestack with compact units has a right adjoint. -/
theorem hasPushforward_of_hasCompactUnits {P A W : Prestack k} {q₁ : P ⟶ A} {q₂ : P ⟶ W}
    (sq : IsPullback (dgPointsMap q₁) (dgPointsMap q₂) (dgPointsMap (toPoint A))
      (dgPointsMap (toPoint W)))
    (hA : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra A)) : HasPushforward q₂ := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := Prestack.quasicategory_dgPoints W
  have hl : leftFibrations (dgPointsMap q₂) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq
      (leftFibrations_dgPointsMap _ A.property)
  exact exists_adjunction_of_extensions hm.1 q₂ rfl (hm.1.of_isPullback isPullback_moduleOneProj)
    (exists_pushforward_of_hasCompactUnits q₂ hl (hasCompactUnits_dgPointsMap sq hA).2).1
      (quasicategory_qcoh P) (quasicategory_qcoh W)

section Signs

variable (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z T : ClassicalPrestack k}
  {L : StackLine X} {L₀ : StackLine Y} {β : T.baseCenter} (hβ : β * β = 1)

/-- The sign is one on crystals isomorphic to one where it is one. -/
theorem centralSign_eq_id_of_iso {M N : ColoursQCoh hm T.deRham} (e : M ≅ N)
    (h : centralSign hm T β hβ N = 𝟙 N) : centralSign hm T β hβ M = 𝟙 M := by
  rw [← cancel_mono e.hom, ← centralSign_naturality, h, Category.comp_id, Category.id_comp]

/-- The sign is minus one on crystals isomorphic to one where it is minus one. -/
theorem centralSign_eq_neg_of_iso {M N : ColoursQCoh hm T.deRham} (e : M ≅ N)
    (h : centralSign hm T β hβ N = -𝟙 N) : centralSign hm T β hβ M = -𝟙 M := by
  rw [← cancel_mono e.hom, ← centralSign_naturality, h, Preadditive.comp_neg, Category.comp_id,
    Preadditive.neg_comp, Category.id_comp]

/-- Inverse images of half-twisted crystals on which the sign is minus one. -/
theorem centralSign_pullback_halfTwisted
    {t : T.toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory}
    (ht : ∀ P, t.map (β.1.app P) = (gerbeCentre L₀).1.app (t.obj P))
    (N : (halfTwisted L₀ : SSet.{u + 1}) _⦋0⦌) :
    centralSign hm T β hβ ((sheafToColours hm _).obj
      (hoObj ((underlyingPullback (deRhamMap t)).app _ N.1))) = -𝟙 _ := by
  have := additive_pullbackColours hm (deRhamMap t)
  refine centralSign_eq_neg_of_iso hm hβ ((toColoursPull hm _).app (hoObj N.1)) ?_
  exact (map_centralSign hm _ hβ t (gerbeCentre L₀) (gerbeCentre_mul_self L₀) ht _).symm.trans
    ((congrArg _ ((centralSign_eq_neg_iff hm (gerbeCentre L₀) (gerbeCentre_mul_self L₀) N.1).2
      ((vertex_mem_fullSubcomplex_iff _).1 N.2))).trans
        ((Functor.map_neg _).trans (congrArg _ (CategoryTheory.Functor.map_id _ _))))

variable {p : T.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hp : ∀ x, p.map (β.1.app x) = (gerbeCentre L).1.app (p.obj x))

include hp

/-- Before a map to a crystal on which the sign is minus one, so is the sign of a factor. -/
theorem map_centralSign_comp {y : ColoursQCoh hm T.deRham} (hy : centralSign hm T β hβ y = 𝟙 _)
    {N : ColoursQCoh hm (squareRootGerbe L).deRham} {M : ColoursQCoh hm T.deRham}
    (e : (pullbackColourMap hm (deRhamMap p) ⋙ MonoidalCategory.tensorRight y).obj N ⟶ M)
    (hM : centralSign hm T β hβ M = -𝟙 _) :
    (pullbackColourMap hm (deRhamMap p) ⋙ MonoidalCategory.tensorRight y).map
        (centralSign hm (squareRootGerbe L) (gerbeCentre L) (gerbeCentre_mul_self L) N) ≫ e =
      (pullbackColourMap hm (deRhamMap p) ⋙ MonoidalCategory.tensorRight y).map (-𝟙 N) ≫ e := by
  have := additive_pullbackColours hm (deRhamMap p)
  have h₁ : (pullbackColourMap hm (deRhamMap p) ⋙ MonoidalCategory.tensorRight y).map
      (centralSign hm (squareRootGerbe L) (gerbeCentre L) (gerbeCentre_mul_self L) N) =
        centralSign hm T β hβ ((pullbackColourMap hm (deRhamMap p)).obj N ⊗ y) := by
    rw [centralSign_tensor, hy, tensorHom_id]
    exact congrArg (· ▷ y) (map_centralSign hm β hβ p (gerbeCentre L) (gerbeCentre_mul_self L) hp N)
  rw [h₁]
  refine (centralSign_naturality hm T β hβ e).symm.trans ?_
  rw [hM, Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.comp_id, Category.id_comp]

include hβ

/-- **Coefficients with half-twisted values**: maps from an invertible sheaf `ε` along `p`, if a
sign that is trivial for `ε` is that of half-twisted crystals at both ends. -/
theorem exists_isMapsAlong_halfTwisted (hpush : HasPushforward (deRhamMap p))
    {s : T.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hs : ∀ P, s.map (β.1.app P) = 𝟙 (s.obj P))
    {t : T.toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory}
    (ht : ∀ P, t.map (β.1.app P) = (gerbeCentre L₀).1.app (t.obj P))
    {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham)
      (SSet.const (structureSheaf Z.deRham))) :
    ∃ κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L,
      IsMapsAlong (deRhamMap p) ((underlyingPullback (deRhamMap s)).app _ ε)
        ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap t)) (κ ≫ (halfTwisted L).ι) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, ⟨adj⟩⟩ := hpush
  have hT := isSymmetricMonoidal_qcohProj hm T.deRham
  obtain ⟨V, hV⟩ := exists_isTensorWith hT ((underlyingPullback (deRhamMap s)).app _ x) (𝟙 _)
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorWith hT ((underlyingPullback (deRhamMap s)).app _ ε)
    (underlyingPullback (deRhamMap p))
  obtain ⟨b⟩ := nonempty_adjunction_tensor adj (isTensorWith_pullback_unit hx (deRhamMap s)) hΨ hV
  let Q := (halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap t)
  let c := Q ≫ (sheafArrow V ≫ G).hom
  have hc : IsRightAdjointOn Ψ Q c := (isRightAdjointOn_iff b Q c).2 (areNaturallyEquivalent_refl _)
  obtain ⟨i⟩ := nonempty_toColours_iso_of_isTensorWith hm hΨ
  obtain ⟨e, he⟩ := exists_bijective_map_of_isRightAdjointOn (isStableCategory_halfTwisted L₀)
    (isStableCategory_qcoh (squareRootGerbe L).deRham) (isStableCategory_qcoh T.deRham) hc
  have hy := centralSign_eq_id_of_iso hm hβ ((toColoursPull hm (deRhamMap s)).app (hoObj ε))
    (centralSign_eq_id hm β hβ s hs _)
  have hmem (N : (halfTwisted L₀ : SSet.{u + 1}) _⦋0⦌) : c.app _ N ∈ (halfTwisted L).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 ((centralSign_eq_neg_iff hm (gerbeCentre L)
      (gerbeCentre_mul_self L) _).1 (((couniversal_iff_of_equivalences i.symm (e.app (hoObj N))).2
        (fun K => he K (hoObj N)) ((sheafToColours hm _).obj (hoObj (c.app _ N)))).1
          (map_centralSign_comp hm hβ hp hy _ (centralSign_pullback_halfTwisted hm hβ ht N))))
  refine ⟨Subcomplex.lift c (range_le_fullSubcomplex (P := {G | ∀ e ∈ negLoops L,
    IsNegatedBy _ G e}) c fun v => (vertex_mem_fullSubcomplex_iff _).1 (hmem v)), Ψ, hΨ, ?_⟩
  exact (Subcomplex.lift_ι c _).symm ▸ hc

end Signs

variable {X Y W Z : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  (hZ : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
    (dgPoints.algebra Z.deRham))
  {x ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh Z.deRham) (SSet.const (structureSheaf Z.deRham)))

include hZ hx

/-- **The coefficient in the second factor** of half-twisted crystals for a product of lines. -/
theorem exists_factorCoefficient_timesRoot
    (ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory) :
    ∃ κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L,
      IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L) Z))
        ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) Z))).app _ ε)
        ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (timesRoot φ ρ)))
        (κ ≫ (halfTwisted L).ι) := by
  refine exists_isMapsAlong_halfTwisted (prodCentre_mul_self (gerbeCentre_mul_self L)
    (mul_one (1 : Z.baseCenter))) (fun _ => rfl) (hasPushforward_of_hasCompactUnits
      (isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison
        (squareRootGerbe L) Z)).flip hZ) (fun _ => rfl) (fun P => ?_) hx
  have e : (prodLift (prodFst (squareRootGerbe L) Z) ((prodSnd (squareRootGerbe L) Z).comp ρ)).map
      ((prodCentre (gerbeCentre L) 1).1.app P) = (prodCentre (gerbeCentre L) 1).1.app _ :=
    ClassicalPrestack.FiberProductPoint.Hom.ext rfl (ρ.map_id _)
  exact (congrArg (exteriorRoots φ).map e).trans (exteriorRoots_map_negFst φ _)

/-- **The coefficient in the first factor** of half-twisted crystals for a product of lines. -/
theorem exists_factorCoefficient_rootTimes
    (ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory) :
    ∃ κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted M,
      IsMapsAlong (deRhamMap (prodSnd Z (squareRootGerbe M)))
        ((underlyingPullback (deRhamMap (prodFst Z (squareRootGerbe M)))).app _ ε)
        ((halfTwisted L₀).ι ≫ underlyingPullback (deRhamMap (rootTimes φ ρ)))
        (κ ≫ (halfTwisted M).ι) := by
  refine exists_isMapsAlong_halfTwisted (prodCentre_mul_self (mul_one (1 : Z.baseCenter))
    (gerbeCentre_mul_self M)) (fun _ => rfl) (hasPushforward_of_hasCompactUnits
      (isPullback_dgPointsMap_toPoint (LanglandsTheory.isIso_deRhamProdComparison
        Z (squareRootGerbe M))) hZ) (fun _ => rfl) (fun P => ?_) hx
  have e : (timesMap ρ (squareRootGerbe M)).map ((prodCentre 1 (gerbeCentre M)).1.app P) =
      (prodCentre 1 (gerbeCentre M)).1.app _ :=
    ClassicalPrestack.FiberProductPoint.Hom.ext (ρ.map_id _) rfl
  exact (congrArg (exteriorRoots φ).map e).trans (exteriorRoots_map_negSnd φ _)

end SatakeTheory.MainEquivalence

end
