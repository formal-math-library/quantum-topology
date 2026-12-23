import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionEssential
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelOfDictionary
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictSections
import Canon.Lemmas.MainEquivalence.HorizontalSections.SectionsPrestack
import Canon.Lemmas.MainEquivalence.HorizontalSections.TimesSquares

/-!
# Sections near all finite subsets are horizontal sections

A section of an affine left fibration over `S × X_dR`, parametrised by a prestack `T` over `S`, is
the same, up to homotopy, as compatible sections near all finite subsets of the curve.

## Main definitions and results

* `MainEquivalence.ranRestriction`: the restriction of a horizontal section to finite subsets.
* `MainEquivalence.bijective_mapπ₀_liftsAlong_ranRestriction`: it does not change lifts.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open DerivedGeometry LanglandsStatement LanglandsSpectral InfinityCat

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The incidence lies over the base. -/
theorem incidenceTimes_fst (S : Prestack k) :
    Prestack.Hom.points (incidenceTimes X S) ≫
        Prestack.Hom.points (Prestack.prod.fst S (schemeDeRham X)) =
      Prestack.Hom.points (incidenceBase X S) ≫
        Prestack.Hom.points (Prestack.prod.fst S (Prestack.ranSpace X)) :=
  congrArg Prestack.Hom.points ((timesDeRham_map_fst S (incidenceMark X)).trans
    (timesDeRham_map_fst S ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)).symm)

variable {S E : Prestack k} (q : E ⟶ Prestack.prod S (schemeDeRham X))
  (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- The restriction of horizontal sections to finite subsets, on points. -/
abbrev ranRestrictionPoints :
    (Prestack.prod (horizontalSections X q hq) (Prestack.ranSpace X)).points ⟶
      (ranSections X q hq).points :=
  relativeSections.restrictAll (g := 𝟙 _) (p := Prestack.Hom.points q) (incidenceTimes_fst X S)
    (Category.comp_id _)
    (isPullback_prodMap (horizontalBase X q hq) (Prestack.ranSpace X))

/-- Restriction keeps the point of the base. -/
theorem ranRestrictionPoints_base :
    ranRestrictionPoints X q hq ≫ Prestack.Hom.points (ranSectionsBase X q hq) =
      Prestack.Hom.points (Prestack.prod.map (horizontalBase X q hq) (𝟙 (Prestack.ranSpace X))) :=
  Over.w (relativeSections.restrict (g := 𝟙 _) (p := Prestack.Hom.points q)
    (incidenceTimes_fst X S) (Category.comp_id _)
    (isPullback_prodMap (horizontalBase X q hq) (Prestack.ranSpace X)).w.symm _)

/-- **The restriction of horizontal sections** to finite subsets. -/
def ranRestriction :
    Prestack.prod (horizontalSections X q hq) (Prestack.ranSpace X) ⟶ ranSections X q hq :=
  ObjectProperty.homMk (Over.homMk (ranRestrictionPoints X q hq) (by
    refine (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (ranSectionsBase X q hq)).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ranRestrictionPoints_base X q hq)).trans ?_)
    exact Prestack.Hom.points_proj (Prestack.prod.map (horizontalBase X q hq) (𝟙 _))))

/-- Restriction keeps the point of the base. -/
theorem ranRestriction_base : ranRestriction X q hq ≫ ranSectionsBase X q hq =
    Prestack.prod.map (horizontalBase X q hq) (𝟙 (Prestack.ranSpace X)) :=
  prestackHom_ext (ranRestrictionPoints_base X q hq)

end

/-- Restriction of lifts is bijective when it is along an isomorphic map into a base change. -/
theorem bijective_mapπ₀_precomp_of_isPullback {A A' B B' C D P P' : SSet.{u}} {q : P ⟶ C}
    {q' : P' ⟶ D} {g : P' ⟶ P} {r : D ⟶ C} (sq : IsPullback g q' q r) {m : A' ⟶ A}
    {M : B' ⟶ B} (a : A ≅ B) (b : A' ≅ B') (w : b.hom ≫ M = m ≫ a.hom) {z : B ⟶ C} {z' : B' ⟶ C}
    (hM : M ≫ z = z') {y : A ⟶ D} {y' : A' ⟶ D} (hm : m ≫ y = y') (ha : a.hom ≫ z = y ≫ r)
    (h : Function.Bijective (SSet.mapπ₀ (mapOver.precomp m hm q'))) :
    Function.Bijective (SSet.mapπ₀ (mapOver.precomp M hM q)) := by
  have hb : b.hom ≫ z' = y' ≫ r := by
    rw [← hM, ← Category.assoc, w, Category.assoc, ha, ← Category.assoc, hm]
  have hi : ∀ {U V : SSet.{u}} (e : U ≅ V) {c : V ⟶ C} {d : U ⟶ C} (hd : e.hom ≫ c = d),
      Function.Bijective (SSet.mapπ₀ (mapOver.precomp e.hom hd q)) := fun e c d hd ↦ by
    have : IsIso (mapOver.precomp e.hom hd q) :=
      ⟨mapOver.precomp e.inv ((Iso.inv_comp_eq _).2 hd.symm) q,
        (SSet.ArrowRetraction.precomp_comp q _ _ _ _).trans
          (SSet.ArrowRetraction.precomp_id q _ _ (Iso.inv_hom_id _)),
        (SSet.ArrowRetraction.precomp_comp q _ _ _ _).trans
          (SSet.ArrowRetraction.precomp_id q _ _ (Iso.hom_inv_id _))⟩
    exact bijective_mapπ₀_of_isIso _
  refine bijective_mapπ₀_of_square
    (l := mapOver.precomp a.hom ha q ≫ (mapOverIsoOfIsPullback sq y).inv)
    (r := mapOver.precomp b.hom hb q ≫ (mapOverIsoOfIsPullback sq y').inv) ?_
    (bijective_mapπ₀_comp (hi a ha) (bijective_mapπ₀_of_isIso _))
    (bijective_mapπ₀_comp (hi b hb) (bijective_mapπ₀_of_isIso _)) h
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc,
    mapOverIsoOfIsPullback_precomp, Iso.inv_hom_id_assoc, SSet.ArrowRetraction.precomp_comp,
    SSet.ArrowRetraction.precomp_comp]
  congr 1

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- Maps of the two factors of a product commute. -/
theorem timesDeRham_map_comp_prodMap {T S : Prestack k} (τ : T ⟶ S)
    {F G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G) :
    (timesDeRham T).map α ≫ Prestack.prod.map τ (𝟙 _) =
      Prestack.prod.map τ (𝟙 _) ≫ (timesDeRham S).map α := by
  refine toProd_ext ?_ ?_
  · refine Eq.trans ?_ ((comp_timesDeRham_fst _ α).trans (lift_component_fst _ _)).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_component_fst _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) (timesDeRham_map_fst T α))
  · refine Eq.trans ?_ ((comp_timesDeRham_snd _ α).trans (congrArg (· ≫ _)
      ((lift_component_snd _ _).trans (Category.comp_id _)))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((lift_component_snd _ _).trans (Category.comp_id _))).trans ?_)
    exact lift_component_snd _ _

/-- The incidence over the Ran space is stable under base change. -/
theorem isPullback_incidenceBase_map {T S : Prestack k} (τ : T ⟶ S) :
    IsPullback (Prestack.Hom.points (incidenceBase X T))
      (Prestack.Hom.points (Prestack.prod.map τ (𝟙 _)))
      (Prestack.Hom.points (Prestack.prod.map τ (𝟙 (Prestack.ranSpace X))))
      (Prestack.Hom.points (incidenceBase X S)) := by
  have h : ∀ R : Prestack k, Prestack.Hom.points (incidenceBase X R) ≫
      Prestack.Hom.points (Prestack.prod.fst R (Prestack.ranSpace X)) =
        Prestack.Hom.points (Prestack.prod.fst R _) := fun R =>
    congrArg Prestack.Hom.points (timesDeRham_map_fst R _)
  refine IsPullback.of_right ?_ (congrArg Prestack.Hom.points (timesDeRham_map_comp_prodMap τ _))
    (isPullback_prodMap τ (Prestack.ranSpace X))
  rw [h, h]
  exact isPullback_prodMap τ _

variable {S E : Prestack k} (q : E ⟶ Prestack.prod S (schemeDeRham X))
  (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- **Restriction of horizontal sections does not change lifts**, when pullback along the incidence
to the curve is bijective on sections of the family. -/
theorem bijective_mapπ₀_liftsAlong_points {T : Prestack k} (τ : T ⟶ S)
    (hτ : SSet.leftFibrations (Prestack.Hom.points τ))
    (hK : Function.Bijective (SSet.mapπ₀ (mapOver.precomp (Prestack.Hom.points (incidenceTimes X T))
      (Category.comp_id _) (pullback.snd (Prestack.Hom.points q)
        (Prestack.Hom.points (Prestack.prod.map τ (𝟙 (schemeDeRham X)))))))) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong
      (isPullback_prodMap (horizontalBase X q hq) (Prestack.ranSpace X))
      (Prestack.Hom.points (ranRestriction X q hq)) (ranRestrictionPoints_base X q hq)
      (isPullback_prodMap τ (Prestack.ranSpace X)).w.symm)) := by
  have hτ' : SSet.leftFibrations
      (Prestack.Hom.points (Prestack.prod.map τ (𝟙 (Prestack.ranSpace X)))) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_prodMap τ (Prestack.ranSpace X)) hτ
  have hl := relativeSections.liftsAlong_lifts (g := 𝟙 _) (p := Prestack.Hom.points q)
    (incidenceTimes_fst X S) (Category.comp_id _)
    (isPullback_prodMap (horizontalBase X q hq) (Prestack.ranSpace X))
    (isPullback_prodMap τ (Prestack.ranSpace X)).w.symm
  refine bijective_mapπ₀_of_square hl ?_ ?_ ?_
  · exact (relativeSections.isHomotopyEquivalence_lifts _ _
      (T := Over.mk (Prestack.Hom.points τ)) hτ hq).bijective_mapπ₀
  · exact (relativeSections.isHomotopyEquivalence_lifts _ _ (T := Over.mk
      (Prestack.Hom.points (Prestack.prod.map τ (𝟙 (Prestack.ranSpace X))))) hτ' hq).bijective_mapπ₀
  · refine bijective_mapπ₀_precomp_of_isPullback
      (m := Prestack.Hom.points (incidenceTimes X T))
      (IsPullback.of_hasPullback (Prestack.Hom.points q)
        (Prestack.Hom.points (Prestack.prod.map τ (𝟙 (schemeDeRham X)))))
      (isPullback_prodMap τ (schemeDeRham X)).isoPullback
      (isPullback_incidenceBase_map X τ).isoPullback ?_ _ (Category.comp_id _) ?_ hK
    · refine pullback.hom_ext ?_ ?_
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (isPullback_incidenceBase_map X τ).isoPullback_hom_fst)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (isPullback_prodMap τ (schemeDeRham X)).isoPullback_hom_fst)).symm
        exact (incidenceTimes_fst X T).symm
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (isPullback_incidenceBase_map X τ).isoPullback_hom_snd)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (isPullback_prodMap τ (schemeDeRham X)).isoPullback_hom_snd)).symm
        exact congrArg Prestack.Hom.points (timesDeRham_map_comp_prodMap τ (incidenceMark X)).symm
    · refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (isPullback_prodMap τ (schemeDeRham X)).isoPullback_hom_snd).trans ?_
      exact (Category.id_comp _).symm

end

section

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {S E : Prestack k}
  (q : E ⟶ Prestack.prod S (schemeDeRham X)) (hq : SSet.leftFibrations (Prestack.Hom.points q))

/-- Horizontal sections times the Ran space are the base change of the horizontal sections. -/
theorem isPullback_horizontalSections :
    IsPullback (Prestack.dgPointsMap (Prestack.prod.fst (horizontalSections X q hq)
        (Prestack.ranSpace X)))
      (Prestack.dgPointsMap (Prestack.prod.map (horizontalBase X q hq) (𝟙 (Prestack.ranSpace X))))
      (Prestack.dgPointsMap (horizontalBase X q hq))
      (Prestack.dgPointsMap (Prestack.prod.fst S (Prestack.ranSpace X))) :=
  Prestack.isPullback_dgPointsMap_of_points (isPullback_prodMap (horizontalBase X q hq) _)
    (Prestack.prod.map_fst _ _).symm

/-- Restriction of horizontal sections lies over the base and the subsets. -/
theorem dgPointsMap_ranRestriction :
    Prestack.dgPointsMap (ranRestriction X q hq) ≫ Prestack.dgPointsMap (ranSectionsBase X q hq) =
      Prestack.dgPointsMap
        (Prestack.prod.map (horizontalBase X q hq) (𝟙 (Prestack.ranSpace X))) := by
  rw [← Prestack.dgPointsMap_comp, ranRestriction_base]

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom] {S E : Prestack k} (q : E ⟶ Prestack.prod S (schemeDeRham X))
  (hq : SSet.leftFibrations (Prestack.Hom.points q)) (ha : IsAffineMorphism (Prestack.Hom.points q))

include ha in
/-- **Sections near all finite subsets are horizontal sections**: restriction does not change the
lifts of a left fibration over the base. -/
theorem bijective_mapπ₀_liftsAlong_ranRestriction {A : SSet.{u + 1}}
    (z : A ⟶ (Prestack.dgPoints S : SSet.{u + 1})) (hz : SSet.leftFibrations z) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong (isPullback_horizontalSections X q hq)
      (Prestack.dgPointsMap (ranRestriction X q hq)) (dgPointsMap_ranRestriction X q hq)
      (z' := pullback.snd z (Prestack.dgPointsMap (Prestack.prod.fst S (Prestack.ranSpace X))))
      (g := pullback.fst z _) pullback.condition.symm)) := by
  refine bijective_mapπ₀_liftsAlong_dgPointsMap (q := horizontalBase X q hq)
    (c := ranRestriction X q hq) (r := ranSectionsBase X q hq)
    (leftFibrations_sectionsBase _ _ q hq)
    (leftFibrations_sectionsBase _ _ q hq) (isPullback_prodMap (horizontalBase X q hq) _)
    (congrArg Prestack.Hom.points (ranRestriction_base X q hq))
    (fun {T} τ hτ => ⟨_, _, _, isPullback_prodMap τ _, ?_⟩)
    (isPullback_horizontalSections X q hq) (dgPointsMap_ranRestriction X q hq) z hz
  refine bijective_mapπ₀_liftsAlong_points X q hq τ hτ ?_
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_incidenceTimes X T
  exact bijective_mapπ₀_precomp_of_isAffineMorphism (fun _ hB => exists_affine_of_connective hB)
    (fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g) (incidenceTimes X T) _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ hq)
    (ha.of_isPullback_over hq (Prestack.prod S (schemeDeRham X)).property
      (by
        rw [Prestack.Hom.points_proj (Prestack.prod.map τ (𝟙 (schemeDeRham X)))]
        exact (Prestack.prod T (schemeDeRham X)).property)
      (IsPullback.of_hasPullback _ _))

end

end MainEquivalence

end
