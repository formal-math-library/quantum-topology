import Canon.Lemmas.CategoryTheory.Monoidal.Contraction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.ChartFunctions
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.EdgeHoms
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.TensorPull

/-!
# Values of maps at points

Let `i : S ⟶ Y` be a map of prestacks, and `M` and `N` sheaves on `S`. A map from `M` to the tensor
product of `N` with the pullback of a direct image on `Y` restricts to a map from `M` to `N` on the
fibre product. In this way the maps between the pullbacks of `M` and `N` to an affine over `S` have
values at the points of `S`, and all of them are values of one linear map.

## Main results

* `SatakeTheory.MainEquivalence.contractAlong_restrictFunctional`: contractions restrict.
* `SatakeTheory.MainEquivalence.exists_valueMap`: the values at a point.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet DerivedGeometry InfinityCat MonoidalCategory
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours linearColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {S T T' Y : Prestack k}

/-- Contractions of maps of sheaves are compatible with restriction. -/
theorem contractAlong_restrictFunctional {M N X : StableHomotopy (isStableCategory_qcoh S)}
    {p : T ⟶ S} {p' : T' ⟶ S} (t : T' ⟶ T) (w : t ≫ p = p') (κ : (hoPull p).obj X ⟶ unitObject T)
    (e : (toColours hm S).obj M ⟶ (toColours hm S).obj N ⊗ (toColours hm S).obj X) :
    contractAlong (toColoursPull hm p') (unitColour hm T') (restrictFunctional t w κ) e =
      restrictHom t w (contractAlong (toColoursPull hm p) (unitColour hm T) κ e) := by
  have h₁ (K : StableHomotopy (isStableCategory_qcoh S)) : (hoPullComp w).hom.app K =
      eqToHom (hoPull_obj_of_comp w K).symm :=
    (exists_hoPullComp_app w K).choose_spec
  have h₂ (K : StableHomotopy (isStableCategory_qcoh S)) : (hoPullComp w).inv.app K =
      eqToHom (hoPull_obj_of_comp w K) := by
    rw [← cancel_epi ((hoPullComp w).hom.app K), Iso.hom_inv_id_app, h₁]
    simp
  have hu : (toColours hm T').map (eqToIso (hoPull_obj_unitObject t)).hom ≫
      (unitColour hm T').hom = (toColoursPull hm t).hom.app (unitObject T) ≫
        (pullbackColourMap hm t).map (unitColour hm T).hom ≫
          Functor.OplaxMonoidal.η (pullbackColourMap hm t) := by
    rw [← map_unitColour hm t, ← Functor.map_comp_assoc]
    simp
  have : NatTrans.IsMonoidal (F₁ := pullbackColourMap hm p ⋙ pullbackColourMap hm t)
      (F₂ := pullbackColourMap hm p') ((colourPullbacks hm).comp w).hom :=
    (colourPullbacks hm).isMonoidal_comp w
  have h := contractAlong_comp _ _ (map_hoPullComp_comp hm w) hu κ e
  rw [h₁, h₂, h₂] at h
  exact h

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- Maps to a fibre product. -/
theorem exists_lift_points {P U : Prestack k} {a : U ⟶ P} {b : U ⟶ S} {p : P ⟶ Y} {i : S ⟶ Y}
    (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points i)) {f : T ⟶ P}
    {g : T ⟶ S} (w : f ≫ p = g ≫ i) : ∃ t : T ⟶ U, t ≫ a = f ∧ t ≫ b = g := by
  have w' : Hom.points f ≫ Hom.points p = Hom.points g ≫ Hom.points i := congrArg Hom.points w
  refine ⟨ObjectProperty.homMk (Over.homMk (hsq.lift _ _ w') ?_),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hsq.lift_fst _ _ w')),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hsq.lift_snd _ _ w'))⟩
  change hsq.lift _ _ w' ≫ U.proj = T.proj
  rw [← Hom.points_proj b, hsq.lift_snd_assoc, Hom.points_proj]

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- A map of prestacks lifts to the affines under points. -/
theorem exists_pointSlice_map (i : S ⟶ Y) (s : S.points _⦋0⦌) :
    ∃ j : pointSlice S s ⟶ pointSlice Y ((Hom.points i).app _ s),
      j ≫ pointSlice.toBase Y _ = pointSlice.toBase S s ≫ i := by
  have := pointSlice.quasicategory_base S
  have := pointSlice.quasicategory_base Y
  have hq := pointSlice.leftFibrations_points Y ((Hom.points i).app _ s)
  have h : (Hom.points (pointSlice.toBase S s ≫ i)).app _ (pointSlice.identityPoint S s) =
      (Hom.points i).app _ s :=
    congrArg ((Hom.points i).app _) (pointSlice.toBase_identityPoint S s)
  obtain ⟨t₀, ht₀, -⟩ := hq.exists_map_of_isStronglyInitial
    (Hom.points (pointSlice.toBase S s ≫ i)) (HomInitial.isStronglyInitial_identity s)
    (pointSlice.identityPoint Y _) ((pointSlice.toBase_identityPoint Y _).trans h.symm)
  refine ⟨ObjectProperty.homMk (Over.homMk t₀ ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ht₀)⟩
  change t₀ ≫ (pointSlice Y _).proj = (pointSlice S s).proj
  rw [← Hom.points_proj (pointSlice.toBase Y _), ← Category.assoc, ht₀, Hom.points_proj]

omit [Quasicategory (DGAlgebra k)] in
/-- Restrictions of functionals on pullbacks along a composite. -/
theorem restrictFunctional_eqToHom_comp {U V : Prestack k} {i : S ⟶ Y} {b : U ⟶ S} {σ : V ⟶ S}
    {t : V ⟶ U} (ht : t ≫ b = σ) {X : StableHomotopy (isStableCategory_qcoh Y)}
    (g : (hoPull (b ≫ i)).obj X ⟶ unitObject U) :
    restrictFunctional t ht (eqToHom (hoPull_obj_of_comp (t := b) (p := i) rfl X).symm ≫ g) =
      eqToHom (hoPull_obj_of_comp (t := σ) (p := i) rfl X).symm ≫
        restrictFunctional t (by rw [← ht, Category.assoc]) g := by
  rw [restrictFunctional, restrictFunctional, Functor.map_comp, eqToHom_map]
  simp only [eqToHom_trans_assoc, Category.assoc]

omit [Quasicategory (DGAlgebra k)] in
/-- Maps of direct images and functionals on pullbacks. -/
theorem map_restrict_comp {P P' U V : Prestack k} {p : P ⟶ Y} {p' : P' ⟶ Y} (D : DirectImage p)
    (D' : DirectImage p') {τ : P' ⟶ P} (wτ : τ ≫ p = p') {i : S ⟶ Y} {a : U ⟶ P} {b : U ⟶ S}
    (w : a ≫ p = b ≫ i) {j : V ⟶ P'} {σ : V ⟶ S} (hj : j ≫ p' = σ ≫ i) {t : V ⟶ U}
    (ht : t ≫ a = j ≫ τ) (ht' : t ≫ b = σ) :
    (hoPull σ).map ((hoPull i).map (D.restrict D' τ wτ)) ≫
        eqToHom (hoPull_obj_of_comp (t := σ) (p := i) rfl _).symm ≫
          restrictFunctional j hj D'.counit =
      restrictFunctional t ht' (eqToHom (hoPull_obj_of_comp (t := b) (p := i) rfl _).symm ≫
        restrictFunctional a w D.counit) := by
  have h : restrictFunctional j hj (restrictFunctional τ wτ D.counit) =
      restrictFunctional t (by rw [← ht', Category.assoc]) (restrictFunctional a w D.counit) := by
    rw [restrictFunctional_comp, restrictFunctional_comp]
    congr 1
    exact ht.symm
  rw [restrictFunctional_eqToHom_comp, ← h, ← D.map_restrict D', restrictFunctional_map_comp,
    hoPull_map_of_comp (t := σ) (p := i) rfl, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

/-- **Values of maps on an affine over `S` at a point**: one linear map gives all of them. -/
theorem exists_valueMap (hY : HasAffineDiagonal Y.proj) {i : S ⟶ Y}
    (D : ∀ z : Y.points _⦋0⦌, DirectImage (pointSlice.toBase Y z))
    (M N : StableHomotopy (isStableCategory_qcoh S)) (s : S.points _⦋0⦌) :
    ∃ Ψ : ((toColours hm S).obj M ⟶
          (tensorPull hm i N).obj (D ((Hom.points i).app _ s)).sheaf) →ₗ[k]
        ((hoPull (pointSlice.toBase S s)).obj M ⟶ (hoPull (pointSlice.toBase S s)).obj N),
      ∀ {y : Y.points _⦋0⦌} {U : Prestack k} {a : U ⟶ pointSlice Y y} {b : U ⟶ S},
        IsPullback (Hom.points a) (Hom.points b) (Hom.points (pointSlice.toBase Y y))
          (Hom.points i) → ∀ f : (hoPull b).obj M ⟶ (hoPull b).obj N,
        ∃ e : (toColours hm S).obj M ⟶ (tensorPull hm i N).obj (D y).sheaf,
          ∀ ε : Edge y ((Hom.points i).app _ s),
            ∃ (t : pointSlice S s ⟶ U) (w : t ≫ b = pointSlice.toBase S s),
              Ψ (e ≫ (tensorPull hm i N).map (edgeRestrict D ε)) = restrictHom t w f := by
  obtain ⟨j, hj⟩ := exists_pointSlice_map i s
  have := linear_pullbackColourMap hm (pointSlice.toBase S s)
  let D' := D ((Hom.points i).app _ s)
  let κ := eqToHom (hoPull_obj_of_comp (t := pointSlice.toBase S s) (p := i) rfl D'.sheaf).symm ≫
    restrictFunctional j hj D'.counit
  refine ⟨(contractLinear (toColoursPull hm _) (unitColour hm _) k κ).comp (Linear.rightComp k _
    ((toColours hm S).obj N ◁ (toColoursPull hm i).inv.app D'.sheaf)), fun {y U a b} hsq f => ?_⟩
  have w : a ≫ pointSlice.toBase Y y = b ≫ i :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hsq.w)
  have hp := pointSlice.leftFibrations_points Y y
  have ha := isAffineMorphism_forget_points (isEquivalence_toAnimated k) hY y
  have := pointSlice.quasicategory_base Y
  have hb : IsAffineMorphism (Hom.points b) :=
    ha.of_isPullback_over hp Y.property (by rw [Hom.points_proj]; exact S.property) hsq
  obtain ⟨Γ, adj, hadj⟩ := exists_affineProjection hm b
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp) hb
  have := hadj ((toColours hm S).obj N) (𝟙_ _)
  obtain ⟨e, rfl⟩ := (bijective_contractAlong (toColoursPull hm b) (unitColour hm U) adj
    ((D y).bijective_restrictFunctional w hp ha hsq)).2 f
  refine ⟨e ≫ (toColours hm S).obj N ◁ (toColoursPull hm i).hom.app (D y).sheaf, fun ε => ?_⟩
  obtain ⟨τ, wτ, hτ⟩ := exists_isEdgeMap ε
  obtain ⟨t, ht, ht'⟩ := exists_lift_points hsq (f := j ≫ τ) (g := pointSlice.toBase S s)
    (by rw [Category.assoc, wτ, hj])
  refine ⟨t, ht', ?_⟩
  rw [← contractAlong_restrictFunctional, ← map_restrict_comp (D y) D' wτ w hj ht ht',
    edgeRestrict_eq D wτ hτ]
  refine (congrArg (contractAlong _ _ κ) ?_).trans (contractAlong_comp_whiskerLeft _ _ κ e _)
  have h : (toColoursPull hm i).hom.app (D y).sheaf ≫ (pullbackColourMap hm i).map
      ((toColours hm Y).map ((D y).restrict D' τ wτ)) ≫ (toColoursPull hm i).inv.app D'.sheaf =
        (toColours hm S).map ((hoPull i).map ((D y).restrict D' τ wτ)) :=
    NatIso.naturality_2 (toColoursPull hm i) _
  rw [← h, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  change ((e ≫ (toColours hm S).obj N ◁ _) ≫ (toColours hm S).obj N ◁ _) ≫
    (toColours hm S).obj N ◁ _ = _
  rw [Category.assoc, Category.assoc]

end SatakeTheory.MainEquivalence
