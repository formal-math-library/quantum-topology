import Canon.Lemmas.MainEquivalence.Transformations.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction

/-!
# Points of a prestack and transformations

A point of a prestack in groupoids is a morphism from the affine scheme of its algebra. A map of
points gives a transformation of these morphisms, along the map of schemes, and composites go to
composites. An element of the centre gives its action.

## Main definitions

* `SatakeTheory.CoarseFunctor.Frame.pointArrow`: the map of a point to its pushforwards.
* `SatakeTheory.CoarseFunctor.Frame.pointTransformation`: the transformation of a map of points.

## Main results

* `SatakeTheory.CoarseFunctor.Frame.pointTransformation_comp`: composites.
* `SatakeTheory.CoarseFunctor.Frame.pointTransformation_centre`: elements of the centre.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- The morphism of a point. -/
abbrev pointMorphism (b : X.obj) :
    (schemePointsPrestack (pointSpec b)).toBasedCategory ⥤ᵇ X.toBasedCategory :=
  pointFunctor X (𝟙 (pointSpec b))

/-- The map of a point to a pushforward. -/
def pointArrow (b : X.obj) (z : (schemePointsPrestack (pointSpec b)).obj) :
    b ⟶ (pointMorphism b).obj z :=
  ((sliceSection X (𝟙 (pointSpec b))).obj z).2.down

/-- The maps to pushforwards are natural. -/
theorem pointArrow_naturality (b : X.obj) {z w : (schemePointsPrestack (pointSpec b)).obj}
    (f : z ⟶ w) : pointArrow b z ≫ (pointMorphism b).map f = pointArrow b w :=
  congrArg ULift.down ((sliceSection X (𝟙 (pointSpec b))).map f).2

/-- Maps out of a pushforward are determined by those of the point. -/
theorem hom_ext_pointArrow {b : X.obj} {z : (schemePointsPrestack (pointSpec b)).obj} {v : X.obj}
    {g g' : (pointMorphism b).obj z ⟶ v} (hp : X.p.map g = X.p.map g')
    (h : pointArrow b z ≫ g = pointArrow b z ≫ g') : g = g' := by
  obtain ⟨t, -, ht⟩ := existsUnique_factor X (pointArrow b z) (pointArrow b z ≫ g) (X.p.map g)
    (X.p.map_comp _ _).symm
  exact (ht g ⟨rfl, rfl⟩).trans (ht g' ⟨hp.symm, h.symm⟩).symm

/-- A morphism of affine schemes lies under a map of points. -/
structure IsUnder {b c : X.obj} (m : b ⟶ c)
    (F : (schemePointsPrestack (pointSpec c)).toBasedCategory ⥤ᵇ
      (schemePointsPrestack (pointSpec b)).toBasedCategory) : Prop where
  obj_eq (z) : X.p.obj ((pointMorphism b).obj (F.obj z)) = X.p.obj ((pointMorphism c).obj z)
  map_eq (z) : X.p.map (pointArrow b (F.obj z)) ≫ eqToHom (obj_eq z) = X.p.map (m ≫ pointArrow c z)

variable {b c : X.obj} {m : b ⟶ c}
  {F : (schemePointsPrestack (pointSpec c)).toBasedCategory ⥤ᵇ
    (schemePointsPrestack (pointSpec b)).toBasedCategory}

/-- The components of the transformation of a map of points. -/
def component (hF : IsUnder m F) (z : (schemePointsPrestack (pointSpec c)).obj) :
    (pointMorphism b).obj (F.obj z) ⟶ (pointMorphism c).obj z :=
  (existsUnique_factor X _ _ _ (hF.map_eq z)).choose

theorem map_component (hF : IsUnder m F) (z : (schemePointsPrestack (pointSpec c)).obj) :
    X.p.map (component hF z) = eqToHom (hF.obj_eq z) :=
  (existsUnique_factor X _ _ _ (hF.map_eq z)).choose_spec.1.1

theorem pointArrow_component (hF : IsUnder m F) (z : (schemePointsPrestack (pointSpec c)).obj) :
    pointArrow b (F.obj z) ≫ component hF z = m ≫ pointArrow c z :=
  (existsUnique_factor X _ _ _ (hF.map_eq z)).choose_spec.1.2

theorem eqToHom_conj {C : Type*} [Category* C] {A A' B B' D E : C} (f : A' ⟶ B') (h₁ : A = A')
    (h₂ : B' = B) (h₃ : B = D) (h₄ : A = E) (h₅ : E = A') (h₆ : B' = D) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ = eqToHom h₄ ≫ eqToHom h₅ ≫ f ≫ eqToHom h₆ := by
  subst h₁ h₂ h₃ h₅
  simp

theorem component_naturality (hF : IsUnder m F)
    {z w : (schemePointsPrestack (pointSpec c)).obj} (f : z ⟶ w) :
    (pointMorphism b).map (F.map f) ≫ component hF w =
      component hF z ≫ (pointMorphism c).map f := by
  refine hom_ext_pointArrow ?_ ?_
  · have h₁ := Functor.congr_hom (F.comp (pointMorphism b)).w f
    have h₂ := Functor.congr_hom (pointMorphism c).w f
    rw [X.p.map_comp, X.p.map_comp, map_component, map_component]
    exact (congrArg (· ≫ _) h₁).trans ((eqToHom_conj _ _ _ _ _ _ _).trans
      (congrArg (_ ≫ ·) h₂).symm)
  · rw [← Category.assoc, pointArrow_naturality, pointArrow_component, ← Category.assoc,
      pointArrow_component, Category.assoc, pointArrow_naturality]

/-- **The transformation of a map of points.** -/
def pointTransformation (hF : IsUnder m F) : F.comp (pointMorphism b) ⟶ pointMorphism c where
  toNatTrans :=
    { app := component hF
      naturality := fun _ _ f => component_naturality hF f }
  isHomLift' z := IsHomLift.of_fac _ _ _ ((F.comp (pointMorphism b)).w_obj z)
    ((pointMorphism c).w_obj z) ((Category.id_comp _).trans (((eqToHom_trans _ _).symm.trans
      (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm)).trans
        (congrArg (_ ≫ · ≫ _) (map_component hF z).symm)))

/-- Composites lie under composites. -/
theorem IsUnder.comp {d : X.obj} {l : c ⟶ d}
    {G : (schemePointsPrestack (pointSpec d)).toBasedCategory ⥤ᵇ
      (schemePointsPrestack (pointSpec c)).toBasedCategory} (hF : IsUnder m F) (hG : IsUnder l G) :
    IsUnder (m ≫ l) (G.comp F) where
  obj_eq z := (hF.obj_eq (G.obj z)).trans (hG.obj_eq z)
  map_eq z := by
    have h₁ := hF.map_eq (G.obj z)
    have h₂ := hG.map_eq z
    calc X.p.map (pointArrow b (F.obj (G.obj z))) ≫ eqToHom _
        = (X.p.map (pointArrow b (F.obj (G.obj z))) ≫ eqToHom (hF.obj_eq (G.obj z))) ≫
            eqToHom (hG.obj_eq z) := by rw [Category.assoc, eqToHom_trans]
      _ = X.p.map m ≫ X.p.map (pointArrow c (G.obj z)) ≫ eqToHom (hG.obj_eq z) := by
          rw [h₁, X.p.map_comp, Category.assoc]
      _ = X.p.map ((m ≫ l) ≫ pointArrow d z) := by
          rw [h₂, X.p.map_comp, X.p.map_comp, X.p.map_comp, Category.assoc]

/-- **Transformations of composites.** -/
theorem pointTransformation_comp {d : X.obj} {l : c ⟶ d}
    {G : (schemePointsPrestack (pointSpec d)).toBasedCategory ⥤ᵇ
      (schemePointsPrestack (pointSpec c)).toBasedCategory} (hF : IsUnder m F) (hG : IsUnder l G) :
    BasedCategory.whiskerLeft G (pointTransformation hF) ≫ pointTransformation hG =
      pointTransformation (hF.comp hG) := by
  refine BasedNatTrans.ext _ _ (NatTrans.ext (funext fun z => hom_ext_pointArrow ?_ ?_))
  · change X.p.map (component hF (G.obj z) ≫ component hG z) = X.p.map (component (hF.comp hG) z)
    rw [X.p.map_comp, map_component, map_component, map_component]
    exact eqToHom_trans _ _
  · change pointArrow b _ ≫ component hF (G.obj z) ≫ component hG z =
      pointArrow b _ ≫ component (hF.comp hG) z
    refine Eq.trans ?_ (pointArrow_component (hF.comp hG) z).symm
    rw [← Category.assoc, pointArrow_component, Category.assoc, pointArrow_component,
      Category.assoc]

/-- Elements of the centre lie over the identity. -/
theorem isUnder_centre (γ : X.baseCenter) (b : X.obj) :
    IsUnder (γ.1.app b) (BasedFunctor.id _) where
  obj_eq _ := rfl
  map_eq z := by
    rw [X.p.map_comp, γ.2 b, Category.id_comp]
    exact Category.comp_id _

/-- **The transformation of an element of the centre** is its action. -/
theorem pointTransformation_centre (γ : X.baseCenter) (b : X.obj) :
    pointTransformation (isUnder_centre γ b) = centreEndomorphism (pointMorphism b) γ := by
  refine BasedNatTrans.ext _ _ (NatTrans.ext (funext fun z => hom_ext_pointArrow ?_ ?_))
  · change X.p.map (component (isUnder_centre γ b) z) = X.p.map (γ.1.app _)
    rw [map_component, γ.2]
    rfl
  · change pointArrow b _ ≫ component (isUnder_centre γ b) z = pointArrow b _ ≫ γ.1.app _
    exact (pointArrow_component (isUnder_centre γ b) z).trans (γ.1.naturality _).symm

/-- The morphism of affine schemes of a map of points. -/
abbrev schemeMorphism (m : b ⟶ c) :
    (schemePointsPrestack (pointSpec c)).toBasedCategory ⥤ᵇ
      (schemePointsPrestack (pointSpec b)).toBasedCategory :=
  ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
    ((algSpec (CommRingCat.of k)).map (X.p.map m).op))

/-- The morphism of affine schemes of a map of points lies under it. -/
theorem isUnder_schemeMorphism (m : b ⟶ c) : IsUnder m (schemeMorphism m) := by
  have h := map_comp_sliceSection_comp m (𝟙 (pointSpec b)) (𝟙 (pointSpec c))
    ((algSpec (CommRingCat.of k)).map (X.p.map m).op)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨_, _, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec b))
  refine ⟨fun z => congrArg Sigma.fst (Functor.congr_obj h z), fun z => ?_⟩
  let g := (sliceToScheme X (𝟙 (pointSpec b))).preimage (eqToHom (Functor.congr_obj h z))
  have hg : X.p.map g.1 = eqToHom (congrArg Sigma.fst (Functor.congr_obj h z)) :=
    (congrArg Subtype.val ((sliceToScheme X (𝟙 (pointSpec b))).map_preimage _)).trans
      (val_eqToHom _)
  refine (congrArg (_ ≫ ·) hg.symm).trans ((X.p.map_comp _ _).symm.trans (congrArg X.p.map ?_))
  exact congrArg ULift.down g.2

end SatakeTheory.CoarseFunctor.Frame

end
