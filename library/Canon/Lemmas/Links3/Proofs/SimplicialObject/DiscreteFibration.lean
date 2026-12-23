import Canon.Bridge.Proofs.Export.Higher.ReedyFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration
import Canon.Published3.SimplicialObject.ReedyFibration

/-!
# Reedy fibrations

The proofs about simplicial spaces use maps relative to which restriction along every monomorphism
of simplicial sets is a Kan fibration.  It suffices to test the inclusions of the boundaries of
simplices, for which the relative restriction is the relative matching map.  So these maps are the
Reedy fibrations.

## Main results

* `Published3.Links.DiscreteFibration.isDiscreteFibration_iff_boundary`
* `Published3.Links.DiscreteFibration.isDiscreteFibration_iff`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon Canon.SimplicialSpace

namespace Published3.Links.DiscreteFibration

attribute [local simp] pullback.lift_fst pullback.lift_snd

/-- Lifting against a map into a fibre product, with separate components. -/
theorem hasLiftingProperty_lift_iff {C : Type*} [Category* C] {A B E P Q S : C} (i : A ⟶ B)
    {p : E ⟶ P} {q : E ⟶ Q} {g : P ⟶ S} {h : Q ⟶ S} [HasPullback g h] (w : p ≫ g = q ≫ h) :
    HasLiftingProperty i (pullback.lift p q w) ↔
      ∀ (a : A ⟶ E) (b : B ⟶ P) (c : B ⟶ Q), a ≫ p = i ≫ b → a ≫ q = i ≫ c → b ≫ g = c ≫ h →
        ∃ l : B ⟶ E, i ≫ l = a ∧ l ≫ p = b ∧ l ≫ q = c := by
  constructor
  · intro H a b c hb hc hbc
    have sq : CommSq a i (pullback.lift p q w) (pullback.lift b c hbc) :=
      ⟨pullback.hom_ext (by simpa using hb) (by simpa using hc)⟩
    have h₁ := sq.fac_right =≫ pullback.fst g h
    have h₂ := sq.fac_right =≫ pullback.snd g h
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    exact ⟨sq.lift, sq.fac_left, h₁, h₂⟩
  · refine fun H => ⟨fun {a b} sq => ?_⟩
    obtain ⟨l, h₁, h₂, h₃⟩ := H a (b ≫ pullback.fst g h) (b ≫ pullback.snd g h)
      (by simpa using sq.w =≫ pullback.fst g h) (by simpa using sq.w =≫ pullback.snd g h)
      (by simp [pullback.condition])
    exact CommSq.HasLift.mk' ⟨l, h₁, pullback.hom_ext (by simpa using h₂) (by simpa using h₃)⟩

section Cotensor

variable {J : Type} [SmallCategory J] {W W' X Y : J ⥤ SSet.{u}} {A B : SSet.{u}}

/-- Composition of a family of maps corresponds to composition of cotensors. -/
theorem cotensorEquiv_postcomp (F : X ⟶ Y) (ψ : A ⟶ mapSpace W X) :
    mapSpace.cotensorEquiv A (ψ ≫ mapSpace.postcomp W F) =
      mapSpace.cotensorEquiv A ψ ≫ Functor.whiskerRight F (ihom A) := by
  ext j : 2
  exact MonoidalClosed.curry_natural_right _ _

/-- Postcomposition and precomposition commute. -/
theorem postcomp_precomp (f : W ⟶ W') (F : X ⟶ Y) :
    mapSpace.postcomp W' F ≫ mapSpace.precomp f Y =
      mapSpace.precomp f X ≫ mapSpace.postcomp W F :=
  rfl

/-- Restriction of cotensors is natural. -/
theorem pre_whiskerRight (i : A ⟶ B) (F : X ⟶ Y) :
    Functor.whiskerLeft X (MonoidalClosed.pre i) ≫ Functor.whiskerRight F (ihom A) =
      Functor.whiskerRight F (ihom B) ≫ Functor.whiskerLeft Y (MonoidalClosed.pre i) := by
  ext j : 2
  exact ((MonoidalClosed.pre i).naturality (F.app j)).symm

/-- Lifting against the relative restriction along a map of diagrams is lifting of that map. -/
theorem hasLiftingProperty_iff (i : A ⟶ B) (f : W ⟶ W') (F : X ⟶ Y) :
    HasLiftingProperty i (pullback.lift _ _ (postcomp_precomp f F)) ↔
      HasLiftingProperty f (pullback.lift _ _ (pre_whiskerRight i F)) := by
  rw [hasLiftingProperty_lift_iff, hasLiftingProperty_lift_iff]
  let e := fun (K : SSet.{u}) (V Z : J ⥤ SSet.{u}) => mapSpace.cotensorEquiv (X := V) (Z := Z) K
  constructor
  · intro H a b c hb hc hbc
    obtain ⟨l, h₁, h₂, h₃⟩ := H ((e A W' X).symm b) ((e B W' Y).symm c) ((e B W X).symm a)
      ((e A W' Y).injective (by
        rw [cotensorEquiv_postcomp, mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hbc]))
      ((e A W X).injective (by
        rw [mapSpace.cotensorEquiv_precomp, mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hb]))
      ((e B W Y).injective (by
        rw [mapSpace.cotensorEquiv_precomp, cotensorEquiv_postcomp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hc]))
    refine ⟨e B W' X l, ?_, ?_, ?_⟩
    · rw [← mapSpace.cotensorEquiv_precomp, h₃, Equiv.apply_symm_apply]
    · rw [← mapSpace.cotensorEquiv_comp, h₁, Equiv.apply_symm_apply]
    · rw [← cotensorEquiv_postcomp, h₂, Equiv.apply_symm_apply]
  · intro H a b c hb hc hbc
    obtain ⟨l, h₁, h₂, h₃⟩ := H (e B W X c) (e A W' X a) (e B W' Y b)
      (by rw [← mapSpace.cotensorEquiv_comp, ← hc, mapSpace.cotensorEquiv_precomp])
      (by rw [← cotensorEquiv_postcomp, ← hbc, mapSpace.cotensorEquiv_precomp])
      (by rw [← cotensorEquiv_postcomp, hb, mapSpace.cotensorEquiv_comp])
    refine ⟨(e B W' X).symm l, (e A W' X).injective ?_, (e B W' Y).injective ?_,
      (e B W X).injective ?_⟩
    · rw [mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply, h₂]
    · rw [cotensorEquiv_postcomp, Equiv.apply_symm_apply, h₃]
    · rw [mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply, h₁]

end Cotensor

variable {X Y : SimplicialObject SSet.{u}} (F : X ⟶ Y)

/-- It suffices that restriction to the boundaries of simplices is a Kan fibration. -/
theorem isDiscreteFibration_iff_boundary :
    IsDiscreteFibration F ↔ ∀ n, Fibration (relativeRestriction F (SSet.boundary.{u} n).ι) := by
  refine ⟨fun h n => h _ inferInstance, fun h K L c hc => ?_⟩
  rw [fibration_iff]
  intro A B i hi
  refine (hasLiftingProperty_iff i (discreteSpaceMap c) F).2
    ((discreteSpaceAdjunction.hasLiftingProperty_iff c _).2 ?_)
  refine (?_ : (MorphismProperty.monomorphisms SSet.{u}).rlp _) c hc
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (discreteSpaceAdjunction.hasLiftingProperty_iff _ _).1
    ((hasLiftingProperty_iff i _ F).1 ((fibration_iff _).1 (h n) i hi))

section Matching

variable (X) (n : ℕ)

/-- The space of maps out of the boundary of a discrete simplex is the matching object. -/
noncomputable def matchingIso :
    mapSpace (discreteSpace (∂Δ[n] : SSet.{u})) X ≅ X.matchingObject n :=
  (Export.ReedyFibrant.isLimit (X := X) (Export.ReedyFibrant.boundaryEquiv.{u} n)
    fun _ _ _ _ => rfl).conePointUniqueUpToIso (Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) X)

variable {n}

/-- The components of the identification are the evaluations. -/
theorem matchingIso_hom_π {j : SimplexCategoryᵒᵖ} (σ : (∂Δ[n] : SSet.{0}).obj j) :
    (matchingIso X n).hom ≫ Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) X σ =
      Export.ReedyFibrant.evalAt X (Export.ReedyFibrant.boundaryEquiv.{u} n j σ) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ (Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) X)
    (Functor.elementsMk _ _ σ)

variable (n)

/-- Restriction to the boundary is the matching map. -/
theorem precomp_matchingIso :
    mapSpace.precomp (discreteSpaceMap (SSet.boundary.{u} n).ι) X ≫ (matchingIso X n).hom =
      (evalStd ⦋n⦌ X).hom ≫ X.matchingMap n := by
  refine Functor.weightedLimObjObj.hom_ext fun {j} σ => ?_
  rw [Category.assoc, Category.assoc, matchingIso_hom_π, matchingMap_π, ← evalStd_naturality]
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun α => ?_
  exact (congrArg (fun t => (α.app j).app l (t, mapSpace.idSimplex l))
    (SSet.stdSimplex.objEquiv.injective
      (Category.id_comp (SSet.stdSimplex.objEquiv σ.val)))).symm

variable {X}

/-- A map of simplicial spaces induces the same map of matching objects. -/
theorem postcomp_matchingIso :
    discretePostcomp F (∂Δ[n] : SSet.{u}) ≫ (matchingIso Y n).hom =
      (matchingIso X n).hom ≫ Functor.weightedLimObjMap (∂Δ[n] : SSet.{0}) F := by
  refine Functor.weightedLimObjObj.hom_ext fun {j} σ => ?_
  rw [Category.assoc, Category.assoc, matchingIso_hom_π, Functor.weightedLimObjMap_π,
    ← Category.assoc, matchingIso_hom_π]
  rfl

/-- The relative restriction to the boundary of a simplex is the relative matching map. -/
theorem nonempty_arrowIso : Nonempty
    (Arrow.mk (relativeRestriction F (SSet.boundary.{u} n).ι) ≅
      Arrow.mk (relativeMatchingMap n F)) := by
  let e := asIso (pullback.map _ _ _ _ (matchingIso X n).hom (evalStd ⦋n⦌ Y).hom
    (matchingIso Y n).hom (postcomp_matchingIso F n) (precomp_matchingIso Y n))
  have h₁ : e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (matchingIso X n).hom :=
    pullback.lift_fst _ _ _
  have h₂ : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (evalStd ⦋n⦌ Y).hom :=
    pullback.lift_snd _ _ _
  have r₁ : relativeRestriction F (SSet.boundary.{u} n).ι ≫ pullback.fst _ _ =
      discretePostcomp F _ := pullback.lift_fst _ _ _
  have r₂ : relativeRestriction F (SSet.boundary.{u} n).ι ≫ pullback.snd _ _ =
      mapSpace.precomp (discreteSpaceMap (SSet.boundary.{u} n).ι) X := pullback.lift_snd _ _ _
  refine ⟨Arrow.isoMk (evalStd ⦋n⦌ X) (pullbackSymmetry _ _ ≪≫ e) (pullback.hom_ext ?_ ?_)⟩
  · refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
      ((precomp_matchingIso X n).symm.trans ?_))
    simp only [Arrow.mk_hom, Iso.trans_hom, Category.assoc]
    rw [h₁, pullbackSymmetry_hom_comp_fst_assoc, reassoc_of% r₂]
  · refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_snd _ _ _)).trans ?_)
    simp only [Arrow.mk_hom, Iso.trans_hom, Category.assoc]
    rw [h₂, pullbackSymmetry_hom_comp_snd_assoc, reassoc_of% r₁]
    rfl

end Matching

/-- **A discrete fibration is a Reedy fibration** of simplicial spaces. -/
theorem isDiscreteFibration_iff : IsDiscreteFibration F ↔ IsReedyFibration F := by
  refine (isDiscreteFibration_iff_boundary F).trans (forall_congr' fun n => ?_)
  rw [fibration_iff, fibration_iff]
  exact J.rlp.arrow_mk_iso_iff (nonempty_arrowIso F n).some

end Published3.Links.DiscreteFibration
