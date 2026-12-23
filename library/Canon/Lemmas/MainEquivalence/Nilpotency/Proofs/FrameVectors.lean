import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FrameFunctor

/-!
# Vectors of representations as sections at a frame

At a frame of the trivial torsor the sheaves of representations are those of vector spaces.  The
endomorphisms of the unit are the scalars, and the section of a vector of a representation is the
vector at the frame.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_smul_tensorUnit`: functions on the point.
* `SatakeTheory.MainEquivalence.exists_frameIso_eq_vectorAt`: vectors at a frame.
-/

noncomputable section

universe u

open CategoryTheory SSet InfinityCat InfinityCat.Operators MonoidalCategory DerivedGeometry
  DerivedGeometry.ComoduleTuple DerivedGeometry.PerfectStacks DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal (ε μ)

namespace SatakeTheory.MainEquivalence

section Composites

variable {C D : Type*} [Category* C] [Category* D] (A : C ⥤ D)

/-- A rearrangement. -/
theorem comp_map_comp {O M : D} {X Y Y' Z W : C} (i : O ⟶ A.obj X) (u : X ⟶ Y) {f : Y ⟶ Y'}
    {g : Y' ⟶ Z} {h : Y ⟶ Z} (w : f ≫ g = h) (e : Z ⟶ W) (c : A.obj W ⟶ M) :
    ((i ≫ A.map (u ≫ f)) ≫ A.map g) ≫ A.map e ≫ c = i ≫ A.map ((u ≫ h) ≫ e) ≫ c := by
  subst w
  simp only [Functor.map_comp, Category.assoc]

/-- Composites with zero. -/
theorem comp_map_eq_zero [Preadditive C] [Preadditive D] [A.Additive] {O M : D} {X Y Z W : C}
    (i : O ⟶ A.obj X) (u : X ⟶ Y) {f : Y ⟶ Z} (h : f = 0) (e : Z ⟶ W) (c : A.obj W ⟶ M) :
    i ≫ A.map ((u ≫ f) ≫ e) ≫ c = 0 := by
  subst h
  simp

end Composites

section Field

variable {k : Type u} [Field k]

/-- Endomorphisms of the trivial representation are scalars. -/
theorem exists_eq_smul_id (f : 𝟙_ (FDComod.{u, u} k k) ⟶ 𝟙_ _) : ∃ r : k, f = r • 𝟙 _ :=
  ⟨FDComod.Hom.toLinearMap f (1 : k), FDComod.hom_ext (LinearMap.ext_ring
    (mul_one (FDComod.Hom.toLinearMap f (1 : k) : k)).symm)⟩

/-- The unit of the functor on vector spaces, as a vector. -/
theorem exists_ε_repColours : ∃ r : k, ε (repColours k k) =
    elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k) ≫ repColourMap (r • 𝟙 _) := by
  let e := elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k)
  let g : (repColour (𝟙_ (FDComod.{u, u} k k)) : ComplexColours k k) ⟶ repColour (𝟙_ _) :=
    inv (elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k)) ≫ ε (repColours k k)
  obtain ⟨f, hf⟩ := (degreeZeroPoint k k).map_surjective g
  obtain ⟨r, rfl⟩ := exists_eq_smul_id f
  refine ⟨r, ?_⟩
  exact ((congrArg (e ≫ ·) hf).trans (IsIso.hom_inv_id_assoc _ _)).symm

end Field

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Functions on the point are elements of the ground field. -/
theorem exists_eq_smul_tensorUnit (f : 𝟙_ (ColoursQCoh hm (point k)) ⟶ 𝟙_ _) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨c, hc⟩ := exists_eq_smul_unitObject ((toColours hm _).preimage (e.hom ≫ f ≫ e.inv))
  refine ⟨c, ?_⟩
  have h := congrArg (toColours hm _).map hc
  rw [Functor.map_preimage, Functor.map_smul, CategoryTheory.Functor.map_id] at h
  have h' := congrArg (fun x => e.inv ≫ x ≫ e.hom) h
  simpa using h'

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Z P : Prestack k}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj Z) G)
  (hl : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  (p : P ⟶ Z) (a : point k ⟶ P)

include hG in
/-- The functor on vector spaces is additive. -/
theorem additive_groundFunctor [Algebra.FiniteType k H] (hGe : InfinityCat.IsEquivalence G) :
    (groundFunctor hl p a).Additive := by
  have := additive_groundSheaves hG hl p hGe
  exact inferInstanceAs
    ((degreeZeroPoint k k ⋙ groundSheaves hl p) ⋙ pullbackColourMap hm a).Additive

/-- The unit of the functor on vector spaces, as a vector. -/
theorem exists_ε_groundFunctor : ∃ r : k, ε (groundFunctor hl p a) =
    ε (pullbackColourMap hm a) ≫ (pullbackColourMap hm a).map (unitVector (groundSheaves hl p) ≫
      (degreeZeroPoint k k ⋙ groundSheaves hl p).map (r • 𝟙 _)) := by
  obtain ⟨r, h⟩ := exists_ε_repColours (k := k)
  have h₁ : ε (groundSheaves hl p) ≫ (groundSheaves hl p).map (ε (repColours k k)) =
      unitVector (groundSheaves hl p) ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
        (r • 𝟙 _) :=
    (congrArg (ε (groundSheaves hl p) ≫ (groundSheaves hl p).map ·) h).trans
      ((congrArg (ε (groundSheaves hl p) ≫ ·) ((groundSheaves hl p).map_comp _ _)).trans
        (Category.assoc _ _ _).symm)
  refine ⟨r, Eq.trans ?_ (congrArg (ε (pullbackColourMap hm a) ≫ (pullbackColourMap hm a).map ·)
    h₁)⟩
  refine (Category.assoc _ _ _).trans (congrArg (ε (pullbackColourMap hm a) ≫ ·) ?_)
  exact ((pullbackColourMap hm a).map_comp _ _).symm

/-- Functions on the point act on the unit as scalars. -/
theorem exists_smul_groundFunctor [Algebra.FiniteType k H]
    (hs : KeepsScalars (a := resolutionsMap k H) (a' := dgPoints.algebra Z) hG.1)
    (f : 𝟙_ (ColoursQCoh hm (point k)) ⟶ 𝟙_ _) : ∃ c : k,
    f ≫ ε (groundFunctor hl p a) = ε (groundFunctor hl p a) ≫
      (groundFunctor hl p a).map (c • 𝟙 (𝟙_ (FDComod.{u, u} k k))) := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_tensorUnit f
  refine ⟨c, ?_⟩
  have := linear_pullbackColourMap hm a
  have h : (groundFunctor hl p a).map (c • 𝟙 (𝟙_ (FDComod.{u, u} k k))) =
      (pullbackColourMap hm a).map (c • 𝟙 _) :=
    congrArg (pullbackColourMap hm a).map (map_smul_groundSheaves hG hl p hs c)
  rw [h, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (c • ·) ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Vectors at a frame. -/
theorem exists_frameIso_eq_vectorAt
    (e : forgetColours k H ⋙ groundSheaves hl p ≅ complexColours hl ⋙ pullbackColourMap hm p) :
    ∃ r : k, ∀ {V : FDComod.{u, u} k H} (l : V),
      (ε (groundFunctor hl p a) ≫ (groundFunctor hl p a).map (fromGround (V := forgetRep V) l)) ≫
        (frameIso hl a e (colourComp hm a p)).hom.app V =
      vectorAt (colourPullbacks hm) a ((unitVector (groundSheaves hl p) ≫
        (degreeZeroPoint k k ⋙ groundSheaves hl p).map (fromGround (V := forgetRep V) (r • l))) ≫
          e.hom.app (repColour V)) := by
  obtain ⟨r, hr⟩ := exists_ε_groundFunctor hl p a
  refine ⟨r, fun {V} l => ?_⟩
  let T := degreeZeroPoint k k ⋙ groundSheaves hl p
  have h : (r • 𝟙 (𝟙_ (FDComod.{u, u} k k))) ≫ fromGround (V := forgetRep V) l =
      fromGround (V := forgetRep V) (r • l) :=
    FDComod.hom_ext (LinearMap.ext_ring
      (((FDComod.Hom.toLinearMap (fromGround (V := forgetRep V) l)).map_smul r (1 : k)).trans
        ((congrArg (r • ·) (one_smul k l)).trans (one_smul k (r • l)).symm)))
  have h' : T.map (r • 𝟙 (𝟙_ (FDComod.{u, u} k k))) ≫ T.map (fromGround (V := forgetRep V) l) =
      T.map (fromGround (V := forgetRep V) (r • l)) :=
    (T.map_comp _ _).symm.trans (congrArg T.map h)
  refine (congrArg (_ ≫ ·) (frameIso_app hl a e (colourComp hm a p) V)).trans ?_
  refine (congrArg (fun x => (x ≫ _) ≫ _) hr).trans ?_
  exact comp_map_comp (pullbackColourMap hm a) (ε (pullbackColourMap hm a))
    (unitVector (groundSheaves hl p)) h' (e.hom.app (repColour V)) _

end SatakeTheory.MainEquivalence

end
