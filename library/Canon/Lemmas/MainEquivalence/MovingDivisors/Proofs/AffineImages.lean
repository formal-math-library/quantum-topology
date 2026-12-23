import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.AtlasImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.TowerShifts

/-!
# Direct images of sheaves carried by an affine scheme

Let `ζ` be a map from an affine scheme to a prestack `P` over an affine base.  If the pairs of
points with the same image are an affine space over the affine scheme, the direct images on the base
of sheaves that are seen on it are integrals of their complexes over the affine scheme.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_image_iso_of_affine`
-/

noncomputable section

universe u

open CategoryTheory Limits Functor LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap pointsMap_pointsProjection)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (CutOut avoiding)
open SatakeTheory.CoarseFunctor.Joint (directImage)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {S B : CommAlgCat.{u} k}
  {q : P.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {ζ : (affineBase B).toBasedCategory ⥤ᵇ P.toBasedCategory} {n : ℕ} {x : Fin n → B}

/-- Points of a prestack over an affine scheme. -/
theorem leftFibrations_pointsMap_affineBase
    (q : P.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) :
    SSet.leftFibrations (pointsMap q) :=
  (ReducedPoints.isDiscreteLeftFibration_ofFunctor _).leftFibrations_of_comp
    (pointsMap_pointsProjection q) P.leftFibrations_pointsProjection

/-- A polynomial algebra over the base is an affine space over the base, mapped to `P`. -/
theorem exists_affineFamily (hx : IsFreeExtension (affineMap (ζ.comp q)) x) :
    ∃ θ : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory,
      (θ.comp ζ).comp q = affineTowerProj (affineBase S) n ∧
        ∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t := by
  obtain ⟨θ, hθ⟩ := exists_toFreeExtension hx (BasedFunctor.id (affineBase S).toBasedCategory)
  exact ⟨θ, ext_of_fromBase fun a => (fromBase_comp_affine θ (ζ.comp q) a).trans (hθ a).1,
    fun a => (hθ a).2⟩

variable {θ : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}

/-- The values of the affine space at pairs of points of the affine scheme over one point of the
base. -/
theorem affineFamily_pairs (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
    (hθ : ∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t)
    (w : (affineTower (affineBase B) n).obj) :
    affineMap (ζ.comp q) ≫ fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w =
        fromBase ((affineTowerProj (affineBase B) n).comp (ζ.comp q)) w ∧
      ∀ t, (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w).hom (x t) =
        affineTowerCoord (affineBase B) n w t := by
  let f := (affineTowerMap ζ n).comp (affineTowerMap q n)
  refine ⟨(fromBase_comp_affine (f.comp θ) (ζ.comp q) w).symm.trans
    (congrArg (fun g => fromBase g w) ?_), fun t => ?_⟩
  · calc (f.comp θ).comp (ζ.comp q) = f.comp ((θ.comp ζ).comp q) := rfl
      _ = (affineTowerMap ζ n).comp ((affineTowerMap q n).comp (affineTowerProj _ n)) :=
        congrArg f.comp hz
      _ = ((affineTowerMap ζ n).comp (affineTowerProj _ n)).comp q :=
        congrArg (affineTowerMap ζ n).comp (affineTowerMap_comp_proj q n)
      _ = _ := congrArg (fun g => g.comp q) (affineTowerMap_comp_proj ζ n)
  · rw [fromBase_comp f θ]
    refine (congrArg (eqToHom (f.w_obj w)).hom (hθ _ t)).trans ?_
    exact (familyCoord_comp_affineTowerMap (affineTowerMap ζ n) q w t).trans
      (familyCoord_affineTowerMap ζ w t)

section Graph

variable [CharZero k] [P.p.Faithful]

/-- **The graph of the affine space**, its sheaves and their direct images on the base. -/
theorem exists_graphSheaves (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
    (hcut : CutOut (affineTower P n)
      {w | ∃ f : ((affineTowerMap q n).comp (θ.comp ζ)).obj w ⟶ (affineTowerProj P n).obj w,
        P.p.IsHomLift (𝟙 ((affineTower P n).p.obj w)) f}
      (avoiding _
        {w | ∃ f : ((affineTowerMap q n).comp (θ.comp ζ)).obj w ⟶ (affineTowerProj P n).obj w,
          P.p.IsHomLift (𝟙 ((affineTower P n).p.obj w)) f}))
    (hq : IsUniversallyLeftAdjointable (deRhamMap q))
    {R : sheafColours P.deRham ⥤ sheafColours (affineBase S).deRham}
    (adj : R ⊣ colourPullback (deRhamMap q)) :
    ∃ s : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineTower P n).toBasedCategory,
      s.comp (affineTowerMap q n) = BasedFunctor.id _ ∧ s.comp (affineTowerProj P n) = θ.comp ζ ∧
        ∃ W : sheafColours (affineTower (affineBase S) n).deRham ⥤
            sheafColours (affineTower P n).deRham,
          (∀ K, vanishesOff s (W.obj K)) ∧
            Nonempty (W ⋙ colourPullback (deRhamMap s) ≅ 𝟭 _) ∧
              Nonempty ((W ⋙ towerImage P n) ⋙ R ≅ towerImage (affineBase S) n) := by
  obtain ⟨s, h₁, h₂⟩ := exists_graph hz
  rw [← show {a | ∃ e, Nonempty (s.obj e ⟶ a)} = _ from
    Set.ext (exists_graph_hom_iff hz h₁ h₂)] at hcut
  have e : s.toFunctor ⋙ (affineTowerMap q n).toFunctor = 𝟭 _ := congrArg (·.toFunctor) h₁
  have : ((affineTowerMap q n).toFunctor ⋙ (affineTower (affineBase S) n).p).Faithful :=
    (affineTowerMap q n).w ▸ inferInstance
  have := Functor.Faithful.of_comp (affineTowerMap q n).toFunctor (affineTower (affineBase S) n).p
  have : (s.toFunctor ⋙ (affineTowerMap q n).toFunctor).Full := e ▸ inferInstance
  have : (s.toFunctor ⋙ (affineTowerMap q n).toFunctor).Faithful := e ▸ inferInstance
  have := Functor.Full.of_comp_faithful s.toFunctor (affineTowerMap q n).toFunctor
  have := Functor.Faithful.of_comp s.toFunctor (affineTowerMap q n).toFunctor
  have hff (a b) : Function.Bijective (s.map : (a ⟶ b) → _) :=
    ⟨s.toFunctor.map_injective, s.toFunctor.map_surjective⟩
  obtain ⟨W, hW, ⟨i⟩⟩ := (isEquivalenceOnto_of_closed hcut (coversLocus_values s)
    fun a b _ => hff a b).exists_lift (C := 𝟭 _) fun _ => trivial
  exact ⟨s, h₁, h₂, W, hW, ⟨i⟩, nonempty_graphImage_pushforward hW i hq
    (leftFibrations_pointsMap_affineBase q) h₁ hcut hff
    ⟨Functor.whiskerLeft (⊤ : ObjectProperty _).ι adj.unit, fun _ => adj.isUniversalArrowTo_unit _⟩⟩

end Graph

section Images

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [P.p.Faithful]
  [Algebra.Smooth k B] (hx : IsFreeExtension (affineMap (ζ.comp q)) x)
  (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
  (hθ : ∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t)
  {C : CommAlgCat.{u} k} {a b : B ⟶ C} {r : ℕ} {y : Fin r → C} (hy : IsFreeExtension a y)
  (hab : affineMap (ζ.comp q) ≫ a = affineMap (ζ.comp q) ≫ b) (hζ : IsSamePoint ζ b a)
  (hC : ∀ {R : CommAlgCat.{u} k} {f g : B ⟶ R}, IsReduced R → IsSamePoint ζ g f →
    ∃! h : C ⟶ R, a ≫ h = f ∧ b ≫ h = g)
  (hP : ∀ {W : ClassicalPrestack k} (u v : W.toBasedCategory ⥤ᵇ P.toBasedCategory),
    CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}
      (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}))
  {s : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineTower P n).toBasedCategory}
  (h₁ : s.comp (affineTowerMap q n) = BasedFunctor.id _)
  (h₂ : s.comp (affineTowerProj P n) = θ.comp ζ)
  {W : sheafColours (affineTower (affineBase S) n).deRham ⥤ sheafColours (affineTower P n).deRham}
  (hW : ∀ K, vanishesOff s (W.obj K)) (e : W ⋙ colourPullback (deRhamMap s) ≅ 𝟭 _)

include hx hz hθ hy hab hζ hC hP h₁ h₂ hW e in
/-- Inverse images to the affine scheme of direct images from it are shifts. -/
theorem nonempty_graphImage_shift : Nonempty (colourPullback (deRhamMap (θ.comp ζ)) ⋙
    (W ⋙ towerImage P n) ⋙ colourPullback (deRhamMap ζ) ≅
      colourShift P.deRham (2 * r) ⋙ colourPullback (deRhamMap ζ)) := by
  obtain ⟨i, hi, h⟩ := exists_closedFamily hy hx hab (affineFamily_pairs hz hθ)
  have hcut := hP ((((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ).comp ζ)
    ((affineTowerProj (affineBase B) n).comp ζ)
  rw [← show {w | IsSamePoint ζ
      (fromBase (((affineTowerMap ζ n).comp (affineTowerMap q n)).comp θ) w)
      (fromBase (affineTowerProj (affineBase B) n) w)} = _ from
    Set.ext fun w => isSamePoint_iff] at hcut
  obtain ⟨j⟩ := nonempty_graphImage_atlas h₁ h₂ hi (isSamePoint_closedFamily hi h hζ) hz
    (fun c d hd => bijective_closedFamily_map hi h fun f f' ha hb =>
      (hC hd (hζ.map f)).unique ⟨rfl, rfl⟩ ⟨ha.symm, hb.symm⟩) hcut
    (coversLocus_closedFamily hy (affineFamily_pairs hz hθ) hi h hζ fun hR hm => (hC hR hm).exists)
    hW e
  obtain ⟨l⟩ := nonempty_towerImage_pullback_iso (x := basePoint B)
    (nonempty_unique_hom B) r
  obtain ⟨m⟩ := nonempty_colourShift_pullback (deRhamMap ζ) (2 * r)
  exact ⟨j ≪≫ Functor.isoWhiskerLeft (colourPullback (deRhamMap ζ)) l ≪≫ m.symm⟩

end Images

section Charts

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k S] [Algebra.Smooth k B]

/-- Direct images along the affine space at the universal points. -/
theorem isDirectImageAt_affineFamily (hx : IsFreeExtension (affineMap (ζ.comp q)) x)
    (hz : (θ.comp ζ).comp q = affineTowerProj (affineBase S) n)
    (hθ : ∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t) :
    IsDirectImageAt (colourPullback (deRhamMap θ) ⋙ towerImage (affineBase S) n) (basePoint S)
      (basePoint B) (affineMap (ζ.comp q)).hom (2 * n) := by
  obtain ⟨z, f, φ, _, hφ, hb, h⟩ := exists_isDirectImageAt_towerImage (basePoint S) n
  obtain ⟨e, he, hex⟩ := hb.exists_iso hx
  have h₁ : affineMap (ζ.comp q) ≫ fromBase θ z = φ :=
    (fromBase_comp_affine θ (ζ.comp q) z).symm.trans
      ((congrArg (fun g => fromBase g z) hz).trans (fromBase_eq _ f hφ))
  have h₂ : e.hom ≫ fromBase θ z = 𝟙 _ := (hb _ φ _).unique
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fromBase θ z) he).trans h₁),
      fun t => (congrArg (fromBase θ z).hom (hex t)).trans (hθ z t)⟩
    ⟨Category.comp_id _, fun _ => rfl⟩
  have h₃ : fromBase θ z ≫ e.hom = 𝟙 B := by
    have h₄ : fromBase θ z = e.inv :=
      ((Iso.eq_inv_comp e).2 h₂).trans (Category.comp_id _)
    exact (congrArg (· ≫ e.hom) h₄).trans e.inv_hom_id
  obtain ⟨g, hg⟩ := exists_hom_basePoint θ z
  have h₄ : e.hom.hom.comp (fromBase θ z).hom = AlgHom.id k B := congrArg CommAlgCat.Hom.hom h₃
  have h₅ : e.hom.hom.comp φ.hom = (affineMap (ζ.comp q)).hom := congrArg CommAlgCat.Hom.hom he
  have h₆ := (isDirectImageAt_colourPullback θ g (σ := fromBase θ z) (hg := hg) (φ := e.hom.hom)
    (ConcreteCategory.bijective_of_isIso e.hom) h₄).comp h
  rw [zero_add] at h₆
  exact (congrArg (fun ψ => IsDirectImageAt _ (basePoint S) (basePoint B) ψ _) h₅).mp h₆

end Charts

section Main

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [P.p.Faithful]
  [Algebra.Smooth k S] [Algebra.Smooth k B]

/-- **Direct images of sheaves that are seen on an affine scheme.** -/
theorem nonempty_image_iso_of_affine (hx : IsFreeExtension (affineMap (ζ.comp q)) x)
    {C : CommAlgCat.{u} k} {a b : B ⟶ C} {r : ℕ} {y : Fin r → C} (hy : IsFreeExtension a y)
    (hab : affineMap (ζ.comp q) ≫ a = affineMap (ζ.comp q) ≫ b) (hζ : IsSamePoint ζ b a)
    (hC : ∀ {R : CommAlgCat.{u} k} {f g : B ⟶ R}, IsReduced R → IsSamePoint ζ g f →
      ∃! h : C ⟶ R, a ≫ h = f ∧ b ≫ h = g)
    (hP : ∀ {W : ClassicalPrestack k} (u v : W.toBasedCategory ⥤ᵇ P.toBasedCategory),
      CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}
        (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}))
    (hq : IsUniversallyLeftAdjointable (deRhamMap q))
    {R : sheafColours P.deRham ⥤ sheafColours (affineBase S).deRham}
    (adj : R ⊣ colourPullback (deRhamMap q)) {A : ObjectProperty (sheafColours P.deRham)}
    (hA : ∀ M, A M → A ((colourShift P.deRham (2 * r)).obj M)) (hA' : ∀ M, vanishesOff ζ M → A M)
    (hff : ∀ {M N}, A M → A N →
      Function.Bijective ((colourPullback (deRhamMap ζ)).map : (M ⟶ N) → _)) :
    Nonempty (A.ι ⋙ R ⋙ colourComplex (basePoint S) ≅
      A.ι ⋙ colourPullback (deRhamMap ζ) ⋙ colourComplex (basePoint B) ⋙
        directImage (affineMap (ζ.comp q)).hom ⋙ shiftFunctor _ (2 * (n : ℤ) - 2 * r)) := by
  obtain ⟨θ, hz, hθ⟩ := exists_affineFamily hx
  obtain ⟨s, h₁, h₂, W, hW, ⟨e⟩, ⟨i⟩⟩ := exists_graphSheaves hz (hP _ _) hq adj
  obtain ⟨j⟩ := nonempty_graphImage_shift hx hz hθ hy hab hζ hC hP h₁ h₂ hW e
  obtain ⟨t⟩ := (isDirectImageAt_affineFamily hx hz hθ).nonempty_colourComplex_iso
  obtain ⟨l⟩ := nonempty_colourShift_leftAdjoint adj (2 * r)
  obtain ⟨l'⟩ := nonempty_colourShift_complex (basePoint S) (2 * r)
  let c := colourComplex (basePoint S)
  let t' := isoWhiskerLeft (colourPullback (deRhamMap (θ.comp ζ))) (isoWhiskerRight i c) ≪≫
    isoWhiskerRight (eqToIso (colourPullback_deRhamMap_comp θ ζ)) (towerImage _ n ⋙ c) ≪≫
      isoWhiskerLeft (colourPullback (deRhamMap ζ)) t
  have hW' (K) : A ((towerImage P n).obj (W.obj K)) := hA' _ (zeroColours_anti
    (O := avoiding P {x | ∃ y, Nonempty ((θ.comp ζ).obj y ⟶ x)})
    (fun w hw d f hd ⟨g, h⟩ => hw d f hd ⟨θ.obj g, h⟩) (vanishesOff_graphImage hW h₂ _))
  exact nonempty_iso_of_restriction (z := colourPullback (deRhamMap ζ)) hff
    (T := colourPullback (deRhamMap (θ.comp ζ)) ⋙ W ⋙ towerImage P n) (fun M _ => hW' _) hA j l l'
    (D := colourPullback (deRhamMap ζ) ⋙ colourComplex (basePoint B) ⋙
      directImage (affineMap (ζ.comp q)).hom) t'

end Main

end SatakeTheory.MainEquivalence

end
