import Canon.Lemmas.LanglandsSpectral.RK1.ProductFrames
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.FrameData

/-!
# The frames of the atlas `S ⟶ S × X` on de Rham prestacks

Let `G₀` be a point of `X` reaching it smooth locally, whose automorphisms over algebras are the
values of a functor `A` of sets.  On de Rham prestacks the bundle of frames of the second
component over the reached points of `S × X` carries the sheaves of `S`, its base those of
`S × X`, and over the slice of every dg point it is the product with the prestack of `A`.

## Main results

* `LanglandsSpectral.RK1.exists_prodFrameData`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RK1

variable {k : Type u} [Field k] [CharZero k] (S : ClassicalPrestack k) {X : ClassicalPrestack k}
  (G₀ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)
  {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G₀.obj R ⟶ G₀.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G₀.obj R ⟶ G₀.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G₀.obj R' ⟶ G₀.obj R') (hg' : X.p.map g' = 𝟙 _),
    G₀.map m ≫ g' = g ≫ G₀.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG₀ : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G₀.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

-- the squares of points are identified by unfolding the bundles of frames

set_option maxHeartbeats 400000 in
-- the squares of points are identified by unfolding the bundles of frames
include e he hG₀ in
/-- **The frames of `S ⟶ S × X`**: the data of a bundle with a section through which the comonad
of the pullback of D-modules along the atlas is computed. -/
theorem exists_prodFrameData :
    ∃ (B P W : Prestack k) (π : P ⟶ B) (hπ : SSet.leftFibrations (Prestack.Hom.points π))
      (pr : W ⟶ S.deRham) (i : S.deRham ⟶ P) (vB : B ⟶ S.deRham) (r : B ⟶ (S.prod X).deRham)
      (a : W ⟶ P) (c : W ⟶ (ofFunctor A).deRham),
      SSet.leftFibrations (Prestack.Hom.points pr) ∧
      i ≫ π ≫ r = deRhamMap (prodAtlas S G₀) ∧ i ≫ π ≫ vB = 𝟙 _ ∧ a ≫ π = pr ≫ i ≫ π ∧
      IsPullback (Prestack.dgPointsMap a) (Prestack.dgPointsMap pr) (Prestack.dgPointsMap π)
        (Prestack.dgPointsMap (i ≫ π)) ∧
      IsPullback (Prestack.dgPointsMap c) (Prestack.dgPointsMap pr)
        (Prestack.dgPointsMap (Prestack.toPoint (ofFunctor A).deRham))
        (Prestack.dgPointsMap (Prestack.toPoint S.deRham)) ∧
      Prestack.IsSliceProduct (ofFunctor A).deRham π hπ ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback i) ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback r) := by
  let V := fiberProductFst S.toFinal X.toFinal
  let G := prodAtlas S G₀
  -- the automorphisms of the point, as the values of `A`
  let η₀' : G₀.toFunctor ⋙ frames G₀ X.toFinal ≅ (ClassicalPrestack.base k).p ⋙ A :=
    NatIso.ofComponents (fun z => Equiv.toIso
        ((autFramesEquiv (V := X.toFinal) G₀.w z).trans (e z))) fun {z w} m =>
      ConcreteCategory.hom_ext _ _ fun φ => he m _ (autFramesEquiv (V := X.toFinal) G₀.w z φ).2 _
        (autFramesEquiv (V := X.toFinal) G₀.w w _).2
          (autFramesEquiv_fac (V := X.toFinal) G₀.w m φ)
  let η₀ := η₀'.symm
  let F := prodFramedSnd S G₀ ⋙ (framedProperty G₀ X.toFinal).ι ⋙ frames G₀ X.toFinal
  let iπ : S.toBasedCategory ⥤ᵇ (framed G V).toBasedCategory :=
    (prodFrameSection S G₀).comp (prodFrameProj S G₀)
  let η : S.p ⋙ A ≅ iπ.toFunctor ⋙ F := Functor.isoWhiskerLeft S.p η₀
  let K : (prodFrameBundle S G₀).obj ⥤ (frameBundle G₀ X.toFinal).obj :=
    InfinityCat.elementsBaseMap (prodFramedSnd S G₀)
      ((framedProperty G₀ X.toFinal).ι ⋙ frames G₀ X.toFinal)
  have hK : (prodFrameBundle S G₀).p = K ⋙ (frameBundle G₀ X.toFinal).p :=
    (congrArg (CategoryOfElements.π F ⋙ (framedProperty G V).ι ⋙ ·)
      (fiberProductSnd S.toFinal X.toFinal).w).symm
  let ηP : (prodFrameBundle S G₀).p ⋙ A ≅ (prodFrameProj S G₀).toFunctor ⋙ F :=
    Functor.isoWhiskerRight (eqToIso hK) A ≪≫
      Functor.isoWhiskerLeft K
        (Functor.isoWhiskerRight (eqToIso (frameBase G₀ X.toFinal).w.symm) A ≪≫
          Functor.isoWhiskerLeft (frameBase G₀ X.toFinal).toFunctor η₀ ≪≫
            Functor.isoWhiskerRight (frameTautological G₀ X.toFinal) (frames G₀ X.toFinal))
  let Q := elementsPrestack (prodFrameBundle S G₀) ((prodFrameBundle S G₀).p ⋙ A)
  let prQ : Q.toBasedCategory ⥤ᵇ (prodFrameBundle S G₀).toBasedCategory :=
    ClassicalPrestack.elementsProj _ _
  let act : Q.toBasedCategory ⥤ᵇ (prodFrameBundle S G₀).toBasedCategory :=
    { toFunctor := CategoryOfElements.map ηP.hom ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  let cQ : Q.toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  let W := elementsPrestack S (S.p ⋙ A)
  let prW : W.toBasedCategory ⥤ᵇ S.toBasedCategory := ClassicalPrestack.elementsProj _ _
  let a : W.toBasedCategory ⥤ᵇ (prodFrameBundle S G₀).toBasedCategory :=
    { toFunctor := CategoryOfElements.map η.hom ⋙ InfinityCat.elementsBaseMap iπ.toFunctor F
      w := congrArg (CategoryOfElements.π (S.p ⋙ A) ⋙ ·) G.w }
  let cW : W.toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hd := ClassicalPrestack.descends_reachedPoints (k := k) (S.prod X)
    (fun z : S.obj => G.obj z) fun x _ => exists_smooth_reach_prodAtlas S G₀ hG₀ x
  have hπ : SSet.leftFibrations (Prestack.Hom.points (deRhamMap (prodFrameProj S G₀))) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  have hpr : SSet.leftFibrations (Prestack.Hom.points (deRhamMap prW)) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  -- morphisms with equal functors have equal maps of de Rham prestacks
  have hext : ∀ {S T : ClassicalPrestack k} {f g : S.toBasedCategory ⥤ᵇ T.toBasedCategory},
      f.toFunctor = g.toFunctor → deRhamMap f = deRhamMap g := fun {S T f g} h => by
    cases f; cases g; cases h; rfl
  have hiv : deRhamMap (prodFrameSection S G₀) ≫ deRhamMap (prodFrameBase S G₀) = 𝟙 S.deRham :=
    (hext (f := (prodFrameSection S G₀).comp (prodFrameBase S G₀)) (g := BasedFunctor.id _)
      (prodFrameSection_comp_prodFrameBase S G₀)).trans rfl
  have hsq : deRhamMap a ≫ deRhamMap (prodFrameProj S G₀) =
      deRhamMap prW ≫ deRhamMap (prodFrameSection S G₀) ≫ deRhamMap (prodFrameProj S G₀) :=
    hext (f := a.comp (prodFrameProj S G₀)) (g := prW.comp iπ) rfl
  refine ⟨(framed G V).deRham, (prodFrameBundle S G₀).deRham, W.deRham,
    deRhamMap (prodFrameProj S G₀), hπ, deRhamMap prW, deRhamMap (prodFrameSection S G₀),
    deRhamMap (framedBase G V), deRhamMap (restrictPointsι _ _ _), deRhamMap a, deRhamMap cW,
    hpr, rfl, hiv, hsq, ?_, ?_, ?_,
    isEquivalence_pullback_deRhamMap _
      fun R _ => isEquivalence_inducedFunctor_prodFrameSection S G₀ R,
    isEquivalence_pullback_framed G V hd (prodAtlas_comp_fst S G₀)⟩
  · refine Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (b := prodFrameProj S G₀) (s := iπ)
        (isPullback_nerveMap_elementsMap (T := iπ.toFunctor) (F := F) η) ?_) hsq
    exact hsq
  · exact Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap_toPoint (t := cW) (a := prW)
        (isPullback_nerveMap_elementsMap (Iso.refl (S.p ⋙ A))))
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Prestack.Hom.points_proj (deRhamMap cW)).trans
          (Prestack.Hom.points_proj (deRhamMap prW)).symm)))
  · intro z
    have hQ : IsPullback (ClassicalPrestack.pointsMap act) (ClassicalPrestack.pointsMap prQ)
      (ClassicalPrestack.pointsMap (prodFrameProj S G₀))
        (ClassicalPrestack.pointsMap (prodFrameProj S G₀)) := isPullback_nerveMap_elementsMap ηP
    have hcQ : IsPullback (ClassicalPrestack.pointsMap cQ) (ClassicalPrestack.pointsMap prQ)
      (ofFunctor A).pointsProjection
        (prodFrameBundle S G₀).pointsProjection :=
      isPullback_nerveMap_elementsMap (Iso.refl ((prodFrameBundle S G₀).p ⋙ A))
    obtain ⟨φ⟩ := framedProperty_snd S G₀ (nerveEquiv ((deRhamPoints (framed G V)).app _ z.1.1) :
      (framedProperty G V).FullSubcategory).property
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
      ((isPullback_deRhamPoints (prodFrameProj S G₀)).map ((evaluation _ _).obj (op ⦋0⦌)))
      (show (prodFrameBundle S G₀).points _⦋0⦌ from
        nerveEquiv.symm (⟨_, φ⟩ : (prodFrameBundle S G₀).obj))
      z.1.1 (ComposableArrows.ext₀ rfl)
    exact Prestack.exists_isPullback_pointSlice hπ
      (isPullback_points_deRhamMap hQ
        (hext (f := act.comp (prodFrameProj S G₀)) (g := prQ.comp (prodFrameProj S G₀)) rfl))
      (isPullback_points_deRhamMap_toPoint hcQ) z.1.1 hp

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
