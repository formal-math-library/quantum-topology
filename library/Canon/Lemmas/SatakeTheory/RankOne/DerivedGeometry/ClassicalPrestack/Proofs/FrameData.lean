import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Frames
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.ReachedComonadic

/-!
# The prestacks of frames of a smooth local cover

Let `G : Z ⟶ X` be a morphism of prestacks in groupoids with a retraction `V`, along the reached
points of which sheaves descend, as for a smooth local cover, and let the automorphisms over
algebras of the points `G z` be the values of a functor `A` of sets, as the units for the atlas of
`W × B𝔾ₘ`.  Sheaves on the de Rham prestack of `X` are those on the framed points, those on the
frame bundle are those on the de Rham prestack of `Z`, and over the slice of every dg point the
frame bundle is the product with the de Rham prestack of `A`.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_frameData`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

/-- If the pullback of a left fibration along itself is the product with `K`, then so is its
pullback to the slice under every point. -/
theorem Prestack.exists_isPullback_pointSlice {k : Type u} [CommRing k] {B P Q K : Prestack k}
    {π : P ⟶ B} (hπ : SSet.leftFibrations (Prestack.Hom.points π)) {act pr : Q ⟶ P}
    (hQ : IsPullback (Prestack.Hom.points act) (Prestack.Hom.points pr) (Prestack.Hom.points π)
      (Prestack.Hom.points π)) {c : Q ⟶ K}
    (hK : IsPullback (Prestack.Hom.points c) (Prestack.Hom.points pr)
      (Prestack.Hom.points (Prestack.toPoint K)) (Prestack.Hom.points (Prestack.toPoint P)))
    (z : B.points _⦋0⦌) {p : P.points _⦋0⦌} (hp : (Prestack.Hom.points π).app _ p = z) :
    ∃ c' : Prestack.strictPullback (Prestack.pointSlice.toBase B z) π hπ ⟶ K,
      IsPullback (Prestack.dgPointsMap c')
        (Prestack.dgPointsMap (Prestack.strictPullback.fst _ _ hπ))
        (Prestack.dgPointsMap (Prestack.toPoint K))
        (Prestack.dgPointsMap (Prestack.toPoint (Prestack.pointSlice B z))) := by
  let g := Prestack.Hom.points (Prestack.pointSlice.toBase B z)
  let x := Prestack.pointSlice.identityPoint B z
  have := Prestack.pointSlice.quasicategory_base B
  have hx : IsStronglyInitial x := HomInitial.isStronglyInitial_identity z
  have := hx.leftAnodyne _ hπ
  have sq : CommSq (SSet.yonedaEquiv.symm p) (SSet.yonedaEquiv.symm x) (Prestack.Hom.points π) g :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hp,
      Prestack.pointSlice.toBase_identityPoint]⟩
  have hσ : sq.lift ≫ Prestack.Hom.points π = g := sq.fac_right
  have hW := (Prestack.strictPullback.isPullback_points
    (Prestack.pointSlice.toBase B z) π hπ).flip
  let w₁ := Prestack.Hom.points (Prestack.strictPullback.fst (Prestack.pointSlice.toBase B z) π hπ)
  let w₂ := Prestack.Hom.points (Prestack.strictPullback.snd (Prestack.pointSlice.toBase B z) π hπ)
  have hw : w₂ ≫ Prestack.Hom.points π = (w₁ ≫ sq.lift) ≫ Prestack.Hom.points π := by
    rw [Category.assoc, hσ]
    exact hW.w
  let e := hQ.lift w₂ (w₁ ≫ sq.lift) hw
  have he : IsPullback e w₁ (Prestack.Hom.points pr) sq.lift := by
    refine IsPullback.of_right ?_ (hQ.lift_snd _ _ hw) hQ
    rw [hQ.lift_fst, hσ]
    exact hW
  have h := he.paste_horiz hK
  have hU : sq.lift ≫ Prestack.Hom.points (Prestack.toPoint P) =
      Prestack.Hom.points (Prestack.toPoint (Prestack.pointSlice B z)) := by
    exact ((congrArg (· ≫ B.proj) hσ.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (sq.lift ≫ ·) (Prestack.Hom.points_proj π)))).symm
  rw [hU] at h
  let c' : Prestack.strictPullback (Prestack.pointSlice.toBase B z) π hπ ⟶ K :=
    ObjectProperty.homMk (Over.homMk (e ≫ Prestack.Hom.points c) (h.w.trans
      (Prestack.Hom.points_proj (Prestack.strictPullback.fst _ π hπ))))
  exact ⟨c', Prestack.isPullback_dgPointsMap_of_points h
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w))⟩

namespace ClassicalPrestack

open _root_.DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Z : ClassicalPrestack k}
  (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) (V : X.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The points that the morphism reaches are those with a frame. -/
theorem framedProperty_iff (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id Z.obj)
    (x : X.obj) : framedProperty G V x ↔ ∃ z, Nonempty (G.obj z ⟶ x) := by
  refine ⟨fun ⟨φ⟩ => ⟨_, ⟨φ.1⟩⟩, fun ⟨z, ⟨g⟩⟩ => ?_⟩
  obtain ⟨z', θ, h, -, -⟩ := exists_vertical_hom G g
  exact ⟨(frames G V).map θ (framedProperty_obj hV z').some⟩

variable {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ z : Z.obj, {g : G.obj z ⟶ G.obj z // X.p.map g = 𝟙 _} ≃ A.obj (Z.p.obj z))
  (he : ∀ {z w : Z.obj} (m : z ⟶ w) (g : G.obj z ⟶ G.obj z) (hg : X.p.map g = 𝟙 _)
    (g' : G.obj w ⟶ G.obj w) (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m → e w ⟨g', hg'⟩ = A.map (Z.p.map m) (e z ⟨g, hg⟩))
  [Algebra ℚ k]
  (hd : MarkedPair.Descends (moduleFamilyProj k)
    (MarkedPair.baseAt (Prestack.dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
    (InfinityCat.fullSubcomplex _ (X.reachedPoints (fun z : Z.obj => G.obj z))).ι)
  (hV : G.toFunctor ⋙ V.toFunctor = CategoryTheory.Functor.id Z.obj)

include hd hV in
/-- When sheaves descend to the reached points, the sheaves on the de Rham prestack are those on
the framed points. -/
theorem isEquivalence_pullback_framed :
    InfinityCat.IsEquivalence (Prestack.underlyingPullback
      (deRhamMap (restrictPointsι X (framedProperty G V)
        (fun {_ _} m ⟨φ⟩ => ⟨(frames G V).map m φ⟩)))) := by
  let hP : ∀ {a b : X.obj}, (a ⟶ b) → framedProperty G V a → framedProperty G V b :=
    fun m ⟨φ⟩ => ⟨(frames G V).map m φ⟩
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (deRhamMap (restrictPointsι X (framedProperty G V) hP))
  have : Mono di := mono_dgPointsMap_restrictPointsι _ hP
  have hrange : Subcomplex.range di =
      InfinityCat.fullSubcomplex _ (X.reachedPoints (fun z : Z.obj => G.obj z)) :=
    (range_dgPointsMap_restrictPointsι _ hP).trans
      (congrArg _ (Set.ext fun y => framedProperty_iff G V hV (classicalPointAt y)))
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 rfl (dgPointsMap_comp_baseAt _).symm
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 ?_
  rw [show Prestack.dgPointsMap (deRhamMap (restrictPointsι X (framedProperty G V) hP)) =
    (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact hd.comp (MarkedPair.descends_of_isIso hq.1 _)

include e he hd hV in
/-- **The frames of a morphism with a retraction**: a bundle `π : P ⟶ B` between the de Rham
prestacks of `Z` and `X` with the same sheaves at both ends and a retraction of `B` to the first,
with `W` the product of that of `Z` and that of `A` and the pullback of `π` along the first, and
`P` over the slice of every dg point of `B` the product with that of `A`. -/
theorem exists_frameData [Z.p.Faithful] :
    ∃ (B P W : Prestack k) (π : P ⟶ B) (hπ : SSet.leftFibrations (Prestack.Hom.points π))
      (pr : W ⟶ Z.deRham) (i : Z.deRham ⟶ P) (vB : B ⟶ Z.deRham) (r : B ⟶ X.deRham) (a : W ⟶ P)
      (c : W ⟶ (ofFunctor A).deRham),
      SSet.leftFibrations (Prestack.Hom.points pr) ∧
      i ≫ π ≫ r = deRhamMap G ∧ i ≫ π ≫ vB = 𝟙 _ ∧ a ≫ π = pr ≫ i ≫ π ∧
      IsPullback (Prestack.dgPointsMap a) (Prestack.dgPointsMap pr) (Prestack.dgPointsMap π)
        (Prestack.dgPointsMap (i ≫ π)) ∧
      IsPullback (Prestack.dgPointsMap c) (Prestack.dgPointsMap pr)
        (Prestack.dgPointsMap (Prestack.toPoint (ofFunctor A).deRham))
        (Prestack.dgPointsMap (Prestack.toPoint Z.deRham)) ∧
      (∀ z : (Prestack.dgPoints B : SSet.{u + 1}) _⦋0⦌,
        ∃ c' : Prestack.strictPullback (Prestack.pointSlice.toBase B z.1.1) π hπ ⟶
            (ofFunctor A).deRham,
          IsPullback (Prestack.dgPointsMap c')
            (Prestack.dgPointsMap (Prestack.strictPullback.fst _ _ hπ))
            (Prestack.dgPointsMap (Prestack.toPoint (ofFunctor A).deRham))
            (Prestack.dgPointsMap (Prestack.toPoint (Prestack.pointSlice B z.1.1)))) ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback i) ∧
      InfinityCat.IsEquivalence (Prestack.underlyingPullback r) := by
  -- the automorphisms of the images of points, as the values of `A`
  let η' : G.toFunctor ⋙ frames G V ≅ Z.p ⋙ A :=
    NatIso.ofComponents (fun z => Equiv.toIso ((autFramesEquiv hV z).trans (e z))) fun {z w} m =>
      ConcreteCategory.hom_ext _ _ fun φ => he m _ (autFramesEquiv hV z φ).2 _
        (autFramesEquiv hV w _).2 (autFramesEquiv_fac hV m φ)
  let η := η'.symm
  let ηP : (frameBundle G V).p ⋙ A ≅
      (frameProj G V).toFunctor ⋙ (framedProperty G V).ι ⋙ frames G V :=
    Functor.isoWhiskerRight (eqToIso (frameBase G V).w.symm) A ≪≫
      Functor.isoWhiskerLeft (frameBase G V).toFunctor η ≪≫
        Functor.isoWhiskerRight (frameTautological G V) (frames G V)
  let Q := elementsPrestack (frameBundle G V) ((frameBundle G V).p ⋙ A)
  let prQ : Q.toBasedCategory ⥤ᵇ (frameBundle G V).toBasedCategory :=
    ClassicalPrestack.elementsProj _ _
  let act : Q.toBasedCategory ⥤ᵇ (frameBundle G V).toBasedCategory :=
    { toFunctor := CategoryOfElements.map ηP.hom ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  let cQ : Q.toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  let W := elementsPrestack Z (Z.p ⋙ A)
  let prW : W.toBasedCategory ⥤ᵇ Z.toBasedCategory := ClassicalPrestack.elementsProj _ _
  let iπ : Z.toBasedCategory ⥤ᵇ (framed G V).toBasedCategory :=
    (frameSection hV).comp (frameProj G V)
  let a : W.toBasedCategory ⥤ᵇ (frameBundle G V).toBasedCategory :=
    { toFunctor := CategoryOfElements.map η.hom ⋙
        InfinityCat.elementsBaseMap iπ.toFunctor ((framedProperty G V).ι ⋙ frames G V)
      w := congrArg (CategoryOfElements.π (Z.p ⋙ A) ⋙ ·) G.w }
  let cW : W.toBasedCategory ⥤ᵇ (ofFunctor A).toBasedCategory :=
    { toFunctor := CategoryOfElements.map (𝟙 _) ⋙ InfinityCat.elementsBaseMap _ _
      w := rfl }
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hπ : SSet.leftFibrations (Prestack.Hom.points (deRhamMap (frameProj G V))) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  have hpr : SSet.leftFibrations (Prestack.Hom.points (deRhamMap prW)) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  -- morphisms with equal functors have equal maps of de Rham prestacks
  have hext : ∀ {S T : ClassicalPrestack k} {f g : S.toBasedCategory ⥤ᵇ T.toBasedCategory},
      f.toFunctor = g.toFunctor → deRhamMap f = deRhamMap g := fun {S T f g} h => by
    cases f; cases g; cases h; rfl
  have hiv : deRhamMap (frameSection hV) ≫ deRhamMap (frameBase G V) = 𝟙 Z.deRham :=
    (hext (f := (frameSection hV).comp (frameBase G V)) (g := BasedFunctor.id _)
      (frameSection_comp_frameBase hV)).trans rfl
  have hsq : deRhamMap a ≫ deRhamMap (frameProj G V) =
      deRhamMap prW ≫ deRhamMap (frameSection hV) ≫ deRhamMap (frameProj G V) :=
    hext (f := a.comp (frameProj G V)) (g := prW.comp iπ) rfl
  refine ⟨(framed G V).deRham, (frameBundle G V).deRham, W.deRham, deRhamMap (frameProj G V), hπ,
    deRhamMap prW, deRhamMap (frameSection hV), deRhamMap (framedBase G V),
    deRhamMap (restrictPointsι X _ _), deRhamMap a, deRhamMap cW, hpr, ?_, hiv, hsq, ?_, ?_, ?_,
    isEquivalence_pullback_deRhamMap _ fun R _ => isEquivalence_inducedFunctor_frameSection hV R,
    isEquivalence_pullback_framed G V hd hV⟩
  · rfl
  · refine Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (b := frameProj G V) (s := iπ)
        (isPullback_nerveMap_elementsMap (T := iπ.toFunctor)
          (F := (framedProperty G V).ι ⋙ frames G V) η) ?_) hsq
    exact hsq
  · exact Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap_toPoint (t := cW) (a := prW)
        (isPullback_nerveMap_elementsMap (Iso.refl (Z.p ⋙ A))))
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Prestack.Hom.points_proj (deRhamMap cW)).trans
          (Prestack.Hom.points_proj (deRhamMap prW)).symm)))
  · intro z
    have hQ : IsPullback (ClassicalPrestack.pointsMap act) (ClassicalPrestack.pointsMap prQ)
      (ClassicalPrestack.pointsMap (frameProj G V))
        (ClassicalPrestack.pointsMap (frameProj G V)) := isPullback_nerveMap_elementsMap ηP
    have hcQ : IsPullback (ClassicalPrestack.pointsMap cQ) (ClassicalPrestack.pointsMap prQ)
      (ofFunctor A).pointsProjection
        (frameBundle G V).pointsProjection :=
      isPullback_nerveMap_elementsMap (Iso.refl ((frameBundle G V).p ⋙ A))
    obtain ⟨φ⟩ := (nerveEquiv ((deRhamPoints (framed G V)).app _ z.1.1) :
      (framedProperty G V).FullSubcategory).property
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
      ((isPullback_deRhamPoints (frameProj G V)).map ((evaluation _ _).obj (op ⦋0⦌)))
      (show (frameBundle G V).points _⦋0⦌ from nerveEquiv.symm (⟨_, φ⟩ : (frameBundle G V).obj))
      z.1.1 (ComposableArrows.ext₀ rfl)
    exact Prestack.exists_isPullback_pointSlice hπ
      (isPullback_points_deRhamMap hQ
        (hext (f := act.comp (frameProj G V)) (g := prQ.comp (frameProj G V)) rfl))
      (isPullback_points_deRhamMap_toPoint hcQ) z.1.1 hp

end ClassicalPrestack

end SatakeTheory.RankOne.DerivedGeometry

end
