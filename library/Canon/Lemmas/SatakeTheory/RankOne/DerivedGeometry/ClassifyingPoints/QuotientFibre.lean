import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Trivialised
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangedDiagram
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalPullbackTriples
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality

/-!
# The fibre of a quotient stack over the trivial torsor

Let `G = Spec H` act on a functor `F`, let `η` go from the points of `pt/G` to a stack `S`, let
`η'` be universal from the points of `[F/G]` to a stack `W`, and let `φ : W ⟶ S` be a left
fibration compatible with them.  Suppose that for each algebra `R` the two arrows from the
trivial torsors over `k` and over `R` to the one over `R ⊗ H` are initial over the torsor over `R`
among the pairs of an arrow out of the trivial torsor over `k` and an arrow with the same end: the
loops of `S` at the trivial torsor are `G`.  Then the points of `F`, sent to their images in `W`
with the identity trivialisation, map universally to the fibre of `φ` over the trivial torsor.

## Main definitions and results

* `DerivedGeometry.torsorArrows`: the pairs of arrows of trivial torsors, in `S`.
* `DerivedGeometry.quotientFibreMap`: the map to the fibre.
* `DerivedGeometry.isDerivedStack_pullback`: a strict fibre product of stacks is a stack.
* `DerivedGeometry.isUniversalMapTo_quotientFibreMap`: it is universal.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization SSet.ArrowRetraction
open InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne

/-- The homotopy of an equality of functors is stationary. -/
theorem InfinityCat.nerveHomotopy_eqToHom_left {J D : Type (u + 1)} [Category.{u} J]
    [Category.{u} D] {F G : J ⥤ D} (h : F = G) :
    InfinityCat.nerveHomotopy (eqToHom h) = fst (nerve J) Δ[1] ≫ nerveMap F := by
  subst h
  exact nerveHomotopy_id F

/-- A natural transformation between equal functors whose members are identities. -/
theorem InfinityCat.eq_eqToHom_of_app {J D : Type*} [Category J] [Category D] {F G : J ⥤ D}
    (α : F ⟶ G) (h : F = G) (hα : ∀ y, α.app y = eqToHom (Functor.congr_obj h y)) :
    α = eqToHom h := by
  subst h
  ext y
  exact hα y

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The strict fibre product of a stack along a left fibration of stacks is a stack. -/
theorem isDerivedStack_pullback {W S : Over (animatedAlgebras k)} (φ : W ⟶ S)
    (hφ : leftFibrations φ.left) (hW : IsDerivedStack W) (hS : IsDerivedStack S)
    {X : SSet.{u + 1}} (p : X ⟶ S.left) (hp : leftFibrations p)
    (hX : IsDerivedStack (Over.mk (p ≫ S.hom))) :
    IsDerivedStack (Over.mk (pullback.snd φ.left p ≫ p ≫ S.hom)) := by
  have := animatedAlgebras.quasicategory k
  have hsnd : leftFibrations (pullback.snd φ.left p) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback φ.left p) hφ
  have hP : leftFibrations (pullback.snd φ.left p ≫ p ≫ S.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hsnd
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp hS.1)
  let f : Over.mk (pullback.snd φ.left p ≫ p ≫ S.hom) ⟶ Over.mk (p ≫ S.hom) :=
    Over.homMk (pullback.snd φ.left p) rfl
  refine (isDerivedStack_iff hP).2 fun c => isLocalAlong_of_restricts hP ?_
  refine Restricts.of_lifts f hsnd
    ((isLocalAlong_iff_restricts c.inclusion hX.1).1 ((isDerivedStack_iff hX.1).1 hX c)) fun b => ?_
  let b' : c.cone ⟶ S := Over.homMk (b.left ≫ p) ((Category.assoc _ _ _).trans (Over.w b))
  have hlift := Restricts.lift hW.1 hS.1 φ hφ
    ((isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c))
    ((isLocalAlong_iff_restricts c.inclusion hS.1).1 ((isDerivedStack_iff hS.1).1 hS c)) b'
  refine (restricts_over_pullback_iff (W := Over.mk φ.left) (p := p) _).2
    (Restricts.of_arrowIso ?_ hlift)
  exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp [b']))
    (Over.isoMk (Iso.refl _) (by simp [b'])) (by ext1; simp)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {S W : Over (animatedAlgebras k)}
  (η : classifyingPoints k H ⟶ S)

/-- The arrow of trivial torsors of a triple, in `S`. -/
def torsorArrow {J : Type (u + 1)} [Category.{u} J] (L : J ⥤ TrivialTorsors k H) :
    nerve (Comma L (Translation.forgetPoint k H)) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj S.left :=
  toArrows (InfinityCat.nerveHomotopy (Comma.natTrans L (Translation.forgetPoint k H)) ≫ η.left)

/-- The arrow starts at the first torsor. -/
theorem torsorArrow_source {J : Type (u + 1)} [Category.{u} J] (L : J ⥤ TrivialTorsors k H) :
    torsorArrow η L ≫ source S.left =
      nerveMap (Comma.fst L (Translation.forgetPoint k H)) ≫ nerveMap L ≫ η.left := by
  rw [comp_source, torsorArrow, toHomotopy_toArrows]
  exact (ι₀_nerveHomotopy_assoc _ _).trans rfl

/-- The arrow ends at the torsor of the point of `G`. -/
theorem torsorArrow_target {J : Type (u + 1)} [Category.{u} J] (L : J ⥤ TrivialTorsors k H) :
    torsorArrow η L ≫ target S.left =
      (nerveMap (Comma.snd L (Translation.forgetPoint k H)) ≫ torsorSlice H η) ≫
        sliceEnd (torsorVertex H η) := by
  rw [comp_target, torsorArrow, toHomotopy_toArrows, Category.assoc, torsorSlice_sliceEnd]
  exact (ι₁_nerveHomotopy_assoc _ _).trans rfl

/-- The pairs of an arrow out of the trivial torsor over the ground ring and an arrow with the same
end, of maps of trivial torsors to points of `G`. -/
def torsorArrows : nerve (Comma (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H)) ⟶
    pullback (sliceEnd (torsorVertex H η)) (arrowTarget S.left) :=
  pullback.lift (nerveMap (Comma.snd _ _) ≫ torsorSlice H η) (torsorArrow η (𝟭 _))
    (torsorArrow_target η _).symm

/-- The universal pair over a trivial torsor. -/
abbrev universalPair (R : TrivialTorsors k H) :
    (nerve (Comma (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H))) _⦋0⦌ :=
  ComposableArrows.mk₀
    { left := R, right := Translation.universalObj k H R, hom := Translation.unitHom R }

variable {A : ActedFunctor (affineGroupFunctor k H)}
  {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W} (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)

/-- The trivial torsor of a point of the functor is that of its unit point. -/
theorem atlasFunctor_torsorFunctor :
    A.atlasFunctor ⋙ A.torsorFunctor = A.unitPoint ⋙ Translation.forgetPoint k H :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun y y' f => heq_of_eq
    (ActedFunctor.QuotientPoint.Hom.ext rfl
      (show (1 : (affineGroupFunctor k H).obj y'.1) =
          1 * ((affineGroupFunctor k H).map f.1 1)⁻¹ by simp))

/-- The identity trivialisation of the points of the functor, in the fibre of `φ` over the trivial
torsor. -/
def quotientFibreMap (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W) (φ : W ⟶ S)
    (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left) :
    (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶
      Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ S.hom) :=
  Over.homMk
    (pullback.lift (nerveMap A.atlasFunctor ≫ η'.left) (nerveMap A.unitPoint ≫ torsorSlice H η)
      (((Category.assoc _ _ _).trans (congrArg (nerveMap A.atlasFunctor ≫ ·) hfac)).trans
        (((Category.assoc _ _ _).trans
          (congrArg (nerveMap A.unitPoint ≫ ·) (torsorSlice_sliceEnd H η))).trans
          ((congrArg (fun F => nerveMap F ≫ η.left) atlasFunctor_torsorFunctor).symm.trans
            rfl)).symm))
    (((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (nerveMap A.unitPoint ≫ ·) (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ S.hom) (torsorSlice_sliceEnd H η))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w η))))))).trans rfl)

set_option backward.isDefEq.respectTransparency false in
include hfac in
/-- **The fibre of a quotient stack over the trivial torsor.** If the loops of `S` at the trivial
torsor are `G`, the points of `F` map universally to the fibre of `[F/G]` over it. -/
theorem isUniversalMapTo_quotientFibreMap (hS : IsDerivedStack S)
    (hη' : IsUniversalMapTo IsDerivedStack η') (hφ : leftFibrations φ.left)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫ arrowSource S.left)
      ((torsorArrows η).app _ (universalPair R))) :
    IsUniversalMapTo IsDerivedStack (quotientFibreMap η η' φ hfac) := by
  have := animatedAlgebras.quasicategory k
  have := hS.1.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let z := sliceEnd (torsorVertex H η)
  let q := η'.left ≫ φ.left
  let Q : Over S.left := Over.mk z
  let Comm : A.Trivialised ⥤ Comma (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H) :=
    { obj := fun d => { left := A.torsorFunctor.obj d.left, right := d.right, hom := d.hom }
      map := fun f => { left := A.torsorFunctor.map f.left, right := f.right, w := f.w } }
  let κ₀ : nerve A.Trivialised ⟶ arrowTriples q z :=
    triplesLift q z (nerveMap (Comma.fst _ _)) (torsorArrow η A.torsorFunctor)
      (nerveMap (Comma.snd _ _) ≫ torsorSlice H η)
      ((congrArg (nerveMap (Comma.fst A.torsorFunctor (Translation.forgetPoint k H)) ≫ ·)
        hfac).trans
        (torsorArrow_source η A.torsorFunctor).symm)
      (torsorArrow_target η _)
  let D : Over (animatedAlgebras k) :=
    Over.mk (nerveMap (Comma.snd A.torsorFunctor (Translation.forgetPoint k H) ⋙
      ActedFunctor.QuotientPoint.forget (translationAction k H)) ≫
        animatedAlgebras.ofAlgebraFunctor k)
  let κ : D ⟶ Over.mk (arrowTriples.hom q Q.hom ≫ S.hom) :=
    Over.homMk κ₀ (by
      refine ((congrArg (κ₀ ≫ ·) (Category.assoc _ _ _)).trans
        (triplesLift_end_assoc _ _ _ _ _ _ _ _)).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg
        (nerveMap (Comma.snd A.torsorFunctor (Translation.forgetPoint k H)) ≫ ·)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.hom) (torsorSlice_sliceEnd H η))).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w η)))))).trans rfl)
  have κp : κ₀ ≫ triplePoint q z = nerveMap (Comma.fst A.torsorFunctor
    (Translation.forgetPoint k H)) := triplesLift_point _ _ _ _ _ _ _
  have κa : κ₀ ≫ tripleArrow q z = torsorArrow η A.torsorFunctor :=
    triplesLift_arrow _ _ _ _ _ _ _
  have κe : κ₀ ≫ tripleEnd q z =
      nerveMap (Comma.snd A.torsorFunctor (Translation.forgetPoint k H)) ≫ torsorSlice H η :=
    triplesLift_end _ _ _ _ _ _ _
  let u : nerve A.QuotientPoint ⟶ D.left := nerveMap A.trivialise
  have hu : (u ≫ κ.left) ≫ triplePoint q Q.hom = 𝟙 _ :=
    ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) κp)).trans
      ((congrArg nerveMap A.trivialise_fst).trans rfl)
  let toPairs : arrowTriples q z ⟶ pullback z (arrowTarget S.left) :=
    pullback.lift (tripleEnd q z) (tripleArrow q z) (tripleArrow_comp q z).symm
  have sq : IsPullback toPairs (triplePoint q z)
      (pullback.snd z (arrowTarget S.left) ≫ arrowSource S.left) q := by
    have sq' : IsPullback toPairs (pullback.fst _ _) (pullback.snd z (arrowTarget S.left))
        (pullback.snd q (source S.left)) := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback z (arrowTarget S.left))
      rw [pullback.lift_fst]
      exact (IsPullback.of_hasPullback (pullback.snd q (source S.left) ≫ target S.left) z).flip
    exact sq'.paste_vert (IsPullback.of_hasPullback q (source S.left)).flip
  have hpairs : κ₀ ≫ toPairs = nerveMap Comm ≫ torsorArrows η := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, κe, torsorArrows, Category.assoc, pullback.lift_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd, κa, torsorArrows, Category.assoc,
        pullback.lift_snd]
      refine toHomotopy_injective ?_
      rw [toHomotopy_comp, torsorArrow, torsorArrow, toHomotopy_toArrows, toHomotopy_toArrows]
      exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left)
        (whiskerRight_nerveMap_comp_nerveHomotopy Comm
          (Comma.natTrans (𝟭 (TrivialTorsors k H)) (Translation.forgetPoint k H))))).trans rfl).symm
  have hinit : ∀ a, IsInitialOver (triplePoint q Q.hom) ((u ≫ κ.left).app _ a) := fun a => by
    obtain ⟨t, rfl⟩ : ∃ t, a = ComposableArrows.mk₀ t := ⟨_, ComposableArrows.ext₀ rfl⟩
    refine isInitialOver_of_isPullback sq ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (u ≫= hpairs) (op ⦋0⦌))
      (ComposableArrows.mk₀ t)
    refine (congrArg (IsInitialOver _) (e.trans (congrArg ((torsorArrows η).app _) ?_))).mpr
      (hloop (A.torsorFunctor.obj t))
    exact ComposableArrows.ext₀ rfl
  let E := (ClassicalPrestack.ofFunctor A.space).animatedPoints
  let c : E ⟶ D := Over.homMk (nerveMap A.constantTriple) rfl
  refine isUniversalMapTo_pullback_of_triples (η := η') (Q := Q) φ hφ hS.1
    (leftFibrations_sliceEnd _)
    (hη'.2.2 S hS.1 hS) (fun V _ hV => hη'.2.2 _ (hM V hV).1 (hM V hV)) κ u hu hinit
    (fun V hV => isLocalAlong_nerveMap_of_adjunction A.trivialiseAdjunction D.hom hV) c
    (fun V hV => ?_)
    (isDerivedStack_pullback φ hφ ⟨hη'.1, hη'.2.1.2⟩ hS z (leftFibrations_sliceEnd _)
      (isDerivedStack_slice_torsorVertex H η hS.1 hk)) _ ?_
  · let r : D ⟶ E := Over.homMk (nerveMap A.untwist) rfl
    have hr : IsLocalAlong r V :=
      isLocalAlong_nerveMap_of_adjunction A.untwistAdjunction E.hom hV
    refine IsLocalAlong.of_comp_right hr ?_
    have hcr : c ≫ r = 𝟙 E := Over.OverMorphism.ext
      ((show nerveMap A.constantTriple ≫ nerveMap A.untwist = _ from
        congrArg nerveMap A.constantTriple_untwist).trans rfl)
    rw [hcr]
    exact isLocalAlong_of_isIso hV _
  · have cp : constTriple φ.left z ≫ triplePoint φ.left z = pullback.fst _ _ := by
      rw [constTriple, pullback.lift_fst_assoc, pullback.lift_fst]
    have ca : constTriple φ.left z ≫ tripleArrow φ.left z =
        (pullback.fst _ _ ≫ φ.left) ≫ ArrowRetraction.constArrow S.left := by
      rw [constTriple, pullback.lift_fst_assoc, pullback.lift_snd, Category.assoc]
    have ce : constTriple φ.left z ≫ tripleEnd φ.left z = pullback.snd _ _ := by
      rw [constTriple, pullback.lift_snd]
    let j := arrowTriplesMap η'.left (rfl : η'.left ≫ φ.left = q) z
    let e := pullback.lift (f := φ.left) (g := z) (nerveMap A.atlasFunctor ≫ η'.left)
      (nerveMap A.unitPoint ≫ torsorSlice H η)
      (Over.Hom.left (quotientFibreMap η η' φ hfac) ≫= pullback.condition |> fun h =>
        ((pullback.lift_fst_assoc _ _ _ _).symm.trans h).trans (pullback.lift_snd_assoc _ _ _ _))
    change nerveMap A.constantTriple ≫ κ₀ ≫ j = e ≫ constTriple φ.left z
    apply triples_ext
    · simp only [Category.assoc]
      refine (congrArg (fun f => nerveMap A.constantTriple ≫ κ₀ ≫ f)
        (arrowTriplesMap_point _ _ _)).trans ?_
      refine (congrArg (nerveMap A.constantTriple ≫ ·)
        ((Category.assoc _ _ _).symm.trans (κp =≫ η'.left))).trans ?_
      refine Eq.trans ?_ (congrArg (e ≫ ·) cp).symm
      exact Eq.trans rfl (pullback.lift_fst _ _ _).symm
    · simp only [Category.assoc]
      refine (congrArg (fun f => nerveMap A.constantTriple ≫ κ₀ ≫ f)
        (arrowTriplesMap_arrow _ _ _)).trans ?_
      refine (congrArg (nerveMap A.constantTriple ≫ ·) κa).trans ?_
      refine Eq.trans ?_ (congrArg (e ≫ ·) ca).symm
      refine toHomotopy_injective ?_
      rw [toHomotopy_comp, torsorArrow, toHomotopy_toArrows, ← Category.assoc e,
        toHomotopy_comp_constArrow]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left)
        (whiskerRight_nerveMap_comp_nerveHomotopy A.constantTriple
          (Comma.natTrans A.torsorFunctor (Translation.forgetPoint k H))))).trans ?_
      have he : Functor.whiskerLeft A.constantTriple
          (Comma.natTrans A.torsorFunctor (Translation.forgetPoint k H)) =
            eqToHom atlasFunctor_torsorFunctor :=
        InfinityCat.eq_eqToHom_of_app _ _ fun y => rfl
      refine (congrArg (InfinityCat.nerveHomotopy · ≫ η.left) he).trans ?_
      rw [InfinityCat.nerveHomotopy_eqToHom_left]
      refine (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
      refine Eq.trans ?_ (congrArg (· ≫ φ.left) (pullback.lift_fst _ _ _)).symm |>.trans
        (Category.assoc _ _ _)
      exact (congrArg (nerveMap A.atlasFunctor ≫ ·) hfac.symm).trans (Category.assoc _ _ _).symm
    · simp only [Category.assoc]
      refine (congrArg (fun f => nerveMap A.constantTriple ≫ κ₀ ≫ f)
        (arrowTriplesMap_end _ _ _)).trans ?_
      refine (congrArg (nerveMap A.constantTriple ≫ ·) κe).trans ?_
      refine Eq.trans ?_ (congrArg (e ≫ ·) ce).symm
      exact Eq.trans rfl (pullback.lift_snd _ _ _).symm

end SatakeTheory.RankOne.DerivedGeometry
