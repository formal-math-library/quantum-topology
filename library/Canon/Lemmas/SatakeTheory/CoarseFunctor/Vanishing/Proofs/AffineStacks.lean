import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SpecEquivalence
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.ReducedTargets
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedRestriction
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Stacks of affine schemes over de Rham prestacks

A point of a scheme over an algebra of finite type is a dg point of the stack of the scheme, whose
image in the de Rham prestack is the restriction to the reduction.  The stack of an affine scheme
has an initial dg point.  If the scheme is reduced, the image of this point in the de Rham prestack
is the identity of the scheme.  An affine prestack with a map to a prestack with discrete points is
determined by the image of its initial dg point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isPointwiseEquivalence_comp_eq`
* `SatakeTheory.CoarseFunctor.exists_dgPoint_schemeStack`
* `SatakeTheory.CoarseFunctor.exists_isStronglyInitial_schemeStack`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.DeRhamLine (finiteTypeAlgebras)
open LanglandsTheory.CrystalPoint (dgPoint finiteTypePoints ofReductionPoint schemePrestack
  toDgPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- Prestacks with initial dg points over one with discrete points are equivalent over it when
these dg points have the same image. -/
theorem exists_isPointwiseEquivalence_comp_eq {U V T : Prestack k}
    (hT : IsDiscreteLeftFibration T.proj) {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {z : (dgPoints V : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    {d : U ⟶ T} {c : V ⟶ T} (h : (dgPointsMap d).app _ y = (dgPointsMap c).app _ z) :
    ∃ g : U ⟶ V, IsPointwiseEquivalence g ∧ g ≫ c = d := by
  have h₁ : (Hom.points d).app _ y.1.1 = (Hom.points c).app _ z.1.1 :=
    congrArg (fun t => t.1.1) h
  have h₂ : y.1.2 = z.1.2 := congrArg (fun t => t.1.2) h
  have := animatedAlgebras.quasicategory k
  have (Y : Prestack k) : Quasicategory Y.points :=
    have := Y.2.innerFibration
    SSet.quasicategory_of_innerFibration Y.proj
  have hu : IsStronglyInitial y.1.1 :=
    (AnimatedEquivalence.isEquivalence_dgPoints_fst U).isStronglyInitial_app hy
  have hv : IsStronglyInitial z.1.1 :=
    (AnimatedEquivalence.isEquivalence_dgPoints_fst V).isStronglyInitial_app hz
  have hp : V.proj.app _ z.1.1 = U.proj.app _ y.1.1 :=
    z.2.trans ((congrArg ((toAnimated k).app _) h₂.symm).trans y.2.symm)
  obtain ⟨m, hm, hmy⟩ :=
    SSet.leftFibrations.exists_map_of_isStronglyInitial V.property U.proj hu _ hp
  let g : U ⟶ V := ObjectProperty.homMk (Over.homMk m hm)
  refine ⟨g, isPointwiseEquivalence_of_isStronglyInitial g hu (hmy.symm ▸ hv),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hT.hom_ext_of_isStronglyInitial hu ?_ ?_))⟩
  · change (m ≫ Hom.points c) ≫ T.proj = Hom.points d ≫ T.proj
    rw [Category.assoc, Hom.points_proj, Hom.points_proj, hm]
  · exact (congrArg ((Hom.points c).app _) hmy).trans h₁.symm

variable {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y)) {W : Over (Spec (CommRingCat.of k))}

include hθ in
/-- An isomorphism from a spectrum is an initial point of the stack of a scheme. -/
theorem isStronglyInitial_schemeStack {A : CommAlgCat.{u} k}
    (x : (algSpec (CommRingCat.of k)).obj (op A) ⟶ W) [IsIso x] :
    IsStronglyInitial ((θ.app W).left.app (op ⦋0⦌) (nerveEquiv.symm
      (((Scheme.schemePoints (CommRingCat.of k)).obj W).elementsMk A x))) := by
  have := animatedAlgebras.quasicategory k
  have (Y : Prestack k) : Quasicategory Y.points :=
    have := Y.2.innerFibration
    SSet.quasicategory_of_innerFibration Y.proj
  let S : Over (Spec (CommRingCat.of k)) := (algSpec (CommRingCat.of k)).obj (op A)
  obtain ⟨ε, hε, hid⟩ := exists_isEquivalence_spec A (AnimatedEquivalence.isDerivedStack_spec _)
    (θ.app S) (hθ S)
  have h₀ : IsStronglyInitial ((θ.app S).left.app (op ⦋0⦌) (specOrdinaryPoint A)) :=
    hid ▸ hε.isStronglyInitial_app (HomInitial.isStronglyInitial_identity _)
  have : IsIso (Hom.points (F.map x)) :=
    inferInstanceAs (IsIso ((F ⋙ ObjectProperty.ι _ ⋙ Over.forget _).map x))
  have h₁ := (isEquivalence_of_isIso_map (Hom.points (F.map x))).isStronglyInitial_app h₀
  have h₂ : (schemeOrdinaryPoints k).map x ≫ θ.app W = θ.app S ≫ (F.map x).hom := θ.naturality x
  refine (congrArg IsStronglyInitial ?_).mp h₁
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left h₂)
    (op ⦋0⦌)) (specOrdinaryPoint A)).symm.trans ?_
  exact congrArg ((θ.app W).left.app (op ⦋0⦌)) (ComposableArrows.ext₀ (congrArg
    (((Scheme.schemePoints (CommRingCat.of k)).obj W).elementsMk A) (Category.id_comp x)))

include hθ in
/-- **Points of a scheme over algebras of finite type** are dg points of the stack, whose images in
the de Rham prestack are their restrictions to the reductions. -/
theorem exists_dgPoint_schemeStack {s : F.obj W ⟶ deRham (F.obj W)} (hs : IsToDeRham s)
    {φ : deRham (F.obj W) ⟶ (schemePrestack W).deRham}
    (hφ : ReductionPoint.toDgPoints (θ.app W) ≫ dgPointsMap φ = finiteTypePoints W)
    (z : ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj W).Elements) :
    ∃ (y : (dgPoints (F.obj W) : SSet.{u + 1}) _⦋0⦌) (e : Edge ((θ.app W).left.app (op ⦋0⦌)
        (nerveEquiv.symm (((Scheme.schemePoints (CommRingCat.of k)).obj W).elementsMk z.1.obj
          z.2))) y.1.1), Nonempty e.InvStruct ∧ (dgPointsMap (s ≫ φ)).app _ y =
            dgPoint ((ofReductionPoint W).obj ((toReductionPoint W).obj z)) := by
  have ev {A B : SSet.{u + 1}} {f g : A ⟶ B} (h : f = g) (a : A _⦋0⦌) : f.app _ a = g.app _ a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a
  -- the points of the stack, as dg points
  let P : ObjectProperty (Over (Spec (CommRingCat.of k))) := ⊤
  let F' : P.FullSubcategory ⥤ Prestack k := P.ι ⋙ F
  let η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F' ⋙ ObjectProperty.ι _ := Functor.whiskerLeft P.ι θ
  let X : P.FullSubcategory := ⟨W, trivial⟩
  obtain ⟨D⟩ := DiscreteHomotopy.nonempty k
  have hsrc := liftedPoints.trivialFibrations_source D F' η X
  obtain ⟨σ, hσ, -⟩ := exists_section_of_hasLiftingProperty_boundary
    (pointwiseLifts.source : (liftsAt D F' η X : SSet.{u + 1}) ⟶ _) fun n =>
      hsrc _ (MorphismProperty.monomorphisms.infer_property _)
  let i : nerve ((finiteTypeAlgebras k).ι ⋙
      (Scheme.schemePoints (CommRingCat.of k)).obj W).Elements ⟶ _ :=
    nerveMap (elementsBaseMap (finiteTypeAlgebras k).ι
      ((Scheme.schemePoints (CommRingCat.of k)).obj W))
  have hi : (i ≫ σ) ≫ pointwiseLifts.source = i :=
    (Category.assoc i σ _).trans ((congrArg (i ≫ ·) hσ).trans (Category.comp_id i))
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_reductionPoints D F' η (X := X) hs
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ W)) hi
  let L : (liftsAt D F' η X : SSet.{u + 1}) _⦋0⦌ := (i ≫ σ).app (op ⦋0⦌) (nerveEquiv.symm z)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (F.obj W).points :=
    have := (F.obj W).2.innerFibration
    SSet.quasicategory_of_innerFibration (F.obj W).proj
  obtain ⟨e, he⟩ := AreNaturallyEquivalent.exists_edge (X := (F.obj W).points)
    (liftedPoints.areNaturallyEquivalent_target D F' η X) L
  have key {a b c : (F.obj W).points _⦋0⦌} (h : b = a) (e : Edge a c) (I : Nonempty e.InvStruct) :
      ∃ e' : Edge b c, Nonempty e'.InvStruct := by
    subst h
    exact ⟨e, I⟩
  obtain ⟨e', I⟩ := key (congrArg ((θ.app W).left.app (op ⦋0⦌))
    (Eq.trans (ComposableArrows.ext₀ rfl) (ev hi (nerveEquiv.symm z)).symm)) e he.nonempty_invStruct
  refine ⟨(liftedPoints.toDgPointsAt D F' η X).app _ L, e', I, ?_⟩
  have hT : IsDiscreteLeftFibration (dgPoints.algebra (schemePrestack W).deRham) :=
    (isDiscreteLeftFibration_functorDeRham _).of_isPullback (isPullback_dgPoints _)
  have e := hT.eq_fst_comp_of_homotopy (H ≫ dgPointsMap φ)
    ((Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (dgPointsMap_algebra φ)).trans hH))
  have e' : ι₁ ≫ H ≫ dgPointsMap φ = ι₀ ≫ H ≫ dgPointsMap φ :=
    (congrArg (ι₁ ≫ ·) e).trans (SSet.ι₁_fst_assoc _ _)
  refine (ev (dgPointsMap_comp s φ) _).trans ?_
  refine (congrArg ((dgPointsMap φ).app (op ⦋0⦌)) (ev hH₀ (nerveEquiv.symm z)).symm).trans ?_
  refine (ev e' (nerveEquiv.symm z)).symm.trans ?_
  refine (congrArg ((dgPointsMap φ).app (op ⦋0⦌)) (ev hH₁ (nerveEquiv.symm z))).trans ?_
  exact (ev hφ _).trans (congrArg ((toDgPoints (schemePrestack W)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl))

omit [CharZero k] in
/-- A point of a scheme in the reduction of a reduced algebra is one in the algebra. -/
theorem exists_toReductionPoint_eq (p : ReductionPoint W) [_root_.IsReduced p.1.obj] :
    ∃ i : (algSpec (CommRingCat.of k)).obj (op p.1.obj) ≅
        (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj p.1.obj)),
      (toReductionPoint W).obj ⟨p.1, i.hom ≫ p.2⟩ = p := by
  let r := (CommAlgCat.toReduction.{u} k).app p.1.obj
  have : IsIso r := (CommAlgCat.isoMk (AlgEquiv.ofBijective r.hom
    ⟨fun a b hab => sub_eq_zero.1 (nilradical_eq_zero p.1.obj ▸
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := nilradical p.1.obj) a b).1 hab :
        a - b ∈ (0 : Ideal p.1.obj)), Ideal.Quotient.mk_surjective⟩)).isIso_hom
  let i := (algSpec (CommRingCat.of k)).mapIso (asIso r).op
  exact ⟨i.symm, Sigma.ext rfl (heq_of_eq (i.hom_inv_id_assoc p.2))⟩

include hθ in
/-- **The stack of a reduced affine scheme** has an initial dg point, whose image in the de Rham
prestack is the identity of the scheme. -/
theorem exists_isStronglyInitial_schemeStack {s : F.obj W ⟶ deRham (F.obj W)} (hs : IsToDeRham s)
    {φ : deRham (F.obj W) ⟶ (schemePrestack W).deRham}
    (hφ : ReductionPoint.toDgPoints (θ.app W) ≫ dgPointsMap φ = finiteTypePoints W)
    (p : ReductionPoint W) [_root_.IsReduced p.1.obj] [IsIso p.2] :
    ∃ y : (dgPoints (F.obj W) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y ∧
      (dgPointsMap (s ≫ φ)).app _ y = dgPoint ((ofReductionPoint W).obj p) := by
  obtain ⟨i, hi⟩ := exists_toReductionPoint_eq p
  have : IsIso (i.hom ≫ p.2) := IsIso.comp_isIso' inferInstance ‹IsIso p.2›
  obtain ⟨y, e, ⟨I⟩, hy⟩ := exists_dgPoint_schemeStack hθ hs hφ ⟨p.1, i.hom ≫ p.2⟩
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (F.obj W).points :=
    have := (F.obj W).2.innerFibration
    SSet.quasicategory_of_innerFibration (F.obj W).proj
  exact ⟨y, (AnimatedEquivalence.isEquivalence_dgPoints_fst (F.obj W)).isStronglyInitial_of_app
    (IsStronglyInitial.of_invStruct (X := (F.obj W).points)
      (isStronglyInitial_schemeStack hθ (i.hom ≫ p.2)) I),
    hy.trans (congrArg (fun q => dgPoint ((ofReductionPoint W).obj q)) hi)⟩

end SatakeTheory.CoarseFunctor

end
