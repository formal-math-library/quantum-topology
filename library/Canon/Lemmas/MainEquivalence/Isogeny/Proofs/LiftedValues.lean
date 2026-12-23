import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddleBijective
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ArrowValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ImageArrows

/-!
# Universal values pull back along functors whose points embed

Let a functor between categories cofibred in groupoids over operations and algebras map the objects
over an operation to the objects of the other category whose image under a map of operations has an
object over it.  If maps of crystals out of the value of a section on these objects are the maps of
the pullbacks, then the pullback of the section has a universal value over this map of operations
when the section has.

## Main results

* `MainEquivalence.PointArrows.isUniversalOver_imagePath`: values on objects with an isomorphism
  from their image.
* `MainEquivalence.PointArrows.isUniversalOver_liftedPath`: values on objects whose image has an
  object over it.
* `MainEquivalence.PointArrows.isUniversalValue_comp_map_of_comp`: values of the pullback.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  fiberProductMap deRhamMap)

noncomputable section

namespace MainEquivalence.PointArrows

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {n : ℕ} {τ : ComposableArrows O n} {x y : SubOperation π τ} (f : x ⟶ y)

/-- The paths to images, for the objects with an isomorphism from their image. -/
abbrev imagePath := (imageArrows hlift hfac ((SubOperation.toOperation τ).map f)).partPath hc hlift
  hfac hW (imageArrows_endAt_zero hlift hfac _) (imageArrows_endAt_one hlift hfac _)

variable {f} [CharZero k]

/-- **The value of a section on the objects with an isomorphism from their image** is universal
when the value over this map of parts is. -/
theorem isUniversalOver_imagePath {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) τ ⟶
      moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) τ s) {m : FinPtd.{u + 1}}
    {ψ : (SubOperation.toFinPtd τ).obj y ⟶ m} (hu : IsUniversalValue hs f ψ) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) _) (PartSections.index _ _ _ y)
      (sectionsFunctor (moduleFamilyProj k) (imagePath hlift hfac hc hW f).target
        (imagePath hlift hfac hc hW f).target_base) ((SubOperation.toFinPtd τ).map f) ψ
      ((imagePath hlift hfac hc hW f).valueHom hs) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let F := operationTransport p hlift hfac ((SubOperation.toOperation τ).map f)
  have := isEquivalence_sectionsFunctor_dgPointsMap (deRhamMap (toImagePoints F))
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (toImagePoints F)
      fun R _ => isEquivalence_fiber_toImagePoints F R)
  refine isUniversalOver_valueHom hs _ (fibreSpaceIso hlift hfac hc hW _)
    (fibreSpaceIso_hom_base hlift hfac hc hW _)
    (κ := Prestack.dgPointsMap (deRhamMap (toImagePoints F))) (Prestack.dgPointsMap_algebra _)
    (T := imageTransport hc hlift hfac hW f) ?_ (hu.forall_transport hs
      (isCoCartesianFamily_moduleFamilyProj k).1 (leftFibrations_dgLift hW) _)
  refine (path_precomp _ hc (toImagePoints F)).trans ?_
  refine (congrArg (fun S : PointArrows p _ _ => S.path hc)
    (precomp_toImagePoints hlift hfac _)).trans ?_
  exact (hom_inv_whiskerRight_assoc (fibreSpaceIso hlift hfac hc hW _) Δ[1] _).symm

/-- Pullback of tuples of sheaves is bijective on arrows over a map into one point where pullback of
sheaves is on the arrows from the product. -/
theorem existsUnique_lift_of_sheafPullback' {Z W : Prestack k} (φ : Z ⟶ W)
    {x b : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra W)} {c d : FinPtd.{u + 1}}
    (hd : d = FinPtd.of 1) {ψ : c ⟶ d}
    (hbij : ∀ (M N : Prestack.qcohHo.obj (op W)) (v : x ⟶ ((toSheafColours W).obj M).1),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift (ψ ≫ eqToHom hd) v →
        Function.Bijective ((Prestack.sheafPullback φ).map : (M ⟶ N) → _))
    (g : (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ)).obj x ⟶ (sectionsFunctor (moduleFamilyProj k)
          (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ)).obj b)
    (hg : (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra Z)).IsHomLift ψ g) :
    ∃! r : x ⟶ b, (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧
      (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ)).map r = g := by
  subst hd
  exact existsUnique_lift_of_sheafPullback φ (fun M N v hv hv' _ =>
    hbij M N v hv ((Category.comp_id ψ).symm ▸ hv')) g hg

/-- A functor on an arrow followed by an identification of its end. -/
theorem map_comp_eqToHom_heq {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {x y z : A}
    (v : x ⟶ y) (e : y = z) : F.map (v ≫ eqToHom e) ≍ F.map v := by
  subst e
  simp

section Functor

variable {C' : Type (u + 1)} [Category.{u} C'] {p' : C' ⥤ Operation π × CommAlgCat.{u} k}
  (hlift' : ∀ (a : C') {d : Operation π × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {W' : SSet.{u + 1}} {ω' : W' ⟶ nerve (Operation π)} {a' : W' ⟶ animatedAlgebras k}
  {c' : W' ⟶ nerve C'}
  (hc' : IsPullback c' (lift ω' a')
    (lift (smallNerveMap (p' ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p' ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW' : SSet.leftFibrations (lift ω' a'))
  (R : C ⥤ C') (hR : R ⋙ p' = p) {g : W ⟶ W'} (hgc : g ≫ c' = c ≫ nerveMap R)
  {G : pullback a (toAnimated k) ⟶ pullback a' (toAnimated k)}
  (hG : G ≫ pullback.fst a' (toAnimated k) = pullback.fst a (toAnimated k) ≫ g)
  (hGω : G ≫ pullback.fst a' (toAnimated k) ≫ ω' = pullback.fst a (toAnimated k) ≫ ω)
  (hGa : G ≫ pullback.snd a' (toAnimated k) = pullback.snd a (toAnimated k))

/-- The paths to images, for the objects whose image has an object of the first category over
it. -/
abbrev liftedPath (f : x ⟶ y) :=
  ((imageArrows hlift' hfac' ((SubOperation.toOperation τ).map f)).precomp
    (toImage _ (fibreMap hlift hfac hlift' hfac' R hR
      ((SubOperation.toOperation τ).obj y)))).partPath hc' hlift' hfac' hW'
        (precomp_endAt _ _ (imageArrows_endAt_zero hlift' hfac' _))
        (precomp_endAt _ _ (imageArrows_endAt_one hlift' hfac' _))

variable (hU : Prestack.IsUniversallyLeftAdjointable (deRhamMap
    (operationTransport p' hlift' hfac' ((SubOperation.toOperation τ).map f))))
  (hy : (SubOperation.toFinPtd τ).obj y = FinPtd.of 1)
  {s : partPoints (pullback.fst a' (toAnimated k) ≫ ω') τ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k) τ s)

/-- The objects of the first category over the images. -/
abbrev liftedEnd (f : x ⟶ y) : (Prestack.dgPoints (fiberProduct (operationTransport p' hlift' hfac'
      ((SubOperation.toOperation τ).map f)) (fibreMap hlift hfac hlift' hfac' R hR
        ((SubOperation.toOperation τ).obj y))).deRham : SSet.{u + 1}) ⟶
    partSpace (pullback.fst a (toAnimated k) ≫ ω) y :=
  Prestack.dgPointsMap (deRhamMap (fiberProductSnd _ _)) ≫ (fibreSpaceIso hlift hfac hc hW _).hom

omit [CharZero k] in
/-- They lie over the algebras of the images. -/
theorem liftedEnd_base (f : x ⟶ y) :
    liftedEnd hlift hfac hc hW hlift' hfac' R hR f ≫
      partSpace.base _ (pullback.snd a (toAnimated k)) y = Prestack.dgPoints.algebra _ := by
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) (fibreSpaceIso_hom_base hlift hfac hc hW _)).trans
    (Prestack.dgPointsMap_algebra _)

include hgc hG hU hy in
/-- **The value of a section on the objects whose image has an object over it.** -/
theorem isUniversalOver_liftedPath (hu : IsUniversalValue hs f (𝟙 _))
    {θ : (sectionsFunctor (moduleFamilyProj k) _
        (liftedPath hlift hfac hlift' hfac' hc' hW' R hR f).source_base).obj (valueObj hs x) ⟶
      (sectionsFunctor (moduleFamilyProj k) _ (liftedEnd_base hlift hfac hc hW hlift' hfac' R hR
        f)).obj (valueObj (hs.comp_map (moduleFamilyProj k) G hGω hGa) y)}
    (hθ : θ ≍ (liftedPath hlift hfac hlift' hfac' hc' hW' R hR f).valueHom hs) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) _) (PartSections.index _ _ _ y)
      (sectionsFunctor (moduleFamilyProj k) _ (liftedEnd_base hlift hfac hc hW hlift' hfac' R hR
        f)) ((SubOperation.toFinPtd τ).map f) (𝟙 _) θ := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let F := operationTransport p' hlift' hfac' ((SubOperation.toOperation τ).map f)
  let U := fibreMap hlift hfac hlift' hfac' R hR ((SubOperation.toOperation τ).obj y)
  have hw₁ : deRhamMap (toImage F U) ≫ deRhamMap (fiberProductSnd F _) =
      deRhamMap (fiberProductSnd F U) ≫ deRhamMap U := rfl
  have hl := Prestack.isPointwiseEquivalence_lift_left
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_toImage F U) hw₁) hw₁
  refine isUniversalOver_of_lift
    (isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hU (BasedFunctor.id _)) hw₁ hl hy
    (i := Iso.refl _) (Category.id_comp _) (fibreSpaceIso_hom_base hlift' hfac' hc' hW' _)
    (i' := Iso.refl _) (Category.id_comp _) (fibreSpaceIso_hom_base hlift hfac hc hW _)
    (imagePath hlift' hfac' hc' hW' f).target_base (Category.id_comp _)
    (liftedEnd_base hlift hfac hc hW hlift' hfac' R hR f) (Category.id_comp _)
    (Prestack.dgPointsMap_algebra _) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (operationPointsMap_base hGω hGa _)
    (fibreSpaceIso_hom_map hlift hfac hlift' hfac' R hR hc hW hc' hW' hgc hG hGω hGa _)
    ?_ (isUniversalOver_imagePath hlift' hfac' hc' hW' hs hu) ?_ ?_ ?_ (𝟙 _) fun i => ⟨i, rfl⟩
  · exact MainEquivalence.isHomLift_valueHom hs _
  · refine (Functor.congr_obj (sectionsFunctor_comp_eq
      (imagePath hlift' hfac' hc' hW' f).source_base (Prestack.dgPointsMap_algebra _) _ ?_)
      (valueObj hs x)).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (Prestack.dgPointsMap_comp _ _).symm
  · exact valueObj_comp_map G hGω hGa hs y
  · exact hθ.trans (PartPath.map_valueHom _ hs _ _ (path_precomp _ hc' _)).symm

include hgc hG hGa in
omit [CharZero k] in
/-- The ends of the paths are images of the objects over them. -/
theorem liftedEnd_map :
    liftedEnd hlift hfac hc hW hlift' hfac' R hR f ≫ operationPointsMap hGω _ =
      (liftedPath hlift hfac hlift' hfac' hc' hW' R hR f).target := by
  refine (Category.assoc _ _ _).trans ((congrArg (Prestack.dgPointsMap _ ≫ ·)
    (fibreSpaceIso_hom_map hlift hfac hlift' hfac' R hR hc hW hc' hW' hgc hG hGω hGa _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Prestack.dgPointsMap_comp _ _).symm)

variable {J : (operationFibre p hlift hfac ((SubOperation.toOperation τ).obj x)).toBasedCategory ⥤ᵇ
    (fiberProduct (operationTransport p' hlift' hfac' ((SubOperation.toOperation τ).map f))
      (fibreMap hlift hfac hlift' hfac' R hR ((SubOperation.toOperation τ).obj y))).toBasedCategory}
  (hJ₁ : (imageArrows hlift' hfac' ((SubOperation.toOperation τ).map f)).precomp
      (J.comp (toImage _ _)) =
    (transportArrows ((SubOperation.toOperation τ).map f) hlift hfac).map R hR)
  (hJ₂ : J.comp (fiberProductSnd _ _) =
    operationTransport p hlift hfac ((SubOperation.toOperation τ).map f))

include hJ₁ in
omit [CharZero k] in
/-- The images of objects of the first category are paths to images. -/
theorem comp_liftedPath :
    Prestack.dgPointsMap (deRhamMap J) ▷ Δ[1] ≫
      (liftedPath hlift hfac hlift' hfac' hc' hW' R hR f).path =
        ((transportArrows ((SubOperation.toOperation τ).map f) hlift hfac).map R hR).path hc' :=
  (path_precomp _ hc' J).trans (congrArg (fun S : PointArrows p' _ _ => S.path hc') hJ₁)

include hJ₂ in
omit [CharZero k] in
/-- The ends of the images of objects of the first category. -/
theorem comp_liftedEnd :
    Prestack.dgPointsMap (deRhamMap J) ≫ liftedEnd hlift hfac hc hW hlift' hfac' R hR f =
      (fibreSpaceIso hlift hfac hc hW _).hom ≫ (imageTransport hc hlift hfac hW f).target := by
  have h : deRhamMap J ≫ deRhamMap (fiberProductSnd _ _) = deRhamMap (operationTransport p hlift
      hfac ((SubOperation.toOperation τ).map f)) :=
    (deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap hJ₂)
  refine Eq.trans ?_ ((fibreSpaceIso hlift hfac hc hW _).hom_inv_id_assoc _).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Prestack.dgPointsMap_comp _ _).symm.trans (congrArg Prestack.dgPointsMap h)

include hc hgc hG hU hy hJ₁ hJ₂ hW in
/-- **Universal values pull back along functors** whose points embed. -/
theorem isUniversalValue_comp_map_of_comp (hu : IsUniversalValue hs f (𝟙 _))
    (hJ : ∀ (M N : Prestack.qcohHo.obj (op (fiberProduct (operationTransport p' hlift' hfac'
        ((SubOperation.toOperation τ).map f)) (fibreMap hlift hfac hlift' hfac' R hR
          ((SubOperation.toOperation τ).obj y))).deRham))
      (v : (sectionsFunctor (moduleFamilyProj k) _ (liftedPath hlift hfac hlift' hfac' hc' hW' R hR
        f).source_base).obj (valueObj hs x) ⟶ ((toSheafColours _).obj M).1),
      Operators.IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) v →
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift
        ((SubOperation.toFinPtd τ).map f ≫ eqToHom hy) v →
        Function.Bijective ((Prestack.sheafPullback (deRhamMap J)).map : (M ⟶ N) → _)) :
    IsUniversalValue (hs.comp_map (moduleFamilyProj k) G hGω hGa) f (𝟙 _) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let q := moduleFamilyProj k
  have hs' := hs.comp_map q G hGω hGa
  let D := liftedPath hlift hfac hlift' hfac' hc' hW' R hR f
  have hD := liftedEnd_base hlift hfac hc hW hlift' hfac' R hR f
  have e : (sectionsFunctor q D.target D.target_base).obj (valueObj hs y) =
      (sectionsFunctor q _ hD).obj (valueObj hs' y) := by
    refine Eq.trans ?_ (congrArg (sectionsFunctor q _ hD).obj
      (valueObj_comp_map G hGω hGa hs y)).symm
    exact (Functor.congr_obj (sectionsFunctor_comp_eq (operationPointsMap_base hGω hGa _) hD
      D.target_base (liftedEnd_map hlift hfac hc hW hlift' hfac' hc' hW' R hR hgc hG hGω hGa))
        (valueObj hs y)).symm
  have hθ : (sectionsIndex q _).IsHomLift ((SubOperation.toFinPtd τ).map f)
      (D.valueHom hs ≫ eqToHom e) := by
    have := MainEquivalence.isHomLift_valueHom hs D
    infer_instance
  have h₂ := isUniversalOver_liftedPath hlift hfac hc hW hlift' hfac' hc' hW' R hR hgc hG hGω hGa
    hU hy hs hu (comp_eqToHom_heq (D.valueHom hs) e)
  have h₃ := isUniversalOver_map_of_existsUnique (P₁ := sectionsIndex q _)
    (E := sectionsFunctor q (Prestack.dgPointsMap (deRhamMap J))
      (Prestack.dgPointsMap_algebra _)) (sectionsFunctor_index q _ hD) hθ h₂ fun V g hg =>
        existsUnique_lift_of_sheafPullback' _ hy (fun M N v hv hv' => hJ M N v hv (by
          rwa [Category.comp_id] at hv')) g hg
  let T := imageTransport hc hlift hfac hW f
  let i := fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation τ).obj x)
  have hi := fibreSpaceIso_hom_base hlift hfac hc hW ((SubOperation.toOperation τ).obj x)
  have := isEquivalence_sectionsFunctor_of_iso q i hi
  let G₁ := PartPath.ofTransport i.hom T hi
  have hp₁ : Prestack.dgPointsMap (deRhamMap J) ▷ Δ[1] ≫ D.path =
      (mapPath G hGω hGa G₁).path := by
    refine (comp_liftedPath hlift hfac hlift' hfac' hc' hW' R hR hJ₁).trans ?_
    refine (path_map _ hc R hR hc' hG hGω hGa hgc).symm.trans (congrArg (· ≫ G) ?_)
    exact (hom_inv_whiskerRight_assoc i Δ[1] _).symm
  refine ⟨T, (IsUniversalOver.map_iff (E := sectionsFunctor q i.hom hi)
    (sectionsFunctor_index q _ _)).1 ((isUniversalOver_congr ?_ ?_ ?_).1 h₃)⟩
  · refine (sectionsFunctor_comp q _ _ _ _).trans
      (Eq.trans ?_ (sectionsFunctor_comp q _ _ _ _).symm)
    refine sectionsFunctor_congr q ?_ _ _
    exact (comp_liftedEnd hlift hfac hc hW hlift' hfac' R hR hJ₂).symm
  · refine Eq.trans ?_ (congrArg (sectionsFunctor q i.hom hi).obj
      (valueObj_comp_map G hGω hGa hs x)).symm
    refine (Functor.congr_obj (sectionsFunctor_comp_eq D.source_base _
      (mapPath G hGω hGa G₁).source_base (comp_source_eq D _ hp₁)) _).trans ?_
    exact (Functor.congr_obj (sectionsFunctor_comp q _ _ _ _) _).symm
  · refine (map_comp_eqToHom_heq (sectionsFunctor q (Prestack.dgPointsMap (deRhamMap J))
      (Prestack.dgPointsMap_algebra _)) (D.valueHom hs) e).trans ?_
    refine (D.map_valueHom hs _ _ hp₁).trans ?_
    exact (valueHom_comp_map G hGω hGa hs G₁).symm.trans (PartPath.valueHom_ofTransport hs' T hi)

end Functor

end MainEquivalence.PointArrows

end
