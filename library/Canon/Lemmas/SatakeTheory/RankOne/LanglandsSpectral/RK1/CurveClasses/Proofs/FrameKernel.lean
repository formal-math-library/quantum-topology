import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.ExchangeInjective
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.FrameTorsor
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.RetractionPullbacks
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.Proofs.PointCone
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ClassifyingGmClasses

/-!
# Retractions on the frames of a point

Let `G` be a point of `X` reaching it smooth locally with automorphisms `𝔾ₘ`.  A triangle of
sheaves on the de Rham prestack of `X` with connecting map a non-zero class of degree two splits
on the frames of `G`, and the pullbacks of a retraction along the two frames of a pair differ.

See more: Lurie, *Higher algebra*, Section 4.7.5.

## Main results

* `LanglandsSpectral.FrameTorsor.exists_frameAdjunction`: pullback to the frames has a right
  adjoint with injective base change along the pairs;
* `LanglandsSpectral.FrameTorsor.map_retraction_pairs_ne`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
open InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

open _root_.LanglandsSpectral _root_.LanglandsSpectral.FrameTorsor

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ X.toBasedCategory)

omit [CharZero k] in
/-- Based functors with the same functor have the same map of de Rham prestacks. -/
theorem deRhamMap_congr {S T : ClassicalPrestack k}
    {f g : S.toBasedCategory ⥤ᵇ T.toBasedCategory} (h : f.toFunctor = g.toFunctor) :
    ClassicalPrestack.deRhamMap f = ClassicalPrestack.deRhamMap g := by
  cases f; cases g; cases h; rfl

omit [CharZero k] in
/-- Maps agreeing after a functor move morphisms of its source across. -/
theorem map_comp_eqToHom_comp {B C D : Type*} [Category* B] [Category* C] [Category* D]
    {π : B ⥤ C} {p₁ p₂ : C ⥤ D} (hσ : π ⋙ p₁ = π ⋙ p₂) {x y : B} (b : x ⟶ y) {Z w : C}
    (χ : Z ⟶ π.obj x) (ε₀ : π.obj y ⟶ w) {ε : π.obj x ⟶ w} (hε : ε = π.map b ≫ ε₀) :
    p₁.map (χ ≫ π.map b) ≫ eqToHom (Functor.congr_obj hσ y) ≫ p₂.map ε₀ =
      p₁.map χ ≫ eqToHom (Functor.congr_obj hσ x) ≫ p₂.map ε := by
  subst hε
  have := Functor.congr_hom hσ b
  simp only [Functor.comp_map] at this
  simp [this]

variable {A : CommAlgCat.{u} k ⥤ Type u}
  (e : ∀ R : (ClassicalPrestack.base k).obj, {g : G.obj R ⟶ G.obj R // X.p.map g = 𝟙 _} ≃
    A.obj ((ClassicalPrestack.base k).p.obj R))
  (he : ∀ {R R' : (ClassicalPrestack.base k).obj} (m : R ⟶ R') (g : G.obj R ⟶ G.obj R)
    (hg : X.p.map g = 𝟙 _) (g' : G.obj R' ⟶ G.obj R') (hg' : X.p.map g' = 𝟙 _),
    G.map m ≫ g' = g ≫ G.map m →
      e R' ⟨g', hg'⟩ = A.map ((ClassicalPrestack.base k).p.map m) (e R ⟨g, hg⟩))
  (hG : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)),
    ∃ (z : (ClassicalPrestack.base k).obj) (b : X.obj) (m : x ⟶ b), Nonempty (G.obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

/-- Pullbacks from the frames along both frames of a pair agree after pullback to the frames. -/
theorem hoPullback_toTarget_pairs :
    hoPullback (ClassicalPrestack.deRhamMap (toTarget G)) ⋙ hoPullback
        (ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A))) =
      hoPullback (ClassicalPrestack.deRhamMap (toTarget G)) ⋙ hoPullback
          (ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he)) := by
  rw [← hoPullback_comp, ← hoPullback_comp]
  exact congrArg hoPullback
    (deRhamMap_congr (f := (FrameTorsor.pairFst G).comp (toTarget G)) (g :=
      (FrameTorsor.pairSnd G e he).comp (toTarget G))
      rfl)

section Adjunction

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {Gq : underlyingQCat (qcohMonoidal hq (ofFunctor A).deRham) ⟶
    underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq (ofFunctor A).deRham)
    (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

-- the pullbacks along the frames are composed by unfolding

set_option maxHeartbeats 600000 in
-- the pullbacks along the frames are composed by unfolding
include e he hG adjq hGq in
/-- **Pullback to the frames has a right adjoint for which base change along the pairs is
injective.** -/
theorem exists_frameAdjunction
    {f : hoFunctor.obj (QCoh X.deRham : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (bundle G).deRham : SSet.{u + 1})}
    (hf : f = hoPullback (ClassicalPrestack.deRhamMap (toTarget G))) :
    ∃ (R : hoFunctor.obj (QCoh (bundle G).deRham : SSet.{u + 1}) ⥤
        hoFunctor.obj (QCoh X.deRham : SSet.{u + 1})) (adj : f ⊣ R)
      (σ : f ⋙ hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A))) =
        f ⋙ hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he))),
      ∀ Z N, Function.Injective fun φ : Z ⟶ f.obj (R.obj N) =>
        (hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A)))).map φ ≫
          eqToHom (Functor.congr_obj σ (R.obj N)) ≫
            (hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he))).map
            (adj.counit.app N) := by
  let π := ClassicalPrestack.deRhamMap (frameProj G X.toFinal)
  let p₁ := ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A))
  let p₂ := ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he)
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hπ : SSet.leftFibrations (Prestack.Hom.points π) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  have hp₁ : SSet.leftFibrations (Prestack.Hom.points p₁) :=
    leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)
  have hsq : p₂ ≫ π = p₁ ≫ π := deRhamMap_congr (f :=
    (FrameTorsor.pairSnd G e he).comp (frameProj G X.toFinal))
    (g := (FrameTorsor.pairFst G (A := A)).comp (frameProj G X.toFinal))
    (pairSnd_comp_frameProj G e he)
  have hQ := isPullback_points_deRhamMap (isPullback_pointsMap_pairs G e he) hsq
  have hcQ : IsPullback (ClassicalPrestack.pointsMap (pairElement G (A := A)))
    (ClassicalPrestack.pointsMap (FrameTorsor.pairFst G (A := A)))
      (ofFunctor A).pointsProjection (bundle G).pointsProjection :=
    isPullback_nerveMap_elementsMap (Iso.refl ((bundle G).p ⋙ A))
  have hC := Prestack.isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap_toPoint hcQ)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Prestack.Hom.points_proj (ClassicalPrestack.deRhamMap (pairElement G (A := A)))).trans
        (Prestack.Hom.points_proj p₁).symm)))
  have hloc : IsSliceProduct (ofFunctor A).deRham π hπ := fun z => by
    obtain ⟨φ⟩ := (nerveEquiv ((deRhamPoints (framed G X.toFinal)).app _ z.1.1) :
      (framedProperty G X.toFinal).FullSubcategory).property
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
      ((isPullback_deRhamPoints (frameProj G X.toFinal)).map ((CategoryTheory.evaluation _ _).obj
          (op ⦋0⦌)))
      (show (bundle G).points _⦋0⦌ from nerveEquiv.symm (⟨_, φ⟩ : (bundle G).obj))
      z.1.1 (ComposableArrows.ext₀ rfl)
    exact Prestack.exists_isPullback_pointSlice hπ hQ (isPullback_points_deRhamMap_toPoint hcQ)
      z.1.1 hp
  obtain ⟨Gπ, adjπ, -⟩ := exists_pushforward_of_isSliceProduct hq hloc adjq hGq
  obtain ⟨Gp, adjp, -⟩ := exists_pushforward_of_isSliceProduct hq
    (IsSliceProduct.of_isPullback_toPoint hp₁ hC) adjq hGq
  have hQf : underlyingPullback π ≫ underlyingPullback p₂ =
      underlyingPullback π ≫ underlyingPullback p₁ := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hsq]
  have hex := InfinityCat.Adjunction.isExchangeEquivalence_of_isStronglyFinal adjπ adjp
    (ObjectProperty.homMk (underlyingPullback π)) (ObjectProperty.homMk (underlyingPullback p₂)) hQf
    fun d => isStronglyFinal_mapSquare_of_leftFibration hq.1
      (hq.1.of_isPullback isPullback_moduleOneProj) π hπ
      (hasPointwisePushforward_of_isSliceProduct hq hloc adjq hGq) adjπ π
      (Prestack.isPullback_dgPointsMap_of_points hQ hsq) hQf d
  have hd := ClassicalPrestack.descends_reachedPoints (k := k) X
    (fun z : (ClassicalPrestack.base k).obj => G.obj z) fun y _ => hG y
  let ρ := ClassicalPrestack.deRhamMap (restrictPointsι X (framedProperty G X.toFinal)
    (fun {_ _} m ⟨φ⟩ => ⟨(frames G X.toFinal).map m φ⟩))
  have : (hoPullback ρ).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pullback_framed G X.toFinal hd G.w)
  have hf' : f = hoPullback ρ ⋙ hoPullback π := by
    rw [hf, ← hoPullback_comp]
    rfl
  subst hf'
  let E := (hoPullback ρ).asEquivalence.toAdjunction
  let adj₀ : hoPullback π ⊣ HoCat.functor Gπ := adjπ.homotopyCategoryAdjunction
  refine ⟨_, E.comp adj₀, hf ▸ hoPullback_toTarget_pairs G e he, fun Z N φ ψ hφ => ?_⟩
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
  let b := E.counit.app ((HoCat.functor Gπ).obj (Truncated.HomotopyCategory.mk y))
  have : IsIso b := ((hoPullback ρ).asEquivalence.counitIso.app _).isIso_hom
  refine (cancel_mono ((hoPullback π).map b)).1 ?_
  refine CurveClasses.injective_map_comp_counit_of_isExchangeEquivalence adjπ adjp
    (ObjectProperty.homMk (underlyingPullback π)) (ObjectProperty.homMk (underlyingPullback p₂))
    (ObjectProperty.hom_ext _ hQf.symm) hex y Z ?_
  have hσ : hoPullback π ⋙ hoPullback p₁ = hoPullback π ⋙ hoPullback p₂ := by
    rw [← hoPullback_comp, ← hoPullback_comp, hsq]
  have key : ∀ χ : Z ⟶ (hoPullback ρ ⋙ hoPullback π).obj
      ((HoCat.functor Gπ ⋙ (hoPullback ρ).asEquivalence.inverse).obj
        (Truncated.HomotopyCategory.mk y)), (hoPullback p₁).map (χ ≫ (hoPullback π).map b) ≫
        eqToHom (Functor.congr_obj hσ _) ≫ (hoPullback p₂).map (adj₀.counit.app _) =
      (hoPullback p₁).map χ ≫ eqToHom (Functor.congr_obj hσ _) ≫
        (hoPullback p₂).map ((E.comp adj₀).counit.app (Truncated.HomotopyCategory.mk y)) :=
    fun χ => map_comp_eqToHom_comp hσ b χ _ (Adjunction.comp_counit_app _ _ _)
  exact (key φ).trans (hφ.trans (key ψ).symm)

variable
  (h : ∀ {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham))}
    (_ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq (ofFunctor A).deRham)
      (isSymMonFunctor_pullback hq (toPoint (ofFunctor A).deRham))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (ofFunctor A).deRham)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀),
    letI e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
      SSet.hoObj (structureSheaf (Prestack.point k))
    ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)

include e he hG adjq hGq h in
/-- **The two pullbacks of a retraction to the pairs of frames differ.** -/
theorem map_retraction_pairs_ne {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (hL : Nonempty (L ≅ (unitSheaf (Prestack.point k))⟦(1 : ℤ)⟧))
    {M : hoFunctor.obj (QCoh X.deRham : SSet.{u + 1})}
    {ι : (hoPullback (toPoint X.deRham)).obj L ⟶ M} {β : M ⟶ unitSheaf X.deRham}
    {c : unitSheaf X.deRham ⟶ ((hoPullback (toPoint X.deRham)).obj L)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ι β c ∈ distTriang _) (h0 : c ≠ 0)
    (hc : (hoPullback (ClassicalPrestack.deRhamMap (toTarget G))).map c = 0)
    {r : (hoPullback (ClassicalPrestack.deRhamMap (toTarget G))).obj M ⟶
      (hoPullback (ClassicalPrestack.deRhamMap (toTarget G))).obj
          ((hoPullback (toPoint X.deRham)).obj L)}
    (hr : (hoPullback (ClassicalPrestack.deRhamMap (toTarget G))).map ι ≫ r = 𝟙 _) :
    (hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairFst G (A := A)))).map r ≫
        eqToHom (Functor.congr_obj (hoPullback_toTarget_pairs G e he) _) ≠
      eqToHom (Functor.congr_obj (hoPullback_toTarget_pairs G e he) M) ≫
        (hoPullback (ClassicalPrestack.deRhamMap (FrameTorsor.pairSnd G e he))).map r := by
  let S := (ClassicalPrestack.base k).deRham
  let f := hoPullback (ClassicalPrestack.deRhamMap (toTarget G))
  obtain ⟨_, _⟩ := RK1.exists_isTriangulated_hoPullback (ClassicalPrestack.deRhamMap (toTarget G))
  obtain ⟨R, adj, σ, hinj⟩ := exists_frameAdjunction G e he hG hq adjq hGq (f := f) rfl
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (ClassicalPrestack.base k).p.Faithful := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).Faithful
  let i := ClassicalPrestack.deRhamMap (frameSection (V := X.toFinal) G.w)
  have : (hoPullback i).IsEquivalence := isEquivalence_hoFunctor_map
    (isEquivalence_pullback_deRhamMap _
      fun R _ => isEquivalence_inducedFunctor_frameSection G.w R)
  have hu : f ⋙ hoPullback i = hoPullback (ClassicalPrestack.deRhamMap G) :=
    (hoPullback_comp i (ClassicalPrestack.deRhamMap (toTarget G))).symm.trans (congrArg hoPullback
      (deRhamMap_congr (f := (frameSection (V := X.toFinal) G.w).comp (toTarget G)) (g := G) rfl))
  let adjU := adj.comp (hoPullback i).asEquivalence.toAdjunction
  refine CurveClasses.map_retraction_ne adj σ hinj hT h0 hc (fun {K} v δ hU ψ hψ => ?_) hr
  let η := R.mapIso (asIso ((hoPullback i).asEquivalence.toAdjunction.unit.app
    (f.obj ((hoPullback (toPoint X.deRham)).obj L))))
  have hU' : Triangle.mk (adjU.unit.app ((hoPullback (toPoint X.deRham)).obj L)) (η.inv ≫ v) δ ∈
      distTriang _ := by
    refine Pretriangulated.isomorphic_distinguished _ hU _
      (Triangle.isoMk _ _ (Iso.refl _) η.symm (Iso.refl _)
      ?_ ?_ ?_)
    · change adjU.unit.app _ ≫ η.inv = 𝟙 _ ≫ adj.unit.app _
      rw [Adjunction.comp_unit_app, Category.id_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) η.hom_inv_id).trans (Category.comp_id _)
    · exact (Category.comp_id _).trans rfl
    · exact ((congrArg (δ ≫ ·) ((shiftFunctor _ (1 : ℤ)).map_id _)).trans
        (Category.comp_id _)).trans (Category.id_comp _).symm
  obtain ⟨i₁⟩ := RK1.nonempty_iso_hoPullback_shift (toPoint S) 1
  obtain ⟨iL⟩ := hL
  refine RK1.eq_zero_of_map_eq_zero_to_cone_unit hq G e he hG adjq hGq h
    (F := f ⋙ hoPullback i) hu adjU (x := unitSheaf S) (fun j hj θ => ?_)
    (a := unitSheaf X.deRham) (b := (hoPullback (toPoint X.deRham)).obj L) ?_ ?_ hU' ψ ?_
  · obtain ⟨iⱼ⟩ := RK1.nonempty_iso_hoPullback_shift (toPoint S) j
    rw [← cancel_mono iⱼ.inv, zero_comp]
    exact RK1.eq_zero_of_class_base hj.ne (Iso.refl _) _
  · exact ⟨eqToIso ((Functor.congr_obj hu _).trans (hoPullback_obj_unitSheaf _))⟩
  · exact ⟨eqToIso ((Functor.congr_obj hu _).trans
      (hoPullback_obj_base (toPoint_ext (ClassicalPrestack.deRhamMap G ≫ toPoint X.deRham)
          (toPoint S)) L)) ≪≫
        (hoPullback (toPoint S)).mapIso iL ≪≫ i₁⟩
  · have := RK1.additive_hoPullback i
    exact (congrArg (hoPullback i).map hψ).trans ((hoPullback i).map_zero _ _)

end Adjunction

end SatakeTheory.RankOne.LanglandsSpectral.FrameTorsor

end
