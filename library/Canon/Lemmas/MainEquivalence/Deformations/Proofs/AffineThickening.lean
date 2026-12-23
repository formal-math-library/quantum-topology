import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TensorOrthogonal
import Canon.Lemmas.MainEquivalence.Deformations.ImageTriangle
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointRetraction
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SplitThickening
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Split thickenings from families

Let an arrow in a diagram of points have a section on algebras, and a principal kernel whose
annihilator is the kernel.  The spectrum of the source is a split first-order thickening of the
spectrum of the target, and the connecting map of its triangle is that of the extension of modules.

## Main results

* `SatakeTheory.MainEquivalence.exists_moduleColours`: sheaves on affine prestacks are modules.
* `SatakeTheory.MainEquivalence.isDerivation_of_forall_hom`: a degree bound for derivations.
* `SatakeTheory.IsResolvedLift.exists_splitThickening`: the thickening.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat Pretriangulated
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor hiding toColours

noncomputable section

namespace SatakeTheory

namespace MainEquivalence

/-- Maps between shifts vanish if maps to one object do. -/
theorem eq_zero_of_forall_hom_shift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {A X : C} {d : ℤ}
    (h : ∀ n : ℤ, n ≠ d → ∀ f : A⟦n⟧ ⟶ X, f = 0) {n a : ℤ} (hn : n ≠ d + a) (f : A⟦n⟧ ⟶ X⟦a⟧) :
    f = 0 := by
  let i : A⟦n⟧ ≅ (A⟦n - a⟧)⟦a⟧ := (shiftFunctorAdd' C (n - a) a n (by omega)).app A
  obtain ⟨g, hg⟩ := (shiftFunctor C a).map_surjective (i.inv ≫ f)
  rw [h _ (by omega) g, Functor.map_zero] at hg
  rw [← cancel_epi i.inv, ← hg, Limits.comp_zero]

/-- Modules over an ordinary algebra are determined by their elements. -/
theorem faithful_ordinaryModules {k : Type u} [Field k] [CharZero k] (B : CommAlgCat.{u} k) :
    (ordinaryModules B).Faithful := by
  obtain ⟨E, hE⟩ := exists_elements (B := B)
  refine ⟨fun {V W f g} h => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩
  have hv := (hE V W f ((E V).symm v)).symm.trans ((congrArg (fun φ => E W (_ ≫ φ)) h).trans
    (hE V W g ((E V).symm v)))
  rwa [AddEquiv.apply_symm_apply] at hv

end MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Z : Prestack k}
  {a : (dgPoints O : SSet.{u + 1}) _⦋0⦌} (ha : IsStronglyInitial a)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra O).app _ a = algebraVertex R)

include ha hR in
/-- **The connecting map is a derivation** if the direct image is in one degree. -/
theorem isDerivation_of_forall_hom {i : Z ⟶ O} {S : ColoursQCoh hm Z ⥤ ColoursQCoh hm O}
    {adj : pullbackColourMap hm i ⊣ S} (T : UnitTriangle adj)
    (h : ∀ n : ℤ, n ≠ 1 → ∀ f : (𝟙_ (ColoursQCoh hm O))⟦n⟧ ⟶ S.obj T.degree, f = 0) :
    letI := adj.rightAdjointLaxMonoidal
    T.IsDerivation := by
  let := adj.rightAdjointLaxMonoidal
  refine UnitTriangle.isDerivation_of_forall_eq_zero _ fun E => ?_
  let := (chosenColours hm O).commShift
  let X := S.obj T.degree
  have h' (n a : ℤ) (hn : n ≠ 1 + a) (f : (𝟙_ (ColoursQCoh hm O))⟦n⟧ ⟶ X⟦a⟧) : f = 0 :=
    eq_zero_of_forall_hom_shift h hn f
  let e : (X ⊗ X)⟦(-2 : ℤ)⟧ ≅ X⟦(-1 : ℤ)⟧ ⊗ X⟦(-1 : ℤ)⟧ :=
    (shiftFunctorAdd' _ (-1 : ℤ) (-1) (-2) (by norm_num)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso
        (((tensorRight X).commShiftIso (-1 : ℤ)).app X).symm ≪≫
      (((tensorLeft (X⟦(-1 : ℤ)⟧)).commShiftIso (-1 : ℤ)).app X).symm
  refine (shiftFunctor _ (-2 : ℤ)).map_injective ?_
  rw [Functor.map_zero, ← cancel_epi e.inv, Limits.comp_zero]
  exact eq_zero_of_forall_hom_unit_shift (hoToColours hm O) rfl (suspensionHoQCoh hm O) ha hR
    (forall_hom_unit_shift_tensor (hoToColours hm O) rfl (suspensionHoQCoh hm O) ha
      (fun n hn f => h' n _ (by omega) f) (fun n hn f => h' n _ (by omega) f))
    (fun n hn f => h' n _ (by omega) f) _

variable (hm)

include ha in
/-- **Sheaves on an affine prestack are modules**, with the unit as free module. -/
theorem exists_moduleColours :
    ∃ (E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O)
      (_ : E.CommShift ℤ), E.IsEquivalence ∧ E.IsTriangulated ∧
        Nonempty (E.obj (freeModule R) ≅ 𝟙_ _) ∧ Nonempty (CoarseFunctor.toColours hm O ≅
          StableHomotopy.map (isStableCategory_qcoh O) _ (pointValue hR) ⋙ E) := by
  let V := StableHomotopy.map (isStableCategory_qcoh O) (isStableCategory_moduleCategory R)
    (pointValue hR)
  have : V.IsEquivalence := StableHomotopy.isEquivalence_map (isEquivalence_pointValue hm.1 hR ha)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh O)
    (hD := isStableCategory_moduleCategory _) (preservesSmallColimits_pointValue hR)
  let adj : V ⊣ V.inv := V.asEquivalence.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : V.inv.IsTriangulated := adj.isTriangulated_rightAdjoint
  let L := CoarseFunctor.toColours hm O
  let : L.CommShift ℤ := (chosenColours hm O).commShift
  have : L.IsTriangulated := (chosenColours hm O).isTriangulated
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm O
  have hV : V.obj (unitObject O) = freeModule R := congrArg hoObj (pointValue_structureSheaf hR)
  exact ⟨V.inv ⋙ L, inferInstance, inferInstance, inferInstance,
    ⟨L.mapIso (V.inv.mapIso (eqToIso hV.symm) ≪≫ (V.asEquivalence.unitIso.app _).symm) ≪≫ e⟩,
    ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight V.asEquivalence.unitIso L ≪≫
      Functor.associator _ _ _⟩⟩

end MainEquivalence

namespace IsResolvedLift

open MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s) {i j : J} (m : i ⟶ j) {σ : D.obj j ⟶ D.obj i}
  (hσ : σ ≫ D.map m = 𝟙 _)

include h hσ

/-- An arrow with a section on algebras gives an affine prestack with a point onto which it
retracts. -/
theorem exists_retractedPoint :
    ∃ (O : Prestack k) (f : O ⟶ Y) (a z : (dgPoints O : SSet.{u + 1}) _⦋0⦌)
      (ha : (dgPoints.algebra O).app _ a = algebraVertex (resolvedObj k (D.obj i)))
      (hz : (dgPoints.algebra O).app _ z = algebraVertex (resolvedObj k (D.obj j))),
      IsStronglyInitial a ∧
        (∃ r : O ⟶ pointSlice O z.1.1, IsPointwiseEquivalence (pointSlice.toBase O z.1.1 ≫ r)) ∧
          hoPull f ⋙ StableHomotopy.map _ _ (pointValue ha) = h.value i ∧
            Nonempty (StableHomotopy.map (isStableCategory_qcoh O)
                (isStableCategory_moduleCategory _) (pointValue hz) ≅
              StableHomotopy.map (isStableCategory_qcoh O)
                (isStableCategory_moduleCategory _) (pointValue ha) ⋙
                  extendScalars (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))) := by
  obtain ⟨ε, hε⟩ := h.exists_edge i
  obtain ⟨a, ha, hav⟩ := exists_isStronglyInitial_pointSlice ε hε
  let y := x.app (op ⦋0⦌) (nerveEquiv.symm i)
  let O := pointSlice Y y
  let f := pointSlice.toBase Y y
  have hf : leftFibrations (dgPointsMap f) := pointSlice.leftFibrations_dgPointsMap Y y
  obtain ⟨e, rfl, he⟩ := hf.exists_lift_edge a ((nerve.edgeMk m).map s).edge
    (((nerve.edgeMk m).map s).src_eq.trans hav.symm)
  let e' : Edge ((dgPoints O : SSet.{u + 1}).δ 1 e) ((dgPoints O : SSet.{u + 1}).δ 0 e) :=
    Edge.mk' e
  have hae : (dgPoints.algebra O).app _ e =
      (dgPoints.algebra Y).app _ ((nerve.edgeMk m).map s).edge := by
    rw [← he, ← dgPointsMap_algebra f]
    rfl
  have ha' : (dgPoints.algebra O).app _ ((dgPoints O : SSet.{u + 1}).δ 1 e) =
      algebraVertex (resolvedObj k (D.obj i)) := by
    rw [← h.algebra_app i, ← hav, ← dgPointsMap_algebra f]
    rfl
  have hz : (dgPoints.algebra O).app _ ((dgPoints O : SSet.{u + 1}).δ 0 e) =
      algebraVertex (resolvedObj k (D.obj j)) :=
    (δ_naturality_apply (dgPoints.algebra O) 0 e).trans ((congrArg _
      (hae.trans (h.algebra_edgeMk m))).trans (algebraEdge (R := resolvedObj k (D.obj i))
        (S := resolvedObj k (D.obj j)) _).tgt_eq)
  refine ⟨O, f, _, _, ha', hz, ha, ?_, ?_, ?_⟩
  · refine exists_retraction_of_comp_eq_id (a := ((dgPoints O : SSet.{u + 1}).δ 1 e).1.1) ?_
      (e'.map (dgPoints.point O)) (resolvedPoints k ≫ toAnimated k) hσ ?_
    · exact (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) O).isStronglyInitial_app ha
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_dgPoints O).w _) e).trans
        (congrArg ((toAnimated k).app _) (hae.trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app h.1 (op ⦋1⦌)) (nerve.edgeMk m).edge).trans
            (congrArg ((resolvedPoints k).app _) ?_))))
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ ha' hav (h.algebra_app i)))
  · obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh O)
      (hD := isStableCategory_moduleCategory _) (areNaturallyEquivalent_pointValue
        (R := resolvedObj k (D.obj i)) (S := resolvedObj k (D.obj j))
          (resolutionMap ((degreeZeroAlgebras k).map (D.map m))) ha' hz e'
            (hae.trans (h.algebra_edgeMk m)))
    exact ⟨i ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

variable [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The thickening of an arrow** with a section and a principal kernel of square zero. -/
theorem exists_splitThickening {t : D.obj i} (ht : ∀ a, (D.map m).hom a = 0 ↔ ∃ b, a = b * t)
    (ht' : ∀ b, b * t = 0 ↔ (D.map m).hom b = 0) {I : Ideal (D.obj i)}
    (hI : I = RingHom.ker (D.map m).hom) {d}
    (hd : Triangle.mk ((ordinaryModules (D.obj i)).map (ModuleCat.ofHom I.subtype))
      ((ordinaryModules _).map (ModuleCat.ofHom I.mkQ)) d ∈ distTriang _)
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value i ⊣ G) :
    ∃ (O : Prestack k) (f : O ⟶ Y) (T : SplitThickening hm O)
      (E : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj i))) ⥤
        ColoursQCoh hm O) (G' : ColoursQCoh hm O ⥤ ColoursQCoh hm Y)
      (_ : pullbackColourMap hm f ⊣ G') (_ : E ⋙ G' ≅ G ⋙ CoarseFunctor.toColours hm Y)
      (b : E.obj ((ordinaryModules _).obj (.of _ (_ ⧸ I))) ≅ T.push.obj (𝟙_ _))
      (c : E.obj (((ordinaryModules _).obj (.of _ I))⟦(1 : ℤ)⟧) ≅ T.push.obj T.triangle.degree),
        b.hom ≫ T.triangle.boundary = E.map d ≫ c.hom := by
  obtain ⟨O, f, a, z, ha, hz, hai, ⟨r, hr⟩, hf, ⟨e⟩⟩ := h.exists_retractedPoint m hσ
  obtain ⟨E, _, _, _, ⟨e₀⟩, ⟨e₁⟩⟩ := exists_moduleColours hm hai ha
  obtain ⟨a', hai', hz'⟩ := exists_isStronglyInitial_pointSlice (SSet.Edge.id z.1.1)
    ⟨SSet.Edge.InvStruct.invStructId _⟩
  let q := pointSlice.toBase O z.1.1
  have ha' : (dgPoints.algebra (pointSlice O z.1.1)).app _ a' =
      algebraVertex (resolvedObj k (D.obj j)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra q) _) a').symm.trans
      ((congrArg ((dgPoints.algebra O).app (op ⦋0⦌)) hz').trans hz)
  obtain ⟨E₁, _, _, _, ⟨e₀'⟩, ⟨e₁'⟩⟩ := exists_moduleColours hm hai' ha'
  let V := StableHomotopy.map (isStableCategory_qcoh O) (isStableCategory_moduleCategory _)
    (pointValue ha)
  have : V.IsEquivalence := StableHomotopy.isEquivalence_map (isEquivalence_pointValue hm.1 ha hai)
  let X := extendScalars (R := resolvedObj k (D.obj i)) (S := resolvedObj k (D.obj j))
    (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))
  have hq : hoPull q ⋙ StableHomotopy.map (isStableCategory_qcoh _) _ (pointValue ha') =
      StableHomotopy.map (isStableCategory_qcoh O) (isStableCategory_moduleCategory _)
        (pointValue hz) :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ ha' hz' hz))
  obtain ⟨c⟩ : Nonempty (E ⋙ pullbackColourMap hm q ≅ X ⋙ E₁) := nonempty_iso_of_comp (V := V)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁.symm _ ≪≫
      (toColoursPull hm q).symm ≪≫ Functor.isoWhiskerLeft _ e₁' ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso hq ≪≫ e) E₁ ≪≫
          Functor.associator _ _ _)
  have hql := pointSlice.leftFibrations_points O z.1.1
  have hqa := isAffineMorphism_pointSlice_toBase O z.1.1
    ⟨_, (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) O).isStronglyInitial_app hai⟩
  obtain ⟨S, adjS, hS⟩ := exists_affineProjection hm q hql hqa
  have := isLeftAdjoint_extendScalars (R := resolvedObj k (D.obj i)) (S := resolvedObj k (D.obj j))
    (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))
  let adjX := Adjunction.ofIsLeftAdjoint X
  -- the direct image of the unit
  obtain ⟨u₀⟩ := nonempty_restrictScalars_iso (φ := (D.map m).hom.toRingHom)
    (fun y => ⟨σ.hom y, ConcreteCategory.congr_hom hσ y⟩) hI
  obtain ⟨u₁⟩ := nonempty_restrict_ordinaryModules (D.map m) adjX
  obtain ⟨u₂⟩ := nonempty_image_iso adjS adjX c ((ordinaryModules _).obj (.of (D.obj j) (D.obj j)))
  obtain ⟨u₃⟩ := nonempty_freeModule_iso (D.obj j)
  obtain ⟨u₄⟩ := nonempty_freeModule_iso (D.obj i)
  let b₀ : E.obj ((ordinaryModules _).obj (.of _ (D.obj i ⧸ I))) ≅ S.obj (𝟙_ _) :=
    E.mapIso ((ordinaryModules _).mapIso u₀.symm ≪≫ u₁.symm.app _) ≪≫ u₂ ≪≫
      S.mapIso (E₁.mapIso u₃.symm ≪≫ e₀')
  have := faithful_ordinaryModules (D.obj i)
  have : (pullbackColourMap hm (q ≫ r)).IsEquivalence := Tori.isEquivalence_colourPullback hr
  have : (pullbackColourMap hm r ⋙ pullbackColourMap hm q).IsEquivalence :=
    Functor.isEquivalence_of_iso (eqToIso (pullbackColourMap_comp hm rfl).symm)
  obtain ⟨b, hb⟩ := exists_iso_comp_unit (Φ := ordinaryModules (D.obj i) ⋙ E)
    (E.mapIso u₄.symm ≪≫ e₀) b₀ (exists_eq_comp_unit adjS (pullbackColourMap hm r))
  -- the triangle
  let := adjS.rightAdjointCommShift ℤ
  obtain ⟨v⟩ := nonempty_ideal_iso (I := I) (t := t) (fun a => by rw [hI]; exact ht a)
    (fun b => by rw [hI]; exact ht' b)
  let l : E.obj (((ordinaryModules _).obj (.of _ I))⟦(1 : ℤ)⟧) ≅ S.obj ((𝟙_ _)⟦(1 : ℤ)⟧) :=
    (E.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
      (E.mapIso ((ordinaryModules _).mapIso v) ≪≫ b₀) ≪≫ ((S.commShiftIso (1 : ℤ)).app _).symm
  let T := unitTriangleOf adjS hd (E.mapIso u₄.symm ≪≫ e₀) b hb l
  have hT : letI := adjS.rightAdjointLaxMonoidal; T.IsDerivation := by
    refine isDerivation_of_forall_hom hai ha T fun n hn g => ?_
    let w : E.obj ((freeModule (resolvedObj k (D.obj i)))⟦n⟧) ≅ (𝟙_ (ColoursQCoh hm O))⟦n⟧ :=
      (E.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e₀
    obtain ⟨g', hg'⟩ := E.map_surjective (w.hom ≫ g ≫ l.inv)
    rw [eq_zero_of_forall_hom_shift (d := 0)
      (fun a ha g => hom_shift_ordinaryModules_eq_zero ha _ g) (by omega) g', E.map_zero] at hg'
    have hg : g ≫ l.inv = 0 := (cancel_epi w.hom).1 (hg'.symm.trans Limits.comp_zero.symm)
    exact (cancel_mono l.inv).1 (hg.trans Limits.zero_comp.symm)
  obtain ⟨adj'⟩ := nonempty_adjunction_inv (L := CoarseFunctor.toColours hm Y) (E := E)
    (P := pullbackColourMap hm f) adj ((toColoursPull hm f).symm ≪≫
      Functor.isoWhiskerLeft _ e₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso hf) E)
  exact ⟨O, f, ⟨pointSlice O z.1.1, q, hql, hqa, _, r, hr, S, adjS, hS, T, hT⟩, E, _, adj',
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _, b, l,
        comp_boundary_unitTriangleOf adjS hd (E.mapIso u₄.symm ≪≫ e₀) b hb l⟩

end IsResolvedLift

end SatakeTheory

end
