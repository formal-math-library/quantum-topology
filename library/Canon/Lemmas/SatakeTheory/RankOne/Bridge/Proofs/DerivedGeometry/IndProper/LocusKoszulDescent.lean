import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.PointStep
import Canon.Lemmas.CategoryTheory.Triangulated.LeftAdjointDescent
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.LocusSections
import Canon.Lemmas.InfinityCat.InitialVertexSections
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence

/-!
# Left adjoints of pullback to the locus of one cycle at an affine point

Let `w` be a strongly initial dg point of `W` with algebra `T`, let `f` be a cycle of degree zero
of `T`, and let `S` be the points where its class is nilpotent.  If a map `φ : W ⟶ U` sends the
end `v'` of every edge out of `w` over `T ⟶ T[e]/(de = f)` to a strongly initial dg point, then
pullback of sheaves from `U` to `S` has a left adjoint: sheaves on `S` are the restrictions of the
torsion sheaves, pullback to the slice under `v'` has torsion universal arrows and detects zero
torsion sheaves, and pullback from `U` to that slice is an equivalence.

## Main results

* `DerivedGeometry.Prestack.isRightAdjoint_sheafPullback_koszulLocus`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
  InfinityCat.MarkedPair MonoidalCategory CartesianMonoidalCategory CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack
open MappingFamily ClosedSupport

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback along a map that carries a strongly initial dg point to one is an equivalence. -/
theorem isEquivalence_sheafPullback_of_isStronglyInitial {X Y : Prestack k} (ψ : X ⟶ Y)
    {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    (hy : IsStronglyInitial ((dgPointsMap ψ).app _ x)) : (sheafPullback ψ).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun W : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := fun W : Prestack k => quasicategory_of_iso (sectionsIso hM W)
  let r : (Δ[0] : SSet.{u + 1}) ⟶ dgPoints X := SSet.const x
  have := quasicategory_sectionsOver hq.1 (r ≫ dgPoints.algebra X)
  have hres : IsEquivalence (restriction (moduleOneProj k) (dgPointsMap ψ)
    (dgPointsMap_algebra ψ)) :=
    IsEquivalence.of_comp_right
      (isEquivalence_restriction_of_isStronglyInitial hq hx (SSet.const_app_vertex _ _)
        (rfl : r ≫ dgPoints.algebra X = _))
      ((restriction_comp _ _).symm ▸
        isEquivalence_restriction_of_isStronglyInitial hq hy
          (r := r ≫ dgPointsMap ψ) (congrArg ((dgPointsMap ψ).app _) (SSet.const_app_vertex x _)) _)
  have h : IsEquivalence (underlyingPullback ψ) := by
    rw [underlyingPullback_eq_restriction hM]
    exact (isEquivalence_of_isIso (sectionsIso hM Y).inv).comp
      (hres.comp (isEquivalence_of_isIso (sectionsIso hM X).hom))
  exact isEquivalence_hoFunctor_map h

/-- The value at a strongly initial vertex identifies the sections with the fibre there. -/
theorem isEquivalence_sectionsOverValue_of_isStronglyInitial {E S K : SSet.{u}} [Quasicategory S]
    [Quasicategory K] {q : E ⟶ S} (hq : IsCoCartesianFibration q) (v : K ⟶ S) {w : K _⦋0⦌}
    (hw : IsStronglyInitial w) : IsEquivalence (sectionsOverValue q v w) := by
  let r : (Δ[0] : SSet.{u}) ⟶ K := SSet.const w
  have hr : r.app _ (stdSimplex.obj₀Equiv.symm 0) = w := SSet.const_app_vertex _ _
  suffices h : IsEquivalence (sectionsOverValue q v (r.app _ (stdSimplex.obj₀Equiv.symm 0))) from
    hr ▸ h
  have := hq.1
  have := isIso_sectionsOverValue hq.1 (r ≫ v)
  have := quasicategory_sectionsOver hq.1 v
  have := quasicategory_sectionsOver hq.1 (r ≫ v)
  have := quasicategory_fibre q ((r ≫ v).app _ (stdSimplex.obj₀Equiv.symm 0))
  have h := (isEquivalence_restriction_of_isStronglyInitial hq hw hr (rfl : r ≫ v = _)).comp
    (isEquivalence_of_isIso (sectionsOverValue q (r ≫ v) (stdSimplex.obj₀Equiv.symm 0)))
  rwa [show restriction q r (rfl : r ≫ v = _) ≫
      sectionsOverValue q (r ≫ v) (stdSimplex.obj₀Equiv.symm 0) =
        sectionsOverValue q v (r.app _ (stdSimplex.obj₀Equiv.symm 0)) from
    (cancel_mono (fibre q _).ι).1 ((Category.assoc _ _ _).trans
      (restriction_comp_sectionsOverValue_ι r _))] at h

/-- A vertex is a vertex of the fibre over its image. -/
theorem exists_fibre_vertex_of_app_eq {E S : SSet.{u}} (q : E ⟶ S) {s : S _⦋0⦌} (z : E _⦋0⦌)
    (h : q.app _ z = s) : ∃ x : (InfinityCat.fibre q s : SSet.{u}) _⦋0⦌, x.1 = z :=
  ⟨⟨z, (vertex_mem_fibre_iff q s z).2 h⟩, rfl⟩

/-- The image of a simplex under a map over the base is its image in the base. -/
theorem app_app_eq_of_section {E S K : SSet.{u}} {q : E ⟶ S} {σ : K ⟶ E} {v : K ⟶ S}
    (h : σ ≫ q = v) {n : SimplexCategoryᵒᵖ} (a : K.obj n) : q.app _ (σ.app _ a) = v.app _ a := by
  subst h
  rfl

/-- An equivalence preserves and detects zero objects. -/
theorem isZero_obj_iff_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] {X : C} : IsZero (F.obj X) ↔ IsZero X := by
  let e := fun A B : C => (Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := A) (Y := B)
  refine ⟨fun h => ⟨fun Y => ⟨@Equiv.unique _ _ (h.unique_to _).some (e X Y)⟩,
    fun Y => ⟨@Equiv.unique _ _ (h.unique_from _).some (e Y X)⟩⟩, fun h =>
      ⟨fun Z => ?_, fun Z => ?_⟩⟩
  · exact ⟨@Equiv.unique _ _ (h.unique_to (F.objPreimage Z)).some
      (((e _ _).trans (Iso.homCongr (Iso.refl _) (F.objObjPreimageIso Z))).symm)⟩
  · exact ⟨@Equiv.unique _ _ (h.unique_from (F.objPreimage Z)).some
      (((e _ _).trans (Iso.homCongr (F.objObjPreimageIso Z) (Iso.refl _))).symm)⟩

/-- A sheaf is zero exactly when its value at a strongly initial dg point is. -/
theorem isZero_iff_isZero_value {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) (n : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZero (C := qcohHo.obj (op Y)) (hoObj n) ↔
      IsZero (hoObj ((sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) y).app _
        ((sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ n))) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := hq.1
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra Y)
  have := quasicategory_of_iso (sectionsIso hM Y)
  have := quasicategory_fibre (moduleOneProj k) ((dgPoints.algebra Y).app _ y)
  let G : (QCoh Y : SSet.{u + 1}) ⟶ _ :=
    (sectionsIso hM Y).inv ≫ sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) y
  have : (hoFunctor.map G).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map ((isEquivalence_of_isIso (sectionsIso hM Y).inv).comp
      (isEquivalence_sectionsOverValue_of_isStronglyInitial hq _ hy))
  exact (isZero_obj_iff_of_isEquivalence (hoFunctor.map G).toFunctor (X := hoObj n)).symm

variable {W : Prestack k} {T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : zeroCycles T.1}
  {w v' : (dgPoints W : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
  (α : SSet.Edge w v')
  (hα : (dgPoints.algebra W).app _ α.edge =
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge)
  {O : Set (W.points _⦋0⦌)}
  (hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
    (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge φ).edge →
        (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun a : Fin 1 =>
          CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap φ (![f] a))) = ⊤))
  {U' : Prestack k} (j : U' ⟶ W) {o : (dgPoints U' : SSet.{u + 1}) _⦋0⦌}
  (ho : IsStronglyInitial o) (hoj : (dgPointsMap j).app _ o = v')

include hw hα hO ho hoj

/-- Universal arrows to the slice under the end of the edge start at torsion sheaves. -/
theorem exists_universalArrow_zeroValuesOn_koszul (b : qcohHo.obj (op U')) :
    ∃ (N : qcohHo.obj (op W)) (η : b ⟶ (sheafPullback j).obj N),
      ZeroValuesOn (isCoCartesianFibration_moduleFamilyProj k) O (𝟙 W) N ∧
        (sheafPullback j).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints W
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have hv : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  have hwT : (dgPoints.algebra W).app _ w = algebraVertex T :=
    ((α.map (dgPoints.algebra W)).src_eq.symm.trans (congrArg _ hα)).trans
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).src_eq
  let γK : (Δ[1] : SSet.{u + 1}) ⟶ dgPoints W := SSet.yonedaEquiv.symm α.edge
  let γ : (Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k := γK ≫ dgPoints.algebra W
  have hγ : γ = SSet.yonedaEquiv.symm
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge := by
    rw [← hα, ← SSet.yonedaEquiv_symm_comp]
  have hγ₀ : γK.app _ (stdSimplex.obj₀Equiv.symm 0) = w :=
    (yonedaEquiv_symm_app_zero α.edge).trans α.src_eq
  have hγ₁ : γK.app _ (stdSimplex.obj₀Equiv.symm 1) = v' :=
    (yonedaEquiv_symm_app_one α.edge).trans α.tgt_eq
  have := fun X : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra X)
  have := fun X : Prestack k => quasicategory_of_iso (sectionsIso hM X)
  have := quasicategory_sectionsOver hq.1 γ
  have := quasicategory_sectionsOver hq.1 (edgeEnd ≫ γ)
  have := quasicategory_sectionsOver hq.1 (edgeStart ≫ γ)
  let a := restriction (moduleOneProj k) γK (rfl : γK ≫ dgPoints.algebra W = γ)
  have ha : IsEquivalence a := by
    refine IsEquivalence.of_comp_right
      (descends_of_leftAnodyne hq leftAnodyne_edgeStart γ) ?_
    rw [restriction_comp]
    exact isEquivalence_restriction_of_isStronglyInitial hq hw
      ((congrArg (γK.app _) (SSet.const_app_vertex _ _)).trans hγ₀) _
  have hend : (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ dgPointsMap j = edgeEnd ≫ γK := by
    rw [SSet.const_comp, edgeEnd, SSet.const_comp, hoj, hγ₁]
  let c := restriction (moduleOneProj k) (SSet.const o) (show
      (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ dgPoints.algebra U' = edgeEnd ≫ γ by
    rw [← dgPointsMap_algebra j, ← Category.assoc, hend, Category.assoc])
  have hc : IsEquivalence c :=
    isEquivalence_restriction_of_isStronglyInitial hq ho (SSet.const_app_vertex _ _) _
  let res := restriction (moduleOneProj k) edgeEnd (rfl : edgeEnd ≫ γ = edgeEnd ≫ γ)
  have hsq : restriction (moduleOneProj k) (dgPointsMap j) (dgPointsMap_algebra j) ≫ c =
      a ≫ res := by
    rw [restriction_comp, restriction_comp]
    congr 1
  let A : qcohHo.obj (op W) ⥤ hoFunctor.obj (sectionsOver (moduleOneProj k) γ) :=
    (hoFunctor.map ((sectionsIso hM W).inv ≫ a)).toFunctor
  let C : qcohHo.obj (op U') ⥤ hoFunctor.obj (sectionsOver (moduleOneProj k) (edgeEnd ≫ γ)) :=
    (hoFunctor.map ((sectionsIso hM U').inv ≫ c)).toFunctor
  have : A.IsEquivalence :=
    isEquivalence_hoFunctor_map ((isEquivalence_of_isIso (sectionsIso hM W).inv).comp ha)
  have : C.IsEquivalence :=
    isEquivalence_hoFunctor_map ((isEquivalence_of_isIso (sectionsIso hM U').inv).comp hc)
  have hsq' : underlyingPullback j ≫ (sectionsIso hM U').inv ≫ c =
      ((sectionsIso hM W).inv ≫ a) ≫ res := by
    rw [underlyingPullback_eq_restriction hM, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hsq]
  have eK : sheafPullback j ⋙ C = A ⋙ (hoFunctor.map res).toFunctor := by
    have h := congrArg (fun m => (hoFunctor.map m).toFunctor) hsq'
    simp only [Functor.map_comp, Cat.Hom.comp_toFunctor] at h
    simp only [A, C, Functor.map_comp, Cat.Hom.comp_toFunctor]
    exact h
  obtain ⟨s, e, z, he, hz, htor⟩ := exists_isUniversalArrow_torsion_koszul (R := T) ![f] hγ
    (C.obj b).as.as
  obtain ⟨N, η, i, hη, -⟩ := Functor.IsUniversalArrowTo.exists_of_map eK (M := b)
    (G₁ := (hoFunctor.map res).toFunctor) (N₁ := hoObj s)
    (η₁ := SSet.Truncated.HomotopyCategory.homMk e.toTruncated) fun y => by
      obtain ⟨y, rfl⟩ : ∃ y', SSet.Truncated.HomotopyCategory.mk y' = y := ⟨y.as.as, rfl⟩
      exact he.bijective_homMk y
  refine ⟨N, η, fun y hy => ?_, hη⟩
  let sec := (sectionsIso hM W).inv.app _ N.as.as
  -- the value at `w` vanishes on the open locus
  have := hq.1
  have := quasicategory_fibre (moduleOneProj k) (γ.app _ (stdSimplex.obj₀Equiv.symm 0))
  let ev := sectionsOverValue (moduleOneProj k) γ (stdSimplex.obj₀Equiv.symm 0)
  have hval : (sectionsAt.value (moduleOneProj k) _ _ sec).app _ w ∈
      vanishingValues (moduleOneProj k) (dgPoints.algebra W) (dgPointsIn O) w := by
    have h := mem_vanishingValues_of_iso hq (v := dgPoints.algebra W) (U := dgPointsIn O) (y := w)
      (congrArg ((dgPoints.algebra W).app _) hγ₀) (p := ev.app _ s) (p' := ev.app _ (a.app _ sec))
      ⟨((hoFunctor.map ev).toFunctor.mapIso i :)⟩
      (hz ▸ (mem_vanishingValues_moduleOne_iff hO hwT hv z).2 htor)
    rwa [sectionsOverValue_restriction, hγ₀, sectionsOverValue_app_val] at h
  -- hence at every point
  refine (congrArg (IsFibreZero (moduleOneProj k)) (InfinityCat.MarkedPair.value_app_eq sec y)).mp
    ?_
  exact isFibreZero_of_isStronglyInitial_mem_vanishingValues hq
    ((InfinityCat.sectionsAt.value_comp sec).trans (baseAt_fst _))
    (InfinityCat.sectionsAt.isCoCartesianEdge_value sec) hw hval (U := dgPointsIn O) hy

/-- A torsion sheaf that vanishes on the slice under the end of the edge is zero. -/
theorem isZero_of_isZero_sheafPullback_koszul {N : qcohHo.obj (op W)}
    (hN : ZeroValuesOn (isCoCartesianFibration_moduleFamilyProj k) O (𝟙 W) N)
    (h₀ : IsZero ((sheafPullback j).obj N)) : IsZero N := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints W
  have := quasicategory_dgPoints U'
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := hq.1
  have hv : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  have hwT : (dgPoints.algebra W).app _ w = algebraVertex T :=
    ((α.map (dgPoints.algebra W)).src_eq.symm.trans (congrArg _ hα)).trans
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).src_eq
  have := fun X : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra X)
  have := fun X : Prestack k => quasicategory_of_iso (sectionsIso hM X)
  let n : (QCoh W : SSet.{u + 1}) _⦋0⦌ := N.as.as
  let sec : (sectionsOver (moduleOneProj k) (dgPoints.algebra W)) _⦋0⦌ :=
    (sectionsIso hM W).inv.app _ n
  let σ := sectionsAt.value (moduleOneProj k) (fst _ (Δ[0] : SSet.{u + 1}) ≫ dgPoints.algebra W)
    (stdSimplex.obj₀Equiv.symm 0) sec
  have hσ : σ ≫ moduleOneProj k = dgPoints.algebra W :=
    (InfinityCat.sectionsAt.value_comp sec).trans (baseAt_fst _)
  obtain ⟨hfib, -⟩ := ClosedSupport.zero_modules hM (exists_isPresentable_moduleCategory (k := k))
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange
  -- the value at the end of the edge is zero
  have hend : IsFibreZero (moduleOneProj k) (σ.app _ v') := by
    have := quasicategory_fibre (moduleOneProj k) ((dgPoints.algebra U').app _ o)
    have hp := (isZero_iff_isZero_value ho ((underlyingPullback j).app _ n)).1 h₀
    obtain ⟨z, hz⟩ := hfib ((dgPoints.algebra U').app _ o)
    refine ⟨_, _, isZeroVertex_of_iso ((isZero_hoObj hz).iso hp) hz, ?_⟩
    rw [show (sectionsIso hM U').inv.app _ ((underlyingPullback j).app _ n) =
        (restriction (moduleOneProj k) (dgPointsMap j) (dgPointsMap_algebra j)).app _ sec from by
      rw [underlyingPullback_eq_restriction hM]
      exact Iso.hom_inv_id_app_apply (sectionsIso hM U') (op ⦋0⦌) _]
    exact (sectionsOverValue_restriction _ _ _ _).trans ((sectionsOverValue_app_val _ _).trans
      (congrArg (σ.app _) hoj))
  -- so the value at the start is zero, being torsion
  obtain ⟨x, hx⟩ := exists_fibre_vertex_of_app_eq (moduleOneProj k) (σ.app _ w) (s :=
    algebraVertex T)
    ((app_app_eq_of_section hσ w).trans hwT)
  have htor : ∀ a, (fibreModule x).toDGModule.IsTorsionAt ((![f] a)).1 := by
    refine (mem_vanishingValues_moduleOne_iff hO hwT hv x).1 ?_
    rw [hx]
    refine (forall_mem_vanishingValues_iff hq hσ
      (InfinityCat.sectionsAt.isCoCartesianEdge_value sec)).2 (fun b hb => ?_) w
    exact (congrArg (IsFibreZero (moduleOneProj k))
      (InfinityCat.MarkedPair.value_app_eq sec b).symm).mp (hN b hb)
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f]))
  have hFx := (hF.isFibreZero_iff hq x (e := σ.app _ α.edge)
    (InfinityCat.sectionsAt.isCoCartesianEdge_value sec α.edge)
    ((app_app_eq_of_section hσ α.edge).trans hα)
    (((δ_naturality_apply σ 1 α.edge).symm.trans (congrArg (σ.app _) α.src_eq)).trans hx.symm)).1
    (by
      rwa [← δ_naturality_apply, α.tgt_eq])
  have hx₀ : IsZeroVertex (InfinityCat.fibre (moduleOneProj k) (algebraVertex T) : SSet.{u + 1})
    x :=
    (isZeroVertex_moduleOne_iff x).2 (isAcyclic_of_baseChange_koszulIncl _ ![f] htor
      ((isZeroVertex_transport_iff rfl hF x).1 hFx))
  -- and sheaves are determined there
  have hz : ∀ {s : (DGAlgebra k) _⦋0⦌}, s = algebraVertex T →
      ∀ p : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌, p.1 = x.1 →
        IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) p := by
    rintro _ rfl p hp
    obtain rfl : p = x := Subtype.ext hp
    exact hx₀
  have := quasicategory_fibre (moduleOneProj k) ((dgPoints.algebra W).app _ w)
  exact (isZero_iff_isZero_value hw n).2
    (isZero_hoObj (hz hwT _ ((sectionsOverValue_app_val _ _).trans hx.symm)))

omit hw α hα hO j o ho hoj

/-- The closed and open locus of one cycle at a strongly initial dg point: restriction of sections
to the closed one has a fully faithful left adjoint onto those vanishing on the open one. -/
theorem exists_isLeftAdjoint_restriction_koszulLocus (hw : IsStronglyInitial w)
    (hwT : (dgPoints.algebra W).app _ w = algebraVertex T) {S : Set (W.points _⦋0⦌)}
    (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
    (hSeq : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge φ).edge →
          (y ∈ dgPointsIn S ↔ ∀ a : Fin 1,
            IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap φ (![f] a)))))
    (hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge φ).edge →
          (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun a : Fin 1 =>
            CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap φ (![f] a))) = ⊤)) :
    ∃ L : sectionsOver (moduleOneProj k)
          ((InfinityCat.fullSubcomplex _ (dgPointsIn S)).ι ≫ dgPoints.algebra W) ⟶
        sectionsOver (moduleOneProj k) (dgPoints.algebra W),
      IsLeftAdjoint L (restriction (moduleOneProj k)
          (InfinityCat.fullSubcomplex _ (dgPointsIn S)).ι rfl) ∧
        InfinityCat.IsFullyFaithful L ∧
          essentialImage L = InfinityCat.fullSubcomplex _ (zeroSections O) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints W
  let K : SSet.{u + 1} := dgPoints W
  let v : K ⟶ DGAlgebra k := dgPoints.algebra W
  have hv : SSet.leftFibrations v :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have hclosed : ∀ a b : K _⦋0⦌, SSet.Edge a b → a ∈ dgPointsIn S → b ∈ dgPointsIn S :=
    fun a b g h => hS _ _ (g.map ((dgPoints W).ι ≫ fst _ _)) h
  have heq : ∀ x : K _⦋0⦌, ∃ c : Fin 1 → zeroCycles (algebraOf (v.app _ x)).1,
      (∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S' : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (φ : (algebraOf (v.app _ x)).1 ⟶ S'.1), v.app _ g.edge = (algebraEdge φ).edge →
          (y ∈ dgPointsIn S ↔ ∀ a,
            IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap φ (c a))))) ∧
      ∀ (y : K _⦋0⦌) (g : SSet.Edge x y) (S' : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (φ : (algebraOf (v.app _ x)).1 ⟶ S'.1), v.app _ g.edge = (algebraEdge φ).edge →
          (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun a =>
            CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap φ (c a))) = ⊤) := by
    intro x
    obtain ⟨g⟩ := hw.nonempty_edge x
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
      ((g.map v).ofEq hwT (CoherentNerve.eq_vertexOf_obj (v.app _ x)))
    refine ⟨fun a => zeroCyclesMap φ (![f] a), fun y g' S' ψ hg' => ?_,
      openEquations_of_edge hO hv g hφ.symm⟩
    obtain ⟨g'', hg''⟩ := exists_edge_algebraEdge_comp hv g hφ.symm g' hg'
    exact hSeq y g'' S' (φ ≫ ψ) hg''
  choose c hcS hcO using heq
  have hAP : ∀ y ∈ dgPointsIn S,
      ∀ p : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌,
        p.1 ∈ vanishingValues (moduleOneProj k) v (dgPointsIn O) y := fun y hy p => by
    obtain ⟨g⟩ := hw.nonempty_edge y
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
      ((g.map v).ofEq hwT (CoherentNerve.eq_vertexOf_obj (v.app _ y)))
    exact mem_vanishingValues_of_isNilpotent (openEquations_of_edge hO hv g hφ.symm)
      (CoherentNerve.eq_vertexOf_obj _) hv ((hSeq y g _ φ hφ.symm).1 hy) p
  have hext := fun x => extend_and_fullyFaithfulOut_point K v hv (dgPointsIn S) (dgPointsIn O)
    hclosed hAP x (algebraOf (v.app _ x)) (CoherentNerve.eq_vertexOf_obj _) 1 (c x) (hcS x) (hcO x)
  obtain ⟨L, hadj, hff, himg⟩ := exists_isLeftAdjoint_restriction_of_forall_slice hq
    (vanishingValues_coCartesian (v := v) (U := dgPointsIn O) hq)
    (InfinityCat.fullSubcomplex K (dgPointsIn S)) (fun x => (hext x).1) (fun x => (hext x).2)
  refine ⟨L, hadj, hff, himg.trans (congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun s => ?_))⟩
  refine (mem_valuesIn_vanishingValues_iff hq s).trans (forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [InfinityCat.MarkedPair.value_app_eq]

variable [∀ X : Prestack k, HasShift (qcohHo.obj (op X)) ℤ]
  [∀ X : Prestack k, Preadditive (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasZeroObject (qcohHo.obj (op X))]
  [∀ (X : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op X)) n).Additive]
  [∀ X : Prestack k, Pretriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasCoproducts.{u} (qcohHo.obj (op X))]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).CommShift ℤ]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).IsTriangulated]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y) (J : Type u),
    Limits.PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- **Pullback to the locus of one cycle has a left adjoint** when the ends of the edges over the
inclusion into its Koszul algebra go to strongly initial dg points. -/
theorem isRightAdjoint_sheafPullback_koszulLocus {U : Prestack k} (φ : W ⟶ U)
    (hw : IsStronglyInitial w) (hwT : (dgPoints.algebra W).app _ w = algebraVertex T)
    {S : Set (W.points _⦋0⦌)} (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
    (hSeq : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn S ↔ ∀ a : Fin 1,
            IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] a)))))
    (hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun a : Fin 1 =>
            CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] a))) = ⊤))
    (hφ : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge w y),
      (dgPoints.algebra W).app _ g.edge =
        (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge →
      IsStronglyInitial ((dgPointsMap φ).app _ y)) :
    (sheafPullback (subprestackMap _ hS ≫ φ)).IsRightAdjoint := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hT := isEquivalence_toAnimated (k := k)
  have hv : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  obtain ⟨L, hL, hff, himg⟩ := exists_isLeftAdjoint_restriction_koszulLocus hw hwT hS hSeq hO
  -- the end of an edge over the inclusion into the Koszul algebra lies on the locus
  obtain ⟨g₁, hs, hvg, -⟩ := (isCoCartesianFibration_of_leftFibrations hv).2 w
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge
    ((algebraEdge _).src_eq.trans hwT.symm)
  obtain ⟨v', hv'⟩ : ∃ v', (dgPoints W : SSet.{u + 1}).δ 0 g₁ = v' := ⟨_, rfl⟩
  let α : SSet.Edge w v' := SSet.Edge.mk g₁ hs hv'
  have hv'S : v' ∈ dgPointsIn S :=
    (hSeq v' α (koszulSemifree ![f]) (koszulIncl ![f]) hvg).2 fun a =>
      (toZeroHomology_koszulIncl ![f] a).symm ▸ IsNilpotent.zero
  -- the slice under it maps into the locus
  let U' := pointSlice W v'.1.1
  let j := pointSlice.toBase W v'.1.1
  have hjS : ∀ p : U'.points _⦋0⦌, (Hom.points j).app _ p ∈ S := fun p => by
    have := pointSlice.quasicategory_base W
    obtain ⟨g⟩ := (HomInitial.isStronglyInitial_identity (X := W.points) v'.1.1).nonempty_edge p
    exact hS _ _ (g.map (Hom.points j))
      (Set.mem_of_eq_of_mem (pointSlice.toBase_identityPoint W v'.1.1) hv'S)
  let j' : U' ⟶ subprestack _ hS :=
    ObjectProperty.homMk (Over.homMk
      (SSet.Subcomplex.lift (Hom.points j) (range_le_fullSubcomplex _ hjS))
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (Over.w j.hom)))
  have hj' : j' ≫ subprestackMap _ hS = j :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (SSet.Subcomplex.lift_ι (Hom.points j) (range_le_fullSubcomplex _ hjS)))
  have ho := pointSlice.isStronglyInitial_identityDGPoint W v' hT
  have hoj := pointSlice.dgPointsMap_identityDGPoint W v'
  let ι := sheafPullback (subprestackMap _ hS)
  have hext : ∀ M, ∃ N, ZeroValuesOn hM O (𝟙 W) N ∧ Nonempty (ι.obj N ≅ M) :=
    exists_zeroValuesOn_pullback_iso hS hM O (𝟙 W) hL hff himg
  have hbij : ∀ N, ZeroValuesOn hM O (𝟙 W) N → ∀ N', Function.Bijective
      fun ψ : N ⟶ N' => ι.map ψ :=
    bijective_map_of_zeroValuesOn hS hM O (𝟙 W) hL hff himg
  have hj'ι : ι ⋙ sheafPullback j' = sheafPullback j := by
    rw [← hj', sheafPullback_comp]
  -- pullback to the slice from the locus has a left adjoint and detects zero sheaves
  have hR : (sheafPullback j').IsRightAdjoint := Functor.IsUniversalArrowTo.isRightAdjoint fun b =>
    by
    obtain ⟨N, η, hN, hη⟩ :=
      exists_universalArrow_zeroValuesOn_koszul hw α hvg hO j ho hoj b
    refine ⟨ι.obj N, η ≫ eqToHom (Functor.congr_obj hj'ι N).symm, fun M => ?_⟩
    obtain ⟨N', -, ⟨i⟩⟩ := hext M
    let η' := η ≫ eqToHom (Functor.congr_obj hj'ι N).symm
    have h₁ : Function.Bijective fun ψ : N ⟶ N' => η' ≫ (sheafPullback j').map (ι.map ψ) := by
      have e : (fun ψ : N ⟶ N' => η' ≫ (sheafPullback j').map (ι.map ψ)) =
          ((Iso.refl b).homCongr (eqToIso (Functor.congr_obj hj'ι N').symm)) ∘
            fun ψ => η ≫ (sheafPullback j).map ψ := funext fun ψ => by
        have hc := Functor.congr_hom hj'ι ψ
        simp only [Functor.comp_map] at hc
        simp [η', Iso.homCongr, hc]
      rw [e]
      exact (Equiv.bijective _).comp (hη N')
    have h₂ : Function.Bijective fun χ : ι.obj N ⟶ ι.obj N' => η' ≫ (sheafPullback j').map χ :=
      (Function.Bijective.of_comp_iff _ (hbij N hN N')).1 h₁
    refine ((Function.Bijective.of_comp_iff _ ((Iso.refl (ι.obj N)).homCongr i).bijective).1 ?_)
    have e : (fun χ : ι.obj N ⟶ M => η' ≫ (sheafPullback j').map χ) ∘
        ((Iso.refl (ι.obj N)).homCongr i) =
        ((Iso.refl b).homCongr ((sheafPullback j').mapIso i)) ∘
          fun χ => η' ≫ (sheafPullback j').map χ := funext fun χ => by
      simp [Iso.homCongr]
    exact e ▸ (Equiv.bijective _).comp h₂
  have hcons : ∀ M, IsZero ((sheafPullback j').obj M) → IsZero M := fun M hM' => by
    obtain ⟨N, hN, ⟨i⟩⟩ := hext M
    have h₀ : IsZero ((sheafPullback j).obj N) :=
      hM'.of_iso ((eqToIso (Functor.congr_obj hj'ι N).symm) ≪≫ (sheafPullback j').mapIso i)
    exact (ι.map_isZero (isZero_of_isZero_sheafPullback_koszul hw α hvg hO j ho hoj hN h₀)).of_iso
      i.symm
  -- pullback from the target to the slice is an equivalence
  have hψ : (sheafPullback (j ≫ φ)).IsEquivalence :=
    isEquivalence_sheafPullback_of_isStronglyInitial (j ≫ φ) ho
      (by
        rw [dgPointsMap_comp]
        exact (congrArg (fun y => IsStronglyInitial ((dgPointsMap φ).app _ y)) hoj).mpr
          (hφ v' α hvg))
  have e : sheafPullback (subprestackMap _ hS ≫ φ) ⋙ sheafPullback j' =
      sheafPullback (j ≫ φ) := by
    rw [← sheafPullback_comp, ← Category.assoc, hj']
  refine Functor.isRightAdjoint_of_forall_comp.{u} (A := PUnit.{u + 1})
    (sheafPullback (subprestackMap _ hS ≫ φ))
    (fun _ => Adjunction.ofIsRightAdjoint (sheafPullback j')) (fun M h => hcons M (h ⟨⟩)) ?_
  intro _ b
  rw [e, Functor.leftAdjointObjIsDefined_iff_exists_universal]
  exact ⟨_, _, (sheafPullback (j ≫ φ)).asEquivalence.symm.toAdjunction.isUniversalArrowTo_unit b⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
