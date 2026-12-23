import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Pullback and tensoring with a class over cut-out loci

Let `p : U ⟶ P` be a map of prestacks over `W_dR` and `c` a class of sheaves on `U`.  The functor
`N ↦ O ⊗ p^* N`, for `O` of class `c`, commutes with restriction to parts, so it respects sheaves
supported on a locus and morphisms invertible on one.

## Main results

* `SatakeTheory.Tori.nonempty_line_comp_sheafPullback_iso`: restriction;
* `SatakeTheory.Tori.AcyclicOver.line`, `SatakeTheory.Tori.isIso_restrictTo_line`: loci;
* `SatakeTheory.Tori.nonempty_commShift_tensorClass`: shifts.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet DerivedGeometry InfinityCat
  InfinityFoundations

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] [CharZero k]

/-- Equivalences carry zero objects to zero objects. -/
theorem isZero_obj_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (E : C ⥤ D)
    [E.IsEquivalence] {Z : C} (hZ : IsZero Z) : IsZero (E.obj Z) where
  unique_to Y := (hZ.unique_to (E.objPreimage Y)).map fun h => @Equiv.unique _ _ h
    ((E.objObjPreimageIso Y).homToEquiv.symm.trans
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm)
  unique_from Y := (hZ.unique_from (E.objPreimage Y)).map fun h => @Equiv.unique _ _ h
    ((E.objObjPreimageIso Y).homFromEquiv.symm.trans
      (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm)

/-- The homology of a pullback is that of the sheaf at the image. -/
theorem homologyVanishes_sheafPullback_iff {Y Z : Prestack k} (f : Y ⟶ Z) (N : qcohHo.obj (op Z))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (∀ a, ((valueTuple Y ((sheafPullback f).obj N).as.as y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple Z N.as.as ((dgPointsMap f).app _ y)).obj a).toDGModule.HomologyVanishes n :=
  Iff.of_eq (congrArg (fun v : SemifreeTuple k => ∀ a, (v.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback f N.as.as y))

/-- The pullback of a zero sheaf is zero. -/
theorem isZero_sheafPullback {Y Z : Prestack k} (f : Y ⟶ Z) {N : qcohHo.obj (op Z)}
    (hN : IsZero N) : IsZero ((sheafPullback f).obj N) :=
  (isZero_iff_forall_homologyVanishes _).2 fun y n =>
    (homologyVanishes_sheafPullback_iff f N y n).2 ((isZero_iff_forall_homologyVanishes N).1 hN _ n)

/-- A sheaf restricts to zero on a part exactly when it has no homology at its points. -/
theorem isZero_sheafPullback_subprestackMap_iff {Y : Prestack k} {A : Set (Y.points _⦋0⦌)}
    (hA : ∀ a b, SSet.Edge a b → a ∈ A → b ∈ A) (N : qcohHo.obj (op Y)) :
    IsZero ((sheafPullback (subprestackMap Y hA)).obj N) ↔
      ∀ y ∈ dgPointsIn A, ∀ n a,
        ((valueTuple Y N.as.as y).obj a).toDGModule.HomologyVanishes n := by
  rw [isZero_iff_forall_homologyVanishes]
  constructor
  · intro h y hy n
    let z := (subprestack.dgPointsIso hA).inv.app _ ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
    have hz : (dgPointsMap (subprestackMap Y hA)).app _ z = y := by
      rw [← subprestack.dgPointsIso_hom_ι hA]
      exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hA) _ _)
    exact hz ▸ (homologyVanishes_sheafPullback_iff (subprestackMap Y hA) N z n).1 (h z n)
  · intro h y n
    refine (homologyVanishes_sheafPullback_iff (subprestackMap Y hA) N y n).2 (h _ ?_ n)
    rw [← subprestack.dgPointsIso_hom_ι hA]
    exact (vertex_mem_fullSubcomplex_iff _).1 (((subprestack.dgPointsIso hA).hom.app _ y).2)

/-- **Pullback and tensoring commute with restriction.** -/
theorem nonempty_line_comp_sheafPullback_iso {U P U₀ P₀ : Prestack k} {p : U ⟶ P} {t : U₀ ⟶ U}
    {p₀ : U₀ ⟶ P₀} {s : P₀ ⟶ P} (w : t ≫ p = p₀ ≫ s) (c : SheafClasses U) :
    Nonempty ((sheafPullback p ⋙ tensorClass c) ⋙ sheafPullback t ≅
      sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass t c)) := by
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t c
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (eqToIso (sheafPullback_square w)) _ ≪≫ Functor.associator _ _ _⟩

variable {W : ClassicalPrestack k} {S O : Set W.obj} {U P : Prestack k} {p : U ⟶ P}
  {t : P ⟶ deRham W} (h : CutOut W S O)

include h in
/-- A sheaf supported on a locus stays so. -/
theorem AcyclicOver.line (c : (SheafClasses U)ˣ) {N : qcohHo.obj (op P)}
    (hN : AcyclicOver t O N) :
    AcyclicOver (p ≫ t) O ((sheafPullback p ⋙ tensorClass (c : SheafClasses U)).obj N) := by
  have hA := subprestack.preimage_closed h.deRhamSet_open_closed t
  have hA' := subprestack.preimage_closed h.deRhamSet_open_closed (p ≫ t)
  refine (isZero_sheafPullback_subprestackMap_iff hA' _).1 ?_
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι hA p hA' fun _ hx => hx).symm (c : SheafClasses U)
  have : (tensorClass (pullbackClass (subprestackMap U hA') (c : SheafClasses U))).IsEquivalence :=
    isEquivalence_tensorClass (Units.map (pullbackClass _) c)
  have h₀ : IsZero ((sheafPullback (subprestackMap P hA)).obj N) :=
    (isZero_sheafPullback_subprestackMap_iff hA N).2 hN
  have h₁ := isZero_sheafPullback (subprestack.map hA p hA' fun _ hx => hx) h₀
  have h₂ := isZero_obj_of_isEquivalence
    (tensorClass (pullbackClass (subprestackMap U hA') (c : SheafClasses U))) h₁
  exact (θ.app N).isZero_iff.2 h₂

/-- A morphism invertible on a locus stays so. -/
theorem isIso_restrictTo_line (c : SheafClasses U) {N N' : qcohHo.obj (op P)} (f : N ⟶ N')
    (hf : IsIso ((restrictTo t h).map f)) :
    IsIso ((restrictTo (p ≫ t) h).map ((sheafPullback p ⋙ tensorClass c).map f)) := by
  have hA := subprestack.preimage_closed h.deRhamSet_closed t
  have hA' := subprestack.preimage_closed h.deRhamSet_closed (p ≫ t)
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι hA p hA' fun _ hx => hx).symm c
  have h₁ : IsIso ((sheafPullback (subprestack.map hA p hA' fun _ hx => hx) ⋙
      tensorClass (pullbackClass (subprestackMap U hA') c)).map ((restrictTo t h).map f)) :=
    inferInstance
  exact (NatIso.isIso_map_iff θ f).2 h₁

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)

include hψ

/-- Tensoring with a class commutes with shifts. -/
theorem exists_commShift_tensorClass (c : SheafClasses U) :
    Nonempty ((tensorClass c).CommShift ℤ) := by
  have := quasicategory_dgAlgebra k
  have hS := isStableCategory_qcoh U
  have := hS.quasicategory
  let _ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := iH U
  let _ : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iP U
  have : HasZeroObject (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iZ U
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive := iA U
  let _ : Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1})) := iT U
  obtain ⟨ψ, hdist⟩ := hψ U
  obtain ⟨h, -⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh U : SSet.{u + 1})) (D := (QCoh U : SSet.{u + 1}))
    ((preservesColimitsInEachVariable_qcoh_of_field (isCoCartesianFamily_moduleFamilyProj k) U
      (Operators.exists_tensorProduct _).choose_spec).1 (exists_sheafClass_eq c).choose)
    hS.exists_zero ψ ψ hS.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh U) fun _ => inferInstance) hdist hdist
  exact ⟨h⟩

/-- Tensoring with an invertible class commutes with shifts. -/
theorem nonempty_commShift_tensorClass (c : (SheafClasses U)ˣ) :
    Nonempty ((tensorClass (c : SheafClasses U)).CommShift ℤ) :=
  exists_commShift_tensorClass hψ c.val

end SatakeTheory.Tori

end
