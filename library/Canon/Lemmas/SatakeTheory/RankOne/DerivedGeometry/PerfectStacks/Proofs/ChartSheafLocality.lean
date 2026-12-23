import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartSheaf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LocalisationTorsion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ScalarTorsion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact

/-!
# Torsion, covers and generation for pushforwards from affine opens

Let `A` be the pushforward of the structure sheaf of an affine open with dg point `y` initial in
it.  A sheaf `F` has `A ⊗ F = 0` exactly when its value at `y` is acyclic.  So sections of `A ⊗ F`
are torsion where the values of `F` vanish on localisations, the pushforwards from a cover detect
zero sheaves, and the unit detects whether `A ⊗ F` is zero.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_comp_mulBy_chartSheaf_eq_zero`: torsion.
* `DerivedGeometry.PerfectStacks.isZero_of_forall_isZero_tensor_chartSheaf`: covers.
* `DerivedGeometry.PerfectStacks.isZero_chartSheaf_tensor_of_sections`: generation by the unit.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))

/-- **Pushforwards from a cover detect zero sheaves**, read at the dg points of the cover. -/
theorem isZero_of_forall_isZero_pointFunctor (hT : InfinityCat.IsEquivalence (toAnimated k))
    {κ : Type w} {c : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {R : κ → {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : ∀ i, (dgPoints.algebra X).app _ (c i) = algebraVertex (R i))
    (hc : ∀ i, IsAffineOpenPoint X (c i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
      ∃ i, Nonempty (SSet.Edge (c i).1.1 x))
    (M : HomotopyQCoh X hY) (h : ∀ i, IsZero ((pointFunctor hY (hR i)).obj M)) : IsZero M := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X
  have := hS.quasicategory
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨(F : (QCoh X : SSet.{u + 1}) _⦋0⦌), hF⟩ :=
    Truncated.HomotopyCategory.mk_surjective (LC.inv.obj M)
  have hacyclic : ∀ i n a, ((valueTuple X F (c i)).obj a).toDGModule.HomologyVanishes n := by
    intro i n
    have h' : IsZero ((hoFunctor.map (Prestack.pointValue (hR i))).toFunctor.obj
      (LC.inv.obj M)) := h i
    rw [← hF] at h'
    rw [valueTuple_eq_pointValue (hR i)]
    exact fun _ => (isZero_pointValue_iff (hR i) F).1 h' n
  have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)
      (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), v = algebraVertex R →
      (∀ n a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) → IsZero (hoObj x) := by
    rintro v x R rfl h
    have := quasicategory_moduleCategory R
    let : Preadditive (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) :=
      hoPreadditive (isStableCategory_moduleCategory R)
    exact isZero_hoObj_of_isZeroVertex
      ((isZeroVertex_moduleCategory_iff x).2 fun n => (forall_tupleOf_iff x n).1 (h n))
  let : Preadditive (hoFunctor.obj (QCoh X : SSet.{u + 1})) := hoPreadditive hS
  have hstab : ∀ v : (DGAlgebra k) _⦋0⦌,
      SSet.IsStableCategory (underlying (modProj v) : SSet.{u + 1}) := fun v => by
    obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
    exact isStableCategory_moduleCategory R
  let : ∀ i, Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1})) :=
    fun i => hoPreadditive (hstab _)
  refine IsZero.of_full_of_faithful_of_isZero LC.inv M ?_
  rw [← hF]
  exact isZero_of_isZero_evaluation hT hc hcov _ fun i => key _ (R i) (hR i) (hacyclic i)

variable {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra X).app _ y = algebraVertex R)

/-- Where a sheaf vanishes at a dg point receiving the localisations at `f`, maps from the unit
into its value are killed by powers of `f`. -/
theorem exists_pow_scalarEnd_comp_pointFunctor_eq_zero
    [Preadditive (hoFunctor.obj (moduleCategory R))]
    [HasBinaryBiproducts (hoFunctor.obj (moduleCategory R))]
    {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ z = algebraVertex S) {f : R.1.zeroHomology}
    (hedge : ∀ (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S'.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) →
        ∀ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y w),
          (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge → Nonempty (SSet.Edge z w))
    {M : HomotopyQCoh X hY} (hM : IsZero ((pointFunctor hY hS).obj M))
    {W : hoFunctor.obj (moduleCategory R)} (j : W ≅ hoObj (unitObject R))
    (v : W ⟶ (pointFunctor hY hR).obj M) : ∃ N : ℕ, scalarEnd (f ^ N) W ≫ v = 0 := by
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨(F : (QCoh X : SSet.{u + 1}) _⦋0⦌), hF⟩ :=
    Truncated.HomotopyCategory.mk_surjective (LC.inv.obj M)
  have hM' : IsZero ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj F)) := by
    rw [show (hoObj F : hoFunctor.obj (QCoh X : SSet.{u + 1})) = LC.inv.obj M from hF]
    exact hM
  obtain ⟨N', hN'⟩ := exists_eq_moduleObject ((Prestack.pointValue hR).app _ F)
  have hN : valueTuple X F y = oneTuple R N' := by
    rw [valueTuple_eq_pointValue hR, hN', moduleOf_moduleObject]
  have ht := exists_pow_smul_eq_zero_of_edges F hR hedge
    (fun n => by
      rw [valueTuple_eq_pointValue hS]
      exact fun _ => (isZero_pointValue_iff hS F).1 hM' n) hN 0
  have e : (pointFunctor hY hR).obj M ≅ hoObj (moduleObject R N') :=
    eqToIso ((congrArg (hoFunctor.map (Prestack.pointValue hR)).toFunctor.obj hF.symm).trans
      (congrArg hoObj hN'))
  obtain ⟨N, hN⟩ := exists_pow_scalarEnd_comp_eq_zero j ht (v ≫ e.hom)
  exact ⟨N, (cancel_mono e.hom).1 (by simpa using hN)⟩

variable (hdiag : HasAffineDiagonal X.proj) (hy : IsAffineOpenPoint X y.1.1)

include hR in
/-- The evaluation factors through the modules, the unit going to the algebra. -/
private theorem exists_factorisation :
    ∃ E : hoFunctor.obj (moduleCategory R) ⥤ Colours (isOperatorCategory_homotopyIndex
        (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y))),
      E.Full ∧ E.Faithful ∧ Nonempty (pointFunctor hY hR ⋙ E ≅ evaluationColours hY y) ∧
      Nonempty ((pointFunctor hY hR).obj (𝟙_ (HomotopyQCoh X hY)) ≅ hoObj (unitObject R)) := by
  obtain ⟨K, hK, ⟨i⟩, ⟨j⟩⟩ := exists_pointFunctor_iso hY hR
  exact ⟨K.inv, inferInstance, inferInstance, ⟨Functor.isoWhiskerRight i.symm K.inv ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ K.asEquivalence.unitIso.symm ≪≫
    Functor.rightUnitor _⟩, ⟨(i.app _).symm ≪≫
      K.mapIso (Functor.Monoidal.εIso (evaluationColours hY y)).symm ≪≫ j⟩⟩

/-- The products with the pushforward are local for the open. -/
private theorem isIso_chartSheaf_tensor (F : HomotopyQCoh X hY) :
    IsIso ((chartAdjunction hY hdiag hy).unit.app (chartSheaf hY hdiag hy ⊗ F)) :=
  isIso_chartAdjunction_unit_tensor hY hdiag hy _ F
    (inferInstanceAs (IsIso ((chartAdjunction hY hdiag hy).unit.app
      ((chartPushforward hY hdiag hy).obj (𝟙_ _)))))

variable [Preadditive (HomotopyQCoh X hY)] [HasBinaryBiproducts (HomotopyQCoh X hY)]

include hR in
/-- A product with the pushforward vanishes exactly when the value does. -/
theorem isZero_chartSheaf_tensor_iff (F : HomotopyQCoh X hY) :
    IsZero (chartSheaf hY hdiag hy ⊗ F) ↔ IsZero ((pointFunctor hY hR).obj F) := by
  have := quasicategory_moduleCategory R
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  have := additive_pointFunctor hY hdiag hy hR
  obtain ⟨E, _, _, ⟨i⟩, -⟩ := exists_factorisation hY hR
  exact isZero_tensor_iff_isZero_value (evaluationColours hY y) η[chartSheaf hY hdiag hy]
    (chartAdjunction hY hdiag hy) i (isIso_chartSheaf_tensor hY hdiag hy F)

/-- **Pushforwards from a cover detect zero sheaves.** -/
theorem isZero_of_forall_isZero_tensor_chartSheaf (hT : InfinityCat.IsEquivalence (toAnimated k))
    {κ : Type w} {c : κ → (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hc : ∀ i, IsAffineOpenPoint X (c i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) →
      ∃ i, Nonempty (SSet.Edge (c i).1.1 x))
    (M : HomotopyQCoh X hY) (h : ∀ i, IsZero (M ⊗ chartSheaf hY hdiag (hc i))) : IsZero M := by
  choose R hR using fun i => (⟨_, CoherentNerve.eq_ofNerve_zero _⟩ :
    ∃ R, (dgPoints.algebra X).app _ (c i) = algebraVertex R)
  exact isZero_of_forall_isZero_pointFunctor hY hT hR hc hcov M fun i =>
    (isZero_chartSheaf_tensor_iff hY (hR i) hdiag (hc i) M).1 ((h i).of_iso (β_ _ _))

variable [MonoidalPreadditive (HomotopyQCoh X hY)]

/-- **Torsion**: where a sheaf vanishes on an open whose dg point receives the localisations at
`f`, each section of its product with the pushforward is killed by a power of `f`. -/
theorem exists_comp_mulBy_chartSheaf_eq_zero
    {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hz : IsAffineOpenPoint X z.1.1) {f : R.1.zeroHomology}
    (hedge : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) →
        ∀ (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y w),
          (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge → Nonempty (SSet.Edge z w))
    {F : HomotopyQCoh X hY} (hF : IsZero (F ⊗ chartSheaf hY hdiag hz))
    (x : 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy ⊗ F) :
    ∃ n : ℕ, x ≫ mulBy (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy from
      chartSectionsEquiv hY hdiag hy hR (f ^ n)) ▷ F = 0 := by
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra X).app _ z = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hFz := (isZero_chartSheaf_tensor_iff hY hS hdiag hz F).1 (hF.of_iso (β_ _ _))
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have := additive_pointFunctor hY hdiag hy hR
  obtain ⟨E, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_factorisation hY hR
  refine exists_whiskerRight_eq_zero_of_value (evaluationColours hY y) η[chartSheaf hY hdiag hy]
    (chartAdjunction hY hdiag hy) i (isIso_chartSheaf_tensor hY hdiag hy F)
    (fun n => mulBy (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy from
      chartSectionsEquiv hY hdiag hy hR (f ^ n)))
    (fun n => scalarEnd (f ^ n) _) (fun n => ?_)
    (exists_pow_scalarEnd_comp_pointFunctor_eq_zero hY hR hS hedge hFz j) x
  rw [mulBy, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  exact (exists_chartScalarSections hY hdiag hy hR).choose_spec _

variable [HasShift (hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ] [HasShift (HomotopyQCoh X hY) ℤ]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  (LC : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ HomotopyQCoh X hY) [LC.CommShift ℤ]
  (hLC : LC = underlyingToColours (qcohTensorCategory X hY))

include φ hLC in
omit [MonoidalPreadditive (HomotopyQCoh X hY)] in
/-- **Generation by the unit**: the sections of the shifts detect whether the product with the
pushforward vanishes. -/
theorem isZero_chartSheaf_tensor_of_sections (M : HomotopyQCoh X hY)
    (hM : ∀ (n : ℤ) (x : 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy ⊗ M⟦n⟧), x = 0) :
    IsZero (chartSheaf hY hdiag hy ⊗ M) := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra X).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have := quasicategory_dgAlgebra k
  obtain ⟨hC, -, -⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X
  have hst := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have := additive_pointFunctor hY hdiag hy hR
  obtain ⟨E, _, _, ⟨i⟩, ⟨j⟩⟩ := exists_factorisation hY hR
  rw [isZero_chartSheaf_tensor_iff hY hR hdiag hy]
  let L := underlyingToColours (qcohTensorCategory X hY)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let c : ∀ Z : hoFunctor.obj (QCoh X : SSet.{u + 1}), L.obj Z ≅ LC.obj Z :=
    fun Z => eqToIso (congrArg (fun T => T.obj Z) hLC.symm)
  let Z := L.inv.obj M
  obtain ⟨(F : (QCoh X : SSet.{u + 1}) _⦋0⦌), hF⟩ := Truncated.HomotopyCategory.mk_surjective Z
  suffices h : IsZero ((hoFunctor.map (Prestack.pointValue hR)).toFunctor.obj (hoObj F)) by
    rw [show (hoObj F : hoFunctor.obj (QCoh X : SSet.{u + 1})) = Z from hF] at h
    exact h
  refine (isZero_pointValue_iff hR F).2 fun n => ?_
  rw [← neg_neg n]
  refine (isZero_valueHomology_shift_iff hR φ hC (hoObj F) (-n)).1 ?_
  obtain ⟨(V : (QCoh X : SSet.{u + 1}) _⦋0⦌), hV⟩ := Truncated.HomotopyCategory.mk_surjective
    ((shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (-n)).obj (hoObj F))
  let P₀ := (hoFunctor.map (Prestack.pointValue hR)).toFunctor
  -- maps from the unit into the value of the shift are sections
  let b' : M⟦(-n : ℤ)⟧ ≅ L.obj (hoObj V) :=
    (shiftFunctor _ (-n)).mapIso ((L.asEquivalence.counitIso.app M).symm ≪≫
        L.mapIso (eqToIso hF.symm) ≪≫ c _) ≪≫ (LC.commShiftIso (-n)).symm.app _ ≪≫
      (c _).symm ≪≫ L.mapIso (eqToIso hV.symm)
  let a : L.inv.obj (M⟦(-n : ℤ)⟧) ≅ hoObj V :=
    L.inv.mapIso b' ≪≫ L.asEquivalence.unitIso.symm.app _
  have h0 : ∀ v : hoObj (unitObject R) ⟶ P₀.obj (hoObj V), v = 0 := fun v => by
    have : j.hom ≫ v ≫ (P₀.mapIso a).inv = 0 :=
      eq_zero_of_sections (evaluationColours hY y) η[chartSheaf hY hdiag hy]
        (chartAdjunction hY hdiag hy) i (isIso_chartSheaf_tensor hY hdiag hy _) (hM (-n)) _
    exact (cancel_mono (P₀.mapIso a).inv).1 ((cancel_epi j.hom).1 (this.trans comp_zero.symm)
      |>.trans zero_comp.symm)
  obtain ⟨N, hN⟩ := exists_eq_moduleObject ((Prestack.pointValue hR).app _ V)
  obtain ⟨b⟩ := nonempty_unit_iso_shift_zero (R := R)
  have : Subsingleton
      ((moduleOf R ((Prestack.pointValue hR).app _ V)).toDGModule.homology 0) := by
    rw [← DGModule.homologyVanishes_iff_subsingleton, hN, moduleOf_moduleObject,
      ← forall_hom_shift_unit_eq_zero_iff R 0 N]
    intro g
    refine (cancel_mono (eqToHom (congrArg hoObj hN.symm))).1 ?_
    refine (cancel_epi (b.inv)).1 ?_ |>.trans zero_comp.symm
    exact (h0 _).trans comp_zero.symm
  rw [← hV, AddCommGrpCat.isZero_iff_subsingleton]
  exact (valueHomologyObjIso hR V).toLinearEquiv.toEquiv.subsingleton

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
