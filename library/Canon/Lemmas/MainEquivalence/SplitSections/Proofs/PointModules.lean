import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartSheaf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ScalarTorsion
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances

/-!
# The modules of sheaves at dg points

At a dg point over the semifree algebra `R` a sheaf has a module over `R`.  This is additive, it is
an equivalence on affine prestacks, and it commutes with pullback.  An endomorphism of a sheaf that
is a scalar at a dg point is the image of the scalar at the end of each edge.

If a sheaf vanishes at the points where a function on `R` is invertible, its sections at the dg
point are killed by powers of the function.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.19.

## Main definitions and results

* `MainEquivalence.pointModule`: the module at a dg point.
* `MainEquivalence.pointModule_map_eq_scalarEnd`: scalars along an edge.
* `MainEquivalence.exists_pow_scalarEnd_comp_eq_zero`: torsion.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet InfinityCat InfinityFoundations
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne
open DerivedGeometry.PerfectStacks (pointFunctor)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X Y : Prestack k}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (hm) in
/-- The module of a sheaf at a dg point. -/
abbrev pointModule {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    ColoursQCoh hm Y ⥤ hoFunctor.obj (moduleCategory R) :=
  pointFunctor (isSymmetricMonoidal_qcohProj hm Y) hy

/-- The module of a pullback at a dg point is that at the image. -/
theorem nonempty_pullback_pointModule_iso (f : X ⟶ Y) {x : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hx : (dgPoints.algebra X).app _ x = algebraVertex R)
    (hfx : (dgPointsMap f).app _ x = y) (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) :
    Nonempty (pullbackColourMap hm f ⋙ pointModule hm hx ≅ pointModule hm hy) := by
  let LX := hoToColours hm X
  let LY := hoToColours hm Y
  have : LX.IsEquivalence := isEquivalence_underlyingToColours _
  have : LY.IsEquivalence := isEquivalence_underlyingToColours _
  let φ := HoCat.functor (underlyingFunctor (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
    (isSymMonFunctor_pullback hm f))
  have h : φ ⋙ (hoFunctor.map (Prestack.pointValue hx)).toFunctor =
      (hoFunctor.map (Prestack.pointValue hy)).toFunctor := by
    have := congrArg (fun g => (hoFunctor.map g).toFunctor)
      (underlyingPullback_comp_pointValue f hx hfx hy)
    rw [Functor.map_comp] at this
    exact this
  let e : pullbackColourMap hm f ⋙ LX.inv ≅ LY.inv ⋙ φ :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight LY.asEquivalence.counitIso.symm _ ≪≫ 
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft LY.inv
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
            (isSymMonFunctor_pullback hm f)) LX.inv ≪≫ Functor.associator _ _ _ ≪≫ 
              Functor.isoWhiskerLeft φ LX.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso h)⟩

section

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- On an affine prestack the module at the initial point determines the sheaf. -/
theorem isEquivalence_pointModule (hy : IsStronglyInitial y) :
    (pointModule hm hR).IsEquivalence := by
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  have := quasicategory_moduleCategory R
  have := quasicategory_underlyingSSet_qcohMonoidal hm Y
  have : (hoFunctor.map (Prestack.pointValue hR)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_pointValue hm.1 hR hy)
  exact inferInstanceAs ((hoToColours hm Y).inv ⋙ 
    (hoFunctor.map (Prestack.pointValue hR)).toFunctor).IsEquivalence

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
include hR in
/-- The identity of a dg point lies over the same algebra. -/
theorem algebra_identityDGPoint :
    (dgPoints.algebra (pointSlice Y y.1.1)).app _ (pointSlice.identityDGPoint Y y) =
      algebraVertex R := by
  rw [← hR, ← dgPointsMap_algebra (pointSlice.toBase Y y.1.1)]
  exact congrArg ((dgPoints.algebra Y).app _) (pointSlice.dgPointsMap_identityDGPoint Y y)

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable [Preadditive (hoFunctor.obj (moduleCategory R))]

/-- **The module at a dg point is additive.** -/
theorem additive_pointModule : (pointModule hm hR).Additive := by
  let V := pointModule hm (algebra_identityDGPoint hR)
  have : V.IsEquivalence := isEquivalence_pointModule _
    (pointSlice.isStronglyInitial_identityDGPoint Y y (isEquivalence_toAnimated k))
  have : HasBinaryProducts (ColoursQCoh hm (pointSlice Y y.1.1)) := inferInstance
  have : V.Additive := Functor.additive_of_preserves_binary_products V
  obtain ⟨e⟩ := nonempty_pullback_pointModule_iso (hm := hm) (pointSlice.toBase Y y.1.1)
    (algebra_identityDGPoint hR) (pointSlice.dgPointsMap_identityDGPoint Y y) hR
  exact Functor.additive_of_iso e

end

section Scalars

variable {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R)
  (hS : (dgPoints.algebra Y).app _ z = algebraVertex S)

/-- The module of the structure sheaf is the algebra. -/
theorem nonempty_pointModule_unit_iso :
    Nonempty ((pointModule hm hR).obj (𝟙_ _) ≅ hoObj (unitObject R)) := by
  obtain ⟨K, hK, ⟨i⟩, ⟨j⟩⟩ :=
    PerfectStacks.exists_pointFunctor_iso (isSymmetricMonoidal_qcohProj hm Y) hR
  exact ⟨(i.app _).symm ≪≫ K.mapIso (Functor.Monoidal.εIso (PerfectStacks.evaluationColours
    (isSymmetricMonoidal_qcohProj hm Y) y)).symm ≪≫ j⟩

/-- The endomorphisms of the module of the structure sheaf are the scalars. -/
theorem bijective_scalarEnd_pointModule_unit : Function.Bijective fun r : R.1.zeroHomology =>
    scalarEnd r ((pointModule hm hR).obj (𝟙_ _)) := by
  obtain ⟨i⟩ := nonempty_pointModule_unit_iso (hm := hm) hR
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp
    ((Iso.homCongr i.symm i.symm).bijective.comp (bijective_scalarEnd_unitObject (R := R)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.inv)
    (scalarEnd_naturality t i.hom)).trans (by simp))

/-- **Scalars along an edge**: an endomorphism that is a scalar at a dg point is the image of the
scalar at the end of an edge. -/
theorem pointModule_map_eq_scalarEnd {φ : R.1 ⟶ S.1} (e : SSet.Edge y z)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) {M : ColoursQCoh hm Y}
    {t : M ⟶ M} {r : R.1.zeroHomology} (ht : (pointModule hm hR).map t = scalarEnd r _) :
    (pointModule hm hS).map t = scalarEnd (CommDGAlgCat.zeroHomologyMap φ r) _ := by
  obtain ⟨j⟩ := PerfectStacks.nonempty_pointFunctor_edgeIso
    (isSymmetricMonoidal_qcohProj hm Y) hR hS φ e he
  have hn := scalarEnd_naturality (CommDGAlgCat.zeroHomologyMap φ r) (j.hom.app M)
  rw [← NatIso.naturality_2 j, Functor.comp_map, ht, map_baseChange_scalarEnd]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.inv.app M) hn).trans
    ((Category.assoc _ _ _).trans ((congrArg _ (j.hom_inv_id_app M)).trans (Category.comp_id _))))

end Scalars

section Torsion

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) {f : R.1.zeroHomology}

omit [Quasicategory (DGAlgebra k)] in
include hR in
/-- A sheaf that is acyclic where a function is invertible has homology killed by its powers. -/
theorem exists_pow_smul_eq_zero (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) →
        ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y w),
          (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge →
            ∀ n a, ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n)
    {M : SemifreeModule R.1.obj} (hM : valueTuple Y F y = oneTuple R M) (n : ℤ)
    (m : M.toDGModule.homology n) : ∃ N : ℕ, f ^ N • m = 0 := by
  obtain ⟨S, φ, hφ, hloc⟩ := exists_localisation_model R f
  obtain ⟨w, e, he⟩ := exists_dgPoints_edge hR φ
  have hu : IsUnit (CommDGAlgCat.zeroHomologyMap φ f) := by
    let := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
    have := hloc
    exact IsLocalization.Away.algebraMap_isUnit (S := S.1.zeroHomology) f
  obtain ⟨M', N, hM', hN, hg⟩ := exists_homology_baseChange F e hφ he
  obtain rfl : M' = M :=
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp (hM'.symm.trans hM)).2.2) 0
  obtain ⟨g, hg⟩ := hg n
  have hv := hF S φ hu w e he n
  rw [hN] at hv
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hv (⟨0, Nat.one_pos⟩ : Fin 1))
  exact hg.exists_pow_smul_eq_zero hloc (Subsingleton.elim _ _)

variable [Preadditive (hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (hoFunctor.obj (moduleCategory R))]

/-- **Torsion**: sections of a sheaf that vanishes where a function is invertible are killed by
powers of the function. -/
theorem exists_pow_scalarEnd_comp_eq_zero {M : ColoursQCoh hm Y}
    (hM : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      IsUnit (CommDGAlgCat.zeroHomologyMap φ f) →
        ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y w),
          (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge →
            ∀ hS : (dgPoints.algebra Y).app _ w = algebraVertex S,
              IsZero ((pointModule hm hS).obj M))
    (v : (pointModule hm hR).obj (𝟙_ _) ⟶ (pointModule hm hR).obj M) :
    ∃ N : ℕ, scalarEnd (f ^ N) _ ≫ v = 0 := by
  let L := hoToColours hm Y
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨(F : (QCoh Y : SSet.{u + 1}) _⦋0⦌), hF⟩ :=
    Truncated.HomotopyCategory.mk_surjective (L.inv.obj M)
  obtain ⟨N', hN'⟩ := exists_eq_moduleObject ((Prestack.pointValue hR).app _ F)
  have hN : valueTuple Y F y = oneTuple R N' := by
    rw [valueTuple_eq_pointValue hR, hN', moduleOf_moduleObject]
  have ht := exists_pow_smul_eq_zero hR F (fun S φ hφ w e he n => by
    have hS : (dgPoints.algebra Y).app _ w = algebraVertex S := by
      have h' := SSet.δ_naturality_apply (dgPoints.algebra Y) (n := 0) 0 e.edge
      rwa [e.tgt_eq, he, (algebraEdge φ).tgt_eq] at h'
    have h₁ : IsZero ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj F)) := by
      rw [show (hoObj F : hoFunctor.obj (QCoh Y : SSet.{u + 1})) = L.inv.obj M from hF]
      exact hM S φ hφ w e he hS
    rw [valueTuple_eq_pointValue hS]
    exact fun _ => (isZero_pointValue_iff hS F).1 h₁ n) hN 0
  have e : (pointModule hm hR).obj M ≅ hoObj (moduleObject R N') :=
    eqToIso ((congrArg (hoFunctor.map (Prestack.pointValue hR)).toFunctor.obj hF.symm).trans
      (congrArg hoObj hN'))
  obtain ⟨j⟩ := nonempty_pointModule_unit_iso (hm := hm) hR
  obtain ⟨N, hN⟩ := PerfectStacks.exists_pow_scalarEnd_comp_eq_zero j ht (v ≫ e.hom)
  exact ⟨N, (cancel_mono e.hom).1 (by simpa using hN)⟩

end Torsion


end MainEquivalence

end
