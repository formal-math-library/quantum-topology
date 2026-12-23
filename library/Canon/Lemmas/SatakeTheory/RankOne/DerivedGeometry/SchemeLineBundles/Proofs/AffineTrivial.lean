import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Proofs.DGPointsSurjective
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SchemeLineBundles.Proofs.AffinePoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.EigenRestriction

/-!
# Line bundles on the stack of a scheme are trivial on small affine opens

Let `F` take the schemes over `k` to derived stacks, with `Spec R` going to the prestack
corepresented by `R`.  A dg point under the identity of `Spec R` is initial, so sheaves on
`F (Spec R)` are modules at it; near each prime the module of a line bundle is free.  So around
each point of a scheme `X` some affine open has the line bundle trivial on its stack.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1.4.

## Main results

* `DerivedGeometry.PerfectStacks.exists_affine_iso_structureSheaf`: the affine open.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.Operators AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

/-- The homotopy functors of a composite agree on the class of a vertex. -/
theorem hoFunctor_map_obj_hoObj {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (e : f ≫ g = h) (x : A _⦋0⦌) : (hoFunctor.map g).toFunctor.obj (hoObj (f.app _ x)) =
      (hoFunctor.map h).toFunctor.obj (hoObj x) := by
  subst e
  rfl

variable {k : Type u} [Field k] [CharZero k]

section

variable {X : Prestack k} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hY : IsSymmetricMonoidal (qcohProj X))
  (hS : (dgPoints.algebra X).app _ z = algebraVertex S)

/-- A sheaf with the unit as monoidal value at a dg point has the algebra as module there. -/
theorem nonempty_module_iso_unitObject {M : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (j : 𝟙_ _ ≅ (evaluationColours hY z).obj (PerfectStacks.homotopyClass hY M)) :
    Nonempty ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj M) ≅
      hoObj (unitObject S)) := by
  let LC := underlyingToColours (qcohTensorCategory X hY)
  have : LC.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨K, -, ⟨eK⟩, ⟨k₁⟩⟩ := exists_pointFunctor_iso hY hS
  exact ⟨(hoFunctor.map (Prestack.pointValue hS)).toFunctor.mapIso
    (LC.asEquivalence.unitIso.app _) ≪≫ (eK.app _).symm ≪≫ K.mapIso j.symm ≪≫ k₁⟩

include hY in
/-- The structure sheaf has the algebra as module at every dg point. -/
theorem nonempty_structureSheaf_module_iso_unitObject :
    Nonempty ((hoFunctor.map (Prestack.pointValue hS)).toFunctor.obj (hoObj (structureSheaf X)) ≅
      hoObj (unitObject S)) := by
  obtain ⟨io⟩ : Nonempty (PerfectStacks.homotopyClass hY (structureSheaf X) ≅ 𝟙_ _) :=
    nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory X hY)
      ((congrArg (fun v => IsTensorOf (qcohProj X) v _) (funext fun i => i.elim0)).mp
        ((isUnitVertex_structureSheaf X).isTensorOf_const hY.isCoCartesianFibration 0))
      (underlyingColour (C := qcohTensorCategory X hY) (structureSheaf X)).2
  exact nonempty_module_iso_unitObject hY hS
    (Functor.Monoidal.εIso (evaluationColours hY z) ≪≫ (evaluationColours hY z).mapIso io.symm)

end

variable (F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k)
  (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (hspec : ∀ R : CommAlgCat.{u} k,
    ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
        (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶
        F.obj ((algSpec (CommRingCat.of k)).obj (op R)),
      InfinityCat.IsEquivalence θ.hom.left ∧
        θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
          (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
            (specOrdinaryPoint R))

include hspec in
/-- A dg point under the identity of a spectrum is strongly initial. -/
theorem exists_initial_dgPoint_spec (R : CommAlgCat.{u} k) :
    ∃ w : (dgPoints (F.obj ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial w ∧ Nonempty (SSet.hoObj w.1.1 ≅ SSet.hoObj (schemePointImage
        (η.app ((algSpec (CommRingCat.of k)).obj (op R))) R (𝟙 _))) := by
  obtain ⟨θ, hθ, hid⟩ := hspec R
  let Y := F.obj ((algSpec (CommRingCat.of k)).obj (op R))
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨w, ⟨i⟩⟩ := exists_dgPoint_iso Y
    (schemePointImage (η.app ((algSpec (CommRingCat.of k)).obj (op R))) R (𝟙 _))
  refine ⟨w, isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) Y ?_, ⟨i⟩⟩
  have hω : IsStronglyInitial (schemePointImage
      (η.app ((algSpec (CommRingCat.of k)).obj (op R))) R (𝟙 _)) :=
    (congrArg IsStronglyInitial hid).mp
      (hθ.isStronglyInitial_app (HomInitial.isStronglyInitial_identity _))
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq i.inv
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk c.toTruncated) := hc ▸ i.symm.isIso_hom
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk c this
  exact IsStronglyInitial.of_invStruct hω I

include hspec in
/-- A line bundle is trivial on the stack of a basic open around each point of a chart. -/
theorem exists_basicOpen_iso_structureSheaf
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {L : (QCoh (F.obj X) : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle _ L) {R : CommAlgCat.{u} k}
    (j₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X) [IsOpenImmersion j₀.left]
    (q : PrimeSpectrum R) :
    ∃ (R' : CommAlgCat.{u} k) (j : (algSpec (CommRingCat.of k)).obj (op R') ⟶ X),
      IsOpenImmersion j.left ∧ j₀.left q ∈ Set.range j.left ∧
        Nonempty (hoObj ((underlyingPullback (F.map j)).app _ L) ≅
          hoObj (structureSheaf (F.obj ((algSpec (CommRingCat.of k)).obj (op R'))))) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨w, -, ⟨a⟩⟩ := exists_initial_dgPoint_spec F η hspec R
  obtain ⟨α, hα⟩ :=
    exists_edge_dgPoints_schemePoint _ (isEquivalence_toAnimated k) (𝟙 _) w a
  let S := algebraOf ((dgPoints.algebra _).app _ w)
  have hS : (dgPoints.algebra _).app _ w = algebraVertex S := CoherentNerve.eq_ofNerve_zero _
  let p : Ideal S.1.zeroHomology := q.asIdeal.comap α
  have hp : p.IsPrime := Ideal.IsPrime.comap (f := α) (hK := q.2)
  obtain ⟨f, hf, hfz⟩ := exists_forall_nonempty_value_iso_unit
    (isSymmetricMonoidal_qcohProj hM _) hS (hL.pullback (F.map j₀)) p
  -- the basic open of the function
  let R' : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away (α f))
  let g : R ⟶ R' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (α f)))
  have hg : Set.range (PrimeSpectrum.comap g.hom.toRingHom) =
      (PrimeSpectrum.basicOpen (α f) : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (α f)) (α f)
  have himm : IsOpenImmersion ((algSpec (CommRingCat.of k)).map g.op).left :=
    IsOpenImmersion.of_isLocalization (α f)
  obtain ⟨c, hc⟩ := hg.superset (show q ∈ _ from hf)
  let j₁ : (algSpec (CommRingCat.of k)).obj (op R') ⟶ (algSpec (CommRingCat.of k)).obj (op R) :=
    (algSpec (CommRingCat.of k)).map g.op
  refine ⟨R', j₁ ≫ j₀, ?_, ⟨c, congrArg j₀.left hc⟩, ?_⟩
  · rw [Over.comp_left]
    exact inferInstanceAs (IsOpenImmersion (_ ≫ _))
  obtain ⟨w', hw', ⟨a'⟩⟩ := exists_initial_dgPoint_spec F η hspec R'
  let Y' := F.obj ((algSpec (CommRingCat.of k)).obj (op R'))
  let z := (dgPointsMap (F.map j₁)).app _ w'
  -- the image of the identity of the basic open
  have himage : (F.map j₁).hom.left.app _
      (schemePointImage (η.app _) R' (𝟙 ((algSpec (CommRingCat.of k)).obj (op R')))) =
      schemePointImage (η.app ((algSpec (CommRingCat.of k)).obj (op R))) R'
        (j₁ ≫ 𝟙 _) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg CommaMorphism.left (η.naturality j₁)) (op ⦋0⦌))
        (schemePointVertex R' (𝟙 _))).symm.trans ?_
    rw [Category.comp_id]
    exact congrArg (fun m => (η.app ((algSpec (CommRingCat.of k)).obj (op R))).left.app (op ⦋0⦌)
      (schemePointVertex R' m)) (Category.id_comp j₁)
  obtain ⟨e, φ, he, hφ⟩ := hα g z
    ((hoFunctor.map (F.map j₁).hom.left).toFunctor.mapIso a' ≪≫
      eqToIso (congrArg SSet.hoObj himage))
  let S' := algebraOf ((dgPoints.algebra _).app _ z)
  have hS' : (dgPoints.algebra _).app _ z = algebraVertex S' := CoherentNerve.eq_ofNerve_zero _
  obtain ⟨i⟩ := hfz hS' φ e he
    (hφ f (IsLocalization.Away.algebraMap_isUnit (α f)))
  obtain ⟨u₁⟩ := nonempty_module_iso_unitObject _ hS' i
  have hx : (dgPoints.algebra Y').app _ w' = algebraVertex S' := hS'
  obtain ⟨u₂⟩ :=
    nonempty_structureSheaf_module_iso_unitObject (isSymmetricMonoidal_qcohProj hM Y') hx
  let P := (hoFunctor.map (Prestack.pointValue hx)).toFunctor
  have : P.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (Prestack.isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hx hw')
  rw [Functor.map_comp, ← underlyingPullback_underlyingPullback]
  exact ⟨P.preimageIso (eqToIso (hoFunctor_map_obj_hoObj
    (underlyingPullback_comp_pointValue (F.map j₁) hx rfl hS') _) ≪≫ u₁ ≪≫ u₂.symm)⟩

include hspec in
/-- **Around each point some affine open has a given line bundle trivial on its stack.** -/
theorem exists_affine_iso_structureSheaf {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {L : (QCoh (F.obj X) : SSet.{u + 1}) _⦋0⦌} (hL : IsLineBundle _ L) (x : X.left) :
    ∃ (R : CommAlgCat.{u} k) (j : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left ∧
        Nonempty (hoObj ((underlyingPullback (F.map j)).app _ L) ≅
          hoObj (structureSheaf (F.obj ((algSpec (CommRingCat.of k)).obj (op R))))) := by
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (Set.mem_univ _)
  obtain ⟨q, rfl⟩ : ∃ q, (affineChart hV).left q = x := hV.range_fromSpec.ge hxV
  exact exists_basicOpen_iso_structureSheaf F η hspec hL (affineChart hV) q

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
