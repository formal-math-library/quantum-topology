import Canon.Bridge.Proofs.DerivedGeometry.ModuleCyclicFibre
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Maps out of the shifts of the structure sheaf

On a prestack with a strongly initial dg point the maps out of the shift by `n` of the structure
sheaf into a sheaf vanish exactly when the value there has no homology in degree `n`.  If a sheaf on
the target of an affine map has no maps to connective sheaves, neither has its pullback, as
pushforward along the map keeps connective sheaves connective.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5 and 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_iff_homologyVanishes`: homology at the point.
* `SatakeTheory.CoarseFunctor.exists_adjunction_of_isAffineMorphism`: pushforward along affine maps.

-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.DerivedFoundations (exists_isShift)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Shifting both objects keeps the vanishing of the maps between them. -/
theorem subsingleton_hom_iff_of_isShift {C : SSet.{u}} (hC : IsStableCategory C) {n : ℤ}
    {x x' z z' : C _⦋0⦌} (h : IsShift C n x x') (h' : IsShift C n z z') :
    Subsingleton (hoObj x ⟶ hoObj z) ↔ Subsingleton (hoObj x' ⟶ hoObj z') := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x x').1 h
  obtain ⟨b⟩ := (isShift_iff (suspensionShiftIso hC) hC n z z').1 h'
  exact ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (hoFunctor.obj C) n)).homEquiv.trans
    (a.homCongr b)).subsingleton_congr

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of sheaves carries shifts to shifts. -/
theorem isShift_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y) {n : ℤ}
    {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsShift (QCoh Y : SSet.{u + 1}) n x y) :
    IsShift (QCoh X : SSet.{u + 1}) n ((underlyingPullback f).app _ x)
      ((underlyingPullback f).app _ y) := by
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  have hf := preservesSmallColimits_underlyingPullback_field f
  exact h.map fun _ _ => isSuspension_map ((preservesSmallColimits_iff _).1 hf _ fun _ =>
    inferInstance) fun _ => isZeroVertex_app_of_preservesSmallColimits hf
      (isStableCategory_qcoh X).exists_zero

/-- Shifting a sheaf shifts the homology of its values. -/
theorem homologyVanishes_valueTuple_iff_of_isShift {X : Prestack k} {n : ℤ}
    {M M' : (QCoh X : SSet.{u + 1}) _⦋0⦌} (h : IsShift (QCoh X : SSet.{u + 1}) n M M')
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
    (∀ a, ((valueTuple X M' y).obj a).toDGModule.HomologyVanishes m) ↔
      ∀ a, ((valueTuple X M y).obj a).toDGModule.HomologyVanishes (m - n) := by
  have hC := isStableCategory_qcoh X
  let := suspensionHasShift hC
  obtain ⟨e⟩ := (isShift_iff (suspensionShiftIso hC) hC n M M').1 h
  refine Iff.trans ?_
    (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso hC) (hoObj M) y n m)
  have key : ∀ {F F' : (QCoh X : SSet.{u + 1}) _⦋0⦌}, (hoObj F ≅ hoObj F') →
      (∀ a, ((valueTuple X F' y).obj a).toDGModule.HomologyVanishes m) →
        ∀ a, ((valueTuple X F y).obj a).toDGModule.HomologyVanishes m := fun e =>
    forall_valueTuple_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ y (fun M => M.HomologyVanishes m)
      fun g g' hg hN => hN.of_maps g g' hg
  exact ⟨key e, key e.symm⟩

/-- Sheaves of degree at least `n` are those whose values have no homology below `n`. -/
theorem mem_connectiveFrom_connectiveSheaves_iff {Y : Prestack k} {n : ℤ}
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    F ∈ connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) n ↔
      ∀ y a, ∀ m < n, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes m := by
  have hC := isStableCategory_qcoh Y
  refine ⟨fun ⟨F', hF', hs⟩ y a m hm => ?_, fun h => ?_⟩
  · exact (homologyVanishes_valueTuple_iff_of_isShift hs y m).2 (fun a => hF' y a _ (by lia)) a
  · obtain ⟨F', hF'⟩ := exists_isShift hC (-n) F
    have hs := (hF' F').2 ⟨Iso.refl _⟩
    refine ⟨F', fun y a m hm => ?_, neg_neg n ▸ hs.neg hC⟩
    exact (homologyVanishes_valueTuple_iff_of_isShift hs y m).2 (fun a => h y a _ (by lia)) a

/-- Over a vertex of the algebras the maps out of an object with the tuple of the unit vanish
exactly when the homology of the target does in degree zero. -/
theorem subsingleton_hom_iff_of_tupleOf_eq_unitTuple {v : (DGAlgebra k) _⦋0⦌}
    {o x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (ho : tupleOf o.1.1 = unitTuple (algebraOf v)) :
    Subsingleton (hoObj o ⟶ hoObj x) ↔
      ∀ a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes 0 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject o
  rw [show tupleOf (moduleObject R N).1.1 = _ from tupleOf_moduleCategoryIncl R (moduleObject R N),
    moduleOf_moduleObject] at ho
  obtain rfl : N = SemifreeModule.unit R.1.obj :=
    congrFun (eq_of_heq (SemifreeTuple.mk.inj ho).2.2) (⟨0, Nat.one_pos⟩ : Fin 1)
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (isStableCategory_moduleCategory R)
  obtain ⟨e⟩ := nonempty_unit_iso_shift_zero (R := R)
  have h := forall_tupleOf_iff (moduleObject R M) 0
  rw [moduleOf_moduleObject] at h
  refine Iff.trans ?_ ((forall_hom_shift_unit_eq_zero_iff R 0 M).trans h.symm)
  refine (e.homFromEquiv (Z := hoObj (moduleObject R M))).symm.subsingleton_congr.trans ?_
  exact ⟨fun h f => Subsingleton.elim _ _, fun h => ⟨fun f g => (h f).trans (h g).symm⟩⟩

/-- **Homology of degree zero at a strongly initial dg point** is seen by the maps out of the
structure sheaf. -/
theorem subsingleton_structureSheaf_hom_iff {U : Prestack k}
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (M : (QCoh U : SSet.{u + 1}) _⦋0⦌) :
    Subsingleton (hoObj (structureSheaf U) ⟶ hoObj M) ↔
      ∀ a, ((valueTuple U M y).obj a).toDGModule.HomologyVanishes 0 := by
  have := (isStableCategory_qcoh U).quasicategory
  have := (isStableCategory_underlying_modProj (k := k)
    (v := (dgPoints.algebra U).app _ y)).quasicategory
  have : (hoFunctor.map (underlyingEvaluation U y)).toFunctor.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_of_isStronglyInitial U hy)
  refine ((Functor.FullyFaithful.ofFullyFaithful
    (hoFunctor.map (underlyingEvaluation U y)).toFunctor).homEquiv (X := hoObj (structureSheaf U))
      (Y := hoObj M)).subsingleton_congr.trans ?_
  exact subsingleton_hom_iff_of_tupleOf_eq_unitTuple
    (o := (underlyingEvaluation U y).app _ (structureSheaf U))
    (x := (underlyingEvaluation U y).app _ M) (tupleOf_structureSheaf U y)

/-- **Homology at a strongly initial dg point** is seen by the maps out of the shifts of the
structure sheaf. -/
theorem subsingleton_hom_iff_homologyVanishes {U : Prestack k}
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {n : ℤ}
    {K M : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (hK : IsShift (QCoh U : SSet.{u + 1}) n (structureSheaf U) K) :
    Subsingleton (hoObj K ⟶ hoObj M) ↔
      ∀ a, ((valueTuple U M y).obj a).toDGModule.HomologyVanishes n := by
  have hC := isStableCategory_qcoh U
  obtain ⟨M', hM'⟩ := exists_isShift hC (-n) M
  have h : IsShift (QCoh U : SSet.{u + 1}) n M' M :=
    neg_neg n ▸ ((hM' M').2 ⟨Iso.refl _⟩).neg hC
  rw [← subsingleton_hom_iff_of_isShift hC hK h, subsingleton_structureSheaf_hom_iff hy,
    homologyVanishes_valueTuple_iff_of_isShift h y n, sub_self]

/-- **Pushforward along an affine map** detects isomorphisms and does not lower degrees. -/
theorem exists_adjunction_of_isAffineMorphism {T Y : Prestack k} {g : T ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) :
    ∃ (R : qcohHo.obj (op T) ⥤ qcohHo.obj (op Y)) (_ : sheafPullback g ⊣ R),
      R.ReflectsIsomorphisms ∧
        ∀ (n : ℤ), ∀ E ∈ connectiveFrom (QCoh T : SSet.{u + 1}) (connectiveSheaves T) n,
          (R.obj (hoObj E)).as.as ∈
            connectiveFrom (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) n := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  let j := pathReplacement.proj g
  have hj : leftFibrations (dgPointsMap j) := pathReplacement.leftFibrations_dgPoints g
  have haff : IsAffineMorphism (dgPointsMap j) := (isAffineMorphism_pathReplacement_iff g).2 hg
  have hM : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -, -, -, hval⟩ := exists_affinePushforward j hj haff
    (isStableCategory_qcoh Y).quasicategory (isStableCategory_qcoh _).quasicategory
  let I := sheafPullback (pathReplacement.incl g)
  have : I.IsEquivalence := isEquivalence_qcohHo_map_incl g
  let S := sheafPullback (fibreProduct.snd (𝟙 Y) g)
  have := (isStableCategory_qcoh (pathReplacement g)).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  let G₀ : qcohHo.obj (op (pathReplacement g)) ⥤ qcohHo.obj (op Y) :=
    (hoFunctor.map G.hom).toFunctor
  have : G₀.ReflectsIsomorphisms :=
    (isConservative_affinePushforward j hj haff adj).reflectsIsomorphisms_hoFunctor
  let a : sheafPullback j ⊣ G₀ := adj.homotopyCategoryAdjunction
  have eS : S ⋙ I = 𝟭 _ := (sheafPullback_comp _ _).symm.trans
    ((congrArg sheafPullback (pathReplacement.incl_snd g)).trans (sheafPullback_id T))
  have eI : sheafPullback j ⋙ I = sheafPullback g :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (pathReplacement.incl_proj g))
  let i : I.inv ≅ S := (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso eS.symm) I.inv ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S I.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor S
  have : S.IsEquivalence := Functor.isEquivalence_of_iso i
  refine ⟨S ⋙ G₀, (a.comp (I.asEquivalence.toAdjunction.ofNatIsoRight i)).ofNatIsoLeft
    (eqToIso eI), inferInstance, fun n E hE => ?_⟩
  refine mem_connectiveFrom_connectiveSheaves_iff.2 fun y b m hm => ?_
  obtain ⟨w, hw⟩ :=
    (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) y).1 (haff y)
  refine (forall_homologyVanishes_affinePushforward_iff hM (hval hM y w hw) _ m).2 (fun b => ?_) b
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes m)
    (valueTuple_pullback (fibreProduct.snd (𝟙 Y) g) E _)).mpr
      (fun b => mem_connectiveFrom_connectiveSheaves_iff.1 hE _ b m hm) b

end SatakeTheory.CoarseFunctor

end
