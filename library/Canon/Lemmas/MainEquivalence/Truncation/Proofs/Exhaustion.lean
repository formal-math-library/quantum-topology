import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.LanglandsTheory.Kashiwara.Equations
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekLevels
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.DescendedTStructure
import Canon.Lemmas.MainEquivalence.Truncation.Exhaustion

/-!
# t-structures on increasing unions

Let a prestack in groupoids be the union of an increasing sequence of sub-prestacks on sets of
points. If the crystals on these have t-structures that restriction keeps, the crystals on the
prestack have one: objects are read on the members.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_of_exhaustion`
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet Triangulated Simplicial
open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh dgPoints dgPointsMap underlyingPullback isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {U : ℕ → ObjectProperty X.obj} (hU : ∀ m {a b : X.obj}, (a ⟶ b) → U m a → U m b)

/-- The members of an increasing sequence of sub-prestacks. -/
abbrev member (m : ℕ) : ClassicalPrestack k := restrictPoints X (U m) (hU m)

/-- Their inclusions. -/
abbrev memberMap (hmono : Monotone U) {i j : ℕ} (h : i ≤ j) :
    (member hU i).toBasedCategory ⥤ᵇ (member hU j).toBasedCategory :=
  restrictPointsLift (restrictPointsι X (U i) (hU i)) fun z => hmono h _ z.property

/-- Restriction of crystals to a smaller member. -/
abbrev restrictMember (hmono : Monotone U) {i j : ℕ} (h : i ≤ j) :
    StableHomotopy (isStableCategory_qcoh (member hU j).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (member hU i).deRham) :=
  StableHomotopy.map _ _ (underlyingPullback (deRhamMap (memberMap hU hmono h)))

/-- Restriction of crystals to a member. -/
abbrev toMember (m : ℕ) : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (member hU m).deRham) :=
  StableHomotopy.map _ _ (underlyingPullback (deRhamMap (restrictPointsι X (U m) (hU m))))

/-- **t-structures on an increasing union** of sub-prestacks. -/
theorem exists_tStructure_of_exhaustion (hmono : Monotone U)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ m, U m a)
    (t : ∀ m, TStructure (StableHomotopy (isStableCategory_qcoh (member hU m).deRham)))
    (hle : ∀ {i j : ℕ} (h : i ≤ j) M, (t j).le 0 M → (t i).le 0 ((restrictMember hU hmono h).obj M))
    (hge : ∀ {i j : ℕ} (h : i ≤ j) M,
      (t j).ge 0 M → (t i).ge 0 ((restrictMember hU hmono h).obj M)) :
    ∃ T : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)),
      (∀ n M, T.le n M ↔ ∀ m, (t m).le n ((toMember hU m).obj M)) ∧
      ∀ n M, T.ge n M ↔ ∀ m, (t m).ge n ((toMember hU m).obj M) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  let J := ULift.{u + 1} ℕᵒᵈ
  let lvl (j : J) : ℕ := OrderDual.ofDual j.down
  let f (m : ℕ) := dgPointsMap (deRhamMap (restrictPointsι X (U m) (hU m)))
  have hf (m : ℕ) : Mono (f m) := mono_dgPointsMap_restrictPointsι _ _
  have hle' {i j : ℕ} (h : i ≤ j) : dgPointsMap (deRhamMap (memberMap hU hmono h)) ≫ f j = f i :=
    (Prestack.dgPointsMap_comp _ _).symm
  let A : Jᵒᵖ ⥤ (dgPoints X.deRham : SSet.{u + 1}).Subcomplex :=
    { obj := fun j => Subcomplex.range (f (lvl j.unop))
      map := fun {i j} g => homOfLE (by
        have h : lvl i.unop ≤ lvl j.unop := (leOfHom g.unop : j.unop ≤ i.unop)
        rw [← hle' h]
        rintro n _ ⟨x, rfl⟩
        exact ⟨_, rfl⟩) }
  let P := A ⋙ Subcomplex.toSSetFunctor
  let ε : P ⟶ (Functor.const Jᵒᵖ).obj (dgPoints X.deRham : SSet.{u + 1}) :=
    { app := fun j => (A.obj j).ι }
  have hd : Descends (moduleOneProj k) (dgPoints.algebra X.deRham) (replacement.desc ε) := by
    refine descends_of_exhaustion hq _ ε (fun j => inferInstanceAs (Mono (A.obj j).ι))
      (fun j => {x | U (lvl j) (classicalPointAt x)}) (fun j => ?_) (fun j x y e h => ?_)
      fun x => ?_
    · refine Eq.trans ?_ (range_dgPointsMap_restrictPointsι (U (lvl j)) (hU _))
      exact Subfunctor.range_ι _
    · exact hU _ (nerve.homEquiv (e.map (classicalPoints X))) h
    · obtain ⟨m, hm⟩ := hcov _ (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt x)
      exact ⟨⟨OrderDual.toDual m⟩, hm⟩
  -- crystals on the members as sections
  let e (m : ℕ) := asIso (Subcomplex.toRange (f m))
  let π (j : J) : P.obj (op j) ⟶ (dgPoints (member hU (lvl j)).deRham : SSet.{u + 1}) :=
    (e (lvl j)).inv
  have hπ (j : J) : π j ≫ f (lvl j) = ε.app (op j) :=
    (e (lvl j)).inv_hom_id_assoc (Subcomplex.range (f (lvl j))).ι
  have hπ' (j : J) : π j ≫ dgPoints.algebra _ = levelBase ε (dgPoints.algebra X.deRham) j :=
    ((congrArg (π j ≫ ·) (Prestack.dgPointsMap_algebra _).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ dgPoints.algebra X.deRham) (hπ j))
  let d (j : J) := Prestack.sheafSections hM (π j) (hπ' j)
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  have hlvl {i j : J} (g : i ⟶ j) : lvl j ≤ lvl i := (leOfHom g : i ≤ j)
  have hr (j : J) : underlyingPullback (deRhamMap (restrictPointsι X (U (lvl j)) (hU (lvl j)))) ≫
      d j = (Prestack.sectionsIso hM X.deRham).inv ≫ restriction (moduleOneProj k) (ε.app (op j))
        (rfl : _ = levelBase ε (dgPoints.algebra X.deRham) j) := by
    refine (Prestack.sheafSections_square hM _ (hπ' j) (Category.id_comp _) (ε.app (op j)) rfl
      ((hπ j).trans (Category.comp_id _).symm)).trans ?_
    rw [Prestack.sheafSections, restriction_id, Category.comp_id]
  have hg {i j : J} (g : i ⟶ j) : π j ≫ dgPointsMap (deRhamMap (memberMap hU hmono (hlvl g))) =
      P.map g.op ≫ π i := by
    refine (cancel_mono (f (lvl i))).1 ((Category.assoc _ _ _).trans ?_)
    rw [hle', hπ]
    exact ((congrArg (P.map g.op ≫ ·) (hπ i)).symm.trans (Category.assoc _ _ _).symm)
  obtain ⟨T, hT, hT'⟩ := exists_tStructure_of_descends.{u} hq hd (isStableCategory_qcoh X.deRham)
    (c := (Prestack.sectionsIso hM X.deRham).inv) (isEquivalence_of_isIso _)
    (E := fun j => QCoh (member hU (lvl j)).deRham) (fun j => isStableCategory_qcoh _) (d := d)
    (fun j => Prestack.isEquivalence_sheafSections hM
      (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (e (lvl j)).inv) (hπ' j))
    (r := fun j => underlyingPullback (deRhamMap (restrictPointsι X (U (lvl j)) (hU (lvl j)))))
    hr (fun j => preservesSmallColimits_underlyingPullback_field _) (fun j => t (lvl j))
    fun {i j} g => ⟨underlyingPullback (deRhamMap (memberMap hU hmono (hlvl g))),
      preservesSmallColimits_underlyingPullback_field _,
      Prestack.sheafSections_square hM _ (hπ' j) (hπ' i) (P.map g.op) rfl (hg g),
      fun M => hle _ M, fun M => hge _ M⟩
  exact ⟨T, fun n M => (hT n M).trans ⟨fun h m => h ⟨OrderDual.toDual m⟩, fun h j => h _⟩,
    fun n M => (hT' n M).trans ⟨fun h m => h ⟨OrderDual.toDual m⟩, fun h j => h _⟩⟩

end SatakeTheory.MainEquivalence

end
