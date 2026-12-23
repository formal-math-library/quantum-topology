import Canon.Lemmas.SatakeTheory.Unique.Proofs.TwistAction

/-!
# Twists of sheaves on powers of a classifying stack

A sheaf on a power of a prestack gives an object over one colour, through the values of a bundle at
the labels of a tuple.  Its twist by a local system is the object of the sheaf pulled back along the
values moved by the local system.

## Main definitions

* `MainEquivalence.powerObject X x`: the object of a sheaf on a power.
* `MainEquivalence.movedValues X m τ n`: the values at the labels, moved by a local system.

## Main results

* `MainEquivalence.exists_iso_twist_power`: the twist.
* `MainEquivalence.pullbackClass_movedValues`: the class of an exterior product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsTheory LanglandsStatement SatakeTheory SSet
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

namespace MainEquivalence

/-- Maps to the dg points of a power are equal if their members are. -/
theorem dgPoints_power_hom_ext {k : Type u} [Field k] {W : Prestack k} {r : ℕ} {K : SSet.{u + 1}}
    {f g : K ⟶ (dgPoints (prestackPower W r) : SSet.{u + 1})}
    (h : ∀ i, f ≫ dgPointsMap (ObjectProperty.homMk (powerEval W r i) : prestackPower W r ⟶ W) =
      g ≫ dgPointsMap (ObjectProperty.homMk (powerEval W r i) : prestackPower W r ⟶ W))
    (h' : f ≫ dgPoints.algebra _ = g ≫ dgPoints.algebra _) : f = g := by
  let p := dgPoints.point (prestackPower W r)
  have hw := (isPullback_dgPoints (prestackPower W r)).w
  have e : (f ≫ p) ≫ (prestackPower W r).proj = (g ≫ p) ≫ (prestackPower W r).proj := by
    refine ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hw).trans ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) hw)).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toAnimated k) h').trans (Category.assoc _ _ _))
  refine dgPoints_hom_ext ?_ h'
  let a : Over.mk ((f ≫ p) ≫ (prestackPower W r).proj) ⟶ (prestackPower W r).obj :=
    Over.homMk (f ≫ p)
  let b : Over.mk ((f ≫ p) ≫ (prestackPower W r).proj) ⟶ (prestackPower W r).obj :=
    Over.homMk (g ≫ p) e.symm
  refine congrArg (fun t => t.left) (powerEval_hom_ext (a := a) (b := b) fun i => ?_)
  refine Over.OverMorphism.ext ?_
  have hp (t : K ⟶ (dgPoints (prestackPower W r) : SSet.{u + 1})) :
      (t ≫ dgPointsMap (ObjectProperty.homMk (powerEval W r i) : prestackPower W r ⟶ W)) ≫
        dgPoints.point W = (t ≫ p) ≫ (powerEval W r i).left :=
    (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (dgPointsMap_point _)).trans
      (Category.assoc _ _ _).symm)
  exact (hp f).symm.trans ((congrArg (· ≫ dgPoints.point W) (h i)).trans (hp g))

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {BG BZ : Prestack k}
  (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) (τ : schemeDeRham X ⟶ BZ)
  (n : ℕ)

/-- The value of a bundle at a label, moved by a local system. -/
abbrev movedValue (i : Fin (n + 1)) : spreadPrestack X BG (Labels.{u} n) ⟶ BG :=
  prod.lift (Tori.entryValue X BG ⟨i⟩) ((spreadProj X BG _ ≫ Tori.entryPoint X ⟨i⟩) ≫ τ) ≫
    centralActionMap m

/-- The values of a bundle at the labels, moved by a local system. -/
def movedValues : spreadPrestack X BG (Labels.{u} n) ⟶ prestackPower BG (n + 1) :=
  ObjectProperty.homMk (powerLift fun i => (movedValue X m τ n i).hom)

variable {n} in
/-- The members of the moved values. -/
theorem movedValues_powerEval (i : Fin (n + 1)) : movedValues X m τ n ≫
    ObjectProperty.homMk (powerEval BG (n + 1) i) = movedValue X m τ n i :=
  ObjectProperty.hom_ext _ (powerLift_powerEval _ i)

variable (BG) {n} in
/-- The values of a bundle at the labels. -/
theorem spreadValues_comp_powerEval (i : Fin (n + 1)) : spreadValues X BG n ≫
    ObjectProperty.homMk (powerEval BG (n + 1) i) = Tori.entryValue X BG ⟨i⟩ :=
  ObjectProperty.hom_ext _ (powerLift_powerEval _ i)

/-- The values of a twisted bundle are moved by the local system. -/
theorem twistPoints_spreadValues
    (ha : (representationTwist X m τ).left ≫ representationPoints.toAlgebras X BG =
      representationPoints.toAlgebras X BG)
    (hω : dgPointsOverMap (representationTwist X m τ).left ha ≫
        pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
          representationPoints.toOperation X BG =
      pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG) :
    twistPoints X m τ n ha hω ≫ wholeIdentity X BG n ≫ colourPoints.toDgPoints X BG n ≫
        dgPointsMap (spreadValues X BG n) = wholeIdentity X BG n ≫
          colourPoints.toDgPoints X BG n ≫ dgPointsMap (movedValues X m τ n) := by
  have hmap {Y : Prestack k} (f : spreadPrestack X BG (Labels.{u} n) ⟶ prestackPower BG (n + 1))
      (g : prestackPower BG (n + 1) ⟶ Y) : (wholeIdentity X BG n ≫ colourPoints.toDgPoints X BG n ≫
        dgPointsMap f) ≫ dgPointsMap g = wholeIdentity X BG n ≫ colourPoints.toDgPoints X BG n ≫
          dgPointsMap (f ≫ g) := by
    rw [dgPointsMap_comp, Category.assoc, Category.assoc]
  refine dgPoints_power_hom_ext (fun i => ?_) ?_
  · rw [Category.assoc, hmap, hmap, spreadValues_comp_powerEval, movedValues_powerEval]
    exact twistPoints_entryValue X n m τ ha hω i
  · have halg {Y : Prestack k} (f : spreadPrestack X BG (Labels.{u} n) ⟶ Y) :
        (wholeIdentity X BG n ≫ colourPoints.toDgPoints X BG n ≫ dgPointsMap f) ≫
          dgPoints.algebra Y = wholePartPoints.algebra X BG n := by
      rw [Category.assoc, Category.assoc, dgPointsMap_algebra, colourPoints.toDgPoints_algebra]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (halg _)).trans
      (Eq.trans ?_ (halg _).symm))
    simp only [twistPoints, partPoints.map, dgPointsOverMap, pullback.lift_snd_assoc,
      Category.assoc, pullback.lift_snd]

variable {n} [CharZero k] (x : (QCoh (prestackPower BG (n + 1)) : SSet.{u + 1}) _⦋0⦌)

/-- The object over one colour of a sheaf on a power. -/
@[reducible] def powerObject : (fibre (representationFamily.proj X BG)
    (nerveEquiv.symm (oneColour.{u} n true)) : SSet.{u + 1}) _⦋0⦌ :=
  (fromSpreadSheaves X BG n).app _ ((underlyingPullback (spreadValues X BG n)).app _ x)

variable {x}

/-- **The twist of the object of a sheaf on a power.** -/
theorem exists_iso_twist_power {N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N = pullbackClass (movedValues X m τ n) (sheafClass x)) :
    ∃ e : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG))
        ((representationFamily.twist X m τ).app _ (powerObject X x).1) ≅
          representationObject ((fromSpreadSheaves X BG n).app _ N),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (oneColour n true)) e.hom := by
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have ha : (representationTwist X m τ).left ≫ representationPoints.toAlgebras X BG =
      representationPoints.toAlgebras X BG :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ)))
  have hω : dgPointsOverMap (representationTwist X m τ).left ha ≫
      pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG =
      pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG := by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst _ _ ≫ ·) ?_))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ)))
  refine exists_iso_of_modules (LanglandsSpectral.leftFibrations_representationPoints X BG)
    (Y := oneColour n true) rfl rfl ?_
  have key : twistPoints X m τ n ha hω ≫ ((fromSpreadSheaves X BG n).app _
      ((underlyingPullback (spreadValues X BG n)).app _ x)).1.2.1 =
      wholeIdentity X BG n ≫ colourPoints.toDgPoints X BG n ≫
        sectionMap _ ((underlyingPullback (movedValues X m τ n)).app _ x) := by
    rw [fromSpreadSheaves_section, sectionMap_pullback, sectionMap_pullback]
    have h := congrArg (· ≫ sectionMap _ x) (twistPoints_spreadValues X m τ n ha hω)
    simpa only [Category.assoc] using h
  have eN := CatTransfer.areNaturallyEquivalentOver_comp_left (wholeIdentity X BG n)
    (CatTransfer.areNaturallyEquivalentOver_comp_left (colourPoints.toDgPoints X BG n)
      (areNaturallyEquivalentOver_sectionMap (hN.trans (pullbackClass_sheafClass _ x)).symm))
  rwa [← key, ← fromSpreadSheaves_section] at eN

/-- **The class of the twist of an exterior product**, when the local system multiplies the factors
by crystals on the curve. -/
theorem pullbackClass_movedValues {c : Fin (n + 1) → SheafClasses BG}
    {l : Fin (n + 1) → SheafClasses (schemeDeRham X)}
    (h : ∀ i {Y : Prestack k} (b : Y ⟶ BG) (x : Y ⟶ schemeDeRham X),
      pullbackClass (prod.lift b (x ≫ τ) ≫ centralActionMap m) (c i) =
        pullbackClass x (l i) * pullbackClass b (c i)) {s : SheafClasses (prestackPower BG (n + 1))}
    (hs : s = ∏ i, pullbackClass (ObjectProperty.homMk (powerEval BG (n + 1) i)) (c i)) :
    pullbackClass (movedValues X m τ n) s =
      (∏ i, pullbackClass (spreadProj X BG (Labels.{u} n))
        (pullbackClass (Tori.entryPoint X ⟨i⟩) (l i))) *
          pullbackClass (spreadValues X BG n) s := by
  rw [hs, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    movedValues_powerEval, spreadValues_comp_powerEval, h]

end MainEquivalence

end
