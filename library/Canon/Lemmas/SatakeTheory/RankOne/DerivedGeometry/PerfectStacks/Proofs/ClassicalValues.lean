import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.InfinityCat.Operators.SectionColour
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartReflection

/-!
# Sheaves on the classical points and their values

The sections over the classical dg points are a symmetric monoidal infinity-category, restriction
to them and evaluation at each of them are monoidal, and the values at the target of an edge of
classical points are determined by those at the source: they differ by the transport along the
edge.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.classicalTensorCategory`, `classicalEvaluation`.
* `DerivedGeometry.PerfectStacks.classicalEvaluation_map_eq_of_edge`: values along edges.
* `DerivedGeometry.PerfectStacks.exists_classicalSections_of_isAmple`: ample sections as maps out
  of the unit.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SymmetricMonoidalInfinityCategory

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

variable (X) in
/-- The algebras of the classical dg points, over pointed finite sets. -/
abbrev classicalBase :
    (classicalDGPoints X : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
  (classicalDGPoints X).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra X ▷ NFin.{u + 1}

/-- The sections over the classical points are symmetric monoidal. -/
theorem isSymmetricMonoidal_classicalSections :
    IsSymmetricMonoidal (coCartesianSectionsProj (moduleFamilyProj k) (classicalBase X)) := by
  have := quasicategory_dgAlgebra k
  have key : ∀ g, (classicalDGPoints.algebra X) ▷ NFin.{u + 1} = g →
      IsSymmetricMonoidal (coCartesianSectionsProj (moduleFamilyProj k) g) := by
    rintro g rfl
    exact (isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections _
  exact key _ (comp_whiskerRight _ _ _)

variable (X) in
/-- The sections over the classical points. -/
abbrev classicalTensorCategory : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨(coCartesianSections (moduleFamilyProj k) (classicalBase X) : SSet.{u + 1}),
    coCartesianSectionsProj _ _, isSymmetricMonoidal_classicalSections⟩

/-- Restriction to the classical points is symmetric monoidal. -/
theorem isSymmetricMonoidalFunctor_classicalRestriction (hY : IsSymmetricMonoidal (qcohProj X)) :
    SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (qcohTensorCategory X hY)
      (classicalTensorCategory X)
      (classicalRestriction X) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact ⟨coCartesianSectionsRestrict_proj _ _ _, fun e he =>
    isCoCartesianEdge_coCartesianSectionsRestrict
      (isCoCartesianFamily_moduleFamilyProj k).1 e he⟩

omit [CharZero k] in
/-- Evaluation at a classical point lands in the modules there. -/
theorem range_classicalEvaluation_le (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    Subcomplex.range (coCartesianSectionsEval (moduleFamilyProj k) (classicalBase X) y) ≤
      DerivedGeometry.Mod ((dgPoints.algebra X).app _ y.1) :=
  InfinityCat.range_le_fibre _ _ _ (by
    rw [← lift_fst (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc,
      show lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k) = moduleFamilyProj k from rfl,
      coCartesianSectionsEval_comp]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc, lift_fst_assoc,
      SSet.const_comp]
    rfl)

/-- Evaluation at a classical point. -/
def classicalEvaluationMap (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    (classicalTensorCategory X).total ⟶
      (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1)).total :=
  Subcomplex.lift (coCartesianSectionsEval (moduleFamilyProj k) (classicalBase X) y)
    (range_classicalEvaluation_le y)

/-- Evaluation at a classical point is symmetric monoidal. -/
theorem isSymmetricMonoidalFunctor_classicalEvaluation
    (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (classicalTensorCategory X)
      (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1)) (classicalEvaluationMap y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine ⟨?_, fun e he => ?_⟩
  · have h := congrArg (· ≫ snd _ _)
      (coCartesianSectionsEval_comp (moduleFamilyProj k) (classicalBase X) y)
    simp only [Category.assoc, whiskerRight_snd, lift_snd] at h
    refine Eq.trans ?_ h
    change Subcomplex.lift _ _ ≫ ((DerivedGeometry.Mod _).ι ≫ moduleFamilyToNFin k) = _
    rw [← Category.assoc, Subcomplex.lift_ι]
    exact congrArg (_ ≫ ·) (lift_snd _ _).symm
  · refine IsCoCartesianEdge.of_isPullback (isPullback_mod _) ?_
    have h := (hq.isCoCartesianEdge_familiesProj_iff (g := classicalBase X) e).1 he y
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
    exact congrArg (fun z => (familiesMap (moduleFamilyProj k) _).app _ (z, e))
      (const_app_one (A := (classicalTensorCategory X).total) y e)

/-- Restriction followed by evaluation at a classical point is evaluation there. -/
theorem classicalRestriction_comp_classicalEvaluationMap
    (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    classicalRestriction X ≫ classicalEvaluationMap y = Prestack.evaluation X y.1 := by
  refine (cancel_mono (DerivedGeometry.Mod ((dgPoints.algebra X).app _ y.1)).ι).1 ?_
  rw [Category.assoc, classicalEvaluationMap, Subcomplex.lift_ι]
  exact (coCartesianSectionsRestrict_comp_eval (moduleFamilyProj k) _ (classicalDGPoints X).ι
    y).trans (Subcomplex.lift_ι _ _).symm

variable (X) in
/-- The monoidal homotopy category of the classical points. -/
abbrev HomotopyClassical : Type (u + 1) :=
  Colours (isOperatorCategory_homotopyIndex (classicalTensorCategory X))

/-- Restriction to the classical points, on monoidal homotopy categories. -/
abbrev classicalColours (hY : IsSymmetricMonoidal (qcohProj X)) :
    HomotopyQCoh X hY ⥤ HomotopyClassical X :=
  colourMap (C := qcohTensorCategory X hY) (D := classicalTensorCategory X)
    (isSymmetricMonoidalFunctor_classicalRestriction hY)

/-- Evaluation at a classical point, on monoidal homotopy categories. -/
abbrev classicalEvaluation (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    HomotopyClassical X ⥤ Colours (isOperatorCategory_homotopyIndex
      (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1))) :=
  colourMap (C := classicalTensorCategory X) (isSymmetricMonoidalFunctor_classicalEvaluation y)

/-- Restriction followed by evaluation is evaluation. -/
def classicalColoursCompIso (hY : IsSymmetricMonoidal (qcohProj X))
    (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌) :
    classicalColours hY ⋙ classicalEvaluation y ≅ evaluationColours hY y.1 :=
  colourMapComp (C := qcohTensorCategory X hY) (D := classicalTensorCategory X)
    (E := moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1))
    (isSymmetricMonoidalFunctor_classicalRestriction hY)
    (isSymmetricMonoidalFunctor_classicalEvaluation y) _
    (classicalRestriction_comp_classicalEvaluationMap y)

/-- **Values along edges**: maps with equal values at the source of an edge of classical points
have equal values at its target. -/
theorem classicalEvaluation_map_eq_of_edge {z y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌}
    (ε : Edge z y) {P Q : HomotopyClassical X} (f g : P ⟶ Q)
    (h : (classicalEvaluation z).map f = (classicalEvaluation z).map g) :
    (classicalEvaluation y).map f = (classicalEvaluation y).map g := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq : IsCoCartesianFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    (isCoCartesianFamily_moduleFamilyProj k).1
  let ε' : Edge ((dgPoints.algebra X).app _ z.1) ((dgPoints.algebra X).app _ y.1) :=
    ε.map ((classicalDGPoints X).ι ≫ dgPoints.algebra X)
  obtain ⟨F, hF, hFm⟩ := hq.exists_isAssociatedFunctor_isSymMonFunctor ε'
  have key : ∀ g' (he : (classicalDGPoints.algebra X) ▷ NFin.{u + 1} = g')
      (E : (coCartesianSections (moduleFamilyProj k) g' : SSet.{u + 1}) ⟶
        DerivedGeometry.Mod ((dgPoints.algebra X).app _ z.1))
      (E' : (coCartesianSections (moduleFamilyProj k) g' : SSet.{u + 1}) ⟶
        DerivedGeometry.Mod ((dgPoints.algebra X).app _ y.1)),
      E ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k) g' z →
      E' ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k) g' y →
        AreNaturallyEquivalentOver (modProj ((dgPoints.algebra X).app _ y.1)) (E ≫ F) E' := by
    rintro g' rfl E E' hE hE'
    exact hq.areNaturallyEquivalentOver_eval_edge (a := classicalDGPoints.algebra X) ε rfl hF hFm
      hE hE'
  obtain ⟨-, Φ, h₀, h₁, hΦ, hinv⟩ := key _ (comp_whiskerRight _ _ _) (classicalEvaluationMap z)
    (classicalEvaluationMap y) (Subcomplex.lift_ι _ _) (Subcomplex.lift_ι _ _)
  let D := moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1)
  let C := classicalTensorCategory X
  let τ := transOfHomotopy (C := C) (D := D) Φ h₀ h₁
  have hτ : ∀ a, IsIso (τ.app a) := fun a => by
    obtain ⟨v, rfl⟩ : ∃ v, Truncated.HomotopyCategory.mk v = a :=
      Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨e, he, hi⟩ := hinv v
    have hi' : InfinityCat.IsInvertibleEdge (X := D.total)
      (Operators.homotopyEdge (C := C) (D := D) Φ h₀ h₁ v) :=
      isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map (fibre (modProj _) _).ι) he
        (hi.map _)
    have := quasicategory_total D
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hi')
  refine Subtype.ext ?_
  have hf := τ.naturality f.1
  have hg := τ.naturality g.1
  have e : (Truncated.mapHomotopyCategory ((truncation 2).map
      (classicalEvaluationMap z ≫ F))).map f.1 =
      (Truncated.mapHomotopyCategory ((truncation 2).map (classicalEvaluationMap z ≫ F))).map g.1 :=
    by
    have hcomp := congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (classicalEvaluationMap z) F)
    change (SSet.hoFunctor.map (classicalEvaluationMap z ≫ F)).toFunctor.map f.1 =
      (SSet.hoFunctor.map (classicalEvaluationMap z ≫ F)).toFunctor.map g.1
    rw [Functor.congr_hom hcomp f.1, Functor.congr_hom hcomp g.1]
    refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
    exact congrArg (SSet.hoFunctor.map F).toFunctor.map (congrArg Subtype.val h)
  have := hτ P.1
  exact (cancel_epi (τ.app P.1)).1 (hf.symm.trans ((congrArg (· ≫ τ.app Q.1) e).trans hg))

/-- **Ample sections**: maps out of the unit into powers over the classical points, invertible at
a point exactly where the sections are, with affine loci covering the field points. -/
theorem exists_classicalSections_of_isAmple {L : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hY : IsSymmetricMonoidal (qcohProj X))
    (hL : (homotopyIndex (qcohTensorCategory X hY).proj).obj
      (Truncated.HomotopyCategory.mk L.1) = FinPtd.of 1)
    (h : IsAmpleOnClassicalPoints X L) :
    ∃ (m : ℕ) (n : Fin m → ℕ)
      (σ : ∀ j, 𝟙_ (HomotopyClassical X) ⟶
        linePower ((classicalColours hY).obj (colourMk L.1 hL)) (n j)),
      (∀ j, 0 < n j) ∧
      (∀ j, IsAffineSubprestack {y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ |
        IsIso ((classicalEvaluation y).map (σ j))}) ∧
      ∀ y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌,
        IsField (algebraOf ((classicalDGPoints.algebra X).app _ y)).1.zeroHomology →
          ∃ j, IsIso ((classicalEvaluation y).map (σ j)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨-, m, n, s, hs, haff, hfield⟩ := h
  have hσ : ∀ j, ∃ σ : 𝟙_ (HomotopyClassical X) ⟶
      linePower ((classicalColours hY).obj (colourMk L.1 hL)) (n j),
      ∀ y, IsIso ((classicalEvaluation y).map σ) ↔ IsCoCartesianEdge (moduleFamilyProj k)
        ((coCartesianSectionsEval (moduleFamilyProj k) (classicalBase X) y).app _ (s j)) := by
    intro j
    obtain ⟨ht, σ, hσ⟩ := exists_unitMap_of_edge (C := classicalTensorCategory X)
      (Edge.mk' (s j)) (hs j).2.2
    obtain ⟨i⟩ := nonempty_iso_linePower_of_isTensorOf (C := classicalTensorCategory X)
      (hs j).2.1 ((classicalColours hY).obj (colourMk L.1 hL)).2 ht
    refine ⟨σ ≫ i.hom, fun y => ?_⟩
    refine Iff.trans ?_
      ((hσ (isSymmetricMonoidalFunctor_classicalEvaluation y)).trans ⟨fun he => ?_, fun he => ?_⟩)
    · have := Iso.isIso_hom ((classicalEvaluation y).mapIso i)
      have : IsIso ((classicalEvaluation y).map i.hom) := this
      exact Iff.trans (Iff.of_eq (congrArg (fun t => IsIso t)
        ((classicalEvaluation y).map_comp σ i.hom)))
          ⟨fun he => @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this he,
            fun he => @IsIso.comp_isIso _ _ _ _ _ _ _ he this⟩
    · exact (isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_app_of_isPullback
        (isPullback_mod ((dgPoints.algebra X).app _ y.1)) he
    · exact IsCoCartesianEdge.of_isPullback (isPullback_mod ((dgPoints.algebra X).app _ y.1)) he
  choose σ hσ using hσ
  refine ⟨m, n, σ, fun j => (hs j).1, fun j => ?_, fun y hy => ?_⟩
  · exact (congrArg IsAffineSubprestack (Set.ext fun y => hσ j y)).mpr (haff j)
  · exact (hfield y hy).imp fun j hj => (hσ j y).2 hj

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
