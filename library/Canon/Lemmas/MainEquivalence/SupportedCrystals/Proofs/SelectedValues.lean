import Canon.Lemmas.MainEquivalence.Families.Proofs.ActedTuples
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedClasses

/-!
# Products of tuples of crystals that vanish at a point

The product of a tuple of objects is that of a part of the tuple and of the rest. So the product of
a tuple of crystals vanishes at a point if that of a part of it does.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `InfinityCat.Operators.exists_iso_tensorColour`: products of tuples and of their parts.
* `MainEquivalence.vanishesAt_of_selection`: crystals.
-/

universe u v

open CategoryTheory DerivedGeometry InfinityCat InfinityCat.Operators LanglandsSpectral
  LanglandsStatement MonoidalCategory SatakeTheory.MainEquivalence

noncomputable section

/-- **The product of a tuple** is that of a part of the tuple and another object. -/
theorem InfinityCat.Operators.exists_iso_tensorColour {E : Type*} [Category* E]
    {P : E ⥤ FinPtd.{v}} (hP : IsOperatorCategory P) {a : E} {x y : Colour P} {f : a ⟶ x.1}
    {g : a ⟶ y.1} (hf : IsUniversalArrow P f) (hg : IsUniversalArrow P g)
    (h : ∀ i, selection f i = none → selection g i = none) :
    ∃ z, Nonempty (x ≅ tensorColour hP y z) := by
  classical
  let φ : P.obj a ⟶ FinPtd.of 1 := fun i => if selection g i = none then selection f i else none
  have hφ : selection (liftOp hP a φ) = φ := selection_liftOp hP a φ
  have hd : Operators.Disjoint (selection g) (selection (liftOp hP a φ)) := fun i =>
    (em (selection g i = none)).imp_right fun hi => (congrFun hφ i).trans (if_neg hi)
  refine ⟨_, ⟨descIso hf (isUniversalArrow_combine hP hd hg (isUniversalArrow_liftOp hP a φ)) ?_⟩⟩
  rw [selection_combine, hφ]
  funext i
  change _ = (selection g i).or (if selection g i = none then selection f i else none)
  by_cases hi : selection g i = none
  · rw [if_pos hi, hi, Option.none_or]
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 fun h' => hi (h i h')
    rw [hc, hc', Option.some_or]
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

/-- **The tensor product of a tuple vanishes where that of a part of it does.** -/
theorem MainEquivalence.vanishesAt_of_selection {k : Type u} [Field k] [CharZero k]
    {P : ClassicalPrestack k}
    {x : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {M N : sheafColours P.deRham} {m : x ⟶ ((valueColours P.deRham).obj M).1}
    {n : x ⟶ ((valueColours P.deRham).obj N).1} (hm : IsUniversalArrow (valuePositions _) m)
    (hn : IsUniversalArrow (valuePositions _) n)
    (h : ∀ i, selection m i = none → selection n i = none) {y : P.obj}
    (hy : VanishesAt (toSkeleton N) y) : VanishesAt (toSkeleton M) y := by
  let T := valueColours P.deRham
  obtain ⟨z, ⟨j⟩⟩ := exists_iso_tensorColour
    (isOperatorCategory_homotopyIndex (valueTensor P.deRham)) hm hn h
  let i : M ≅ N ⊗ T.objPreimage z := T.preimageIso (j ≪≫
    whiskerLeftIso (T.obj N) (T.objObjPreimageIso z).symm ≪≫ Functor.Monoidal.μIso T N _)
  have e : toSkeleton M = toSkeleton N * toSkeleton (T.objPreimage z) :=
    (toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩).trans (Skeleton.toSkeleton_tensorObj N _)
  exact e ▸ hy.mul _

end
