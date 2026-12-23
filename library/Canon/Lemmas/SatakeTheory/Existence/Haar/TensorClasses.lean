import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Classes of tensor products

A tensor product of finitely many objects of a symmetric monoidal infinity-category, given by
coCartesian edges, has the product of their isomorphism classes as its class.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main results

* `SatakeTheory.toSkeleton_eq_prod_of_isTensorOf`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators

namespace SatakeTheory

/-- For operations out of one object that pick single points, each subset of the points is picked by
a universal operation into the product of their targets. -/
theorem exists_universal_prod {E : Type*} [Category* E] {P : E ⥤ FinPtd.{u}}
    (hP : IsOperatorCategory P) {n : ℕ} {a : E} (ha : P.obj a = FinPtd.of n)
    (x : Fin n → Colours hP) (π : ∀ i, a ⟶ (x i).1) (hπ : ∀ i, IsUniversalArrow P (π i))
    (hs : ∀ i, selection (π i) = eqToHom ha ≫ FinPtd.rho.{u} n i) (S : Finset (Fin n)) :
    ∃ (T : Colours hP) (f : a ⟶ T.1), IsUniversalArrow P f ∧
      selection f = eqToHom ha ≫ (fun j => if j ∈ S then some (0 : Fin 1) else none :
        FinPtd.of.{u} n ⟶ FinPtd.of 1) ∧ toSkeleton T = ∏ i ∈ S, toSkeleton (x i) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨unitColour hP, unitOp hP a, isUniversalArrow_unitOp hP a, ?_, rfl⟩
    rw [selection_unitOp]
    funext k
    change (none : Option (Fin 1)) = (eqToHom ha k).bind _
    simp
  | @insert i S hi ih =>
    obtain ⟨T, f, hf, hsf, hT⟩ := ih
    have H : InfinityCat.Operators.Disjoint (selection (π i)) (selection f) := by
      rw [hsf, hs i]
      refine Disjoint.comp (fun k => ?_) _
      change (if k = i then some (0 : Fin 1) else none) = none ∨
        (if k ∈ S then some (0 : Fin 1) else none) = none
      grind
    refine ⟨tensorColour hP (x i) T, combine hP (π i) f H,
      isUniversalArrow_combine hP H (hπ i) hf, ?_, ?_⟩
    · refine (selection_combine hP (π i) f H).trans ?_
      rw [hsf, hs i, ← comp_union]
      refine congrArg (eqToHom ha ≫ ·) (funext fun k => ?_)
      change Option.or (if k = i then some (0 : Fin 1) else none)
        (if k ∈ S then some (0 : Fin 1) else none) = if k ∈ insert i S then some 0 else none
      grind
    · rw [Finset.prod_insert hi, ← hT]
      exact Skeleton.toSkeleton_tensorObj (C := Colours hP) (x i) T

/-- **The class of a tensor product** is the product of the classes. -/
theorem toSkeleton_eq_prod_of_isTensorOf {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ}
    {x : Fin n → (underlying C.proj : SSet.{u}) _⦋0⦌} {t : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (h : IsTensorOf C.proj (fun i => (x i).1) t.1) :
    toSkeleton (underlyingColour t) = ∏ i, toSkeleton (underlyingColour (x i)) := by
  obtain ⟨w, hw, e, he, hpe⟩ := h
  choose e' he' hpe' using hw
  have h' := isStronglyCocartesian_edgeClass (FinPtd.fold.{u} n) e he hpe
  have hi := fun i => isStronglyCocartesian_edgeClass (FinPtd.rho.{u} n i) (e' i) (he' i) (hpe' i)
  have := h'.toIsHomLift
  have ha := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} n) (edgeClass C e)
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶
      (underlyingColour t).1 :=
    edgeClass C e
  let π : ∀ i, Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶
      (underlyingColour (x i)).1 := fun i => edgeClass C (e' i)
  obtain ⟨T, f, hf, hsf, hT⟩ := exists_universal_prod (isOperatorCategory_homotopyIndex C) ha
    (fun i => underlyingColour (x i)) π (fun i => isUniversalArrow_of_isStronglyCocartesian (hi i))
    (fun i => selection_of_isHomLift (π i) (hi i).toIsHomLift) Finset.univ
  let T' : Colour (homotopyIndex C.proj) := underlyingColour t
  let g : T' ≅ T := descIso (f := c) (g := f) (isUniversalArrow_of_isStronglyCocartesian h') hf
    ((selection_of_isHomLift c h'.toIsHomLift).trans (Eq.trans
      (congrArg (eqToHom ha ≫ ·) (funext fun k => (if_pos (Finset.mem_univ k)).symm)) hsf.symm))
  exact (toSkeleton_eq_toSkeleton_iff.2 ⟨g⟩).trans hT

end SatakeTheory
