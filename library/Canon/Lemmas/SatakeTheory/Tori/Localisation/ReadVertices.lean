import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Points of tuples at vertices

The points of de Rham prestacks that a family of tuples has are determined by the tuples at the
vertices.  So the marks of tuples, and their sets of entries, agree for families over different
operations with the same points of the curve.

## Main results

* `SatakeTheory.readDeRham_ext`: the points agree if they do at vertices.
* `SatakeTheory.markedTuple_ext`, `SatakeTheory.markedSubset_ext`: marks and sets of entries.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry CartesianMonoidalCategory
  LanglandsStatement
open LanglandsTheory.SpectralFibration (tupleChains)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C C' : Type (u + 1)}
  [Category.{0} C] [Category.{0} C'] {T : C ⥤ HeckeOperation.{u}} {T' : C' ⥤ HeckeOperation.{u}}
  {F : CommAlgCat.{u} k ⥤ Type u} {K : SSet.{u + 1}} {c : K ⟶ nerve C} {c' : K ⟶ nerve C'}
  {q q' : K ⟶ (heckeTuples X).left} (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)
  (h' : c' ≫ nerveMap T' = q' ≫ (heckeTuples X).hom ≫ fst _ _)

/-- The tuple `x` of a family at a vertex. -/
abbrev HasValue (T : C ⥤ HeckeOperation.{u}) (c : K ⟶ nerve C) (q : K ⟶ (heckeTuples X).left)
    (v : K _⦋0⦌) (R : CommAlgCat.{u} k)
    (x : HeckeTuple X (T.obj (nerveEquiv (c.app _ v)), R)) : Prop :=
  nerveEquiv ((q ≫ tupleChains X).app _ v) = ⟨(T.obj (nerveEquiv (c.app _ v)), R), ⟨x⟩⟩

/-- The element of a family at a vertex. -/
theorem HasValue.elements {v : K _⦋0⦌} {R : CommAlgCat.{u} k}
    {x : HeckeTuple X (T.obj (nerveEquiv (c.app _ v)), R)} (hx : HasValue T c q v R x) :
    nerveEquiv ((OutputReading.elements h).app _ v) = ⟨(nerveEquiv (c.app _ v), R), ⟨x⟩⟩ := by
  obtain ⟨a, ha⟩ : ∃ a, nerveEquiv ((OutputReading.elements h).app _ v) = a := ⟨_, rfl⟩
  have h₁ : a.1.1 = nerveEquiv (c.app _ v) :=
    (congrArg (fun a => a.1.1) ha).symm.trans (congrArg
      (fun f : K ⟶ nerve (C × CommAlgCat.{u} k) => (nerveEquiv (f.app _ v)).1)
        (OutputReading.elements_π h))
  have h₂ : (Functor.Elements.precomp (operationOver k T) (heckeTupleFunctor X)).obj a =
      ⟨(T.obj (nerveEquiv (c.app _ v)), R), ⟨x⟩⟩ := by
    rw [← hx, ← ha, ← OutputReading.elements_precomp h]
    rfl
  rw [ha]
  obtain ⟨⟨c₀, S⟩, y⟩ := a
  obtain rfl : c₀ = _ := h₁
  obtain rfl : S = R := congrArg (fun e : (heckeTupleFunctor X).Elements => e.1.2) h₂
  exact congrArg (Sigma.mk _) (eq_of_heq (Sigma.mk.inj h₂).2)

/-- **Points of de Rham prestacks agree if they do for the tuples at vertices.** -/
theorem readDeRham_ext {α : operationOver k T ⋙ heckeTupleFunctor X ⟶ pointsOver C F}
    {α' : operationOver k T' ⋙ heckeTupleFunctor X ⟶ pointsOver C' F}
    (ha : q ≫ heckeTuples.toAlgebras X = q' ≫ heckeTuples.toAlgebras X)
    (hv : ∀ v, ∃ R x x', HasValue T c q v R x ∧ HasValue T' c' q' v R x' ∧
      (α.app (_, R) ⟨x⟩).down = (α'.app (_, R) ⟨x'⟩).down) :
    readDeRham α h = readDeRham α' h' := by
  refine deRham_hom_ext ((readDeRham_proj α h).trans (ha.trans (readDeRham_proj α' h').symm))
    fun v => ?_
  obtain ⟨R, x, x', hx, hx', e⟩ := hv v
  rw [readDeRham_elements, readDeRham_elements]
  refine (congrArg (readElements α).obj (hx.elements h)).trans
    (Eq.trans ?_ (congrArg (readElements α').obj (hx'.elements h')).symm)
  exact congrArg (Sigma.mk R) e

variable {ι : Type u} {m : OutputMarks T ι} {m' : OutputMarks T' ι}

/-- **Marks of tuples agree if they do at vertices.** -/
theorem markedTuple_ext (ha : q ≫ heckeTuples.toAlgebras X = q' ≫ heckeTuples.toAlgebras X)
    (hv : ∀ v, ∃ R x x', HasValue T c q v R x ∧ HasValue T' c' q' v R x' ∧
      ∀ i, x.1 (m.mark _ i) = x'.1 (m'.mark _ i)) : markedTuple h m = markedTuple h' m' :=
  congrArg (· ≫ Prestack.Hom.points (tuplesMarks X ι).inv) (readDeRham_ext h h' ha fun v => by
    obtain ⟨R, x, x', hx, hx', e⟩ := hv v
    exact ⟨R, x, x', hx, hx', funext e⟩)

/-- **Sets of entries with marks agree if they do at vertices.** -/
theorem markedSubset_ext {hT : KeepsAllLabels T} {hT' : KeepsAllLabels T'}
    (ha : q ≫ heckeTuples.toAlgebras X = q' ≫ heckeTuples.toAlgebras X)
    (hv : ∀ v, ∃ R x x', HasValue T c q v R x ∧ HasValue T' c' q' v R x' ∧
      Set.range x.1 = Set.range x'.1 ∧ ∀ i, x.1 (m.mark _ i) = x'.1 (m'.mark _ i)) :
    markedSubset h m hT = markedSubset h' m' hT' :=
  readDeRham_ext h h' ha fun v => by
    obtain ⟨R, x, x', hx, hx', e, e'⟩ := hv v
    exact ⟨R, x, x', hx, hx', Subtype.ext (Prod.ext (Subtype.ext e) (funext e'))⟩

section Congr

variable {c c' : K ⟶ nerve C} (hc : c = c') (hq : q = q')
  (h : c ≫ nerveMap T = q ≫ (heckeTuples X).hom ≫ fst _ _)
  (h' : c' ≫ nerveMap T = q' ≫ (heckeTuples X).hom ≫ fst _ _)

include hc hq

/-- Marks depend on the operations and the tuples alone. -/
theorem markedTuple_congr : markedTuple h m = markedTuple h' m := by
  subst hc hq
  rfl

/-- So do sets of entries. -/
theorem markedSubset_congr {hT : KeepsAllLabels T} :
    markedSubset h m hT = markedSubset h' m hT := by
  subst hc hq
  rfl

end Congr

end SatakeTheory

end
