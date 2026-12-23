import Canon.InfinityCat.DeltaAlgebra
import Canon.Models.FoundationalLemmas.FamilyPushforward
import Canon.Lemmas.FoundationalLemmas.OrderedFibreProduct
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Monoids as algebras in sets with the cartesian product, over intervals

A monoid, commutative or not, is an algebra over `Δ¹` in sets with the cartesian product, seen in
the pullback along the cut functor: a map of intervals multiplies the cells that it puts together
from left to right.

## Main definitions and results

* `FoundationalLemmas.monoidFamily M`: the functor of a monoid on intervals, over the cut functor.
* `FoundationalLemmas.monoidDeltaAlg M`: the algebra of the monoid.
-/

namespace FoundationalLemmas

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

/-- The cut of a map of intervals is monotone where it is defined. -/
theorem isMonotonePartial_cut {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) :
    IsMonotonePartial ((DeltaN.cut 1).map f) := by
  intro i i' j j' hlt hi hi'
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv x.unop.shape).surjective i'
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j
  obtain ⟨d', rfl⟩ := (DeltaN.cellEquiv y.unop.shape).surjective j'
  have h := (DeltaN.cut_map_eq_some_iff f.unop c d).1 hi 0
  have h' := (DeltaN.cut_map_eq_some_iff f.unop c' d').1 hi' 0
  have hcc : (c 0 : ℕ) < c' 0 := by
    have := Fin.lt_def.1 hlt
    rwa [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one] at this
  change (DeltaN.cellEquiv y.unop.shape d : ℕ) ≤ (DeltaN.cellEquiv y.unop.shape d' : ℕ)
  rw [DeltaN.cellEquiv_one, DeltaN.cellEquiv_one]
  by_contra hd
  have hmono : (f.unop 0).toOrderHom (d' 0).succ ≤ (f.unop 0).toOrderHom (d 0).castSucc :=
    (f.unop 0).toOrderHom.monotone (show (d' 0 : ℕ) + 1 ≤ (d 0 : ℕ) by omega)
  have h₁ := h.1
  have h₂ := h'.2
  rw [Fin.le_def, Fin.val_castSucc] at h₁
  rw [Fin.le_def, Fin.val_succ] at h₂
  rw [Fin.le_def] at hmono
  omega

variable (M : Type) [Monoid M]

/-- A monoid as a functor on intervals: cells that are put together are multiplied from left to
right. -/
def monoidFamily : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd where
  obj x := ⟨((DeltaN.cut.{1} 1).obj x).card, fun _ => M⟩
  map f := ⟨(DeltaN.cut.{1} 1).map f, fibreMul ((DeltaN.cut.{1} 1).map f)⟩
  map_id x := TypeProd.hom_ext ((DeltaN.cut.{1} 1).map_id x) fun j y =>
    (fibreMul_congr ((DeltaN.cut.{1} 1).map_id x) j y).trans
      (fibreMul_eq_of_unique _ rfl fun _ h => Option.some.inj h)
  map_comp f g := TypeProd.hom_ext ((DeltaN.cut.{1} 1).map_comp f g) fun j w =>
    (fibreMul_congr ((DeltaN.cut.{1} 1).map_comp f g) j w).trans
      (fibreMul_bind (isMonotonePartial_cut f) _ j _)

/-- A monoid as a section of the pullback along the cut functor. -/
noncomputable def monoidDeltaMap :
    NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  pullback.lift (nerveMap (monoidFamily M)) (𝟙 _) rfl

/-- The section of a monoid over the families. -/
theorem monoidDeltaMap_fst :
    monoidDeltaMap M ≫ pullback.fst TypeProd.proj (NDelta.cut.{1} 1) = nerveMap (monoidFamily M) :=
  pullback.lift_fst _ _ _

/-- **A monoid is an algebra over `Δ¹`** in sets with the cartesian product. -/
noncomputable def monoidDeltaAlg :
    {A : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) A} :=
  ⟨monoidDeltaMap M, pullback.lift_snd _ _ _, fun e _ he => by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [show (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        ((monoidDeltaMap M).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _ from
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (monoidDeltaMap_fst M)).trans
        (nerveMap_app_mk₁ _ f)]
    exact TypeProd.isCoCartesianEdge_of_bijective _ fun j =>
      bijective_fibreMul (M := M)
          (DeltaN.existsUnique_cut_map_eq_some_of_isInert (f := f.unop) he j)⟩

end FoundationalLemmas
