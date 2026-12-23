import Canon.Lemmas.Tangle.Higher.LittleDisks.DiskFunctors
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.LoopsValue

/-!
# Monoidal functors out of framed tangles as maps of algebras

An `E_m`-monoidal `(∞, k)`-category is an algebra over the little `m`-disks operad, by the action of
the operad on the `m`-fold loops in its delooping.  The monoidal functors from the framed tangles
to it are all homotopy coherent maps of algebras from the tangles in the open unit disk.

## Main results

* `HigherTangle.exists_diskAlgebraMaps`: this fact.
-/

open CategoryTheory Opposite HigherBord HigherCat

namespace HigherTangle

variable {m k : ℕ}

/-- **Monoidal functors out of framed tangles are maps of algebras over the little disks operad.**
Let `m ≥ 1` and let `C` be an `E_m`-monoidal `(∞, k)`-category, that is, an `m`-fold iterated monoid
in `(∞, k)`-categories, with the unit `x`.  The little `m`-disks operad acts on the `m`-fold loops
in `C`.  They are a monoid over the operad, which is carried by the underlying `(∞, k)`-category of
`C`.  The `(∞, k)`-category `Tang.monoidalFun` of monoidal functors from the tangles to `C` is that
of all homotopy coherent maps over the operad from the tangles in the disk to these loops. -/
theorem exists_diskAlgebraMaps (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k) (x : C.carrier.Obj) :
    IsDiskMonoid (diskLoops m k (pointedDiagram C.carrier x)) ∧
      (∀ l, ∃ ψ : Prod.sectR ((DiskOperators.degrees m 1).obj (op l)) _ ⋙
          diskLoops m k (pointedDiagram C.carrier x) ⟶ C.underlying,
        ∀ K, IsWeakEquivalence (ψ.app K)) ∧
      ∃ φ : Tang.monoidalFun m k (pointedDiagram C.carrier x) ⟶
          coherentHom (CategoryTheory.Prod.snd (DiskOperators m) _) (diskTuples m k ⋙ discrete)
            (diskLoops m k (pointedDiagram C.carrier x)),
        ∀ K, IsWeakEquivalence (φ.app K) := by
  refine ⟨isDiskMonoid_diskLoops hm C x, exists_value_diskLoops hm C x,
    Tang.toDiskMaps m k _, isWeakEquivalence_toDiskMaps_app m k ?_⟩
  have kC := (FurtherNotions.Deloopings.isIteratedMonoid_iff_isKMonoidal.1 C.isIteratedMonoid).1
  rintro ⟨i, K⟩
  fin_cases i
  · exact kanComplex_tensorUnit
  · exact kC K

end HigherTangle
