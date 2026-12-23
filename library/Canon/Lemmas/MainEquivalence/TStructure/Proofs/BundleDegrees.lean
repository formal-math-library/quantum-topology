import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleTStructure
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts

/-!
# The t-structure of half-twisted crystals on the stack of bundles

The degrees of a half-twisted crystal on the stack of bundles of a reductive group are read on all
smooth charts of the gerbe of square roots.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_isReadOn_chartHomology`: all crystals on the gerbe.
* `SatakeTheory.MainEquivalence.halfTwistedTStructure`: the t-structure of half-twisted crystals.
* `SatakeTheory.MainEquivalence.isReadOn_halfTwistedTStructure`: its degrees.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Triangulated ClassicalLanglands DerivedGeometry
  LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartModule)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

include hG in
/-- **The t-structure of crystals on the gerbe of square roots**, read on all smooth charts. -/
theorem exists_isReadOn_chartHomology :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)),
      IsReadOn t chartHomology := by
  have e (F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)) (P : ℤ → Prop) :
      (∀ (w : (squareRootGerbe L).obj) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj w)),
        (squareRootGerbe L).HasInfinitesimalLifting w → ∀ m, P m →
          IsZero ((chartModule w).obj (F⟦m⟧))) ↔
      ∀ (w : Chart (squareRootGerbe L)) m, P m → IsZero ((chartHomology w).obj (F⟦m⟧)) :=
    ⟨fun h w m hm =>
      have := w.2.1
      (isZero_chartHomology_iff w.1 w.2.2 _).2 (h w.1 w.2.1 w.2.2 m hm),
    fun h w hw hw' m hm => (isZero_chartHomology_iff w hw' _).1 (h ⟨w, hw, hw'⟩ m hm)⟩
  obtain ⟨t, ht⟩ := exists_tStructure_squareRootGerbe hG L
  exact ⟨t, fun n F => (ht n F).1.trans (e F _), fun n F => (ht n F).2.trans (e F _)⟩

/-- **The t-structure of half-twisted crystals** on the stack of bundles, the only one whose degrees
are read on all smooth charts. -/
def halfTwistedTStructure : TStructure (StableHomotopy (isStableCategory_halfTwisted L)) :=
  (exists_isReadOn_halfTwisted (exists_isReadOn_chartHomology hG L).choose_spec).choose

/-- **Its degrees** are read on all smooth charts. -/
theorem isReadOn_halfTwistedTStructure :
    IsReadOn (halfTwistedTStructure hG L) fun w => ofHalfTwisted L ⋙ chartHomology w :=
  (exists_isReadOn_halfTwisted (exists_isReadOn_chartHomology hG L).choose_spec).choose_spec

end SatakeTheory.MainEquivalence
