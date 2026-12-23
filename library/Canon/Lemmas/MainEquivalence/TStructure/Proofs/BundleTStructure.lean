import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CrystalTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology

/-!
# The t-structure of crystals on the stack of bundles

Crystals on the gerbe of square roots of a line on the stack of bundles of a reductive group have a
t-structure: the degrees of a crystal are those of its modules over the operators on all smooth
charts.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_squareRootGerbe`
-/

noncomputable section

universe u

open CategoryTheory Limits Triangulated AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **The t-structure of crystals on the gerbe of square roots**, read on all smooth charts. -/
theorem exists_tStructure_squareRootGerbe (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k))))) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)), ∀ n F,
      (t.le n F ↔ ∀ (w : (squareRootGerbe L).obj)
        (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj w)),
        (squareRootGerbe L).HasInfinitesimalLifting w → ∀ m, n < m →
          IsZero ((chartModule w).obj (F⟦m⟧))) ∧
      (t.ge n F ↔ ∀ (w : (squareRootGerbe L).obj)
        (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj w)),
        (squareRootGerbe L).HasInfinitesimalLifting w → ∀ m, m < n →
          IsZero ((chartModule w).obj (F⟦m⟧))) := by
  obtain ⟨Λ, t, h, ht⟩ := CoarseFunctor.Vanishing.exists_coordinateAtlas hG L
  let I := {w : (squareRootGerbe L).obj // Algebra.Smooth k ((squareRootGerbe L).p.obj w) ∧
    (squareRootGerbe L).HasInfinitesimalLifting w}
  have (i : I) : Algebra.Smooth k ((squareRootGerbe L).p.obj i.1) := i.2.1
  obtain ⟨T, hT⟩ := exists_tStructure_chartModule (fun i : I => i.1) (fun x _ p => by
    obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
    exact ⟨⟨t l, (h l).2.1, (h l).1⟩, b, m, hl, hm, hp⟩) fun i b hb => by
      obtain ⟨c, m, n, hc, hn, hc'⟩ :=
        exists_smooth_coproduct_squareRootGerbe_bunStack L i.2.2 b
      exact ⟨c, m, n, hc', hn, hc⟩
  exact ⟨T, fun n F => ⟨(hT n F).1.trans ⟨fun h w hw hw' => h ⟨w, hw, hw'⟩,
    fun h i => h i.1 i.2.1 i.2.2⟩, (hT n F).2.trans ⟨fun h w hw hw' => h ⟨w, hw, hw'⟩,
      fun h i => h i.1 i.2.1 i.2.2⟩⟩⟩

end SatakeTheory.MainEquivalence

end
