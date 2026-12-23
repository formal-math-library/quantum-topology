import Canon.Lemmas.MainEquivalence.Covectors.LocalRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootedPoint
import Canon.MainEquivalence.ContractingChart

/-!
# Open parts of gerbes of square roots

An open part of a prestack in groupoids gives one of each gerbe of square roots, and this is
quasi-compact if the former is.

## Main results

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.squareRootGerbe`
* `DerivedGeometry.ClassicalPrestack.IsQuasiCompactPart.squareRootGerbe`
-/

universe u

open CategoryTheory LanglandsStatement
open SatakeTheory.CoarseFunctor.Presentation (exists_isRootedPoint)

namespace DerivedGeometry.ClassicalPrestack

/-- **Open parts of gerbes of square roots.** -/
theorem IsOpenPart.squareRootGerbe {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {U : ObjectProperty X.obj} (hU : X.IsOpenPart U) (L : StackLine X) :
    (LanglandsStatement.squareRootGerbe L).IsOpenPart fun P : SquareRootPoint L ↦ U P.point where
  of_hom f := hU.of_hom f.point
  exists_ideal P h := by
    have : Algebra.FiniteType k (X.p.obj (SquareRootPoint.point (L := L) P)) := h
    obtain ⟨I, hI⟩ := hU.exists_ideal (SquareRootPoint.point (L := L) P)
    exact ⟨I, fun Q f ↦ hI _ f.point⟩

/-- **Quasi-compact open parts of gerbes of square roots.** -/
theorem IsQuasiCompactPart.squareRootGerbe {k : Type u} [Field k] {X : ClassicalPrestack k}
    {U : ObjectProperty X.obj} (hU : X.IsQuasiCompactPart U) (ho : X.IsOpenPart U)
    (L : StackLine X) : (LanglandsStatement.squareRootGerbe L).IsQuasiCompactPart
      fun P : SquareRootPoint L ↦ U P.point := by
  obtain ⟨m, a, ha, hx⟩ := hU
  choose b μ δ hδ hs using fun i ↦ exists_isRootedPoint L (a i)
  refine ⟨m, b, fun i ↦ ⟨?_, (hδ i).hasInfinitesimalLifting (ha i).2.1, ho.of_hom (μ i) (ha i).2.2⟩,
    fun (P : SquareRootPoint L) hP hUP ↦ ?_⟩
  · have h := (RingHom.smooth_algebraMap.2 (ha i).1).comp (hs i)
    exact RingHom.smooth_algebraMap.1 ((X.p.map (μ i)).hom.comp_algebraMap ▸ h)
  · obtain ⟨i, ⟨f⟩⟩ := hx P.point hP hUP
    have : IsLocalRing (X.p.obj P.point) := (RingEquiv.ofBijective _ hP).isLocalRing
    obtain ⟨ε, hε⟩ := P.exists_span_root_eq_top
    obtain ⟨g, -⟩ := (hδ i).existsUnique f ε hε
    exact ⟨i, ⟨g⟩⟩

end DerivedGeometry.ClassicalPrestack
