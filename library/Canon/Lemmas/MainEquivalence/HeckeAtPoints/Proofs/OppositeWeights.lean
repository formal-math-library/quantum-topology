import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Datum
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.IrreducibleSums
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData

/-!
# Irreducible representations with a given lowest weight

For a coweight `κ` of a reductive group there is an irreducible representation of the dual group
whose highest weight is conjugate to `-κ`. By the theorem of Satake its values are the intersection
cohomology of the closure of the orbit of `t ^ (-κ)`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsOppositeWeight`
* `SatakeTheory.MainEquivalence.exists_isOppositeWeight`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory SSet DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh SheafClasses sheafClass pullbackClass)
open Multiplicative (ofAdd)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
  (P : Pinning k H Λ) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {ι : Type u} [Fintype ι]
  (D : CellDatum k H ι Λ (Λ →+ ℤ))

/-- The values of a sheaf at a point have the **weight opposite** to a coweight. -/
def IsOppositeWeight (y : testScheme (CommAlgCat.of k k) ⟶ X)
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) (κ : Λ →+ ℤ) : Prop :=
  ∃ l : Λ →+ ℤ, (∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O).1) hM y l) ∧
    ∃ c c' : ArcGroup k H k, D.tpow (ofAdd (-κ)) =
      ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd l) * ArcGroup.toLoopGroup k H k c'

variable {S P D}

/-- **Irreducible representations** with values of the weight opposite to a given one. -/
theorem exists_isOppositeWeight (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {b : D.P.Base}
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (hb : P.HasBasedRootDatum D.P b)
    (y : testScheme (CommAlgCat.of k k) ⟶ X) (κ : Λ →+ ℤ) :
    ∃ (V : FDComod.{u, u} k Hd) (_ : Nontrivial V) (c : SheafClasses BG)
      (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌),
      IsRepresentationClass η (degreeZero V) c ∧
        sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) c ∧
          IsOppositeWeight S P D y O κ := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨_, hpos⟩ := hb.isReduced_and_positiveRoots_eq hG
  obtain ⟨l, hl, c, c', h⟩ := D.exists_cartan b (D.tpow (ofAdd (-κ)))
  have hl' : Pd.IsDominantWeight l.toIntLinearMap :=
    (hdual.isDominantWeight_iff hG hGd).2 ((BorelTorus.isDominant_iff hev hpos).2 hl)
  obtain ⟨V, hV, hVl⟩ := (representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hGd
    Pd.toBorelTorus).2.2.2.1 _ hl'
  obtain ⟨d, hd, -⟩ := exists_isRepresentationClass hη
  obtain ⟨O, hO⟩ : ∃ O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
    sheafClass O = pullbackClass (Tori.entryValue X BG ⟨0⟩) (d (degreeZero V)) :=
    Prestack.exists_sheafClass_eq _
  exact ⟨V, Module.finrank_pos_iff.1 (FDComod.finrank_ne_zero_of_simple V).bot_lt, _, O, hd _, hO,
    l, fun hM => hS.2.2.2.1 V _ _ hV hVl (isGivenByRepresentation_ofComodule (hd _) hO) hM y, c, c',
    h⟩

end SatakeTheory.MainEquivalence
