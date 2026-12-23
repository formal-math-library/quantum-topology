import Canon.Lemmas.MainEquivalence.Connected.JoinedByCurve
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.IrreducibleUnits
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.ValueRank
import Canon.Lemmas.MainEquivalence.GenusOne.OneMember

/-!
# Values at the irreducible local systems of a class

## Main results

* `SatakeTheory.MainEquivalence.nonempty_value_equiv_of_sameClass`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [LieAlgebra.IsKilling k (PointDerivation k Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **The irreducible members of a class** have equally many values. -/
theorem nonempty_value_equiv_of_sameClass (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
    {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hB : IsClosedPoint B) {N M : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (hM : IsPointSheaf D.LS (localSystemPoint f B).pt M) (h : A.toBunPoint.SameClass B.toBunPoint)
    (hA' : A.IsIrreducible) (hB' : B.IsIrreducible) (i : ℤ) :
    Nonempty (D.Value N i ≃ₗ[k] D.Value M i) := by
  obtain hX | hX := le_or_gt 2 (curveGenus X)
  · obtain ⟨-, -, C, t, δ, _, _, hδ, hC, ⟨α⟩, ⟨β⟩⟩ :=
      LocalSystemPoint.joinedByCurve hGd hX hA hB hA' hB' h
    have := smooth_of_derivation_eq_one hδ
    exact nonempty_value_equiv_of_curve hG hGd D hA hB hN hM α β hδ
      (fun _ adjQ i => isFiniteFrom_of_isIrreducible D.nonempty_iso hG hGd
        hdual D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient
        D.preservesSmallColimits D.hasLanglandsLaws D.adj hf hC adjQ i)
      (fun h _ adjG => hasZeroJets D.isLocallyFreeOfRank D.nonempty_iso hG hGd hdual
        D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient
        D.preservesSmallColimits D.hasLanglandsLaws D.adj h adjG) i
  · obtain ⟨m⟩ := nonempty_hom_of_curveGenus_le_one hGd (Nat.le_of_lt_succ hX) hA hB h hA' hB'
    obtain ⟨a⟩ := nonempty_iso_of_hom hGd D hA hB hN hM m
    exact ⟨Linear.homCongr k (Iso.refl _) ((shiftFunctor _ i).mapIso (D.e.mapIso a))⟩

end SatakeTheory.MainEquivalence
