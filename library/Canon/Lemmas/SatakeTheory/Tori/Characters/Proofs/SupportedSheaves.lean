import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Sheaves supported on a cut-out locus

Every sheaf on a cut-out locus is the restriction of a sheaf without homology over the
complementary locus.

## Main results

* `SatakeTheory.Tori.exists_acyclicOver_restrictTo_iso`
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}
  {U : Prestack k} (t : U ⟶ deRham W)

/-- **Every sheaf on a cut-out locus is the restriction of a sheaf supported on it.** -/
theorem exists_acyclicOver_restrictTo_iso (h : CutOut W S O)
    (M : qcohHo.obj (op (subprestack _ (subprestack.preimage_closed h.deRhamSet_closed t)))) :
    ∃ N, AcyclicOver t O N ∧ Nonempty ((restrictTo t h).obj N ≅ M) := by
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t
  obtain ⟨N, hN, e⟩ := exists_zeroValuesOn_pullback_iso h.deRhamSet_closed
    (isCoCartesianFibration_moduleFamilyProj k) _ t hL hff himg M
  exact ⟨N, fun y hy n => homologyVanishes_of_mem_zeroSections hN hy n, e⟩

end SatakeTheory.Tori

end
