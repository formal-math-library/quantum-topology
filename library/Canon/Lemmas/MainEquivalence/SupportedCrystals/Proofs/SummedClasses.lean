import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.ClassSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Sums of crystals that vanish at a point

If the identity of a crystal is a sum of maps through finitely many crystals that vanish at a point
over a field, the crystal vanishes there.

## Main results

* `MainEquivalence.vanishesAt_of_sum`: the statement.
-/

universe u

open CategoryTheory Limits DerivedGeometry LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh sheafClass sheafClass_eq_iff)

namespace MainEquivalence

/-- **Sums of crystals vanish** at a point over a field where the summands do. -/
theorem vanishesAt_of_sum {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {a : P.obj}
    (ha : IsField (P.p.obj a)) {M : StableHomotopy (isStableCategory_qcoh P.deRham)} {n : ℕ}
    {N : Fin n → StableHomotopy (isStableCategory_qcoh P.deRham)} (i : ∀ j, N j ⟶ M)
    (p : ∀ j, M ⟶ N j) (h : ∑ j, p j ≫ i j = 𝟙 M)
    (hN : ∀ j, VanishesAt (toSkeleton ((toSheafColours _).obj (N j))) a) :
    VanishesAt (toSkeleton ((toSheafColours _).obj M)) a := by
  choose b hb f hN using hN
  obtain ⟨z, hz, g, m⟩ := exists_common_hom ha hb f
  obtain ⟨Z, c, hc⟩ := OneLabel.exists_zeroOver_iff (O := {c | Nonempty (z ⟶ c)})
    fun s ⟨t⟩ => ⟨t ≫ s⟩
  have key (j) : IsZero ((hoPull c).obj (N j)) :=
    (hc (N j)).1 fun y ⟨t⟩ => hN j (N j).as.as rfl y ⟨(m j).some ≫ t⟩
  have hM : IsZero ((hoPull c).obj M) := (IsZero.iff_id_eq_zero _).2 <| by
    rw [← (hoPull c).map_id, ← h, (hoPull c).map_sum]
    exact Finset.sum_eq_zero fun j _ => ((hoPull c).map_comp _ _).trans
      ((congrArg (· ≫ _) ((key j).eq_zero_of_tgt _)).trans zero_comp)
  refine ⟨z, hz, g, fun K hK => ?_⟩
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (hK : sheafClass K = sheafClass M.as.as)
  exact OneLabel.ZeroOver.of_iso ((hc M).2 hM) e.symm

end MainEquivalence
