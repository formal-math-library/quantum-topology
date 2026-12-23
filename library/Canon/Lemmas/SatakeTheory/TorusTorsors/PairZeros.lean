import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.RootDatum.HighestWeight.PositiveRoots
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairTwists

/-!
# Zeros of the maps of the simple roots

## Main results

* `HopfAlgebra.BorelTorus.positiveRoots_subset_closure`: positive roots are sums of simple roots.
* `LanglandsStatement.CharacterPair.exists_zeros`: twists change the number of zeros.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SplitTorus CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Positive roots are sums of simple roots.** -/
theorem HopfAlgebra.BorelTorus.positiveRoots_subset_closure [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (P : BorelTorus k H Λ) (hG : IsReductive k H) :
    P.positiveRoots ⊆ AddSubmonoid.closure P.simpleRoots := by
  have := hG.1
  obtain ⟨ι, _, R, F, b, hb, -⟩ := P.exists_rootDecomposition hG
  have := Fintype.ofFinite ι
  rw [F.positiveRoots_eq hb, F.simpleRoots_eq hb]
  rintro _ ⟨i, hi, rfl⟩
  exact b.root_mem_closure_of_isPos hi

namespace LanglandsStatement.CharacterPair

variable {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The number of zeros of the map of a simple root under a twist. -/
private theorem IsTwist.finsum_zeroOrder_add [IsIntegral X.left] [IsLocallyNoetherian X.left]
    {w w' : CharacterPair P X} {D : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)} (h : w.IsTwist w' D)
    (hw : w.IsGeneric) (α : P.simpleRoots) :
    ∑ᶠ p : testScheme (.of k k) ⟶ X,
        (zeroOrder (w'.map α) (p.left (IsLocalRing.closedPoint k)) : ℤ) +
        D.sum (fun _ l ↦ l α.1) =
      ∑ᶠ p : testScheme (.of k k) ⟶ X,
        (zeroOrder (w.map α) (p.left (IsLocalRing.closedPoint k)) : ℤ) := by
  have hfin : (Function.support fun p : testScheme (.of k k) ⟶ X ↦
      (zeroOrder (w'.map α) (p.left (IsLocalRing.closedPoint k)) : ℤ)).Finite :=
    ((finite_setOf_zeroOrder_ne_zero X.hom (hasLineFrames_associatedBundle w'.torsor α.1)
      (hasLineFrames_canonicalBundle X.hom) (h.isGeneric hw α)).preimage
        (Subtype.val_injective.comp (curvePointEquiv X).injective).injOn).subset
          fun p hp h0 ↦ hp (congrArg Nat.cast h0)
  have hD : (Function.support fun p ↦ D p α.1) ⊆ D.support := fun p hp ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hp (DFunLike.congr_fun h0 _)
  rw [Finsupp.sum, ← finsum_eq_sum_of_support_subset _ hD,
    ← finsum_add_distrib hfin (D.support.finite_toSet.subset hD)]
  exact finsum_congr fun p ↦ h.zeroOrder_add hw α p

variable (P X) in
/-- **The number of zeros**, counted with the sum of the positive roots. -/
theorem exists_zeros [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) :
    ∃ N : CharacterPair P X → ℕ, ∀ w w' D, w.IsGeneric → w.IsTwist w' D →
      (N w' : ℤ) + D.sum (fun _ l ↦ l (∑ᶠ β ∈ P.positiveRoots, β)) = N w := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  let S : AddSubmonoid Λ :=
    { carrier := {χ | ∃ N : CharacterPair P X → ℕ, ∀ w w' D, w.IsGeneric → w.IsTwist w' D →
        (N w' : ℤ) + D.sum (fun _ l ↦ l χ) = N w}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro χ χ' ⟨N, hN⟩ ⟨N', hN'⟩
        refine ⟨N + N', fun w w' D hw h ↦ ?_⟩
        have h1 := hN w w' D hw h
        have h2 := hN' w w' D hw h
        simp only [map_add, Finsupp.sum_add, Pi.add_apply, Nat.cast_add]
        omega }
  have hS : AddSubmonoid.closure P.simpleRoots ≤ S := AddSubmonoid.closure_le.2 fun α hα ↦
    ⟨fun w ↦ (∑ᶠ p : testScheme (.of k k) ⟶ X,
      (zeroOrder (w.map ⟨α, hα⟩) (p.left (IsLocalRing.closedPoint k)) : ℤ)).toNat,
      fun w w' D hw h ↦ by
        rw [Int.toNat_of_nonneg (finsum_nonneg fun _ ↦ Nat.cast_nonneg _),
          Int.toNat_of_nonneg (finsum_nonneg fun _ ↦ Nat.cast_nonneg _)]
        exact h.finsum_zeroOrder_add hw ⟨α, hα⟩⟩
  exact finsum_mem_induction (p := (· ∈ S)) S.zero_mem (fun _ _ ↦ S.add_mem) fun β hβ ↦
    hS (P.positiveRoots_subset_closure hG hβ)

end LanglandsStatement.CharacterPair

end
