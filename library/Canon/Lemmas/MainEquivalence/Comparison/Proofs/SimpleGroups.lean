import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralCover
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.IsogenyUnits
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductUnits
import Canon.Lemmas.MainEquivalence.Groups.SimpleFactor
import Canon.Lemmas.MainEquivalence.Groups.SimplyConnectedCover
import Canon.Lemmas.MainEquivalence.Groups.SimplyConnectedIsogeny

/-!
# Invertible units from the simple, simply connected groups

A reductive group is a quotient of a product of a simply connected group and a torus by a finite
group, and a simply connected group is a product of simple ones.

## Main results

* `SatakeTheory.MainEquivalence.hasInvertibleUnits_of_simple`: the left adjoints of the Langlands
  functors of a group are fully faithful, if those of the groups with less simple roots and those of
  the simple, simply connected groups with as many are.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The left adjoint of each Langlands functor is fully faithful**, for the simple, simply
connected groups with `n` simple roots. -/
def HasSimpleInvertibleUnits (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (n : ℕ) : Prop :=
  ∀ (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (Λ : Type u) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (P : HopfAlgebra.Pinning k H Λ)
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)), HopfAlgebra.IsReductive k H →
    HopfAlgebra.IsReductive k Hd → P.IsDual Pd → IsSimplyConnectedSimple P →
    P.simpleRoots.ncard = n → HasInvertibleUnits X P Pd

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}

variable (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
  (hM : HasSmallerInvertibleUnits X P.simpleRoots.ncard)
  (hS : HasSimpleInvertibleUnits X P.simpleRoots.ncard)

include hG hGd hdual hM hS

/-- Invertible units for simply connected groups. -/
theorem hasInvertibleUnits_of_closure (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    HasInvertibleUnits X P Pd := by
  obtain h0 | h0 := P.simpleRoots.eq_empty_or_nonempty
  · exact hasInvertibleUnits_of_simpleRoots_eq_empty hG hGd hdual h0
  obtain ⟨A, B, Ad, Bd, _, _, _, _, _, _, _, _, Y, Z, _, _, _, _, _, _, P₁, P₂, Pd₁, Pd₂, Q, Qd, φ,
    f, ⟨hA, _⟩, ⟨hB, _⟩, ⟨hAd, _⟩, ⟨hBd, _⟩, hd₁, hd₂, hQ, hQd, hφ, hs, hle, hlt⟩ :=
    exists_simple_isProduct hG P h0
  have := hA.1
  have := hB.1
  have := hAd.1
  have := hBd.1
  have h₁ : HasInvertibleUnits X P₁ Pd₁ := by
    obtain h | h := hle.lt_or_eq
    · exact hM A Y Ad P₁ Pd₁ hA hAd hd₁ h
    · exact hS A Y Ad P₁ Pd₁ hA hAd hd₁ hs h
  have h₂ : HasInvertibleUnits X P₂ Pd₂ := hM B Z Bd P₂ Pd₂ hB hBd hd₂ hlt
  obtain ⟨hAB, _⟩ := isReductive_tensorProduct hA hB
  obtain ⟨hABd, _⟩ := isReductive_tensorProduct hAd hBd
  have := hAB.1
  have := hABd.1
  have hd := hQ.isDual hA hB hAd hBd hd₁ hd₂ hQd
  obtain ⟨φd, hφd⟩ := hφ.exists_dual hAB hG hd hdual hABd hGd
  have := isKilling_of_closure_positiveCoroots hGd hdual hP
  exact .of_isIsogeny_of_closure hAB hG hABd hGd hd hdual hφ hφd
    (hφ.closure_positiveCoroots hG hAB hP) hM (.of_isProduct hA hAd hd₁ hB hBd hd₂ hQ hQd h₁ h₂)

/-- **Invertible units for all reductive groups**, by induction on the number of simple roots: the
simple, simply connected ones suffice. -/
theorem hasInvertibleUnits_of_simple : HasInvertibleUnits X P Pd := by
  -- the group is a quotient of `P₁ × T`, and `P₀` is the simply connected cover of `P₁`
  obtain ⟨A, _, _, Y, Z, _, _, _, _, _, _, P₁, T, Q, φ, f, hA, _, hT, hQ, hφ, hP₁, hf⟩ :=
    exists_derived hG P
  obtain ⟨Ad, _, _, Pd₁, ⟨hAd, _⟩, hd₁⟩ := exists_isDual hA P₁
  obtain ⟨B, _, _, W, _, _, _, P₀, φ₀, f₀, hB, _, hφ₀, hP₀⟩ :=
    exists_isIsogeny_simplyConnected hA P₁ hP₁
  obtain ⟨Bd, _, _, Pd₀, ⟨hBd, _⟩, hd₀⟩ := exists_isDual hB P₀
  obtain ⟨Td, hTd, hTd'⟩ := exists_isDual_torus hT
  have := hA.1
  have := hAd.1
  have := hB.1
  have := hBd.1
  have hZ := isReductive_addMonoidAlgebra k Z
  have hZd := isReductive_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := hZ.1
  have := hZd.1
  have := connectedSpace_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  obtain ⟨Qd, hQd⟩ := exists_isProduct (X := Module.Dual ℤ (Y × Z)) hAd hZd Pd₁ Td
    (j₁ := (LinearMap.fst ℤ Y Z).dualMap.toAddMonoidHom)
    (j₂ := (LinearMap.snd ℤ Y Z).dualMap.toAddMonoidHom)
    (Module.dualProdDualEquivDual ℤ Y Z).bijective
  obtain ⟨hAZ, _⟩ := isReductive_tensorProduct hA hZ
  obtain ⟨hAZd, _⟩ := isReductive_tensorProduct hAd hZd
  have := hAZ.1
  have := hAZd.1
  have hT' : T.simpleRoots = ∅ :=
    Set.subset_eq_empty (T.simpleRoots_subset.trans T.positiveRoots_subset)
      (BorelTorus.roots_eq_empty_of_injective hT)
  have hn : P₁.simpleRoots.ncard = P.simpleRoots.ncard := by
    rw [← Set.ncard_image_of_injective _ hφ.injective, hφ.image_simpleRoots hAZ, hQ.simpleRoots_eq,
      hT', Set.image_empty, Set.union_empty, Set.ncard_image_of_injective _ hQ.injective_left]
  have hn₀ : P₀.simpleRoots.ncard = P.simpleRoots.ncard := by
    rw [← hn, ← hφ₀.image_simpleRoots hB, Set.ncard_image_of_injective _ hφ₀.injective]
  have h₀ : HasInvertibleUnits X P₀ Pd₀ :=
    hasInvertibleUnits_of_closure hB hBd hd₀ (hn₀ ▸ hM) (hn₀ ▸ hS) hP₀
  obtain ⟨φd, hφd⟩ := hφ₀.exists_dual hB hA hd₀ hd₁ hBd hAd
  have := isKilling_of_closure_positiveCoroots hBd hd₀ hP₀
  have := hφd.isKilling hAd hBd
  have h₁ : HasInvertibleUnits X P₁ Pd₁ :=
    .of_isIsogeny_of_closure hB hA hBd hAd hd₀ hd₁ hφ₀ hφd hP₀ (hn ▸ hM) h₀
  have := finite_centre hB hP₀
  exact .of_isIsogeny_torus hA hAd hd₁ hG hGd hdual hT hTd' hQ hQd hφ
    (fun x => let ⟨a, ha⟩ := hf x; ⟨(f a).2, a, Prod.ext ha rfl⟩) hB hBd hd₀ hφ₀
    (fun D₁ _ hg _ _ _ _ hC _ hA _ hx _ hχ =>
      exists_eq_centreCharacter_zpow_of_not_isKilledAt hB hBd hd₀ D₁ hg hC hP₀
        (isCentralPoint_centreHom hB P₀) (hn₀ ▸ hM) h₀ hA hx hχ)
    (.of_isProduct hA hAd hd₁ hZ hZd hTd hQ hQd h₁
      (hasInvertibleUnits_of_simpleRoots_eq_empty hZ hZd hTd hT'))

end SatakeTheory.MainEquivalence
