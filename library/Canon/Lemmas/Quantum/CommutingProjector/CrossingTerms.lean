/-
The terms that cross a line and the neighbourhoods in which their responses live.
-/
import Canon.Lemmas.Quantum.CommutingProjector.Locality
import Canon.Lemmas.Quantum.CommutingProjector.SpectralCalculus

/-!
# Crossing terms

With commuting projections of range `r` the action of a function on an element of `Z` through
the commutator with the Hamiltonian only sees the terms meeting `Z`, and lives within `r` of it.
Elements that live there for two sets crossing perpendicular lines commute unless both sets are
near the origin.

* `CommutingProjector.adCalc_sum_eq_of_commute`: the action of a function sees the nearby terms.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_nearby`: the neighbourhood of a set.
* `CommutingProjector.commute_of_crossing`: only the origin.
-/

open Finset LatticeDynamics Polynomial

namespace CommutingProjector

variable {A : Type*} [CStarAlgebra A]

/-- Projections that commute with the others and with the element can be dropped from the sum
through whose commutator a function acts. -/
theorem adCalc_sum_eq_of_commute {B : Type*} [Ring B] [Algebra ℂ B] {κ : Type*} [DecidableEq κ]
    {p : κ → B} {s s' : Finset κ} (hp : ∀ i ∈ s, IsIdempotentElem (p i))
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (p i) (p j)) (hsub : s' ⊆ s) {a : B}
    (ha : ∀ i ∈ s, i ∉ s' → Commute (p i) a) (f : ℤ → ℂ) :
    adCalc s.card (∑ i ∈ s, p i) f a = adCalc s'.card (∑ i ∈ s', p i) f a := by
  have h := aeval_fallPoly_sum s p hp hc
  have h' := aeval_fallPoly_sum s' p (fun i hi => hp i (hsub hi))
    fun i hi j hj => hc i (hsub hi) j (hsub hj)
  rw [← sum_sdiff hsub, add_comm] at h ⊢
  exact adCalc_add_left h' h (Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj =>
      hc i (hsub hi) j (mem_sdiff.1 hj).1)
    (Commute.sum_right _ _ _ fun i hi => (ha i (mem_sdiff.1 hi).1 (mem_sdiff.1 hi).2).symm) f

/-- The action of a function through the commutator with an element of a star subalgebra keeps
the star subalgebra. -/
theorem adCalc_mem_starSubalgebra {T : StarSubalgebra ℂ A} {S a : A} (hS : S ∈ T) (ha : a ∈ T)
    (N : ℕ) (f : ℤ → ℂ) : adCalc N S f a ∈ T :=
  adCalc_mem (T := T.toSubalgebra) hS ha f

/-- **Only the origin.** Elements living within `r` of `Z` and of `W`, where `Z` crosses the
first line and `W` the second, both of diameter at most `r`, commute unless both sets lie in
the box of radius `4 r` about the origin. -/
theorem commute_of_crossing {V : Type*} [DecidableEq V] {P : Finset V → StarSubalgebra ℂ A}
    (hP : IsLocalNet P) (c₁ c₂ : V → ℤ) {r : ℤ} (hr : 0 ≤ r) {Z W N M : Finset V}
    (hZ₁ : ∀ x ∈ Z, ∀ y ∈ Z, |c₁ x - c₁ y| ≤ r) (hZ₂ : ∀ x ∈ Z, ∀ y ∈ Z, |c₂ x - c₂ y| ≤ r)
    (hW₁ : ∀ x ∈ W, ∀ y ∈ W, |c₁ x - c₁ y| ≤ r) (hW₂ : ∀ x ∈ W, ∀ y ∈ W, |c₂ x - c₂ y| ≤ r)
    (hZc : (∃ x ∈ Z, 0 ≤ c₁ x) ∧ ∃ x ∈ Z, c₁ x < 0) (hWc : (∃ x ∈ W, 0 ≤ c₂ x) ∧ ∃ x ∈ W, c₂ x < 0)
    (hN : ∀ u ∈ N, ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r)
    (hM : ∀ u ∈ M, ∃ w ∈ W, |c₁ u - c₁ w| ≤ r ∧ |c₂ u - c₂ w| ≤ r)
    (hfar : ¬ ((∀ x ∈ Z, |c₁ x| ≤ 4 * r ∧ |c₂ x| ≤ 4 * r) ∧
      ∀ x ∈ W, |c₁ x| ≤ 4 * r ∧ |c₂ x| ≤ 4 * r))
    {a b : A} (ha : a ∈ P N) (hb : b ∈ P M) : Commute a b := by
  refine hP.commute (disjoint_left.2 fun u hu hu' => hfar ?_) _ ha _ hb
  exact near_origin_of_overlap c₁ c₂ hr hZ₁ hZ₂ hW₁ hW₂ hZc.1 hZc.2 hWc.1 hWc.2 (hN u hu)
    (hM u hu')

end CommutingProjector

namespace Quantum.Lattice.IsQuasiLocalAlgebra

open CommutingProjector

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X}

omit ι hι in
/-- For terms of diameter at most `r` the finite set holding the terms that meet `Z` can be
taken within `r` of `Z`, and to contain `Z`. -/
theorem exists_nearby (hrange : ∀ X : Finset V, ∃ N, ∀ Y : Finset V,
      ¬ Disjoint Y X → ¬ Y ⊆ N → Φ Y = 0) (c₁ c₂ : V → ℤ) {r : ℤ} (hr : 0 ≤ r)
    (hdiam : ∀ Y, Φ Y ≠ 0 → ∀ x ∈ Y, ∀ y ∈ Y, |c₁ x - c₁ y| ≤ r ∧ |c₂ x - c₂ y| ≤ r)
    (Z : Finset V) :
    ∃ N, Z ⊆ N ∧ (∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) ∧
      ∀ u ∈ N, ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r := by
  classical
  obtain ⟨N₀, hN₀⟩ := hrange Z
  refine ⟨Z ∪ N₀.filter fun u => ∃ z ∈ Z, |c₁ u - c₁ z| ≤ r ∧ |c₂ u - c₂ z| ≤ r,
    subset_union_left, fun Y hY hYN => ?_, fun u hu => ?_⟩
  · by_contra hne
    refine hne (hN₀ Y hY fun hYN₀ => hYN fun u hu => mem_union_right _ (mem_filter.2 ⟨hYN₀ hu, ?_⟩))
    obtain ⟨z, hzY, hzZ⟩ := not_disjoint_iff.1 hY
    exact ⟨z, hzZ, hdiam Y hne u hu z hzY⟩
  · rcases mem_union.1 hu with h | h
    · exact ⟨u, h, by simpa using hr, by simpa using hr⟩
    · exact (mem_filter.1 h).2

include hι

/-- **The family does not matter.** For commuting projections a function acts on a local element
through the commutator with the sum of the terms of any finite family holding those that meet
it as it does through the terms inside one such volume `N`. -/
theorem adCalc_sum_eq (hproj : ∀ X, IsIdempotentElem (ι X (Φ X)))
    (hc : ∀ X Y, Commute (ι X (Φ X)) (ι Y (Φ Y))) {Z N : Finset V}
    (hN : ∀ Y : Finset V, ¬ Disjoint Y Z → ¬ Y ⊆ N → Φ Y = 0) {s : Finset (Finset V)}
    (hs : N.powerset ⊆ s) (a : VolumeOp d Z) (f : ℤ → ℂ) :
    adCalc s.card (∑ Y ∈ s, ι Y (Φ Y)) f (ι Z a) =
      adCalc N.powerset.card (∑ Y ∈ N.powerset, ι Y (Φ Y)) f (ι Z a) := by
  refine adCalc_sum_eq_of_commute (fun Y _ => hproj Y) (fun Y _ Y' _ => hc Y Y') hs
    (fun Y _ hY => ?_) f
  by_cases hd : Disjoint Y Z
  · exact hι.commute_apply hd _ _
  · rw [hN Y hd fun h => hY (mem_powerset.2 h), map_zero]
    exact Commute.zero_left _

/-- The action of a function through the commutator with the terms inside `N` keeps the elements
of `N`. -/
theorem adCalc_sum_mem {Z N : Finset V} (hZ : Z ⊆ N) (a : VolumeOp d Z) (M : ℕ) (f : ℤ → ℂ) :
    adCalc M (∑ Y ∈ N.powerset, ι Y (Φ Y)) f (ι Z a) ∈ localRange ι N :=
  adCalc_mem_starSubalgebra (sum_mem fun Y hY => hι.monotone_localRange (mem_powerset.1 hY)
    (apply_mem_localRange Y _)) (hι.monotone_localRange hZ (apply_mem_localRange Z a)) M f

end Quantum.Lattice.IsQuasiLocalAlgebra
