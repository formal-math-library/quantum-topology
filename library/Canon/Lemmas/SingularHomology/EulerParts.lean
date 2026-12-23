/-
The Euler characteristic of a space cut into finitely many open parts.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Euler characteristics of finitely many parts

The Euler characteristic of a space cut into finitely many disjoint open parts is the sum of
theirs.  In particular a compact locally connected space all whose components have Euler
characteristic at most zero has `χ₋ = -χ`.

## Main results

* `AlgebraicTopology.eulerCharacteristic_eq_sum_of_parts`.
* `AlgebraicTopology.eulerCharacteristic_nonpos_of_components`.
* `AlgebraicTopology.negEulerCharacteristic_eq_neg`.
-/

open Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- A space cut into finitely many disjoint open parts of finite type is of finite type, with
the sum of the Euler characteristics. -/
theorem exists_isHomologyFinite_of_parts {ι : Type*} (W : ι → Set X) (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (s : Finset ι) {N : ℕ}
    (hN : ∀ i ∈ s, IsHomologyFinite ↥(W i) N) :
    ∃ N', N ≤ N' ∧ IsHomologyFinite ↥(⋃ i ∈ s, W i) N' ∧
      eulerCharacteristic ↥(⋃ i ∈ s, W i) = ∑ i ∈ s, eulerCharacteristic ↥(W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), W i) := ⟨fun x => by simpa using x.2⟩
    exact ⟨N, le_rfl, isHomologyFinite_of_isEmpty.mono (Nat.zero_le N), by
      simp [eulerCharacteristic_of_isEmpty]⟩
  | insert a s ha ih =>
    obtain ⟨N', hNN, hf, hχ⟩ := ih fun i hi => hN i (Finset.mem_insert_of_mem hi)
    have hempty : IsEmpty ↥(W a ∩ ⋃ i ∈ s, W i) := ⟨fun x => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 x.2.2
      exact disjoint_left.1 (hd (i := a) (j := i) fun h => ha (h ▸ hi)) x.2.1 hx⟩
    obtain ⟨h1, h2⟩ := ((hN a (Finset.mem_insert_self a s)).mono hNN).union_of_isOpen (hW a)
      (isOpen_biUnion fun i _ => hW i) hf
      (isHomologyFinite_of_isEmpty.mono (Nat.zero_le N'))
    refine ⟨N' + 1, by omega, ?_, ?_⟩
    · rw [Finset.set_biUnion_insert]
      exact h1
    · rw [Finset.set_biUnion_insert]
      rw [Finset.sum_insert ha, ← hχ]
      refine h2.trans ?_
      have h0 := @eulerCharacteristic_of_isEmpty _ _ hempty
      erw [h0]
      exact sub_zero _

/-- The parts of a space cut into finitely many disjoint open parts carry its Euler
characteristic. -/
theorem eulerCharacteristic_eq_sum_of_parts {ι : Type*} [Fintype ι] (W : ι → Set X)
    (hW : ∀ i, IsOpen (W i)) (hd : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = univ) {N : ℕ} (hN : ∀ i, IsHomologyFinite ↥(W i) N) :
    eulerCharacteristic X = ∑ i, eulerCharacteristic ↥(W i) := by
  obtain ⟨-, -, -, h⟩ := exists_isHomologyFinite_of_parts W hW hd Finset.univ fun i _ => hN i
  rw [show (⋃ i ∈ (Finset.univ : Finset ι), W i) = ⋃ i, W i from by simp] at h
  rw [hcov, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at h
  exact h

/-- A compact locally connected space carries the sum of the Euler characteristics of its
components. -/
theorem eulerCharacteristic_eq_sum_components [LocallyConnectedSpace X] {N : ℕ}
    [Fintype (ConnectedComponents X)]
    (hN : ∀ c : ConnectedComponents X, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N) :
    eulerCharacteristic X =
      ∑ c : ConnectedComponents X, eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) :=
  eulerCharacteristic_eq_sum_of_parts
    (fun c : ConnectedComponents X => ConnectedComponents.mk ⁻¹' {c})
    (fun c => (isOpen_discrete _).preimage ConnectedComponents.continuous_coe)
    (fun a b hab => disjoint_left.2 fun x hx hx' => hab (hx.symm.trans hx'))
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩) hN

/-- A compact locally connected space none of whose components has positive Euler characteristic
has none itself. -/
theorem eulerCharacteristic_nonpos_of_components [LocallyConnectedSpace X] [CompactSpace X]
    {N : ℕ} (hN : ∀ c : ConnectedComponents X,
      IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 0) :
    eulerCharacteristic X ≤ 0 := by
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents X)
  rw [eulerCharacteristic_eq_sum_components fun c => (hN c).1]
  exact Finset.sum_nonpos fun c _ => (hN c).2

/-- A space with finitely many open components, none of positive Euler characteristic, has
`χ₋ = -χ`. -/
theorem negEulerCharacteristic_eq_neg [LocallyConnectedSpace X] [CompactSpace X] {N : ℕ}
    (hN : ∀ c : ConnectedComponents X,
      IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 0) :
    (negEulerCharacteristic X : ℤ) = -eulerCharacteristic X := by
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents X)
  rw [negEulerCharacteristic, finsum_eq_sum_of_fintype,
    eulerCharacteristic_eq_sum_components fun c => (hN c).1]
  push_cast
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => Int.toNat_of_nonneg (neg_nonneg.2 (hN c).2)

end AlgebraicTopology
