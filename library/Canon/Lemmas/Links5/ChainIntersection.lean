/-
The intersection number of the proofs is the intersection number of a 1-chain and a 2-chain.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingCount
import Canon.Lemmas.Links5.ChainIntersection.EdgeTetrahedron
import Canon.Lemmas.Links5.ChainIntersection.GeneralPosition
import Canon.Lemmas.Published5.ChainIntersection.InteriorMeeting

/-!
# The intersection number of a 1-chain and a 2-chain

The proofs use `Knot.crossingIndex`, the index at the diagonal of the product of the two chains.
Over a local homeomorphism to the 3-sphere it is the intersection number of the two chains, which
exists exactly if each of them misses the boundary of the other.  The proof side also allows maps
that are only locally injective; there the index still counts the common points of chains that moves
have brought into general position, but such moves need not exist.

## Main results

* `Links5.ChainIntersection.crossingIndex_of_isMove_left`,
  `Links5.ChainIntersection.crossingIndex_of_isMove_right`: moves keep the index.
* `Links5.ChainIntersection.signedCount_eq_crossingIndex`: in general position it counts the common
  points.
* `Links5.isChainIntersection_iff`: over a local homeomorphism the two notions agree.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology
open Published5 Published5.ChainIntersection

noncomputable section

namespace Links5

variable {E : Type} [TopologicalSpace E] [T2Space E]
  (p : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hp : IsLocallyInjective p)

namespace ChainIntersection

omit [T2Space E] in
/-- A move can be undone. -/
theorem IsMove.symm {i j : ℕ} {b : singularChain E j} {a a' : singularChain E i}
    (h : IsMove b a a') : IsMove b a' a := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  refine ⟨-u, -v, by rw [map_neg, huv]; abel, ?_, ?_⟩
  · intro σ hσ
    exact hu σ (by simpa using hσ)
  · intro σ hσ
    exact hv σ (by simpa using hσ)

/-- A move of the 1-chain keeps the index. -/
theorem crossingIndex_of_isMove_left {c c' : singularChain E 1} {d : singularChain E 2}
    (h₁ : ChainsDisjoint (singularChainBoundary E 1 c) d)
    (h₂ : ChainsDisjoint c (singularChainBoundary E 2 d)) (h : IsMove d c c') :
    ChainsDisjoint (singularChainBoundary E 1 c') d ∧
      ChainsDisjoint c' (singularChainBoundary E 2 d) ∧
        Knot.crossingIndex p hp c' d = Knot.crossingIndex p hp c d := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  have hu' : ChainsDisjoint u (singularChainBoundary E 2 d) := hu
  have hv' : ChainsDisjoint v d := hv
  obtain rfl : c' = c + v + singularChainBoundary E 2 u := by rw [huv]; abel
  have h0 : singularChainBoundary E 1 (singularChainBoundary E 2 u) = 0 :=
    Manifold.singularChainBoundary_boundary_eq_zero u
  have h₁v : ChainsDisjoint (singularChainBoundary E 1 (c + v)) d := by
    rw [map_add]
    exact h₁.add_left hv'.boundary_left
  have h₁u : ChainsDisjoint (singularChainBoundary E 1 (singularChainBoundary E 2 u)) d := by
    rw [h0]
    exact ChainsDisjoint.zero_left
  have h₂v := h₂.add_left hv'.boundary_right
  refine ⟨?_, h₂v.add_left hu'.boundary_left, ?_⟩
  · rw [map_add]
    exact h₁v.add_left h₁u
  · rw [Knot.crossingIndex_add_left p hp h₁v h₂v h₁u hu'.boundary_left,
      Knot.crossingIndex_add_left p hp h₁ h₂ hv'.boundary_left hv'.boundary_right,
      Knot.crossingIndex_eq_zero_of_disjoint p hp hv', Knot.crossingIndex_boundary_left p hp hu',
      add_zero, add_zero]

/-- A move of the 2-chain keeps the index. -/
theorem crossingIndex_of_isMove_right {c : singularChain E 1} {d d' : singularChain E 2}
    (h₁ : ChainsDisjoint (singularChainBoundary E 1 c) d)
    (h₂ : ChainsDisjoint c (singularChainBoundary E 2 d)) (h : IsMove c d d') :
    ChainsDisjoint (singularChainBoundary E 1 c) d' ∧
      ChainsDisjoint c (singularChainBoundary E 2 d') ∧
        Knot.crossingIndex p hp c d' = Knot.crossingIndex p hp c d := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  have hu' : ChainsDisjoint (singularChainBoundary E 1 c) u := ChainsDisjoint.symm hu
  have hv' : ChainsDisjoint c v := ChainsDisjoint.symm hv
  obtain rfl : d' = d + v + singularChainBoundary E 3 u := by rw [huv]; abel
  have h0 : singularChainBoundary E 2 (singularChainBoundary E 3 u) = 0 :=
    Manifold.singularChainBoundary_boundary_eq_zero u
  have h₂v : ChainsDisjoint c (singularChainBoundary E 2 (d + v)) := by
    rw [map_add]
    exact h₂.add_right hv'.boundary_right
  have h₂u : ChainsDisjoint c (singularChainBoundary E 2 (singularChainBoundary E 3 u)) := by
    rw [h0]
    exact ChainsDisjoint.zero_left.symm
  have h₁v := h₁.add_right hv'.boundary_left
  refine ⟨h₁v.add_right hu'.boundary_right, ?_, ?_⟩
  · rw [map_add]
    exact h₂v.add_right h₂u
  · rw [Knot.crossingIndex_add_right p hp h₁v h₂v hu'.boundary_right h₂u,
      Knot.crossingIndex_add_right p hp h₁ h₂ hv'.boundary_left hv'.boundary_right,
      Knot.crossingIndex_eq_zero_of_disjoint p hp hv', Knot.crossingIndex_boundary_right p hp hu',
      add_zero, add_zero]

/-- The index of a sum of 1-chains. -/
theorem crossingIndex_sum_left {ι : Type*} (s : Finset ι) (f : ι → singularChain E 1)
    {d : singularChain E 2} (h₁ : ∀ i ∈ s, ChainsDisjoint (singularChainBoundary E 1 (f i)) d)
    (h₂ : ∀ i ∈ s, ChainsDisjoint (f i) (singularChainBoundary E 2 d)) :
    ChainsDisjoint (singularChainBoundary E 1 (∑ i ∈ s, f i)) d ∧
      ChainsDisjoint (∑ i ∈ s, f i) (singularChainBoundary E 2 d) ∧
        Knot.crossingIndex p hp (∑ i ∈ s, f i) d = ∑ i ∈ s, Knot.crossingIndex p hp (f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact ⟨ChainsDisjoint.zero_left, ChainsDisjoint.zero_left,
      Knot.crossingIndex_eq_zero_of_disjoint p hp ChainsDisjoint.zero_left⟩
  | insert i s hi ih =>
    obtain ⟨k₁, k₂, k₃⟩ := ih (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
      fun j hj => h₂ j (Finset.mem_insert_of_mem hj)
    have i₁ := h₁ i (Finset.mem_insert_self i s)
    have i₂ := h₂ i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi, map_add]
    exact ⟨i₁.add_left k₁, i₂.add_left k₂, by
      rw [Knot.crossingIndex_add_left p hp i₁ i₂ k₁ k₂, k₃]⟩

/-- The index of a sum of 2-chains. -/
theorem crossingIndex_sum_right {ι : Type*} (s : Finset ι) {c : singularChain E 1}
    (f : ι → singularChain E 2) (h₁ : ∀ i ∈ s, ChainsDisjoint (singularChainBoundary E 1 c) (f i))
    (h₂ : ∀ i ∈ s, ChainsDisjoint c (singularChainBoundary E 2 (f i))) :
    ChainsDisjoint (singularChainBoundary E 1 c) (∑ i ∈ s, f i) ∧
      ChainsDisjoint c (singularChainBoundary E 2 (∑ i ∈ s, f i)) ∧
        Knot.crossingIndex p hp c (∑ i ∈ s, f i) = ∑ i ∈ s, Knot.crossingIndex p hp c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact ⟨ChainsDisjoint.zero_left.symm, ChainsDisjoint.zero_left.symm,
      Knot.crossingIndex_eq_zero_of_disjoint p hp ChainsDisjoint.zero_left.symm⟩
  | insert i s hi ih =>
    obtain ⟨k₁, k₂, k₃⟩ := ih (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
      fun j hj => h₂ j (Finset.mem_insert_of_mem hj)
    have i₁ := h₁ i (Finset.mem_insert_self i s)
    have i₂ := h₂ i (Finset.mem_insert_self i s)
    simp only [Finset.sum_insert hi, map_add]
    exact ⟨i₁.add_right k₁, i₂.add_right k₂, by
      rw [Knot.crossingIndex_add_right p hp i₁ i₂ k₁ k₂, k₃]⟩

/-- **Counting.**  The index of chains in general position is the signed number of their common
points. -/
theorem signedCount_eq_crossingIndex {c : singularChain E 1} {d : singularChain E 2}
    (h : InGeneralPosition (fun x => p x) c d) :
    signedCount (fun x => p x) c d = Knot.crossingIndex p hp c d ∧
      ChainsDisjoint (singularChainBoundary E 1 c) d ∧
        ChainsDisjoint c (singularChainBoundary E 2 d) := by
  have hpair := fun σ (hσ : σ ∈ c.support) τ (hτ : τ ∈ d.support) =>
    chainsDisjoint_single (σ := σ) (τ := τ) (fun x y hxy =>
      ⟨((h.2.2 σ hσ τ hτ).2 (x, y) hxy).1, ((h.2.2 σ hσ τ hτ).2 (x, y) hxy).2.1⟩) 1 1
  have hcount : ∀ σ ∈ c.support, ∀ τ ∈ d.support,
      ∑ᶠ z ∈ meetings σ τ, (SignType.sign (Knot.crossingDet (fun x => p x) σ τ z.1 z.2) : ℤ) =
        Knot.crossingIndex p hp (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    intro σ hσ τ hτ
    have hfin := (h.2.2 σ hσ τ hτ).1
    have ht := fun z hz => (h.2.2 σ hσ τ hτ).2 z (hfin.mem_toFinset.1 hz)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Knot.crossingIndex_single_eq_sum_sign p hp σ τ
      hfin.toFinset (fun z => hfin.mem_toFinset.symm) (fun z hz => ⟨(ht z hz).1, (ht z hz).2.1⟩)
      (fun z hz => Knot.differentiableAt_simplexInCoordinates _ σ (h.1 σ hσ) (ht z hz).1)
      (fun z hz => Knot.differentiableAt_simplexInCoordinates _ τ (h.2.1 τ hτ)
        (ht z hz).2.1) fun z hz => (ht z hz).2.2]
  have hinner : ∀ σ ∈ c.support, ChainsDisjoint (singularChainBoundary E 1 (Finsupp.single σ 1)) d ∧
      ChainsDisjoint (Finsupp.single σ (1 : ℤ)) (singularChainBoundary E 2 d) ∧
        Knot.crossingIndex p hp (Finsupp.single σ 1) d = ∑ τ ∈ d.support,
          d τ * Knot.crossingIndex p hp (Finsupp.single σ 1) (Finsupp.single τ 1) := by
    intro σ hσ
    obtain ⟨k₁, k₂, k₃⟩ := crossingIndex_sum_right p hp d.support (c := Finsupp.single σ 1)
      (fun τ => d τ • Finsupp.single τ (1 : ℤ)) (fun τ hτ => (hpair σ hσ τ hτ).1.zsmul_right _)
      fun τ hτ => by
        rw [map_zsmul]
        exact (hpair σ hσ τ hτ).2.zsmul_right _
    rw [show (∑ τ ∈ d.support, d τ • Finsupp.single τ (1 : ℤ)) = d by
      simpa [Finsupp.sum] using d.sum_single] at k₁ k₂ k₃
    exact ⟨k₁, k₂, k₃.trans (Finset.sum_congr rfl fun τ hτ =>
      Knot.crossingIndex_zsmul_right p hp (hpair σ hσ τ hτ).1 (hpair σ hσ τ hτ).2 _)⟩
  obtain ⟨k₁, k₂, k⟩ := crossingIndex_sum_left p hp c.support (d := d)
    (fun σ => c σ • Finsupp.single σ (1 : ℤ))
    (fun σ hσ => by
      rw [map_zsmul]
      exact (hinner σ hσ).1.zsmul_left _)
    fun σ hσ => (hinner σ hσ).2.1.zsmul_left _
  rw [show (∑ σ ∈ c.support, c σ • Finsupp.single σ (1 : ℤ)) = c by
    simpa [Finsupp.sum] using c.sum_single] at k₁ k₂ k
  refine ⟨?_, k₁, k₂⟩
  rw [k]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Knot.crossingIndex_zsmul_left p hp (hinner σ hσ).1 (hinner σ hσ).2.1, (hinner σ hσ).2.2,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ hτ => by rw [← hcount σ hσ τ hτ]; exact mul_assoc _ _ _

/-- If moves bring the two chains into general position, then each of them misses the boundary of
the other, and the number of common points is the index. -/
theorem signedCount_eq_crossingIndex_of_isMove {c c' : singularChain E 1} {d d' : singularChain E 2}
    (hc : IsMove d c c') (hd : IsMove c' d d') (h : InGeneralPosition (fun x => p x) c' d') :
    ChainsDisjoint (singularChainBoundary E 1 c) d ∧
      ChainsDisjoint c (singularChainBoundary E 2 d) ∧
        signedCount (fun x => p x) c' d' = Knot.crossingIndex p hp c d := by
  obtain ⟨k, k₁, k₂⟩ := signedCount_eq_crossingIndex p hp h
  obtain ⟨l₁, l₂, l⟩ := crossingIndex_of_isMove_right p hp k₁ k₂ (IsMove.symm hd)
  obtain ⟨n₁, n₂, n⟩ := crossingIndex_of_isMove_left p hp l₁ l₂ (IsMove.symm hc)
  exact ⟨n₁, n₂, by rw [k, ← l, ← n]⟩

end ChainIntersection

omit hp in
/-- **The two notions agree.**  Over a local homeomorphism to the 3-sphere the intersection number
exists exactly if each chain misses the boundary of the other, and it is the index. -/
theorem isChainIntersection_iff (hp : IsLocalHomeomorph p) {c : singularChain E 1}
    {d : singularChain E 2} {m : ℤ} :
    IsChainIntersection p c d m ↔ ChainsDisjoint (singularChainBoundary E 1 c) d ∧
      ChainsDisjoint c (singularChainBoundary E 2 d) ∧
        m = Knot.crossingIndex p hp.isLocallyInjective c d := by
  have key : ∀ {m}, IsChainIntersection p c d m → m = Knot.crossingIndex p hp.isLocallyInjective c d
    := fun ⟨_, _, _, _, hc, hd, hgp, hm⟩ => hm.trans
      (ChainIntersection.signedCount_eq_crossingIndex_of_isMove p _ hc hd hgp).2.2
  refine ⟨fun h => ⟨h.2.1.1, h.2.1.2, key h⟩, fun ⟨h₁, h₂, h⟩ => ?_⟩
  obtain ⟨m', hm'⟩ := exists_isChainIntersection hp h₁ h₂
  rwa [h, ← key hm']

end Links5
