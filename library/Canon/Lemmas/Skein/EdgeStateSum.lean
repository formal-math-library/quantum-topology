/-
The state sum over a boundary component as a count of ends, and the grading of the stated skein
module by the state sums over one union of boundary components.
-/
import Canon.Lemmas.Skein.StateGrading
import Canon.Lemmas.Topology.FinitePieces

/-!
# State sums over a boundary component

The statements are written with the sets spelled out, so that they can be read against
definitions of the degree of a stated tangle along a boundary edge without importing them.

## Main definitions and statements

* `Skein.image_val_preimage_mk`, `Skein.connectedComponentIn_subset_image_val`: the set of the
  points of a connected component of a set, given as an element of the type of its connected
  components.
* `Skein.StatedTangle.card_connectedComponents_ends`: the number of the ends with a given state
  of a stated tangle over a set is the number of connected components of the set of their
  points.
* `Skein.StatedTangle.card_sub_card_eq_stateSum`: the state sum over a set is the number of the
  ends with the state `+` over it minus the number of those with the state `-`.
* `Skein.StatedSkein.stateSumPiece o R r C m`: the submodule of the stated skein module spanned
  by the classes of the stated tangles with state sum `m` over `C`.
* `Skein.StatedSkein.stateSumProj o R r C hC k`: the projection to it, for a union `C` of
  boundary components; `stateSumProj_of_mem`, `stateSumProj_of_mem_of_ne`,
  `mem_iSup_stateSumPiece`, `mul_mem_stateSumPiece`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Components

variable {S : Type*} [TopologicalSpace S] {X : Set S}

/-- The points of the connected component of a point `p` of `X`, as an element of the type of
the connected components of `X`, form the connected component of `p` in `X`. -/
theorem image_val_preimage_mk (p : X) :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) =
      connectedComponentIn X p.1 := by
  rw [connectedComponentIn_eq_image p.2]
  congr 1
  ext y
  rw [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe']

/-- The set of the points of a connected component `b` of `X` contains, with every point of
`X`, the connected component of this point in `X`. -/
theorem connectedComponentIn_subset_image_val (b : ConnectedComponents X) :
    ∀ x ∈ X, x ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) →
      connectedComponentIn X x ⊆ Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) := by
  rintro x hx ⟨p, hp, rfl⟩
  rw [mem_preimage, mem_singleton_iff] at hp
  rw [← hp, image_val_preimage_mk]

/-- A point of `X` lies on the connected component of the point `p` exactly when the two points
have the same connected component in `X`. -/
theorem mem_image_val_preimage_mk_iff (p : X) {x : S} (hx : x ∈ X) :
    x ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) ↔
      connectedComponentIn X x = connectedComponentIn X p.1 := by
  rw [image_val_preimage_mk]
  constructor
  · intro h
    exact (connectedComponentIn_eq h).symm
  · intro h
    rw [← h]
    exact mem_connectedComponentIn hx

end Components

section Count

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [T2Space S] in
/-- The points over a set `C` of the ends with the label `l` of a parametrised boundary tangle
form the union of the ends with this label whose middle point lies over `C`. -/
theorem IsTangleParam.bandEnds_inter_preimage {L : Type*} (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) (l : L) (C : Set S) :
    bandEnds a σ l ∩ Prod.fst ⁻¹' C =
      ⋃ e : {e : Fin m × Bool // σ e.1 e.2 = l ∧ (a e.1 (endParam e.2, 0)).1 ∈ C},
        endSegment a e.1 := by
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨hp, hC⟩
    obtain ⟨e, he, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    have hmem : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
    exact ⟨⟨e, he, by rw [← h.fst_eq_of_mem_endSegment hmem]; exact hC⟩, hmem⟩
  · rintro ⟨⟨e, he, hC⟩, hp⟩
    refine ⟨?_, by rw [h.fst_eq_of_mem_endSegment hp]; exact hC⟩
    obtain ⟨s, hs, rfl⟩ := hp
    exact mem_bandEnds_iff.2 ⟨e, he, s, hs, rfl⟩

/-- **The number of the ends with a given label over a set.**  The set of the points over `C`
of the ends with the label `l` of a parametrised boundary tangle has as many connected
components as there are ends with this label whose middle point lies over `C`. -/
theorem IsTangleParam.card_connectedComponents_bandEnds {L : Type*} (h : IsTangleParam I X c a)
    (σ : Fin m → Bool → L) (l : L) (C : Set S) :
    Nat.card (ConnectedComponents ↥(bandEnds a σ l ∩ Prod.fst ⁻¹' C)) =
      Nat.card {e : Fin m × Bool // σ e.1 e.2 = l ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} := by
  rw [h.bandEnds_inter_preimage σ l C]
  refine FinitePieces.card_connectedComponents
    (fun e => ⟨⟨_, endMid_mem a e.1⟩, h.isPreconnected_endSegment e.1⟩)
    (fun e => (h.isCompact_endSegment e.1).isClosed) fun e e' hne => ?_
  rw [Function.onFun, Set.disjoint_left]
  intro p hp hp'
  exact hne (Subtype.ext (h.eq_of_mem_endSegment hp hp'))

open Classical in
/-- The sum of the labels `±1` of the ends over a set is the number of the ends over it with the
label `1` minus the number of those with the label `-1`. -/
theorem paramStateSum_eq_card_sub_card {M : Type*} (a : Fin m → ℝ × ℝ → M × ℝ)
    (σ : Fin m → Bool → ℤˣ) (C : Set M) :
    paramStateSum a σ C =
      (Nat.card {e : Fin m × Bool // σ e.1 e.2 = 1 ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} : ℤ) -
        Nat.card {e : Fin m × Bool // σ e.1 e.2 = -1 ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  unfold paramStateSum
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hC : (a e.1 (endParam e.2, 0)).1 ∈ C
  · rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1
    · simp [hC, h1]
    · simp [hC, h1]
  · simp [hC]

/-- **The state sum as a count of ends.**  The state sum of a stated tangle over a set `C` is
the number of connected components of the set of the points over `C` of its ends with the state
`+`, minus the number of connected components of the set of the points over `C` of its ends
with the state `-`: the number of the ends over `C` with the state `+` minus the number of
those with the state `-`. -/
theorem StatedTangle.card_sub_card_eq_stateSum (T : StatedTangle I X ℤˣ) (C : Set S) :
    (Nat.card (ConnectedComponents ↥(T.1.2 1 ∩ Prod.fst ⁻¹' C)) : ℤ) -
        Nat.card (ConnectedComponents ↥(T.1.2 (-1) ∩ Prod.fst ⁻¹' C)) = T.stateSum C := by
  obtain ⟨n, m, c, a, σ, hpar, -, he⟩ := T.2
  rw [T.stateSum_eq hpar he, he, hpar.card_connectedComponents_bandEnds σ 1 C,
    hpar.card_connectedComponents_bandEnds σ (-1) C, paramStateSum_eq_card_sub_card]

/-- The number of connected components of the set of the points over `C` of the ends with the
state `l` of a stated tangle, for a parametrisation of the tangle: the number of the ends of
the parametrisation with this state whose middle point lies over `C`. -/
theorem StatedTangle.card_connectedComponents_ends (T : StatedTangle I X ℤˣ)
    (h : IsTangleParam I X c a) {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ) (l : ℤˣ)
    (C : Set S) :
    Nat.card (ConnectedComponents ↥(T.1.2 l ∩ Prod.fst ⁻¹' C)) =
      Nat.card {e : Fin m × Bool // σ e.1 e.2 = l ∧ (a e.1 (endParam e.2, 0)).1 ∈ C} := by
  rw [he, h.card_connectedComponents_bandEnds σ l C]

end Count

namespace StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (C : Set S)

omit [T2Space S] in
/-- The submodule of the stated skein module spanned by the classes of the stated tangles whose
state sum over the set `C` is `m`. -/
def stateSumPiece (m : ℤ) : Submodule R (StatedSkein o R r) :=
  Submodule.span R {x | ∃ T : StatedTangle I (I.boundary S) ℤˣ, T.stateSum C = m ∧
    x = mk o R r T}

variable (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C)

/-- The projection of the stated skein module to its part of degree `k`, for the grading by the
state sum over one union `C` of boundary components. -/
def stateSumProj (k : ℤ) : StatedSkein o R r →ₗ[R] StatedSkein o R r :=
  stateSumPart o R r (fun _ : Unit => C) (fun _ => hC) (fun _ => k)

open Classical in
/-- The projection to the part of degree `k` on the class of a stated tangle. -/
theorem stateSumProj_mk (k : ℤ) (T : StatedTangle I (I.boundary S) ℤˣ) :
    stateSumProj o R r C hC k (mk o R r T) = if T.stateSum C = k then mk o R r T else 0 := by
  rw [stateSumProj, stateSumPart_mk]
  by_cases h : T.stateSum C = k
  · rw [if_pos h, if_pos (show StatedTangle.stateDegree (fun _ : Unit => C) T = fun _ => k from
      funext fun _ => h)]
  · rw [if_neg h, if_neg fun h' : StatedTangle.stateDegree (fun _ : Unit => C) T = fun _ => k =>
      h (congrFun h' ())]

/-- The projection to the part of degree `k` fixes the submodule spanned by the classes of the
stated tangles with state sum `k`. -/
theorem stateSumProj_of_mem (k : ℤ) :
    ∀ y ∈ stateSumPiece o R r C k, stateSumProj o R r C hC k y = y := by
  classical
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    rw [stateSumProj_mk, if_pos hT]
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv]
  | smul c u _ hu => rw [map_smul, hu]

/-- The projection to the part of degree `k` kills the submodule spanned by the classes of the
stated tangles with another state sum. -/
theorem stateSumProj_of_mem_of_ne (k m : ℤ) (hmk : m ≠ k) :
    ∀ y ∈ stateSumPiece o R r C m, stateSumProj o R r C hC k y = 0 := by
  classical
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    rw [stateSumProj_mk, if_neg (hT ▸ hmk)]
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]

omit [T2Space S] in
/-- The class of a stated tangle lies in the submodule of its state sum. -/
theorem mk_mem_stateSumPiece (T : StatedTangle I (I.boundary S) ℤˣ) :
    mk o R r T ∈ stateSumPiece o R r C (T.stateSum C) :=
  Submodule.subset_span ⟨T, rfl, rfl⟩

omit [T2Space S] in
/-- The submodules spanned by the classes of the stated tangles with a given state sum span the
stated skein module. -/
theorem mem_iSup_stateSumPiece (x : StatedSkein o R r) : x ∈ ⨆ m, stateSumPiece o R r C m := by
  refine induction_on o R r x (fun T => ?_) (zero_mem _) (fun _ _ hx hy => add_mem hx hy)
    fun c _ hx => Submodule.smul_mem _ c hx
  exact Submodule.mem_iSup_of_mem (T.stateSum C) (mk_mem_stateSumPiece o R r C T)

/-- **The grading is multiplicative.**  The product of an element spanned by classes of stated
tangles with state sum `k` and an element spanned by classes of stated tangles with state sum
`k'` is spanned by classes of stated tangles with state sum `k + k'`. -/
theorem mul_mem_stateSumPiece (k k' : ℤ) :
    ∀ u ∈ stateSumPiece o R r C k, ∀ v ∈ stateSumPiece o R r C k',
      u * v ∈ stateSumPiece o R r C (k + k') := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T', hT', rfl⟩ := hy
      rw [mk_mul_mk]
      exact Submodule.subset_span ⟨T.stack T', by rw [StatedTangle.stateSum_stack, hT, hT'], rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

end StatedSkein

end Skein
