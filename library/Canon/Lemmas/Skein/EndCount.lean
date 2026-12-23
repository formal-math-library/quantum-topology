/-
The number of ends of a stated tangle over parts of the end locus.
-/
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.StatedSummand
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The number of ends of a stated tangle

For a stated boundary tangle and a set `C` of points of the surface, the *end count* over `C` is
the number of ends of the tangle that lie over `C`.  It depends on the bands of the tangle
alone, not on the states.  When `C` is a union of connected components of the end locus, it is
invariant under isotopy.  It is additive over pairwise disjoint sets, the part of a tangle over a
summand of the surface has the ends of the tangle that lie over the summand, and for a tangle all
of whose states are `+` the state sum over a set is the end count over it.

## Main definitions and statements

* `Skein.paramEndCount a C`: the number of ends over `C` of a system of rectangles.
* `Skein.StatedTangle.endCount T C`, `Skein.StatedTangle.endCount_eq`: the end count of a stated
  tangle, and its value for any parametrisation of its bands.
* `Skein.StatedTangle.endCount_congr`: the end count depends on the bands alone.
* `Skein.StatedTangle.endCount_ofParam_univ`: a tangle with `m` arcs has `2 * m` ends.
* `Skein.StatedTangle.IsotopicB.endCount_eq`: invariance under isotopy.
* `Skein.StatedTangle.endCount_iUnion`, `Skein.StatedTangle.endCount_univ_eq_sum`: additivity.
* `Skein.StatedTangle.endCount_part`, `Skein.StatedTangle.endCount_boundaryPart`: the ends of
  the part over a summand.
* `Skein.StatedTangle.stateSum_eq_endCount`: the state sums of a tangle with all states `+`.
* `Skein.StatedTangle.exists_eq_fst_and_snd_eq_empty`: the tangle with the same bands and all
  states `+`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-! ### The number of ends of a system of rectangles -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

open Classical in
/-- The number of ends of a system of rectangles that lie over the set `C`: each rectangle has
the two ends `t = 0` and `t = 1`, and an end lies over `C` when its middle point does. -/
def paramEndCount {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) (C : Set M) : ℕ :=
  ∑ e : Fin m × Bool, if (a e.1 (endParam e.2, 0)).1 ∈ C then 1 else 0

/-- A system of `m` rectangles has `2 * m` ends. -/
theorem paramEndCount_univ {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) :
    paramEndCount a univ = 2 * m := by
  simp [paramEndCount, mul_comm]

/-- A larger set has more ends over it. -/
theorem paramEndCount_mono {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) {C C' : Set M}
    (h : C ⊆ C') : paramEndCount a C ≤ paramEndCount a C' := by
  classical
  unfold paramEndCount
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : (a e.1 (endParam e.2, 0)).1 ∈ C
  · rw [if_pos he, if_pos (h he)]
  · rw [if_neg he]
    exact Nat.zero_le _

/-- Two sets with the same points under the ends have the same number of ends over them. -/
theorem paramEndCount_congr {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ) {C C' : Set M}
    (h : ∀ e : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ C ↔ (a e.1 (endParam e.2, 0)).1 ∈ C') :
    paramEndCount a C = paramEndCount a C' := by
  classical
  unfold paramEndCount
  exact Finset.sum_congr rfl fun e _ => by simp only [h e]

/-- The number of ends over a union of finitely many pairwise disjoint sets is the sum of the
numbers of ends over these sets. -/
theorem paramEndCount_iUnion {M ι : Type*} [Fintype ι] {m : ℕ} (a : Fin m → ℝ × ℝ → M × ℝ)
    {C : ι → Set M} (hC : Pairwise (Disjoint on C)) :
    paramEndCount a (⋃ i, C i) = ∑ i, paramEndCount a (C i) := by
  classical
  unfold paramEndCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (a e.1 (endParam e.2, 0)).1 ∈ ⋃ i, C i
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 he
    rw [if_pos he, Finset.sum_eq_single i₀ (fun i _ hi => if_neg fun hi' =>
      disjoint_left.1 (hC hi) hi' hi₀) fun h => absurd (Finset.mem_univ _) h, if_pos hi₀]
  · rw [if_neg he]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun hi => he (mem_iUnion.2 ⟨i, hi⟩)).symm

/-- Two parametrised boundary tangles with the same bands have the same number of ends over
every set. -/
theorem IsTangleParam.paramEndCount_eq [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hB : bandSystemSet c a = bandSystemSet c' a') (C : Set S) :
    paramEndCount a C = paramEndCount a' C := by
  obtain ⟨g, hg⟩ := h.exists_endEquiv h' (by rw [hB])
  unfold paramEndCount
  refine Fintype.sum_equiv g _ _ fun e => ?_
  have h1 : (a e.1 (endParam e.2, 0)).1 = (a' (g e).1 (endParam (g e).2, 0)).1 :=
    h'.fst_eq_of_mem_endSegment (hg e ▸ endMid_mem a e)
  rw [h1]

end Param

/-! ### The end count of a stated tangle -/

section Tangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L L' : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The *end count* of a stated tangle over a set `C` of points of the surface: the number of
ends of the tangle that lie over `C`.  It does not depend on the parametrisation chosen here
(`Skein.StatedTangle.endCount_eq`), nor on the states. -/
def StatedTangle.endCount (T : StatedTangle I X L) (C : Set S) : ℕ :=
  paramEndCount T.2.choose_spec.choose_spec.choose_spec.choose C

/-- A larger set has more ends of a stated tangle over it. -/
theorem StatedTangle.endCount_mono (T : StatedTangle I X L) {C C' : Set S} (h : C ⊆ C') :
    T.endCount C ≤ T.endCount C' :=
  paramEndCount_mono _ h

/-- The ends of a stated tangle lie over the end locus: the end count over a set is the end
count over its part in the end locus. -/
theorem StatedTangle.endCount_inter (T : StatedTangle I X L) (C : Set S) :
    T.endCount (C ∩ X) = T.endCount C := by
  obtain ⟨h₀, -, -⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact paramEndCount_congr _ fun e => ⟨fun h => h.1, fun h => ⟨h, h₀.end_mem e⟩⟩

/-- The end count over a union of finitely many pairwise disjoint sets is the sum of the end
counts over these sets. -/
theorem StatedTangle.endCount_iUnion {ι : Type*} [Fintype ι] (T : StatedTangle I X L)
    {C : ι → Set S} (hC : Pairwise (Disjoint on C)) :
    T.endCount (⋃ i, C i) = ∑ i, T.endCount (C i) :=
  paramEndCount_iUnion _ hC

/-- **Additivity of the end count**: for finitely many pairwise disjoint sets that cover the end
locus, the number of all ends of a stated tangle is the sum of its end counts over these
sets. -/
theorem StatedTangle.endCount_univ_eq_sum {ι : Type*} [Fintype ι] (T : StatedTangle I X L)
    {C : ι → Set S} (hC : Pairwise (Disjoint on C)) (hX : X ⊆ ⋃ i, C i) :
    T.endCount univ = ∑ i, T.endCount (C i) := by
  rw [← T.endCount_iUnion hC, ← T.endCount_inter univ, ← T.endCount_inter (⋃ i, C i),
    univ_inter, inter_eq_right.2 hX]

/-- **The tangle with the same bands and all states `+`.** -/
theorem StatedTangle.exists_eq_fst_and_snd_eq_empty (T : StatedTangle I X L) :
    ∃ P : StatedTangle I X ℤˣ, P.1.1 = T.1.1 ∧ P.1.2 (-1) = ∅ := by
  obtain ⟨n, m, c, a, σ, hpar, hB, -⟩ := T.2
  refine ⟨StatedTangle.ofParam hpar fun _ _ => 1, hB.symm, ?_⟩
  ext p
  simp only [StatedTangle.ofParam_val, mem_bandEnds_iff, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro e h1
  exact absurd h1 (by decide)

variable [T2Space S]

/-- **The end count does not depend on the parametrisation**: for every parametrisation of the
bands of a stated tangle as a boundary tangle, it is the number of the ends of the rectangles
over the set. -/
theorem StatedTangle.endCount_eq (T : StatedTangle I X L) (h : IsTangleParam I X c a)
    (hB : T.1.1 = bandSystemSet c a) (C : Set S) : T.endCount C = paramEndCount a C := by
  obtain ⟨h₀, hB₀, -⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact h₀.paramEndCount_eq h (hB₀.symm.trans hB) C

/-- Two stated tangles with the same bands have the same end counts, whatever their states and
their types of labels. -/
theorem StatedTangle.endCount_congr {T : StatedTangle I X L} {T' : StatedTangle I X L'}
    (h : T.1.1 = T'.1.1) (C : Set S) : T.endCount C = T'.endCount C := by
  obtain ⟨n', m', c', a', σ', h', hB', -⟩ := T'.2
  rw [T'.endCount_eq h' hB', T.endCount_eq h' (h.trans hB')]

/-- The end counts of the stated tangle of a parametrisation. -/
theorem StatedTangle.endCount_ofParam (h : IsTangleParam I X c a) (σ : Fin m → Bool → L)
    (C : Set S) : (StatedTangle.ofParam h σ).endCount C = paramEndCount a C :=
  StatedTangle.endCount_eq _ h rfl C

/-- **A stated tangle with `m` arcs has `2 * m` ends.** -/
theorem StatedTangle.endCount_ofParam_univ (h : IsTangleParam I X c a) (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).endCount univ = 2 * m := by
  rw [StatedTangle.endCount_ofParam, paramEndCount_univ]

/-- **The end count is invariant under isotopy**, over a set that contains, with every point of
the end locus, the connected component of that point in the end locus: during an isotopy every
end stays over one component of the end locus. -/
theorem StatedTangle.IsotopicB.endCount_eq {T T' : StatedTangle I X L} (h : T.IsotopicB T')
    {C : Set S} (hC : ∀ x ∈ X, x ∈ C → connectedComponentIn X x ⊆ C) :
    T.endCount C = T'.endCount C := by
  classical
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [T.endCount_eq (hpar 0 h0) (congrArg Prod.fst hT),
    T'.endCount_eq (hpar 1 h1) (congrArg Prod.fst hT')]
  unfold paramEndCount
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcont : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) := by
    refine continuous_fst.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop) fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hpre : IsPreconnected ((fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ hcont
  have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hpar u hu).end_mem e
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, (a u e.1 (endParam e.2, 0)).1 ∈ C →
      (a v e.1 (endParam e.2, 0)).1 ∈ C := fun u hu v hv huC =>
    hC _ ((hpar u hu).end_mem e) huC
      (hpre.subset_connectedComponentIn (mem_image_of_mem _ hu) hsub (mem_image_of_mem _ hv))
  have hiff : (a 0 e.1 (endParam e.2, 0)).1 ∈ C ↔ (a 1 e.1 (endParam e.2, 0)).1 ∈ C :=
    ⟨key 0 h0 1 h1, key 1 h1 0 h0⟩
  simp only [hiff]

/-- **The state sums of a tangle with all states `+` are its end counts.** -/
theorem StatedTangle.stateSum_eq_endCount (T : StatedTangle I X ℤˣ) (hT : T.1.2 (-1) = ∅)
    (C : Set S) : T.stateSum C = T.endCount C := by
  classical
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.stateSum_eq hpar he, T.endCount_eq hpar hB]
  unfold paramStateSum paramEndCount
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hσ : σ e.1 e.2 = 1 := by
    rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1
    · exact h1
    · have hmem : a e.1 (endParam e.2, 0) ∈ T.1.2 (-1) := by
        rw [he]
        exact mem_bandEnds_iff.2 ⟨e, h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [hT] at hmem
      exact absurd hmem (notMem_empty _)
  rw [hσ]
  split_ifs <;> simp

end Tangle

/-! ### The ends of the part over a summand -/

section Summand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}
  {X X' : Set S} {L : Type*}

omit [IsManifold I ∞ S] in
/-- Another name of the end locus does not change the end counts. -/
theorem StatedTangle.endCount_copy (T : StatedTangle I X L) (hX : X = X') (C : Set S) :
    (T.copy hX).endCount C = T.endCount C := by
  subst hX
  rfl

variable [T2Space S] [T2Space S₁]

/-- **The ends of the part over a summand** are the ends of the tangle that lie over the
summand: the end count of the part over a set is the end count of the tangle over the image of
the set. -/
theorem StatedTangle.endCount_part (h : IsSummand o₁ o j r) (T : StatedTangle I X L)
    (C : Set S₁) : (T.part h).endCount C = T.endCount (j '' C) := by
  classical
  obtain ⟨n, m, c, a, σ, hc, hB, -⟩ := T.2
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hc.1.exists_enumerations h.isClopen_range_prodMap
  have hB₁ : (T.part h).1.1 = bandSystemSet (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) := by
    rw [StatedTangle.part_fst, hB, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
  rw [(T.part h).endCount_eq (h.isTangleParam_corestrict hc hinj hinj' hmem hmem') hB₁,
    T.endCount_eq hc hB]
  unfold paramEndCount
  have hrect : ∀ b : Bool, (endParam b, (0 : ℝ)) ∈ bandRect := fun b =>
    endParam_mem_bandRect b ⟨by norm_num, by norm_num⟩
  refine Finset.sum_of_injOn (fun q : Fin k' × Bool => (e' q.1, q.2)) ?_ (fun _ _ => ?_) ?_ ?_
  · rintro ⟨i, b⟩ - ⟨i', b'⟩ - hq
    simp only [Prod.mk.injEq] at hq
    exact Prod.ext (hinj' hq.1) hq.2
  · exact Finset.mem_coe.2 (Finset.mem_univ _)
  · rintro ⟨i, b⟩ - hnot
    refine if_neg fun hi => hnot ?_
    obtain ⟨x, -, hx⟩ := hi
    obtain ⟨l, rfl⟩ := hsurj' i (endParam b, 0) (hrect b)
      ⟨(x, (a i (endParam b, 0)).2), Prod.ext hx rfl⟩
    exact ⟨(l, b), Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · rintro ⟨i, b⟩ -
    have hjr : j (r (a (e' i) (endParam b, 0)).1) = (a (e' i) (endParam b, 0)).1 :=
      congrArg Prod.fst (h.prodMap_retraction (hmem' i _ (hrect b)))
    have hiff : (Prod.map r (id : ℝ → ℝ) (a (e' i) (endParam b, 0))).1 ∈ C ↔
        (a (e' i) (endParam b, 0)).1 ∈ j '' C := by
      rw [← hjr, h.injective.mem_set_image]
      rfl
    simp only [comp_apply, hiff]

/-- **The ends of the part over a summand**, for a tangle with ends over the boundary of the
surface: the end count of the part over a set is the end count of the tangle over the image of
the set. -/
theorem StatedTangle.endCount_boundaryPart (h : IsSummand o₁ o j r)
    (T : StatedTangle I (I.boundary S) L) (C : Set S₁) :
    (T.boundaryPart h).endCount C = T.endCount (j '' C) := by
  rw [StatedTangle.boundaryPart, StatedTangle.endCount_copy, StatedTangle.endCount_part]

end Summand

end Skein
