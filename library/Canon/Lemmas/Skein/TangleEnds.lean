/-
The ends of a boundary tangle over the components of the end locus.
-/
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.RelatorFunctional

/-!
# Tangles with at most one end over each component of the end locus

A stated boundary tangle with end locus `X` *has simple ends* if over each connected component
of `X` it has at most one end.  This property is expressed in terms of the set of end points
alone, it is invariant under isotopy, and it is shared by the three tangles of a skein triple
and by a tangle and its union with a trivial loop.  A tangle with an arc both of whose ends lie
over one component of `X` does not have simple ends.  Hence the indicator function of the
tangles with simple ends is a weight on isotopy classes which, when `q + q⁻¹ = 1`, is compatible
with the skein relation and the trivial loop relation, and which vanishes on the tangles with a
returning arc.

## Main definitions and statements

* `Skein.IsTangleParam.mono`: a boundary tangle with end locus `X` whose ends lie over a subset
  `X'` of `X` is a boundary tangle with end locus `X'`.
* `Skein.StatedTangle.HasSimpleEnds`: at most one end over each component of the end locus.
* `Skein.StatedTangle.hasSimpleEnds_iff`: the same in terms of a parametrisation.
* `Skein.StatedTangle.IsotopicB.hasSimpleEnds_iff`: invariance under isotopy.
* `Skein.StatedTangle.simpleEndsWeight`: the indicator function on isotopy classes.
* `Skein.StatedTangle.linearCombination_simpleEndsWeight`: it kills the skein relators of
  tangles when `q + q⁻¹ = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

section Param

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A boundary point of the bands of a boundary tangle is a point `a j (t, s)` of an end, with
`t = 0` or `t = 1`. -/
theorem IsTangleParam.exists_end_of_mem_boundary (h : IsTangleParam I X c a) {p : S × ℝ}
    (hp : p ∈ bandSystemSet c a) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), ∃ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = p := by
  rcases hp with hp | hp
  · exact absurd hb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint p).1
      (HalfPlaneBand.bandSet_subset_interior h.1.1 hp))
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact ⟨j, q.1, (h.1.2.2.2.2.1 j q hq).1 hb, q.2, hq.2, rfl⟩

/-- A boundary tangle with end locus `X` all of whose ends lie over the subset `X'` of `X` is a
boundary tangle with end locus `X'`. -/
theorem IsTangleParam.mono {X' : Set S} (h : IsTangleParam I X c a) (hX : X' ⊆ X)
    (hends : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ X') : IsTangleParam I X' c a := by
  refine ⟨h.1, fun j t ht s hs => ⟨?_, (h.2.1 j t ht s hs).2⟩, h.2.2.1,
    fun p hp q hq hpb hqb hcc he => h.2.2.2 p hp q hq hpb hqb ?_ he⟩
  · rw [(h.2.1 j t ht s hs).2]
    exact hends j t ht
  · obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
    have hpX : (a j (t, s)).1 ∈ X' := by
      rw [(h.2.1 j t ht s hs).2]
      exact hends j t ht
    have hmem : (a j (t, s)).1 ∈ connectedComponentIn X q.1 :=
      connectedComponentIn_mono _ hX (hcc ▸ mem_connectedComponentIn hpX)
    exact (connectedComponentIn_eq hmem).symm

end Param

/-- A continuous function without zeros on the unit interval has the same sign everywhere. -/
theorem pos_of_continuousOn_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≠ 0) {u₀ u₁ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) (h : 0 < f u₀) : 0 < f u₁ := by
  by_contra hneg
  obtain ⟨u, hu, hu0⟩ := (isPreconnected_Icc.image f hf).Icc_subset (mem_image_of_mem f hu₁)
    (mem_image_of_mem f hu₀) ⟨not_lt.1 hneg, h.le⟩
  exact h0 u hu hu0

/-- The parameter of an end of a rectangle: `0` for the first end and `1` for the second. -/
def endParam (b : Bool) : ℝ := bif b then 1 else 0

/-- The parameter of an end is `0` or `1`. -/
theorem endParam_mem (b : Bool) : endParam b ∈ ({0, 1} : Set ℝ) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The two ends of a rectangle have different parameters. -/
theorem endParam_injective : Function.Injective endParam := by
  intro b b' h
  cases b <;> cases b' <;> simp [endParam] at h ⊢

/-- The end of a rectangle of a band system: the image of the segment `{t} × [-1, 1]`, where `t`
is `0` or `1`. -/
def endSegment {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M) (e : Fin m × Bool) : Set M :=
  (fun s => a e.1 (endParam e.2, s)) '' Icc (-1 : ℝ) 1

/-- The set of all end points of a stated boundary tangle, whatever their labels. -/
def StatedTangle.endPoints (T : StatedTangle I X L) : Set (S × ℝ) :=
  {p | ∃ l, p ∈ T.1.2 l}

/-- A stated boundary tangle *has simple ends* if it has at most one end over each connected
component of the end locus: for every point `x`, the set of its end points lying over the
component of `x` is preconnected. -/
def StatedTangle.HasSimpleEnds (T : StatedTangle I X L) : Prop :=
  ∀ x : S, IsPreconnected {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x}

section Ends

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The end points of a tangle are the points of the ends of the rectangles of a
parametrisation. -/
theorem StatedTangle.mem_endPoints_iff {T : StatedTangle I X L} {σ : Fin m → Bool → L}
    (hT : T.1.2 = bandEnds a σ) {p : S × ℝ} : p ∈ T.endPoints ↔ ∃ e, p ∈ endSegment a e := by
  simp only [StatedTangle.endPoints, mem_ofPred_eq, hT, bandEnds, endSegment, mem_image]
  constructor
  · rintro ⟨l, j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨(j, false), s, hs, rfl⟩
    · exact ⟨(j, true), s, hs, rfl⟩
  · rintro ⟨⟨j, b⟩, s, hs, rfl⟩
    cases b
    · exact ⟨σ j false, j, s, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨σ j true, j, s, hs, Or.inr ⟨rfl, rfl⟩⟩

/-- The points of the two ends of the rectangle `[0, 1] × [-1, 1]` belong to it. -/
theorem endParam_mem_bandRect (b : Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (endParam b, s) ∈ bandRect := by
  refine ⟨?_, hs⟩
  cases b
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The points of an end of a boundary tangle all lie over the same point of the surface. -/
theorem IsTangleParam.fst_eq_of_mem_endSegment (h : IsTangleParam I X c a) {e : Fin m × Bool}
    {p : S × ℝ} (hp : p ∈ endSegment a e) : p.1 = (a e.1 (endParam e.2, 0)).1 := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact (h.2.1 e.1 _ (endParam_mem e.2) s hs).2

/-- The point of the surface under an end of a boundary tangle lies in the end locus. -/
theorem IsTangleParam.end_mem (h : IsTangleParam I X c a) (e : Fin m × Bool) :
    (a e.1 (endParam e.2, 0)).1 ∈ X :=
  (h.2.1 e.1 _ (endParam_mem e.2) 0 ⟨by norm_num, by norm_num⟩).1

/-- An end of a boundary tangle is a preconnected set. -/
theorem IsTangleParam.isPreconnected_endSegment (h : IsTangleParam I X c a) (e : Fin m × Bool) :
    IsPreconnected (endSegment a e) := by
  refine isPreconnected_Icc.image _ ?_
  exact (h.1.2.1 e.1).continuousOn.comp (by fun_prop) fun s hs => endParam_mem_bandRect e.2 hs

/-- An end of a boundary tangle is a compact set. -/
theorem IsTangleParam.isCompact_endSegment (h : IsTangleParam I X c a) (e : Fin m × Bool) :
    IsCompact (endSegment a e) := by
  refine isCompact_Icc.image_of_continuousOn ?_
  exact (h.1.2.1 e.1).continuousOn.comp (by fun_prop) fun s hs => endParam_mem_bandRect e.2 hs

/-- Two different ends of a boundary tangle do not meet. -/
theorem IsTangleParam.eq_of_mem_endSegment (h : IsTangleParam I X c a) {e e' : Fin m × Bool}
    {p : S × ℝ} (hp : p ∈ endSegment a e) (hp' : p ∈ endSegment a e') : e = e' := by
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', he⟩ := hp'
  obtain ⟨hj, hq⟩ := h.1.2.2.2.1 e'.1 e.1 _ (endParam_mem_bandRect e'.2 hs') _
    (endParam_mem_bandRect e.2 hs) he
  exact (Prod.ext hj (endParam_injective (congrArg Prod.fst hq))).symm

/-- **Simple ends in terms of a parametrisation.**  A tangle has at most one end over each
component of the end locus exactly when the points under two different ends of a parametrisation
lie in different components. -/
theorem StatedTangle.hasSimpleEnds_iff [T2Space S] {T : StatedTangle I X L}
    {σ : Fin m → Bool → L} (h : IsTangleParam I X c a) (hT : T.1.2 = bandEnds a σ) :
    T.HasSimpleEnds ↔ ∀ e e' : Fin m × Bool,
      connectedComponentIn X (a e.1 (endParam e.2, 0)).1 =
        connectedComponentIn X (a e'.1 (endParam e'.2, 0)).1 → e = e' := by
  constructor
  · intro hs e e' hcc
    by_contra hne
    set x := (a e.1 (endParam e.2, 0)).1 with hx
    have hsub : ∀ e'' : Fin m × Bool, connectedComponentIn X (a e''.1 (endParam e''.2, 0)).1 =
        connectedComponentIn X x → endSegment a e'' ⊆
          {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x} := by
      intro e'' hcc'' p hp
      refine ⟨(StatedTangle.mem_endPoints_iff hT).2 ⟨e'', hp⟩, ?_⟩
      rw [h.fst_eq_of_mem_endSegment hp, ← hcc'']
      exact mem_connectedComponentIn (h.end_mem e'')
    have hB : IsClosed (⋃ e'' ∈ {e'' : Fin m × Bool | e'' ≠ e}, endSegment a e'') :=
      (Set.toFinite _).isClosed_biUnion fun e'' _ => (h.isCompact_endSegment e'').isClosed
    have hcover : {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x} ⊆
        endSegment a e ∪ ⋃ e'' ∈ {e'' : Fin m × Bool | e'' ≠ e}, endSegment a e'' := by
      rintro p ⟨hp, -⟩
      obtain ⟨e'', hp''⟩ := (StatedTangle.mem_endPoints_iff hT).1 hp
      by_cases he : e'' = e
      · exact Or.inl (he ▸ hp'')
      · exact Or.inr (mem_biUnion (x := e'') he hp'')
    have hmem0 : ∀ e'' : Fin m × Bool, a e''.1 (endParam e''.2, 0) ∈ endSegment a e'' :=
      fun e'' => ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    obtain ⟨p, -, hpA, hpB⟩ := isPreconnected_closed_iff.1 (hs x) _ _
      (h.isCompact_endSegment e).isClosed hB hcover
      ⟨_, hsub e rfl (hmem0 e), hmem0 e⟩
      ⟨_, hsub e' hcc.symm (hmem0 e'), mem_biUnion (x := e') (Ne.symm hne) (hmem0 e')⟩
    obtain ⟨e'', he'', hp''⟩ := mem_iUnion₂.1 hpB
    exact he'' (h.eq_of_mem_endSegment hp'' hpA)
  · intro hinj x
    by_cases hex : ∃ e : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ connectedComponentIn X x
    · obtain ⟨e, he⟩ := hex
      have hcc := connectedComponentIn_eq he
      have : {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x} = endSegment a e := by
        ext p
        constructor
        · rintro ⟨hp, hpx⟩
          obtain ⟨e', hp'⟩ := (StatedTangle.mem_endPoints_iff hT).1 hp
          rw [h.fst_eq_of_mem_endSegment hp'] at hpx
          have := hinj e' e ((connectedComponentIn_eq hpx).symm.trans hcc)
          exact this ▸ hp'
        · intro hp
          refine ⟨(StatedTangle.mem_endPoints_iff hT).2 ⟨e, hp⟩, ?_⟩
          rw [h.fst_eq_of_mem_endSegment hp]
          exact he
      rw [this]
      exact h.isPreconnected_endSegment e
    · have : {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x} = ∅ := by
        ext p
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hp hpx
        obtain ⟨e', hp'⟩ := (StatedTangle.mem_endPoints_iff hT).1 hp
        rw [h.fst_eq_of_mem_endSegment hp'] at hpx
        exact hex ⟨e', hpx⟩
      rw [this]
      exact isPreconnected_empty

end Ends

/-- **Simple ends are invariant under isotopy.** -/
theorem StatedTangle.IsotopicB.hasSimpleEnds_iff [T2Space S] {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') : T.HasSimpleEnds ↔ T'.HasSimpleEnds := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [StatedTangle.hasSimpleEnds_iff (hpar 0 h0) (congrArg Prod.snd hT),
    StatedTangle.hasSimpleEnds_iff (hpar 1 h1) (congrArg Prod.snd hT')]
  have key : ∀ e : Fin m × Bool, connectedComponentIn X (a 0 e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (a 1 e.1 (endParam e.2, 0)).1 := by
    intro e
    have hcont : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ?_
      exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
        (by fun_prop)
        fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
    have hpre := isPreconnected_Icc.image _ hcont
    have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hpar u hu).end_mem e
    exact connectedComponentIn_eq
      (hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub (mem_image_of_mem _ h1))
  simp only [key]

/-- A tangle with a rectangle both of whose ends lie over one component of the end locus does not
have simple ends. -/
theorem StatedTangle.not_hasSimpleEnds_of_returning [T2Space S] {T : StatedTangle I X L}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (h : IsTangleParam I X c a) (hT : T.1.2 = bandEnds a σ) (j : Fin m)
    (hj : connectedComponentIn X (a j (0, 0)).1 = connectedComponentIn X (a j (1, 0)).1) :
    ¬T.HasSimpleEnds := by
  intro hs
  have := (StatedTangle.hasSimpleEnds_iff h hT).1 hs (j, false) (j, true) hj
  simp at this

/-- A tangle with a rectangle whose middle line is joined to a path over the end locus by a
continuous family of curves with fixed end points does not have simple ends: the path joins the
points under the two ends of the rectangle inside the end locus. -/
theorem StatedTangle.not_hasSimpleEnds_of_disc [T2Space S] {T : StatedTangle I X L}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (h : IsTangleParam I X c a) (hT : T.1 = (bandSystemSet c a, bandEnds a σ)) (j : Fin m)
    {D : ℝ × ℝ → S × ℝ} (hD : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 ∈ X)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = a j (0, 0) ∧ D (1, u) = a j (1, 0)) :
    ¬T.HasSimpleEnds := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine StatedTangle.not_hasSimpleEnds_of_returning h (congrArg Prod.snd hT) j ?_
  have hcont : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc 0 1) := by
    refine continuous_fst.comp_continuousOn ?_
    exact hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, h0⟩
  have hpre := isPreconnected_Icc.image _ hcont
  have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    exact hbot t ht
  have hmem := hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub
    (mem_image_of_mem _ h1)
  rw [(hside 0 h0).1, (hside 0 h0).2] at hmem
  exact connectedComponentIn_eq hmem

/-- A tangle without ends has simple ends. -/
theorem StatedTangle.hasSimpleEnds_of_forall_eq_empty {T : StatedTangle I X L}
    (h : ∀ l, T.1.2 l = ∅) : T.HasSimpleEnds := by
  intro x
  have : {p | p ∈ T.endPoints ∧ p.1 ∈ connectedComponentIn X x} = ∅ := by
    ext p
    simp only [StatedTangle.endPoints, mem_ofPred_eq, h, mem_empty_iff_false, exists_false,
      false_and]
  rw [this]
  exact isPreconnected_empty

/-- Tangles with the same ends have simple ends together. -/
theorem StatedTangle.hasSimpleEnds_congr {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2) :
    T.HasSimpleEnds ↔ T'.HasSimpleEnds := by
  unfold StatedTangle.HasSimpleEnds StatedTangle.endPoints
  rw [h]

/-- The end points of a boundary tangle without labels are the points of its bands that lie on
the boundary of the thickened surface. -/
theorem StatedTangle.ends_eq_inter_boundary (T : StatedTangle I X Unit) :
    T.1.2 () = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB, he]
  ext p
  constructor
  · rintro ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · have hr : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨j, _, hr, rfl⟩), (h.1.2.2.2.2.1 j _ hr).2 (Or.inl rfl)⟩
    · have hr : ((1 : ℝ), s) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨j, _, hr, rfl⟩), (h.1.2.2.2.2.1 j _ hr).2 (Or.inr rfl)⟩
  · rintro ⟨hp, hb⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
    rcases ht with rfl | rfl
    · exact ⟨j, s, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨j, s, hs, Or.inr ⟨rfl, rfl⟩⟩

/-- A point of an end labelled `l` is a point `a j (t, s)` with `t = 0` or `t = 1` on an end of
the `j`-th rectangle that carries the label `l`. -/
theorem mem_bandEnds_iff {M : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → M} {σ : Fin m → Bool → L}
    {l : L} {p : M} :
    p ∈ bandEnds a σ l ↔ ∃ e : Fin m × Bool, σ e.1 e.2 = l ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, a e.1 (endParam e.2, s) = p := by
  constructor
  · rintro ⟨j, s, hs, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · exact ⟨(j, false), h1, s, hs, rfl⟩
    · exact ⟨(j, true), h1, s, hs, rfl⟩
  · rintro ⟨⟨j, b⟩, h1, s, hs, rfl⟩
    cases b
    · exact ⟨j, s, hs, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨j, s, hs, Or.inr ⟨h1, rfl⟩⟩

/-- The end points of a stated boundary tangle, whatever their labels, are the points of its
bands that lie on the boundary of the thickened surface. -/
theorem StatedTangle.iUnion_ends_eq_inter_boundary (T : StatedTangle I X L) :
    {p | ∃ l, p ∈ T.1.2 l} = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB, he]
  ext p
  constructor
  · rintro ⟨l, j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · have hr : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨j, _, hr, rfl⟩), (h.1.2.2.2.2.1 j _ hr).2 (Or.inl rfl)⟩
    · have hr : ((1 : ℝ), s) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨j, _, hr, rfl⟩), (h.1.2.2.2.2.1 j _ hr).2 (Or.inr rfl)⟩
  · rintro ⟨hp, hb⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
    rcases ht with rfl | rfl
    · exact ⟨σ j false, j, s, hs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨σ j true, j, s, hs, Or.inr ⟨rfl, rfl⟩⟩

/-- A boundary tangle without labels is determined by the set of points of its bands. -/
theorem StatedTangle.ext_of_fst_eq {T T' : StatedTangle I X Unit} (h : T.1.1 = T'.1.1) :
    T = T' := by
  refine Subtype.ext (Prod.ext h (funext fun l => ?_))
  cases l
  rw [T.ends_eq_inter_boundary, T'.ends_eq_inter_boundary, h]

open Classical in
/-- The indicator function, on isotopy classes of stated boundary tangles, of the tangles with
simple ends. -/
def StatedTangle.simpleEndsWeight [T2Space S] (R : Type*) [CommRing R] :
    StatedTangle.Class I X L → R :=
  Quot.lift (fun T => if T.HasSimpleEnds then 1 else 0) fun _ _ h => by
    simp only [h.hasSimpleEnds_iff]

open Classical in
/-- The weight of the class of a tangle is `1` if it has simple ends and `0` otherwise. -/
theorem StatedTangle.simpleEndsWeight_mk [T2Space S] (R : Type*) [CommRing R]
    (T : StatedTangle I X L) :
    StatedTangle.simpleEndsWeight R (Quot.mk _ T) = if T.HasSimpleEnds then 1 else 0 := rfl

open Classical in
/-- Tangles with the same ends have the same weight. -/
theorem StatedTangle.simpleEndsWeight_congr [T2Space S] (R : Type*) [CommRing R]
    {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2) :
    StatedTangle.simpleEndsWeight R (Quot.mk _ T) =
      StatedTangle.simpleEndsWeight R (Quot.mk _ T') := by
  rw [StatedTangle.simpleEndsWeight_mk, StatedTangle.simpleEndsWeight_mk]
  exact if_congr (StatedTangle.hasSimpleEnds_congr h) rfl rfl

/-- The weighted sum of a relator `y + d • x`. -/
theorem linearCombination_single_add_smul {Q R : Type*} [CommRing R] (w : Q → R) (x y : Q)
    (d : R) :
    Finsupp.linearCombination R w (Finsupp.single y 1 + d • Finsupp.single x 1) =
      w y + d * w x := by
  simp

/-- **The indicator of simple ends respects the skein relations at `q + q⁻¹ = 1`.**  The three
tangles of a skein triple have the same ends, and so do a tangle and its union with a trivial
loop; hence the weighted sum of every skein relator of tangles vanishes. -/
theorem StatedTangle.linearCombination_simpleEndsWeight [FiniteDimensional ℝ E]
    [IsManifold I ∞ S] [T2Space S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R]
    {q : Rˣ} (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) {ρ : StatedTangle.Class I X L →₀ R}
    (hρ : ρ ∈ tangleSkeinRelators o X L R q) :
    Finsupp.linearCombination R (StatedTangle.simpleEndsWeight R) ρ = 0 := by
  have hu : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by simp
  rcases hρ with ⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · have ⟨_, _, _, _, _, _, _, _, h0, hi⟩ := h
    refine (RelatorFunctional.linearCombination_triple _ (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) _ _).trans ?_
    rw [← StatedTangle.simpleEndsWeight_congr R h0, ← StatedTangle.simpleEndsWeight_congr R hi]
    linear_combination (-StatedTangle.simpleEndsWeight R (Quot.mk _ Tp)) * hq
  · have ⟨_, _, _, _, hs⟩ := h
    refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    rw [StatedTangle.simpleEndsWeight_congr R hs]
    linear_combination StatedTangle.simpleEndsWeight R (Quot.mk _ T) *
      (((q : R) + ((q⁻¹ : Rˣ) : R) + 1) * hq - 2 * hu)

/-- **The constant weight respects the skein relations at `q + q⁻¹ = 1`.**  The weighted sum of
every skein relator of tangles, for the weight `1` on every class, vanishes. -/
theorem StatedTangle.linearCombination_one [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {R : Type*} [CommRing R] {q : Rˣ}
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) {ρ : StatedTangle.Class I X L →₀ R}
    (hρ : ρ ∈ tangleSkeinRelators o X L R q) :
    Finsupp.linearCombination R (fun _ : StatedTangle.Class I X L => (1 : R)) ρ = 0 := by
  have hu : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by simp
  rcases hρ with ⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩
  · exact RelatorFunctional.linearCombination_one_triple (Quot.mk _ Tp) (Quot.mk _ T0)
      (Quot.mk _ Ti) hq
  · refine (linearCombination_single_add_smul _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
    linear_combination ((q : R) + ((q⁻¹ : Rˣ) : R) + 1) * hq - 2 * hu

end Skein
