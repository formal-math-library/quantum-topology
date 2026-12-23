/-
Connected components of the set of points of a boundary tangle, and tangles with four ends.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Topology.FinitePieces

/-!
# Components of a boundary tangle and the pairing of its ends

The set of points of a boundary tangle is the union of finitely many pairwise disjoint compact
connected bands.  Hence two of its points lie in one connected component (`Skein.Joined`) exactly
when they lie on one band, and which ends of the tangle are joined by a component can be read off
from the set of points alone, without a parametrisation.

A stated boundary tangle *has four ends* over three points `x₁`, `x₂`, `x₃` of the surface
(`Skein.StatedTangle.HasFourEnds`) if its end points form four compact connected sets: one over
`x₁`, one over `x₂` and two over `x₃`, one of these above the other.  The four sets are
determined by the tangle, they are the four ends of every parametrisation, and every end is
joined to exactly one of the three others.

## Main definitions and statements

* `Skein.Joined B y y'`: the points `y` and `y'` lie in one connected component of `B`.
* `Skein.IsTangleParam.joined_endSegment_iff`: two ends are joined exactly when they are the ends
  of one rectangle.
* `Skein.StatedTangle.HasFourEnds`, `Skein.StatedTangle.HasFourEnds.unique`,
  `Skein.StatedTangle.HasFourEnds.exists_ends`,
  `Skein.StatedTangle.HasFourEnds.exists_partner`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Points in one connected component -/

section Joined

variable {M : Type*} [TopologicalSpace M] {B B' Q : Set M} {y y' y'' : M}

/-- The points `y` and `y'` lie in one connected component of the set `B`. -/
def Joined (B : Set M) (y y' : M) : Prop :=
  y' ∈ connectedComponentIn B y

/-- The first of two joined points lies in the set. -/
theorem Joined.mem_left (h : Joined B y y') : y ∈ B :=
  connectedComponentIn_nonempty_iff.1 ⟨y', h⟩

/-- The second of two joined points lies in the set. -/
theorem Joined.mem_right (h : Joined B y y') : y' ∈ B :=
  connectedComponentIn_subset B y h

/-- A point of a set is joined to itself. -/
theorem Joined.refl (hy : y ∈ B) : Joined B y y :=
  mem_connectedComponentIn hy

/-- Being joined is symmetric. -/
theorem Joined.symm (h : Joined B y y') : Joined B y' y := by
  unfold Joined
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn h.mem_left

/-- Being joined is transitive. -/
theorem Joined.trans (h : Joined B y y') (h' : Joined B y' y'') : Joined B y y'' := by
  unfold Joined
  rw [connectedComponentIn_eq h]
  exact h'

/-- Points joined in a set are joined in every larger set. -/
theorem Joined.mono (h : Joined B y y') (hB : B ⊆ B') : Joined B' y y' :=
  connectedComponentIn_mono y hB h

/-- Two points of a preconnected subset are joined. -/
theorem Joined.of_isPreconnected (hQ : IsPreconnected Q) (hQB : Q ⊆ B) (hy : y ∈ Q)
    (hy' : y' ∈ Q) : Joined B y y' :=
  hQ.subset_connectedComponentIn hy hQB hy'

end Joined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-! ### The bands of a boundary tangle -/

section Param

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A rectangle of a boundary tangle is compact. -/
theorem IsTangleParam.isCompact_arc (h : IsTangleParam I X c a) (j : Fin m) :
    IsCompact (a j '' bandRect) :=
  (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
    (h.1.2.1 j).continuousOn

/-- A lengthwise piece of a rectangle of a boundary tangle is preconnected. -/
theorem IsTangleParam.isPreconnected_strip (h : IsTangleParam I X c a) (j : Fin m) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) : IsPreconnected (strip a j u v) := by
  refine (isPreconnected_Icc.prod isPreconnected_Icc).image _ ?_
  exact (h.1.2.1 j).continuousOn.mono (prod_mono (Icc_subset_Icc hu hv) subset_rfl)

omit [TopologicalSpace S] in
/-- A lengthwise piece of a rectangle of a boundary tangle consists of points of the tangle. -/
theorem strip_subset_bandSystemSet (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (j : Fin m) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) : strip a j u v ⊆ bandSystemSet c a := by
  rintro _ ⟨p, hp, rfl⟩
  exact Or.inr (mem_iUnion.2 ⟨j, p, ⟨Icc_subset_Icc hu hv hp.1, hp.2⟩, rfl⟩)

/-- The pieces of a boundary tangle: the union of its annuli, and each of its rectangles. -/
def tanglePiece (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Option (Fin m) → Set (S × ℝ)
  | none => bandSet c
  | some j => a j '' bandRect

omit [TopologicalSpace S] in
/-- The set of points of a boundary tangle is the union of its pieces. -/
theorem bandSystemSet_eq_iUnion_tanglePiece (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : bandSystemSet c a = ⋃ o, tanglePiece c a o := by
  ext x
  simp only [bandSystemSet, arcBandSet, mem_union, mem_iUnion, Option.exists, tanglePiece]

variable [T2Space S]

/-- The pieces of a boundary tangle are closed. -/
theorem IsTangleParam.isClosed_tanglePiece (h : IsTangleParam I X c a) (o : Option (Fin m)) :
    IsClosed (tanglePiece c a o) := by
  cases o with
  | none =>
    change IsClosed (bandSet c)
    rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (h.1.1.isCompact_band i).isClosed
  | some j => exact (h.isCompact_arc j).isClosed

omit [T2Space S] in
/-- The pieces of a boundary tangle are pairwise disjoint. -/
theorem IsTangleParam.pairwise_disjoint_tanglePiece (h : IsTangleParam I X c a) :
    Pairwise (Function.onFun Disjoint (tanglePiece c a)) := by
  intro o o' hoo'
  rw [Function.onFun, Set.disjoint_left]
  have hd := Set.disjoint_left.1 h.1.2.2.2.2.2
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl hoo'
    | some j' =>
      intro x hx hx'
      exact hd hx (mem_iUnion.2 ⟨j', hx'⟩)
  | some j =>
    cases o' with
    | none =>
      intro x hx hx'
      exact hd hx' (mem_iUnion.2 ⟨j, hx⟩)
    | some j' =>
      rintro x ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
      exact hoo' (congrArg some (h.1.2.2.2.1 j' j p' hp' p hp e).1.symm)

/-- A point joined, inside a boundary tangle, to a point of one of its rectangles lies on this
rectangle. -/
theorem IsTangleParam.mem_arc_of_joined (h : IsTangleParam I X c a) {j : Fin m} {y y' : S × ℝ}
    (hy : y ∈ a j '' bandRect) (hj : Joined (bandSystemSet c a) y y') :
    y' ∈ a j '' bandRect := by
  have hsub : connectedComponentIn (bandSystemSet c a) y ⊆ ⋃ o, tanglePiece c a o := by
    rw [← bandSystemSet_eq_iUnion_tanglePiece]
    exact connectedComponentIn_subset _ _
  exact FinitePieces.subset_of_inter_nonempty h.isClosed_tanglePiece
    h.pairwise_disjoint_tanglePiece isPreconnected_connectedComponentIn hsub
    (i := some j) ⟨y, mem_connectedComponentIn hj.mem_left, hy⟩ hj

omit [T2Space S] in
/-- Two points of one rectangle of a boundary tangle are joined inside the tangle. -/
theorem IsTangleParam.joined_of_mem_arc (h : IsTangleParam I X c a) {j : Fin m} {y y' : S × ℝ}
    (hy : y ∈ a j '' bandRect) (hy' : y' ∈ a j '' bandRect) :
    Joined (bandSystemSet c a) y y' :=
  Joined.of_isPreconnected (h.isPreconnected_strip j le_rfl le_rfl)
    (strip_subset_bandSystemSet c a j le_rfl le_rfl) hy hy'

omit [TopologicalSpace S] [ChartedSpace H S] [T2Space S] in
/-- An end of a rectangle lies on the rectangle. -/
theorem endSegment_subset_arc (a : Fin m → ℝ × ℝ → S × ℝ) (e : Fin m × Bool) :
    endSegment a e ⊆ a e.1 '' bandRect := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, endParam_mem_bandRect e.2 hs, rfl⟩

/-- **Two ends are joined exactly when they are the ends of one rectangle.** -/
theorem IsTangleParam.joined_endSegment_iff (h : IsTangleParam I X c a) {e e' : Fin m × Bool}
    {y y' : S × ℝ} (hy : y ∈ endSegment a e) (hy' : y' ∈ endSegment a e') :
    Joined (bandSystemSet c a) y y' ↔ e.1 = e'.1 := by
  constructor
  · intro hj
    obtain ⟨p, hp, hpe⟩ := h.mem_arc_of_joined (endSegment_subset_arc a e hy) hj
    obtain ⟨p', hp', hpe'⟩ := endSegment_subset_arc a e' hy'
    exact (h.1.2.2.2.1 e.1 e'.1 p hp p' hp' (hpe.trans hpe'.symm)).1
  · intro he
    refine h.joined_of_mem_arc (endSegment_subset_arc a e hy) ?_
    rw [he]
    exact endSegment_subset_arc a e' hy'

omit [T2Space S] in
/-- The end points of a tangle are the points of the ends of the rectangles of every
parametrisation of its set of points. -/
theorem StatedTangle.mem_endPoints_iff_of_fst {T : StatedTangle I X L}
    (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a) {p : S × ℝ} :
    p ∈ T.endPoints ↔ ∃ e, p ∈ endSegment a e := by
  have hT : T.endPoints = T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    T.iUnion_ends_eq_inter_boundary
  rw [hT, hB]
  constructor
  · rintro ⟨hp, hb⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
    rcases ht with rfl | rfl
    · exact ⟨(j, false), s, hs, rfl⟩
    · exact ⟨(j, true), s, hs, rfl⟩
  · rintro ⟨e, s, hs, rfl⟩
    have hr := endParam_mem_bandRect e.2 hs
    exact ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, hr, rfl⟩),
      (h.1.2.2.2.2.1 e.1 _ hr).2 ((endParam_mem e.2).imp id id)⟩

end Param

/-! ### Tangles with four ends -/

section FourEnds

variable [T2Space S] {T : StatedTangle I X L} {x₁ x₂ x₃ : S} {e e' : Fin 4 → Set (S × ℝ)}

/-- The stated boundary tangle `T` *has the four ends* `e 0`, `e 1`, `e 2`, `e 3` *over the
points* `x₁`, `x₂`, `x₃`: its end points form four compact connected non-empty sets, `e 0` over
`x₁`, `e 1` over `x₂`, and `e 2` and `e 3` over `x₃`, every point of `e 2` being higher than
every point of `e 3`. -/
def StatedTangle.HasFourEnds (T : StatedTangle I X L) (x₁ x₂ x₃ : S)
    (e : Fin 4 → Set (S × ℝ)) : Prop :=
  T.endPoints = ⋃ k, e k ∧ (∀ k, IsCompact (e k) ∧ IsConnected (e k)) ∧
    (∀ k, ∀ y ∈ e k, y.1 = ![x₁, x₂, x₃, x₃] k) ∧ ∀ y ∈ e 2, ∀ y' ∈ e 3, y'.2 < y.2

omit [T2Space S] in
/-- Having four given ends depends only on the end points of a tangle. -/
theorem StatedTangle.hasFourEnds_congr {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2) :
    T.HasFourEnds x₁ x₂ x₃ e ↔ T'.HasFourEnds x₁ x₂ x₃ e := by
  unfold StatedTangle.HasFourEnds StatedTangle.endPoints
  rw [h]

omit [T2Space S] in
/-- The four ends of a tangle with four ends over three different points are pairwise
disjoint. -/
theorem StatedTangle.HasFourEnds.pairwise_disjoint (hF : T.HasFourEnds x₁ x₂ x₃ e)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    Pairwise (Function.onFun Disjoint e) := by
  obtain ⟨-, -, hb, hlt⟩ := hF
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  intro y hy hy'
  have e1 := hb k y hy
  have e2 := hb k' y hy'
  rw [e1] at e2
  fin_cases k <;> fin_cases k' <;> simp at hkk' e2
  · exact h12 e2
  · exact h13 e2
  · exact h13 e2
  · exact h12 e2.symm
  · exact h23 e2
  · exact h23 e2
  · exact h13 e2.symm
  · exact h23 e2.symm
  · exact lt_irrefl _ (hlt y hy y hy')
  · exact h13 e2.symm
  · exact h23 e2.symm
  · exact lt_irrefl _ (hlt y hy' y hy)

omit [TopologicalSpace S] [T2Space S] in
/-- Two ends of a tangle with four ends lie over the same point only if they are the same end,
or the two ends over `x₃`. -/
theorem fourBase_eq_cases (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) {k q : Fin 4}
    (h : ![x₁, x₂, x₃, x₃] k = ![x₁, x₂, x₃, x₃] q) :
    q = k ∨ (k = 2 ∧ q = 3) ∨ (k = 3 ∧ q = 2) := by
  fin_cases k <;> fin_cases q <;> simp at h ⊢
  · exact h12 h
  · exact h13 h
  · exact h13 h
  · exact h12 h.symm
  · exact h23 h
  · exact h23 h
  · exact h13 h.symm
  · exact h23 h.symm
  · exact h13 h.symm
  · exact h23 h.symm

/-- **The four ends are determined by the tangle.** -/
theorem StatedTangle.HasFourEnds.unique (hF : T.HasFourEnds x₁ x₂ x₃ e)
    (hF' : T.HasFourEnds x₁ x₂ x₃ e') (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    e = e' := by
  obtain ⟨π, hπ⟩ := FinitePieces.exists_equiv (fun k => (hF.2.1 k).2)
    (fun k => (hF.2.1 k).1.isClosed) (hF.pairwise_disjoint h12 h13 h23) (fun k => (hF'.2.1 k).2)
    (fun k => (hF'.2.1 k).1.isClosed) (hF'.pairwise_disjoint h12 h13 h23)
    (hF.1.symm.trans hF'.1)
  have hcases : ∀ k, π k = k ∨ (k = 2 ∧ π k = 3) ∨ (k = 3 ∧ π k = 2) := by
    intro k
    obtain ⟨y, hy⟩ := (hF.2.1 k).2.nonempty
    refine fourBase_eq_cases h12 h13 h23 ?_
    rw [← hF.2.2.1 k y hy, ← hF'.2.2.1 (π k) y (hπ k ▸ hy)]
  have h2 : π 2 = 2 := by
    rcases hcases 2 with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · have h3 : π 3 = 2 := by
        rcases hcases 3 with h' | ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd (π.injective (h'.trans h.symm)) (by decide)
        · exact absurd h' (by decide)
        · exact h'
      obtain ⟨y, hy⟩ := (hF.2.1 2).2.nonempty
      obtain ⟨y', hy'⟩ := (hF.2.1 3).2.nonempty
      have a1 := hF.2.2.2 y hy y' hy'
      have a2 := hF'.2.2.2 y' (h3 ▸ hπ 3 ▸ hy') y (h ▸ hπ 2 ▸ hy)
      exact absurd a1 (not_lt.2 a2.le)
    · exact absurd h (by decide)
  have h3 : π 3 = 3 := by
    rcases hcases 3 with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (by decide)
    · exact absurd (π.injective (h.trans h2.symm)) (by decide)
  funext k
  rw [hπ k]
  rcases hcases k with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [h]
  · rw [h2]
  · rw [h3]

/-- **The four ends are the ends of every parametrisation.**  For a parametrisation of a tangle
with four ends over three different points, the four ends are the ends of its rectangles, each
once. -/
theorem StatedTangle.HasFourEnds.exists_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (hF : T.HasFourEnds x₁ x₂ x₃ e) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ ε : Fin 4 ≃ Fin m × Bool, ∀ k, e k = endSegment a (ε k) := by
  refine FinitePieces.exists_equiv (fun k => (hF.2.1 k).2) (fun k => (hF.2.1 k).1.isClosed)
    (hF.pairwise_disjoint h12 h13 h23)
    (fun ε => ⟨⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, h.isPreconnected_endSegment ε⟩)
    (fun ε => (h.isCompact_endSegment ε).isClosed) ?_ ?_
  · intro ε ε' hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    exact hne (h.eq_of_mem_endSegment hy hy')
  · rw [← hF.1]
    ext p
    rw [StatedTangle.mem_endPoints_iff_of_fst h hB, mem_iUnion]

/-- Some point of the set `A` and some point of the set `A'` lie in one connected component of
the set of points of the tangle `T`. -/
def StatedTangle.EndsJoined (T : StatedTangle I X L) (A A' : Set (S × ℝ)) : Prop :=
  ∃ y ∈ A, ∃ y' ∈ A', Joined T.1.1 y y'

/-- For a parametrisation of a tangle, two ends are joined by a component of the tangle exactly
when they are the ends of one rectangle. -/
theorem StatedTangle.endsJoined_endSegment_iff {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a)
    (ε ε' : Fin m × Bool) :
    T.EndsJoined (endSegment a ε) (endSegment a ε') ↔ ε.1 = ε'.1 := by
  have hmid : ∀ ε' : Fin m × Bool, a ε'.1 (endParam ε'.2, 0) ∈ endSegment a ε' :=
    fun ε' => ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  constructor
  · rintro ⟨y, hy, y', hy', hj⟩
    rw [hB] at hj
    exact (h.joined_endSegment_iff hy hy').1 hj
  · intro he
    refine ⟨_, hmid ε, _, hmid ε', ?_⟩
    rw [hB]
    exact (h.joined_endSegment_iff (hmid ε) (hmid ε')).2 he

/-- **Every end is joined to exactly one other end.**  In a tangle with four ends over three
different points, the ends joined to the end `e k` by a component of the tangle are `e k` itself
and one other end `e (p k)`; the function `p` exchanges the four ends in pairs. -/
theorem StatedTangle.HasFourEnds.exists_partner (hF : T.HasFourEnds x₁ x₂ x₃ e)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ p : Fin 4 → Fin 4, (∀ k, p k ≠ k) ∧ (∀ k, p (p k) = k) ∧
      ∀ k k', T.EndsJoined (e k) (e k') ↔ k' = k ∨ k' = p k := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  obtain ⟨ε, hε⟩ := hF.exists_ends h hB h12 h13 h23
  refine ⟨fun k => ε.symm ((ε k).1, !(ε k).2), fun k hk => ?_, fun k => ?_, fun k k' => ?_⟩
  · have h' := congrArg (fun z => (ε z).2) hk
    simp at h'
  · simp
  · rw [hε k, hε k', StatedTangle.endsJoined_endSegment_iff h hB]
    constructor
    · intro h1
      by_cases h2 : (ε k').2 = (ε k).2
      · exact Or.inl (ε.injective (Prod.ext h1.symm h2))
      · refine Or.inr ?_
        rw [Equiv.eq_symm_apply]
        refine Prod.ext h1.symm ?_
        cases hb : (ε k').2 <;> cases hb' : (ε k).2 <;> simp_all
    · rintro (rfl | rfl)
      · rfl
      · simp

end FourEnds

end Skein
