/-
The states of a boundary tangle are the labellings of its ends.
-/
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.VerticalTangle

/-!
# The states of a boundary tangle

The boundary points of the bands of a boundary tangle form finitely many disjoint closed
segments, the ends of its rectangles, and a connected set of such points lies in one of them.
Hence the ends are determined by the set of points of the bands: if two systems of bands sweep
out the same set, every end of a rectangle of the first system is an end of a rectangle of the
second.  So a stated tangle whose set of points is swept out by a given system of bands is
obtained from it by a labelling of the ends of its rectangles, and two stated tangles with the
same bands differ only by their states.  For the arc across the strip, which has two ends, the
stated tangles with its bands are the arcs with two labels.

## Main results

* `Skein.IsTangleParam.subset_endSegment_of_isPreconnected`: a connected set of boundary points
  of the bands lies in one end.
* `Skein.IsTangleParam.exists_endSegment_eq`: two parametrisations of the same set of bands have
  the same ends.
* `Skein.StatedTangle.exists_labels_of_bands_eq`, `Skein.StatedTangle.exists_labels_fin_one`: a
  stated tangle with the bands of a parametrisation is given by a labelling of the ends of this
  parametrisation.
* `Skein.StatedTangle.ends_subset_inter_boundary`, `Skein.StatedTangle.existsUnique_mem_ends`,
  `Skein.StatedTangle.mem_ends_iff_of_isPreconnected`: the ends of a stated tangle are made of
  boundary points of its bands, every such point has exactly one label, and the label is constant
  on connected sets of such points.
* `Skein.exists_eq_stripTangle_of_bands_eq`: a stated tangle with the bands of the arc across
  the strip is this arc with two labels.
* `Skein.stripTangle_eq_stripTangle_iff`: the arc across the strip determines its two labels.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X X' : Set S} {L : Type*}

section Param

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- The points of an end of a boundary tangle are boundary points of its bands. -/
theorem IsTangleParam.endSegment_subset (h : IsTangleParam I X c a) (e : Fin m × Bool) :
    endSegment a e ⊆ bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rintro _ ⟨s, hs, rfl⟩
  have hr := endParam_mem_bandRect e.2 hs
  exact ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, hr, rfl⟩),
    (h.1.2.2.2.2.1 e.1 _ hr).2 (endParam_mem e.2)⟩

/-- A boundary point of the bands of a boundary tangle lies on one of its ends. -/
theorem IsTangleParam.exists_mem_endSegment (h : IsTangleParam I X c a) {p : S × ℝ}
    (hp : p ∈ bandSystemSet c a) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ e, p ∈ endSegment a e := by
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hb
  rcases ht with rfl | rfl
  · exact ⟨(j, false), s, hs, rfl⟩
  · exact ⟨(j, true), s, hs, rfl⟩

/-- **A connected set of boundary points of the bands lies in one end.**  The ends of a boundary
tangle are finitely many disjoint closed sets which cover the boundary points of its bands, so a
connected set of such points that meets an end is contained in it. -/
theorem IsTangleParam.subset_endSegment_of_isPreconnected [T2Space S]
    (h : IsTangleParam I X c a) {V : Set (S × ℝ)} (hV : IsPreconnected V)
    (hsub : V ⊆ bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) {e : Fin m × Bool}
    {p : S × ℝ} (hp : p ∈ V) (hpe : p ∈ endSegment a e) : V ⊆ endSegment a e := by
  intro q hq
  by_contra hq'
  have hcover : V ⊆ endSegment a e ∪
      ⋃ e' ∈ {e' : Fin m × Bool | e' ≠ e}, endSegment a e' := by
    intro x hx
    obtain ⟨e', hx'⟩ := h.exists_mem_endSegment (hsub hx).1 (hsub hx).2
    by_cases he : e' = e
    · exact Or.inl (he ▸ hx')
    · exact Or.inr (mem_biUnion (x := e') he hx')
  have hclosed : IsClosed (⋃ e' ∈ {e' : Fin m × Bool | e' ≠ e}, endSegment a e') :=
    (Set.toFinite _).isClosed_biUnion fun e' _ => (h.isCompact_endSegment e').isClosed
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hV _ _
    (h.isCompact_endSegment e).isClosed hclosed hcover ⟨p, hp, hpe⟩
    ⟨q, hq, (hcover hq).resolve_left hq'⟩
  obtain ⟨e', he', hx'⟩ := mem_iUnion₂.1 hxB
  exact he' (h.eq_of_mem_endSegment hx' hxA)

/-- **The ends are determined by the bands.**  If two systems of bands of boundary tangles sweep
out the same set, every end of a rectangle of the first system is an end of a rectangle of the
second. -/
theorem IsTangleParam.exists_endSegment_eq [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X' c' a') (hB : bandSystemSet c a = bandSystemSet c' a')
    (e : Fin m × Bool) : ∃ e', endSegment a e = endSegment a' e' := by
  have h0 : a e.1 (endParam e.2, 0) ∈ endSegment a e := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hb := h.endSegment_subset e h0
  rw [hB] at hb
  obtain ⟨e', he'⟩ := h'.exists_mem_endSegment hb.1 hb.2
  refine ⟨e', Subset.antisymm ?_ ?_⟩
  · exact h'.subset_endSegment_of_isPreconnected (h.isPreconnected_endSegment e)
      (hB ▸ h.endSegment_subset e) h0 he'
  · exact h.subset_endSegment_of_isPreconnected (h'.isPreconnected_endSegment e')
      (hB ▸ h'.endSegment_subset e') he' h0

/-- **The states of a tangle are the labellings of its ends.**  If the set of points of a stated
tangle is swept out by the bands `c i` and `a j` of a boundary tangle, then its state is a
labelling of the ends of the rectangles `a j`: for some labels `σ j false` and `σ j true` of the
two ends of each rectangle, the ends of the tangle with label `l` are the ends of the rectangles
with label `l`. -/
theorem StatedTangle.exists_labels_of_bands_eq [T2Space S] (T : StatedTangle I X L)
    (h : IsTangleParam I X' c a) (hB : T.1.1 = bandSystemSet c a) :
    ∃ σ : Fin m → Bool → L, T.1.2 = bandEnds a σ := by
  obtain ⟨n', m', c', a', σ', h', hB', he'⟩ := T.2
  have hBB : bandSystemSet c a = bandSystemSet c' a' := hB.symm.trans hB'
  choose f hf using h.exists_endSegment_eq h' hBB
  refine ⟨fun j b => σ' (f (j, b)).1 (f (j, b)).2, ?_⟩
  rw [he']
  funext l
  ext p
  rw [mem_bandEnds_iff, mem_bandEnds_iff]
  constructor
  · rintro ⟨e', hl, hp⟩
    obtain ⟨e, he⟩ := h'.exists_endSegment_eq h hBB.symm e'
    have hp2 : p ∈ endSegment a' (f e) := by
      rw [← hf e, ← he]
      exact hp
    have hfe : f e = e' := h'.eq_of_mem_endSegment hp2 hp
    refine ⟨e, ?_, ?_⟩
    · rw [hfe]
      exact hl
    · have hp3 : p ∈ endSegment a e := by
        rw [← he]
        exact hp
      exact hp3
  · rintro ⟨e, hl, hp⟩
    refine ⟨f e, hl, ?_⟩
    have hp2 : p ∈ endSegment a' (f e) := by
      rw [← hf e]
      exact hp
    exact hp2

/-- **The states of a tangle with one arc.**  If the set of points of a stated tangle is swept
out by the closed bands `c i` and the single rectangle `a` of a boundary tangle, then its state
is given by two labels, `μ₀` on the end `t = 0` of the rectangle and `μ₁` on its end `t = 1`. -/
theorem StatedTangle.exists_labels_fin_one [T2Space S] (T : StatedTangle I X L)
    {a : ℝ × ℝ → S × ℝ} (h : IsTangleParam I X' c (fun _ : Fin 1 => a))
    (hB : T.1.1 = bandSystemSet c (fun _ : Fin 1 => a)) :
    ∃ μ₀ μ₁ : L, T.1.2 = bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then μ₁ else μ₀) := by
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq h hB
  have e : σ = fun _ b => bif b then σ 0 true else σ 0 false := by
    funext j b
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b <;> rfl
  exact ⟨σ 0 false, σ 0 true, hσ.trans (congrArg (bandEnds _) e)⟩

end Param

/-! ### The labels of the boundary points of a stated tangle -/

section Labels

/-- The ends of a stated tangle with a given label consist of boundary points of its bands. -/
theorem StatedTangle.ends_subset_inter_boundary (T : StatedTangle I X L) (l : L) :
    T.1.2 l ⊆ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  intro p hp
  rw [← T.iUnion_ends_eq_inter_boundary]
  exact ⟨l, hp⟩

/-- **Every boundary point of a stated tangle has exactly one label.** -/
theorem StatedTangle.existsUnique_mem_ends (T : StatedTangle I X L) {p : S × ℝ}
    (hp : p ∈ T.1.1) (hb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : ∃! l, p ∈ T.1.2 l := by
  have hex : p ∈ {p | ∃ l, p ∈ T.1.2 l} := by
    rw [T.iUnion_ends_eq_inter_boundary]
    exact ⟨hp, hb⟩
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  rw [he] at hl hl'
  obtain ⟨e, rfl, hpe⟩ := mem_bandEnds_iff.1 hl
  obtain ⟨e', rfl, hpe'⟩ := mem_bandEnds_iff.1 hl'
  rw [h.eq_of_mem_endSegment (e := e) (e' := e') hpe hpe']

/-- **The label is constant on connected sets of boundary points.**  Two points of a connected
set of boundary points of the bands of a stated tangle lie on the same end, so they carry the
same label. -/
theorem StatedTangle.mem_ends_iff_of_isPreconnected [T2Space S] (T : StatedTangle I X L)
    {V : Set (S × ℝ)} (hV : IsPreconnected V)
    (hsub : V ⊆ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) {p q : S × ℝ} (hp : p ∈ V)
    (hq : q ∈ V) (l : L) : p ∈ T.1.2 l ↔ q ∈ T.1.2 l := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  rw [hB] at hsub
  rw [he]
  have key : ∀ {p q : S × ℝ}, p ∈ V → q ∈ V → p ∈ bandEnds a σ l → q ∈ bandEnds a σ l := by
    intro p q hp hq hl
    obtain ⟨e, hσ, hpe⟩ := mem_bandEnds_iff.1 hl
    exact mem_bandEnds_iff.2
      ⟨e, hσ, h.subset_endSegment_of_isPreconnected hV hsub hp hpe hq⟩
  exact ⟨key hp hq, key hq hp⟩

end Labels

/-! ### The arc across the strip -/

section Strip

variable {h₀ h₁ r : ℝ}

/-- **The states of the arc across the strip.**  A stated tangle of the thickened strip with the
same set of points as the arc across the strip from height `h₀` to height `h₁` is this arc with
some labels at its two ends. -/
theorem exists_eq_stripTangle_of_bands_eq (hr : 0 < r) (δ₀ δ₁ : L)
    (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
    (hT : T.1.1 = (stripTangle h₀ h₁ r hr δ₀ δ₁).1.1) :
    ∃ μ₀ μ₁ : L, T = stripTangle h₀ h₁ r hr μ₀ μ₁ := by
  obtain ⟨μ₀, μ₁, hμ⟩ := T.exists_labels_fin_one
    (isTangleParam_stripPath (h₀ := h₀) (h₁ := h₁) hr (fun i : Fin 0 => i.elim0)) hT
  exact ⟨μ₀, μ₁, Subtype.ext (Prod.ext hT hμ)⟩

/-- The arc across the strip determines the labels of its two ends. -/
theorem stripTangle_eq_stripTangle_iff (hr : 0 < r) (δ₀ δ₁ μ₀ μ₁ : L) :
    stripTangle h₀ h₁ r hr δ₀ δ₁ = stripTangle h₀ h₁ r hr μ₀ μ₁ ↔ δ₀ = μ₀ ∧ δ₁ = μ₁ := by
  constructor
  · intro h
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    constructor
    · have hm : (((⟨0, z0⟩, 0), h₀) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
          (stripTangle h₀ h₁ r hr δ₀ δ₁).1.2 δ₀ :=
        (mem_stripTangle_ends hr δ₀ δ₁ δ₀ _).2 ⟨rfl, Or.inl ⟨rfl, rfl, by simp [hr.le]⟩⟩
      rw [h, mem_stripTangle_ends] at hm
      rcases hm.2 with ⟨e, -, -⟩ | ⟨-, e, -⟩
      · exact e.symm
      · simp at e
    · have hm : (((⟨1, z1⟩, 0), h₁) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
          (stripTangle h₀ h₁ r hr δ₀ δ₁).1.2 δ₁ :=
        (mem_stripTangle_ends hr δ₀ δ₁ δ₁ _).2 ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hr.le]⟩⟩
      rw [h, mem_stripTangle_ends] at hm
      rcases hm.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
      · simp at e
      · exact e.symm
  · rintro ⟨rfl, rfl⟩
    rfl

end Strip

end Skein
