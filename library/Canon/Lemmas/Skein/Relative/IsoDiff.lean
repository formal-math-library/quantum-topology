/-
Relative framed links in the complement of a closed set.
-/
import Canon.Lemmas.Skein.Relative.Push

/-!
# Relative framed links in the complement of a closed set

Let `N` be a region of `W` and `c` a closed subset of `W`.  Away from `c` the region `N \ c` looks
like `N`: a point outside `c` lies on the boundary of `N \ c` exactly when it lies on the boundary
of `N`.  Hence the bands of a relative framed link of `N \ c` are the bands of a relative framed
link of `N` which miss `c`, and an isotopy of bands of `N \ c` is an isotopy of bands of `N` all
of whose links miss `c`.  No hypothesis on the framed points is needed.

## Main results

* `Skein.mem_regionBoundary_sdiff_iff`: the boundary of `N \ c` off the closed set `c`.
* `Skein.isRelLinkParam_diff_iff`, `Skein.isRelLink_diff_iff`: parametrisations and relative
  framed links of `N \ c`.
* `Skein.relBandIsotopic_diff_of_forall_disjoint`: a family of parametrisations of relative
  framed links of `N` which miss `c` is an isotopy of bands of `N \ c`.
* `Skein.Directed.RelBandIsotopic.diff_mono`: isotopies of bands of `N \ c` are isotopies of bands
  of `N \ c'` for a closed subset `c'` of `c`.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [ChartedSpace H W] in
/-- The interior of the complement of a closed set `c` in a set `N` is the interior of `N`
without `c`. -/
theorem interior_sdiff_of_isClosed {N c : Set W} (hc : IsClosed c) :
    interior (N \ c) = interior N \ c := by
  rw [sdiff_eq, interior_inter, hc.isOpen_compl.interior_eq, ← sdiff_eq]

/-- A point outside the closed set `c` lies on the boundary of the region `N \ c` exactly when
it lies on the boundary of `N`. -/
theorem mem_regionBoundary_sdiff_iff {N c : Set W} (hc : IsClosed c) {x : W} (hx : x ∉ c) :
    x ∈ regionBoundary I (N \ c) ↔ x ∈ regionBoundary I N := by
  have hcl : x ∈ closure (N \ c) ↔ x ∈ closure N :=
    ⟨fun h => closure_mono sdiff_subset h, fun h =>
      hc.isOpen_compl.closure_inter ⟨h, hx⟩⟩
  have hint : x ∈ interior (N \ c) ↔ x ∈ interior N := by
    rw [interior_sdiff_of_isClosed hc]
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  unfold regionBoundary frontier
  simp only [mem_union, mem_sdiff, mem_inter_iff, hcl, hint, hx, not_false_eq_true, and_true]

variable [T2Space W] [IsManifold I ∞ W] {N c : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- The bands of a relative framed link of the complement `N \ c` of a closed set `c` are the
bands of a relative framed link of `N` which miss `c`. -/
theorem isRelLinkParam_diff_iff (hc : IsClosed c) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} :
    IsRelLinkParam I (N \ c) ξ b a ↔
      IsRelLinkParam I N ξ b a ∧ Disjoint (bandSet b ∪ arcSet a) c := by
  have hint : interior (N \ c) = interior N \ c := interior_sdiff_of_isClosed hc
  constructor
  · rintro ⟨hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩
    refine ⟨⟨hb, fun i s t ht => ?_, hsm, hder, hemb, hba, fun j p hp => ?_, hend, hall⟩, ?_⟩
    · have := hbN i s t ht
      rw [hint] at this
      exact this.1
    · obtain ⟨h1, h2⟩ := haN j p hp
      exact ⟨h1.1, (mem_regionBoundary_sdiff_iff hc h1.2).symm.trans h2⟩
    · rw [disjoint_left]
      rintro x (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
      · have := hbN i s t ht
        rw [hint] at this
        exact this.2
      · exact (haN j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1.2
  · rintro ⟨⟨hb, hbN, hsm, hder, hemb, hba, haN, hend, hall⟩, hd⟩
    have hb' : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ c := fun i s t ht =>
      disjoint_left.1 hd (Or.inl ⟨i, s, t, ht, rfl⟩)
    have ha' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∉ c := fun j p hp =>
      disjoint_left.1 hd (Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩)
    refine ⟨hb, fun i s t ht => ?_, hsm, hder, hemb, hba, fun j p hp => ?_, hend, hall⟩
    · rw [hint]
      exact ⟨hbN i s t ht, hb' i s t ht⟩
    · obtain ⟨h1, h2⟩ := haN j p hp
      exact ⟨⟨h1, ha' j p hp⟩, (mem_regionBoundary_sdiff_iff hc (ha' j p hp)).trans h2⟩

/-- A relative framed link of the complement `N \ c` of a closed set `c` is a relative framed
link of `N` which misses `c`. -/
theorem isRelLink_diff_iff (hc : IsClosed c) {L : Set W} :
    Directed.IsRelLink I (N \ c) ξ L ↔ Directed.IsRelLink I N ξ L ∧ Disjoint L c := by
  constructor
  · rintro ⟨n, m, b, a, hp, rfl⟩
    exact ⟨⟨n, m, b, a, ((isRelLinkParam_diff_iff hc).1 hp).1, rfl⟩,
      ((isRelLinkParam_diff_iff hc).1 hp).2⟩
  · rintro ⟨⟨n, m, b, a, hp, rfl⟩, hd⟩
    exact ⟨n, m, b, a, (isRelLinkParam_diff_iff hc).2 ⟨hp, hd⟩, rfl⟩

/-- **Families which miss a closed set.**  A smooth one-parameter family of parametrisations of
relative framed links of `N`, all of which miss the closed set `c` for the times in `[0, 1]`, is
an isotopy of bands of the region `N \ c`. -/
theorem relBandIsotopic_diff_of_forall_disjoint (hc : IsClosed c) {n m : ℕ}
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) (a u))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (bandSet (b u) ∪ arcSet (a u)) c) :
    Directed.RelBandIsotopic I (N \ c) ξ (bandSet (b 0) ∪ arcSet (a 0))
      (bandSet (b 1) ∪ arcSet (a 1)) :=
  ⟨n, m, b, a, hb, ha, fun u hu => (isRelLinkParam_diff_iff hc).2 ⟨hp u hu, hd u hu⟩, rfl, rfl⟩

/-- An isotopy of bands of `N \ c` is an isotopy of bands of `N \ c'` for every closed subset
`c'` of the closed set `c`. -/
theorem Directed.RelBandIsotopic.diff_mono (hc : IsClosed c) {c' : Set W} (hc' : IsClosed c')
    (hcc : c' ⊆ c) {L L' : Set W} (h : Directed.RelBandIsotopic I (N \ c) ξ L L') :
    Directed.RelBandIsotopic I (N \ c') ξ L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  refine ⟨n, m, b, a, hb, ha, fun u hu => ?_, hL, hL'⟩
  obtain ⟨h1, h2⟩ := (isRelLinkParam_diff_iff hc).1 (hp u hu)
  exact (isRelLinkParam_diff_iff hc').2 ⟨h1, h2.mono_right hcc⟩

end Skein
