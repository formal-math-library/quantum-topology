/-
A chord system off given discs on a surface of genus `g` with one boundary circle.
-/
import Canon.Lemmas.Surface.DiscTheoremBoundary
import Canon.Lemmas.Surface.DiscsOffCompact
import Canon.Lemmas.Surface.StandardCutChordSystem

/-!
# A chord system off given discs

Let `X` be a Hausdorff space of type `(g, 1, 0)`, a compact orientable surface of genus `g` with
one boundary circle, and let `W k`, `k < g`, and `D j`, `j < m`, be charts of `X` whose closed
unit discs are pairwise disjoint.  Then the charts `W k` carry a chord system whose arcs miss
the closed unit discs of the charts `D j`: `Surface.IsOfType.exists_chords_arcs_off_discs`.

The chord system is built on the standard surface cut by a half-space
(`Surface.StandardCut.exists_isChordSystem`).  Its discs and arcs form a compact set of planar
points of the model, which misses `m` further discs of the model
(`Surface.IsOfType.exists_discs_disjoint_of_isCompact`).  A homeomorphism of the model onto `X`
matches the `g + m` discs of the model with the given ones one by one
(`Surface.IsOfType.exists_homeomorph_image_ball`), and it carries the chord system to the charts
`W k`, the arcs to their images (`Surface.IsChordSystem.exists_of_homeomorph_arcs`), which miss
the images of the further discs: the closed unit discs of the `D j`.
-/

open Metric Set

namespace Surface

/-! ### Two systems of discs put together -/

/-- If the maps `W k` and the maps `D j` are open embeddings, so are the maps of the two families
put together. -/
private theorem isOpenEmbedding_append {X : Type*} [TopologicalSpace X] {g m : ℕ}
    {W : Fin g → EuclideanSpace ℝ (Fin 2) → X} {D : Fin m → EuclideanSpace ℝ (Fin 2) → X}
    (hW : ∀ k, Topology.IsOpenEmbedding (W k)) (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (i : Fin (g + m)) : Topology.IsOpenEmbedding (Fin.append W D i) := by
  induction i using Fin.addCases with
  | left k => simpa only [Fin.append_left] using hW k
  | right j => simpa only [Fin.append_right] using hD j

/-- If the images of a set `s` under the maps `W k` are pairwise disjoint, its images under the
maps `D j` are pairwise disjoint, and every image of the first kind is disjoint from every
image of the second kind, then the images of `s` under the maps of the two families put together
are pairwise disjoint. -/
private theorem pairwise_disjoint_image_append {X : Type*} {g m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin 2))}
    {W : Fin g → EuclideanSpace ℝ (Fin 2) → X} {D : Fin m → EuclideanSpace ℝ (Fin 2) → X}
    (hWW : Pairwise fun k l => Disjoint (W k '' s) (W l '' s))
    (hDD : Pairwise fun i j => Disjoint (D i '' s) (D j '' s))
    (hWD : ∀ k j, Disjoint (W k '' s) (D j '' s)) :
    Pairwise fun i j => Disjoint (Fin.append W D i '' s) (Fin.append W D j '' s) := by
  intro i j hij
  induction i using Fin.addCases with
  | left k =>
    induction j using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact hWW fun e => hij (by rw [e])
    | right j =>
      simp only [Fin.append_left, Fin.append_right]
      exact hWD k j
  | right i =>
    induction j using Fin.addCases with
    | left l =>
      simp only [Fin.append_left, Fin.append_right]
      exact (hWD l i).symm
    | right j =>
      simp only [Fin.append_right]
      exact hDD fun e => hij (by rw [e])

/-! ### A chord system off given discs, on a surface with one boundary circle -/

/-- Let `X` be a Hausdorff space of type `(g, 1, 0)`, and let `W k`, `k < g`, and
`D j`, `j < m`, be open embeddings of the plane into `X` whose closed unit discs are pairwise
disjoint.  Then the charts `W k` carry a chord system whose arcs miss the closed unit discs of
the `D j`. -/
theorem IsOfType.exists_chords_arcs_off_discs {X : Type*} [TopologicalSpace X] [T2Space X]
    {g m : ℕ} (h : IsOfType X g 1 0) (W : Fin g → EuclideanSpace ℝ (Fin 2) → X)
    (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (D : Fin m → EuclideanSpace ℝ (Fin 2) → X) (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hWW : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1))
    (hDD : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hWD : ∀ k j, Disjoint (W k '' closedBall 0 1) (D j '' closedBall 0 1)) :
    ∃ P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ k i, ‖P k i‖ = 1) ∧ (∀ k, Function.Injective (P k)) ∧
      (∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
        AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t) ∧
      ∃ (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1))),
        IsChordSystem W (fun k => (hW k).continuous) P ca cb ∧
        (∀ k t j, ca k t ∉ D j '' closedBall 0 1) ∧ (∀ k t j, cb k t ∉ D j '' closedBall 0 1) := by
  -- a chord system on the model surface
  obtain ⟨W₀, hW₀, hdisj₀, ca₀, cb₀, hsys⟩ := StandardCut.exists_isChordSystem g
  obtain ⟨hpa, hpb, -⟩ := hsys.1
  -- its discs and arcs form a compact set of planar points
  set K : Set ↥(StandardCut.carrier g) :=
    (⋃ k, W₀ k '' closedBall 0 1) ∪ ((⋃ k, range (ca₀ k)) ∪ ⋃ k, range (cb₀ k))
  have hK : IsCompact K :=
    (isCompact_iUnion fun k => (isCompact_closedBall 0 1).image (hW₀ k).continuous).union
      ((isCompact_iUnion fun k => isCompact_range (ca₀ k).continuous).union
        (isCompact_iUnion fun k => isCompact_range (cb₀ k).continuous))
  have hKpl : ∀ x ∈ K, IsPlanarAt x := by
    rintro x (hx | hx | hx)
    · obtain ⟨k, v, -, rfl⟩ := mem_iUnion.1 hx
      exact IsPlanarAt.map (hW₀ k) (isPlanarAt_euclideanSpace v)
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      exact hpa k t
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
      exact hpb k t
  -- `m` further discs of the model off this compact set
  obtain ⟨E, hE, hEE, hEK⟩ := IsOfType.exists_discs_disjoint_of_isCompact (n := 0)
    (StandardCut.isOfType_carrier g) hK hKpl m
  have hWE : ∀ k j, Disjoint (W₀ k '' closedBall 0 1) (E j '' closedBall 0 1) := fun k j =>
    ((hEK j).mono_right (subset_union_of_subset_left
      (subset_iUnion (fun k => W₀ k '' closedBall 0 1) k) _)).symm
  -- a homeomorphism of the model onto `X` that matches the `g + m` discs one by one
  obtain ⟨Θ, hΘ⟩ := IsOfType.exists_homeomorph_image_ball (StandardCut.isOfType_carrier g) h
    (W := Fin.append W₀ E) (W' := Fin.append W D) (isOpenEmbedding_append hW₀ hE)
    (isOpenEmbedding_append hW hD) (pairwise_disjoint_image_append hdisj₀ hEE hWE)
    (pairwise_disjoint_image_append hWW hDD hWD)
  have hΘW : ∀ k, Θ '' (W₀ k '' ball 0 1) = W k '' ball 0 1 := fun k => by
    simpa only [Fin.append_left] using hΘ (Fin.castAdd m k)
  have hΘE : ∀ j, Θ '' (E j '' closedBall 0 1) = D j '' closedBall 0 1 := fun j =>
    image_image_closedBall_of_image_image_ball Θ (hE j).continuous (hD j).continuous
      (by simpa only [Fin.append_right] using hΘ (Fin.natAdd g j))
  -- the chord system carried to `X`, with its arcs
  obtain ⟨P, h1, h2, h3, ca, cb, hsys', hca, hcb⟩ :=
    IsChordSystem.exists_of_homeomorph_arcs hW₀ hW Θ hΘW hsys
  refine ⟨P, h1, h2, h3, ca, cb, hsys', fun k t j hmem => ?_, fun k t j hmem => ?_⟩
  · obtain ⟨t', ht'⟩ := hca k t
    rw [ht', ← hΘE j] at hmem
    obtain ⟨y, hy, e⟩ := hmem
    have hy' : ca₀ k t' ∈ E j '' closedBall 0 1 := Θ.injective e ▸ hy
    exact disjoint_left.1 (hEK j) hy' (Or.inr (Or.inl (mem_iUnion.2 ⟨k, t', rfl⟩)))
  · obtain ⟨t', ht'⟩ := hcb k t
    rw [ht', ← hΘE j] at hmem
    obtain ⟨y, hy, e⟩ := hmem
    have hy' : cb₀ k t' ∈ E j '' closedBall 0 1 := Θ.injective e ▸ hy
    exact disjoint_left.1 (hEK j) hy' (Or.inr (Or.inr (mem_iUnion.2 ⟨k, t', rfl⟩)))

end Surface
