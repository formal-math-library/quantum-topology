/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Position
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Transverse cores meet the wall finitely often

The cores of a germ of a tangle which cross a closed wall `W` transversally have finitely many
wall points.  For every component the parameters in `[0, 1]` of the wall points form a closed
set, because the wall is closed and the core is continuous, and each of them is isolated: in a
wall chart the wall is the line `x = 0`, and the first coordinate of the shadow of the core has
a zero with nonzero derivative there.  A wall point of an arc is never one of its two ends,
because the domain of a wall chart lies in the interior of the surface.

## Main results

* `Skein.KRel.IsWallChart.isInteriorPoint`: the domain of the base chart of a wall chart lies in
  the interior of the surface.
* `Skein.KRel.IsTangleGerm.continuousOn_core`: the cores of a germ of a tangle are continuous on
  their parameters.
* `Skein.KRel.IsCoreTransverse.eventually_notMem_wall`: wall points of transverse cores are
  isolated.
* `Skein.KRel.IsCoreTransverse.finite_wallParams`: transverse cores have finitely many wall
  points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W X : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The domain of the base chart of a wall chart lies in the interior of the surface. -/
theorem IsWallChart.isInteriorPoint {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {x : S}
    (hx : x ∈ e.source) : I.IsInteriorPoint x := by
  have h1 : (ψ !₂[e x 0, e x 1, 0]).1 = x := by
    have h2 : (!₂[(!₂[e x 0, e x 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[e x 0, e x 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = e x := by
      ext i
      fin_cases i <;> simp
    rw [hψ.isFibreChart.proj, h2, e.left_inv hx]
  rw [← h1]
  exact isInteriorPoint_prod_real_iff.1 (hψ.isFibreChart.isInteriorPoint _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The cores of a germ of a tangle are continuous on their parameters. -/
theorem IsTangleGerm.continuousOn_core (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) :
    ContinuousOn (core c a k) (coreDom (n := n) (m := m) k) := by
  rcases k with i | j
  · exact ((hg.closed.1 i).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  · exact (hg.contMDiffOn j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, mem_univ _⟩

/-- A point of the core of an arc which lies over the domain of a wall chart is not an end of
the arc. -/
theorem IsWallChart.mem_Ioo_of_arc_mem_source
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {j : Fin m} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hsrc : (a j (t, 0)).1 ∈ e.source) : t ∈ Ioo (0 : ℝ) 1 := by
  have hint : (a j (t, 0)).1 ∈ I.interior S := hψ.isInteriorPoint hsrc
  have hnb : a j (t, 0) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun hb =>
    (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hint, TangleStack.mem_boundary_prod_real_iff.1 hb⟩
  have h01 : ¬(t = 0 ∨ t = 1) := fun h => hnb ((hg.mem_boundary_iff j t ht 0).2 h)
  exact ⟨lt_of_le_of_ne ht.1 fun h => h01 (Or.inl h.symm),
    lt_of_le_of_ne ht.2 fun h => h01 (Or.inr h)⟩

/-- A parameter of a core of a germ of a tangle whose point lies over the domain of a wall chart
is an interior parameter: a wall chart does not reach the ends of the arcs. -/
theorem IsWallChart.mem_interior_coreDom {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source) :
    s ∈ interior (coreDom (n := n) (m := m) k) := by
  rcases k with i | j
  · rw [coreDom_inl, interior_univ]
    exact mem_univ s
  · rw [coreDom_inr, interior_Icc]
    exact hψ.mem_Ioo_of_arc_mem_source hg hs hsrc

/-- The core of a component of a germ of a tangle is continuous at a parameter whose point lies
over the domain of a wall chart. -/
theorem IsWallChart.continuousAt_core {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hsrc : (core c a k s).1 ∈ e.source) :
    ContinuousAt (core c a k) s := by
  rcases k with i | j
  · exact (hg.continuousOn_core (Sum.inl i)).continuousAt univ_mem
  · have h := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
    exact (hg.continuousOn_core (Sum.inr j)).continuousAt (Icc_mem_nhds h.1 h.2)

/-- **Wall points of transverse cores are isolated.**  Near a wall point of a core which crosses
the wall transversally, the other points of the core are off the wall. -/
theorem IsCoreTransverse.eventually_notMem_wall
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hg : IsTangleGerm I X c a)
    (h : IsCoreTransverse o W c a) {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) (hW : (core c a k s).1 ∈ W) :
    ∀ᶠ s' in 𝓝[≠] s, (core c a k s').1 ∉ W := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW
  have h0 : e (core c a k s).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW
  have hd := h e ψ hψ k s hs hsrc h0
  have hne : ∀ᶠ s' in 𝓝[≠] s, e (core c a k s').1 0 ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd
  have hmem : ∀ᶠ s' in 𝓝[≠] s, (core c a k s').1 ∈ e.source :=
    ((continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)).eventually
      (e.open_source.mem_nhds hsrc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, hmem] with s' hs' hsrc' hW'
  exact hs' ((hψ.mem_wall_iff _ hsrc').1 hW')

/-- The parameters in `[0, 1]` are parameters of every component. -/
theorem Icc_subset_coreDom (k : Fin n ⊕ Fin m) :
    Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := by
  rcases k with i | j
  · exact subset_univ _
  · exact Subset.rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The parameters in `[0, 1]` of the wall points of one core of a germ of a tangle form a
compact set, for a closed wall. -/
theorem IsTangleGerm.isCompact_setOf_core_mem_wall (hW : IsClosed W)
    (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) :
    IsCompact (Icc (0 : ℝ) 1 ∩ (fun s => (core c a k s).1) ⁻¹' W) := by
  have hcont : ContinuousOn (fun s => (core c a k s).1) (Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn ((hg.continuousOn_core k).mono (Icc_subset_coreDom k))
  exact isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc hW)
    inter_subset_left

/-- **Transverse cores meet the wall finitely often.**  The cores of a germ of a tangle which
cross a closed wall transversally have finitely many wall points. -/
theorem IsCoreTransverse.finite_wallParams (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) (hg : IsTangleGerm I X c a)
    (h : IsCoreTransverse o W c a) : (wallParams W c a).Finite := by
  have hfin : ∀ k : Fin n ⊕ Fin m,
      (Icc (0 : ℝ) 1 ∩ (fun s => (core c a k s).1) ⁻¹' W).Finite := by
    intro k
    refine (hg.isCompact_setOf_core_mem_wall hW k).finite
      (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
    rw [inf_principal_eq_bot]
    filter_upwards [h.eventually_notMem_wall hchart hg (Icc_subset_coreDom k hs.1) hs.2]
      with s' hs' hmem
    exact hs' hmem.2
  refine (finite_iUnion fun k => (hfin k).image fun s => (k, s)).subset ?_
  rintro ⟨k, s⟩ hx
  exact mem_iUnion.2 ⟨k, s, ⟨hx.1, hx.2.2⟩, rfl⟩

end Skein.KRel
