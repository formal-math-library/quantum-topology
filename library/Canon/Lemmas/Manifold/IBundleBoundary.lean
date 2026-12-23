/-
The boundary of the total space of a smooth bundle of intervals.
-/
import Canon.Lemmas.Manifold.IBundleTotalSpace
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# The boundary of a bundle of intervals

Let `p : M → F` and `s : F → M` form a smooth bundle of intervals with zero section
(`Manifold.IsIBundleWithZeroSection`).  The boundary of the total space `M` consists of the
fibres over the boundary of the base `F` and of the two end points of every fibre.  If every
component of `F` has boundary, then every point of the boundary of `M` can be joined, inside the
boundary of `M`, to the zero section over the boundary of `F`.

## Main results

* `Manifold.IsIBundleWithZeroSection.mem_boundary_iff_of_trivialization`: the boundary of the
  total space in a smooth local trivialisation.
* `Manifold.IsIBundleWithZeroSection.preimage_subset_boundary`: the fibre over a boundary point
  of the base lies in the boundary.
* `Manifold.IsIBundleWithZeroSection.exists_mem_connectedComponentIn_boundary`: every boundary
  point of the total space lies, inside the boundary, in the connected component of a point of
  the zero section over the boundary of the base.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Manifold.IsIBundleWithZeroSection

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- In a smooth local trivialisation of a bundle of intervals, the boundary points of the total
space are the points over the boundary of the base and the points at the levels `0` and `1`. -/
theorem mem_boundary_iff_of_trivialization {T : Trivialization unitInterval p}
    (hT : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ T T.source)
    (hTs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target) {x : M}
    (hx : x ∈ T.source) :
    x ∈ I.boundary M ↔ p x ∈ J.boundary F ∨ ((T x).2 : ℝ) = 0 ∨ ((T x).2 : ℝ) = 1 := by
  have hint := Skein.Fibred.isInteriorPoint_iff_of_trivialization hT hTs hx
  have hI : x ∈ I.boundary M ↔ ¬ I.IsInteriorPoint x := by
    rw [← ModelWithCorners.compl_interior]
    rfl
  have hJ : p x ∈ J.boundary F ↔ ¬ J.IsInteriorPoint (p x) := by
    rw [← ModelWithCorners.compl_interior]
    rfl
  rw [hI, hint, not_and_or, hJ]
  refine or_congr Iff.rfl ?_
  have ht := (T x).2.2
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact h ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
  · rintro (h | h) hmem
    · exact absurd h hmem.1.ne'
    · exact absurd h hmem.2.ne

/-- The fibre of a bundle of intervals over a boundary point of the base lies in the boundary of
the total space. -/
theorem preimage_subset_boundary (h : IsIBundleWithZeroSection I J p s) {y : F}
    (hy : y ∈ J.boundary F) : p ⁻¹' {y} ⊆ I.boundary M := by
  intro x hx
  have hx' : p x = y := hx
  obtain ⟨e, hxe, he, hes⟩ := h.exists_trivialization_mem_source x
  exact (mem_boundary_iff_of_trivialization he hes hxe).2 (Or.inl (hx' ▸ hy))

/-- **The boundary of a bundle of intervals reaches the zero section.**  If every component of
the base `F` meets the boundary of `F`, then every boundary point `w` of the total space lies,
inside the boundary of the total space, in the connected component of a point `s b` of the zero
section over a boundary point `b` of the base. -/
theorem exists_mem_connectedComponentIn_boundary [LocallyConnectedSpace F]
    (h : IsIBundleWithZeroSection I J p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ J.boundary F) {w : M}
    (hw : w ∈ I.boundary M) :
    ∃ b ∈ J.boundary F, s b ∈ connectedComponentIn (I.boundary M) w := by
  -- the base points all of whose boundary points in the fibre are joined to the zero section
  set S : Set F := {x | ∀ w : M, p w = x → w ∈ I.boundary M →
    ∃ b ∈ J.boundary F, s b ∈ connectedComponentIn (I.boundary M) w} with hS
  -- the fibre over a boundary point of the base is a connected subset of the boundary
  have hfib : ∀ y ∈ J.boundary F, y ∈ S := by
    intro y hy w hwy _
    have hsy : p (s y) = y := by
      obtain ⟨e, hb, -, -, hs⟩ := h y
      exact (hs y hb).1
    exact ⟨y, hy, (h.isConnected_fibre y).isPreconnected.subset_connectedComponentIn hwy
      (h.preimage_subset_boundary hy) hsy⟩
  -- over a connected set in a trivialisation, the two end levels are connected in the boundary
  have key : ∀ e : Trivialization unitInterval p,
      ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source →
      ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target →
      ∀ U : Set F, IsPreconnected U → U ⊆ e.baseSet → ∀ x ∈ U, ∀ x' ∈ U, x ∈ S → x' ∈ S := by
    intro e he hes U hU hUe x hx x' hx' hxS w' hw'x' hw'
    have hw's : w' ∈ e.source := e.mem_source.2 (hw'x' ▸ hUe hx')
    rcases (mem_boundary_iff_of_trivialization he hes hw's).1 hw' with hb | ht
    · exact hfib x' (hw'x' ▸ hb) w' hw'x' hw'
    · have hAt : U ×ˢ ({(e w').2} : Set unitInterval) ⊆ e.target :=
        fun q hq => e.mem_target.2 (hUe hq.1)
      have hAconn : IsPreconnected
          (e.toOpenPartialHomeomorph.symm '' (U ×ˢ ({(e w').2} : Set unitInterval))) :=
        (hU.prod isPreconnected_singleton).image _
          (e.toOpenPartialHomeomorph.continuousOn_symm.mono hAt)
      have hAb : e.toOpenPartialHomeomorph.symm '' (U ×ˢ ({(e w').2} : Set unitInterval)) ⊆
          I.boundary M := by
        rintro _ ⟨q, hq, rfl⟩
        have hqt : q ∈ e.target := hAt hq
        have hqs : e.toOpenPartialHomeomorph.symm q ∈ e.source :=
          e.toOpenPartialHomeomorph.map_target hqt
        refine (mem_boundary_iff_of_trivialization he hes hqs).2 (Or.inr ?_)
        have hq2 : q.2 = (e w').2 := hq.2
        have hinv : e (e.toOpenPartialHomeomorph.symm q) = q :=
          e.toOpenPartialHomeomorph.right_inv hqt
        rw [hinv, hq2]
        exact ht
      have hw₀A : e.toOpenPartialHomeomorph.symm (x, (e w').2) ∈
          e.toOpenPartialHomeomorph.symm '' (U ×ˢ ({(e w').2} : Set unitInterval)) :=
        ⟨(x, (e w').2), ⟨hx, rfl⟩, rfl⟩
      have hw'A : w' ∈
          e.toOpenPartialHomeomorph.symm '' (U ×ˢ ({(e w').2} : Set unitInterval)) := by
        refine ⟨(x', (e w').2), ⟨hx', rfl⟩, ?_⟩
        have h1 : (x', (e w').2) = e w' := by
          rw [← hw'x', ← e.coe_fst hw's]
        rw [h1]
        exact e.toOpenPartialHomeomorph.left_inv hw's
      have hw₀x : p (e.toOpenPartialHomeomorph.symm (x, (e w').2)) = x :=
        e.proj_symm_apply (hAt ⟨hx, rfl⟩)
      obtain ⟨b, hb, hsb⟩ := hxS _ hw₀x (hAb hw₀A)
      have hcc : w' ∈ connectedComponentIn (I.boundary M)
          (e.toOpenPartialHomeomorph.symm (x, (e w').2)) :=
        hAconn.subset_connectedComponentIn hw₀A hAb hw'A
      exact ⟨b, hb, connectedComponentIn_eq hcc ▸ hsb⟩
  -- membership in `S` is locally constant
  have hloc : ∀ x : F, ∃ U ∈ 𝓝 x, ∀ x' ∈ U, (x ∈ S ↔ x' ∈ S) := by
    intro x
    obtain ⟨e, hb, he, hes, -⟩ := h x
    obtain ⟨U, ⟨hUo, hxU, hUc⟩, hUsub⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (e.open_baseSet.mem_nhds hb)
    exact ⟨U, hUo.mem_nhds hxU, fun x' hx' =>
      ⟨key e he hes U hUc.isPreconnected hUsub x hxU x' hx',
        key e he hes U hUc.isPreconnected hUsub x' hx' x hxU⟩⟩
  have hSopen : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨U, hU, hUS⟩ := hloc x
    exact Filter.mem_of_superset hU fun x' hx' => (hUS x' hx').1 hx
  have hSclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨U, hU, hUS⟩ := hloc x
    exact Filter.mem_of_superset hU fun x' hx' hx'S => hx ((hUS x' hx').2 hx'S)
  obtain ⟨y, hy, hyb⟩ := hF (p w)
  have hclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  have hcomp : connectedComponent y ⊆ S := hclopen.connectedComponent_subset (hfib y hyb)
  have hpw : p w ∈ S := hcomp (connectedComponent_eq hy ▸ mem_connectedComponent)
  exact hpw w rfl hw

end Manifold.IsIBundleWithZeroSection
