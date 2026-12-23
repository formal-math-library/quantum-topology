/-
A surface with a connected double around it is one-sided.
-/
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.Manifold3.SurfaceCounterexamples
import Canon.Manifold3.TubularBoundary

/-!
# One-sided surfaces and their doubles

The boundary `D` of a tubular neighbourhood of a surface `S` covers `S` twice.  If `D` is compact
and connected, then every thin neighbourhood stays connected when `S` is taken out, and
`S` has one side only.

## Main results

* `TopManifold.IsProperSubmanifold.of_forall_openPartialHomeomorph`: being a proper submanifold is a
  local matter.
* `Manifold3.IsTubularBoundary.not_isTwoSided`: a surface with a compact connected double is
  one-sided.
-/

open Set Topology unitInterval

namespace TopManifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A closed subset that near each of its points is carried onto a proper submanifold by a partial
homeomorphism of the ambient spaces is a proper submanifold. -/
theorem IsProperSubmanifold.of_forall_openPartialHomeomorph {n k : ℕ} [NeZero n] {S : Set M}
    {S' : Set M'} (h : IsProperSubmanifold n k S') (hS : IsClosed S)
    (hloc : ∀ x ∈ S, ∃ e : OpenPartialHomeomorph M M', x ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ S ↔ e y ∈ S') : IsProperSubmanifold n k S := by
  refine ⟨h.1, hS, fun x hx => ?_⟩
  obtain ⟨e, hxe, he⟩ := hloc x hx
  exact (h.2.2 (e x) ((he x hxe).1 hx)).imp (HasFlatChartAt.of_openPartialHomeomorph e hxe he)
    (HasBoundaryChartAt.of_openPartialHomeomorph e hxe he)

end TopManifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **A surface with a compact connected double is one-sided.**  A thin neighbourhood of the surface
without the surface itself is the image of the double times an interval, so it is connected. -/
theorem IsTubularBoundary.not_isTwoSided {S D : Set M} (h : IsTubularBoundary S D)
    (hDc : IsCompact D) (hD : IsConnected D) : ¬ IsTwoSided S := by
  obtain ⟨τ, h, -, -, hh, hcl, h1, hinj, hS, hfr, -⟩ := h
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have : ConnectedSpace D := isConnected_iff_connectedSpace.1 hD
  have hSi : S ⊆ interior (range h) := by
    rw [← hS]
    rintro _ ⟨x, rfl⟩
    by_contra hn
    have h2 : h (x, 0) ∈ frontier (range h) := ⟨subset_closure (mem_range_self _), hn⟩
    rw [hfr] at h2
    exact zero_ne_one ((hinj x ⟨_, h2⟩ 0 1).1 (h1 ⟨_, h2⟩).symm).1
  obtain ⟨x₀⟩ : Nonempty D := hD.nonempty.to_subtype
  refine not_isTwoSidedRel_of_forall_exists_isPreconnected_diff (hS ▸ ⟨_, mem_range_self x₀⟩)
    fun W hW => ?_
  -- the segments stay in `W` for a short time
  have hpre : IsOpen (h ⁻¹' interior W) := isOpen_interior.preimage hh
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := D))
    (isCompact_singleton (x := (0 : I))) hpre (by
      rintro ⟨x, s⟩ ⟨-, rfl⟩
      exact subset_interior_iff_mem_nhdsSet.2 hW (hS ▸ mem_range_self x))
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : I, 0 < ε ∧ Iio ε ⊆ V :=
    nhds_bot_basis.mem_iff.1 (hV.mem_nhds (h0 rfl))
  refine ⟨h '' (univ ×ˢ Iio ε), ?_, ?_, ?_⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨interior (range h) \ h '' (univ ×ˢ Ici ε),
      isOpen_interior.sdiff (hcl _ (isClosed_univ.prod isClosed_Ici)), ?_, ?_⟩
    · rw [← hS]
      rintro _ ⟨x, rfl⟩
      refine ⟨hSi (hS ▸ mem_range_self x), ?_⟩
      rintro ⟨⟨y, s⟩, ⟨-, hs⟩, hys⟩
      rw [← ((hinj x y 0 s).1 hys.symm).1] at hs
      exact absurd hε (not_lt.2 hs)
    · rintro m ⟨hm, hm'⟩
      obtain ⟨⟨y, s⟩, rfl⟩ := interior_subset hm
      have hs : s < ε := not_le.1 fun hs => hm' ⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩
      exact ⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩
  · rintro _ ⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩
    exact interior_subset (hUV ⟨hU (mem_univ y), hεV hs⟩)
  · have h2 : h '' (univ ×ˢ Iio ε) \ S = h '' (univ ×ˢ Ioo 0 ε) := by
      rw [← hS]
      ext m
      constructor
      · rintro ⟨⟨⟨y, s⟩, ⟨-, hs⟩, rfl⟩, hm⟩
        refine ⟨(y, s), ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 ?_, hs⟩, rfl⟩
        rintro rfl
        exact hm ⟨y, rfl⟩
      · rintro ⟨⟨y, s⟩, ⟨-, hs0, hs⟩, rfl⟩
        refine ⟨⟨(y, s), ⟨mem_univ _, hs⟩, rfl⟩, ?_⟩
        rintro ⟨x, hx⟩
        exact hs0.ne ((hinj x y 0 s).1 hx).1
    rw [h2]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ hh.continuousOn

end Manifold3
