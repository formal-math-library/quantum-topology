/-
Finite families of disjoint cuts of a surface as one wall.
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Several cuts as one wall

A surface is cut along several disjoint curves at once, for example along the interior edges of
an ideal triangulation, or along the two images of the seam when two edges are glued.  The
tangles that can be cut are those that are vertically transverse to all the curves at once
(`Skein.StatedTangle.IsJointlyVerticallyTransverse`), while the presentation of the stated skein
module by tangles in good position is stated for one wall curve
(`Skein.StatedTangle.IsWallTransverse`).  This file joins the two: the union of a finite family
of pairwise disjoint wall curves is a wall curve, its connected components are the members of
the family, and transversality to the wall over the union is joint vertical transversality to
the family.

## Main results

* `Skein.IsTransverseAtB.of_inter_eq`: transversal crossing depends only on the germ of the set
  which is crossed.
* `Skein.exists_mem_nhds_iUnion_inter_eq`: near a point of a member, the union of the family is
  this member.
* `Skein.connectedComponentIn_iUnion_eq_of_isPreconnected`: the components of the union.
* `Skein.IsWallCurve.iUnion`: the union of the family is a wall curve.
* `Skein.isVerticalCrossing_iUnion_iff`: a band crosses the union vertically at a point over a
  member exactly when it crosses the member so.
* `Skein.StatedTangle.isWallTransverse_iUnion_iff`: transversality to the wall over the union
  is joint vertical transversality to the family.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Transversal crossing is a local property of the set which is crossed: if two sets coincide
on a neighbourhood of the point of the curve, a curve which crosses the first transversally
there crosses the second transversally. -/
theorem IsTransverseAtB.of_inter_eq {c c' : Set S} {γ : ℝ → S} {t : ℝ}
    (h : IsTransverseAtB I c γ t) {V : Set S} (hV : V ∈ 𝓝 (γ t)) (hc : c ∩ V = c' ∩ V) :
    IsTransverseAtB I c' γ t := by
  obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  refine ⟨U ∩ V, Filter.inter_mem hU hV, φ, hφ.mono inter_subset_left, ?_, d, hd, hder⟩
  ext z
  constructor
  · rintro ⟨hz, hzU, hzV⟩
    have h1 : z ∈ c ∩ V := hc ▸ ⟨hz, hzV⟩
    have h2 : z ∈ {z ∈ U | φ z = 0} := hcU ▸ ⟨h1.1, hzU⟩
    exact ⟨⟨hzU, hzV⟩, h2.2⟩
  · rintro ⟨⟨hzU, hzV⟩, hz⟩
    have h1 : z ∈ c ∩ U := hcU ▸ (⟨hzU, hz⟩ : z ∈ {z ∈ U | φ z = 0})
    have h2 : z ∈ c' ∩ V := hc ▸ ⟨h1.1, hzV⟩
    exact ⟨h2.1, hzU, hzV⟩

section Family

variable {ι : Type*} [Finite ι] {c : ι → Set S}

/-- Near a point of one member of a finite family of pairwise disjoint closed sets, the union of
the family is this member. -/
theorem exists_mem_nhds_iUnion_inter_eq (hcl : ∀ k, IsClosed (c k))
    (hdis : Pairwise (Function.onFun Disjoint c)) {k : ι} {x : S} (hx : x ∈ c k) :
    ∃ V ∈ 𝓝 x, (⋃ j, c j) ∩ V = c k ∩ V := by
  have hrest : IsClosed (⋃ j : {j // j ≠ k}, c j) := isClosed_iUnion_of_finite fun j => hcl j
  refine ⟨(⋃ j : {j // j ≠ k}, c j)ᶜ, hrest.isOpen_compl.mem_nhds ?_, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro j hxj
    exact disjoint_left.1 (hdis j.2) hxj hx
  · ext z
    constructor
    · rintro ⟨hz, hzV⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_cases hjk : j = k
      · exact ⟨hjk ▸ hj, hzV⟩
      · exact absurd (mem_iUnion.2 ⟨⟨j, hjk⟩, hj⟩) hzV
    · rintro ⟨hz, hzV⟩
      exact ⟨mem_iUnion.2 ⟨k, hz⟩, hzV⟩

/-- The connected component of a point in the union of a finite family of pairwise disjoint
closed preconnected sets is the member of the family which contains the point. -/
theorem connectedComponentIn_iUnion_eq_of_isPreconnected (hcl : ∀ k, IsClosed (c k))
    (hdis : Pairwise (Function.onFun Disjoint c)) (hconn : ∀ k, IsPreconnected (c k)) {k : ι}
    {x : S} (hx : x ∈ c k) : connectedComponentIn (⋃ j, c j) x = c k := by
  have hxU : x ∈ ⋃ j, c j := mem_iUnion.2 ⟨k, hx⟩
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_of_subset_iUnion_of_pairwise_disjoint hcl hdis
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hxU, hx⟩)
    ((hconn k).subset_connectedComponentIn hx (subset_iUnion c k))

/-- The union of a finite family of pairwise disjoint wall curves is a wall curve. -/
theorem IsWallCurve.iUnion (h : ∀ k, IsWallCurve I (c k))
    (hdis : Pairwise (Function.onFun Disjoint c)) : IsWallCurve I (⋃ k, c k) := by
  refine ⟨isClosed_iUnion_of_finite fun k => (h k).isClosed, ?_, ?_⟩
  · rw [disjoint_iUnion_left]
    exact fun k => (h k).disjoint_boundary
  · intro x hx
    obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
    obtain ⟨U, hU, φ, hφ, hcU, hd⟩ := (h k).2.2 x hxk
    obtain ⟨V, hV, hVeq⟩ := exists_mem_nhds_iUnion_inter_eq (fun k => (h k).isClosed) hdis hxk
    have heq : (⋃ j, c j) ∩ (U ∩ V) = c k ∩ (U ∩ V) := by
      rw [inter_comm U V, ← inter_assoc, ← inter_assoc, hVeq]
    refine ⟨U ∩ V, Filter.inter_mem hU hV, φ, hφ.mono inter_subset_left, ?_, ?_⟩
    · rw [heq]
      ext z
      constructor
      · rintro ⟨hz, hzU, hzV⟩
        have h2 : z ∈ {z ∈ U | φ z = 0} := hcU ▸ ⟨hz, hzU⟩
        exact ⟨⟨hzU, hzV⟩, h2.2⟩
      · rintro ⟨⟨hzU, hzV⟩, hz⟩
        have h1 : z ∈ c k ∩ U := hcU ▸ (⟨hzU, hz⟩ : z ∈ {z ∈ U | φ z = 0})
        exact ⟨h1.1, hzU, hzV⟩
    · intro z hz
      rw [heq] at hz
      exact hd z ⟨hz.1, hz.2.1⟩

/-- A band crosses the union of a finite family of pairwise disjoint closed sets vertically and
transversally at a point over one member of the family exactly when it crosses this member
so. -/
theorem isVerticalCrossing_iUnion_iff (hcl : ∀ k, IsClosed (c k))
    (hdis : Pairwise (Function.onFun Disjoint c)) {k : ι} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hp : (b p).1 ∈ c k) :
    IsVerticalCrossing I (⋃ j, c j) b p ↔ IsVerticalCrossing I (c k) b p := by
  obtain ⟨V, hV, hVeq⟩ := exists_mem_nhds_iUnion_inter_eq hcl hdis hp
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃.of_inter_eq hV hVeq⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃.of_inter_eq hV hVeq.symm⟩

variable [IsManifold I ∞ S]

/-- **Several cuts as one wall.**  For a finite family of pairwise disjoint closed connected
subsets of the surface, a stated tangle is transverse to the wall over their union exactly when
it is jointly vertically transverse to the family: one parametrisation crosses every member
vertically and transversally, and heights are distinct over each member. -/
theorem StatedTangle.isWallTransverse_iUnion_iff (hcl : ∀ k, IsClosed (c k))
    (hdis : Pairwise (Function.onFun Disjoint c)) (hconn : ∀ k, IsPreconnected (c k))
    (T : StatedSurfaceTangle I S) :
    T.IsWallTransverse (⋃ k, c k) ↔ T.IsJointlyVerticallyTransverse c := by
  constructor
  · rintro ⟨n, m, cl, a, σ, hp, hT, h₁, h₂, h₃⟩
    refine ⟨n, m, cl, a, σ, hp, hT, fun k => ⟨fun i p hp2 hk => ?_, fun j p hpr hk => ?_,
      fun p hpT q hqT hpk hqk heq => ?_⟩⟩
    · exact (isVerticalCrossing_iUnion_iff hcl hdis hk).1
        (h₁ i p hp2 (mem_iUnion.2 ⟨k, hk⟩))
    · exact (isVerticalCrossing_iUnion_iff hcl hdis hk).1
        (h₂ j p hpr (mem_iUnion.2 ⟨k, hk⟩))
    · refine h₃ p hpT q hqT (mem_iUnion.2 ⟨k, hpk⟩) (mem_iUnion.2 ⟨k, hqk⟩) ?_ heq
      rw [connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hpk,
        connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hqk]
  · rintro ⟨n, m, cl, a, σ, hp, hT, h⟩
    refine ⟨n, m, cl, a, σ, hp, hT, fun i p hp2 hU => ?_, fun j p hpr hU => ?_,
      fun p hpT q hqT hpU hqU hcomp heq => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      exact (isVerticalCrossing_iUnion_iff hcl hdis hk).2 ((h k).1 i p hp2 hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      exact (isVerticalCrossing_iUnion_iff hcl hdis hk).2 ((h k).2.1 j p hpr hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hpU
      obtain ⟨k', hk'⟩ := mem_iUnion.1 hqU
      rw [connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hk,
        connectedComponentIn_iUnion_eq_of_isPreconnected hcl hdis hconn hk'] at hcomp
      exact (h k).2.2 p hpT q hqT hk (hcomp ▸ hk') heq

end Family

end Skein
