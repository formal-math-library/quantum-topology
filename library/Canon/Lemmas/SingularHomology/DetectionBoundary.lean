import Canon.Lemmas.SingularHomology.DetectionConvex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local homology at the boundary of a manifold, and propagation along a connected space

Let `Y` be a Hausdorff space with charts in the closed half space of `ℝⁿ`: open embeddings of open
subsets of `Y` into `EuclideanHalfSpace n`.  This file proves the part of the detection theorem
for top-degree homology (Hatcher, Lemma 3.27, with coefficients and for manifolds with boundary)
which concerns the boundary, and the connectedness argument which ends its proof.

## Main results

* `AlgebraicTopology.relativeHomology.isZero_compl_of_convex_of_boundary`: for a compact convex
  subset `K` of a chart which meets the boundary hyperplane, with corresponding subset `A` of
  `Y`, the groups `H_i(Y, Y ∖ A; R)` vanish in all degrees.
* `AlgebraicTopology.relativeHomology.isZero_compl_singleton_of_boundary`,
  `AlgebraicTopology.exists_mem_nhds_isZero_compl_of_boundary`: the local homology at a boundary
  point vanishes, and so does the homology relative to the complement of a small half ball
  about it.
* `AlgebraicTopology.forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds`:
  on a preconnected space with locally injective restriction maps, a class of `H_n(Y; R)` which
  dies in one local group `H_n(Y, Y ∖ x; R)` dies in all of them.
* `AlgebraicTopology.eq_zero_of_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds`:
  if moreover the classes of `H_n(Y; R)` are detected by the local groups, such a class is zero.
* `AlgebraicTopology.subsingleton_homology_univ_of_isZero_compl_singleton`: under the same
  hypotheses `H_n(Y; R)` vanishes as soon as one local group vanishes.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

section Propagation

/-- The map from the homology of a subspace `A` to the homology relative to `B'` is the map to the
homology relative to a smaller subset `B`, followed by the map induced by the inclusion of
pairs. -/
theorem relativeHomology.fromAbsolute_comp_map_id {A B B' : Set Y} (h : B ⊆ A) (h' : B' ⊆ A)
    (hA : Set.MapsTo (ContinuousMap.id Y) A A) (hB : Set.MapsTo (ContinuousMap.id Y) B B')
    (n : ℕ) :
    relativeHomology.fromAbsolute R A B h n ≫
        relativeHomology.map R (ContinuousMap.id Y) h h' hA hB n =
      relativeHomology.fromAbsolute R A B' h' n := by
  rw [relativeHomology.fromAbsolute_naturality]
  have h1 : singularChainMap R (restrictPair (ContinuousMap.id Y) hA) = 𝟙 _ :=
    singularChainMap_id R
  rw [h1, HomologicalComplex.homologyMap_id, Category.id_comp]

/-- **Propagation of vanishing along a connected space.**  Let `Y` be a preconnected space such
that every point has a neighbourhood `A` for which the maps `H_n(Y, Y ∖ A; R) → H_n(Y, Y ∖ y'; R)`,
`y' ∈ A`, are all injective.  Then a class of `H_n(Y; R)` whose image in one local group
`H_n(Y, Y ∖ x; R)` vanishes has vanishing image in every local group `H_n(Y, Y ∖ y; R)`: the set of
points where the class dies is open and closed. -/
theorem forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds
    [PreconnectedSpace Y] {n : ℕ}
    (hloc : ∀ y : Y, ∃ A ∈ 𝓝 y, ∀ w : relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) n,
      ∀ y' ∈ A, ∀ hm : Set.MapsTo (ContinuousMap.id Y) Aᶜ {y'}ᶜ,
        (relativeHomology.map R (ContinuousMap.id Y) (subset_univ Aᶜ) (subset_univ {y'}ᶜ)
          (mapsTo_univ _ _) hm n).hom w = 0 → w = 0)
    (x : Y) (z : (singularChainComplexB R (univ : Set Y)).homology n)
    (hz : (relativeHomology.fromAbsolute R (univ : Set Y) {x}ᶜ (subset_univ _) n).hom z = 0)
    (y : Y) :
    (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0 := by
  -- near every point the class dies everywhere or nowhere
  have key : ∀ y : Y, ∃ A ∈ 𝓝 y, ∀ y' ∈ A, ∀ y'' ∈ A,
      (relativeHomology.fromAbsolute R (univ : Set Y) {y'}ᶜ (subset_univ _) n).hom z = 0 →
        (relativeHomology.fromAbsolute R (univ : Set Y) {y''}ᶜ (subset_univ _) n).hom z = 0 := by
    intro y
    obtain ⟨A, hA, hinj⟩ := hloc y
    refine ⟨A, hA, fun y' hy' y'' hy'' h0 => ?_⟩
    have hm : ∀ a ∈ A, Set.MapsTo (ContinuousMap.id Y) Aᶜ {a}ᶜ := fun a ha b hb hba =>
      hb ((show b = a from hba) ▸ ha)
    have hres : ∀ a (ha : a ∈ A),
        (relativeHomology.map R (ContinuousMap.id Y) (subset_univ Aᶜ) (subset_univ {a}ᶜ)
          (mapsTo_univ _ _) (hm a ha) n).hom
            ((relativeHomology.fromAbsolute R (univ : Set Y) Aᶜ (subset_univ _) n).hom z) =
          (relativeHomology.fromAbsolute R (univ : Set Y) {a}ᶜ (subset_univ _) n).hom z := by
      intro a ha
      rw [← relativeHomology.fromAbsolute_comp_map_id R (subset_univ Aᶜ) (subset_univ {a}ᶜ)
        (mapsTo_univ _ _) (hm a ha) n]
      rfl
    have hw := hinj _ y' hy' (hm y' hy') ((hres y' hy').trans h0)
    rw [← hres y'' hy'', hw, map_zero]
  have hopen : IsOpen {y : Y |
      (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨A, hA, hAy⟩ := key y
    exact Filter.mem_of_superset hA fun y'' hy'' => hAy y (mem_of_mem_nhds hA) y'' hy'' hy
  have hclosed : IsClosed {y : Y |
      (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨A, hA, hAy⟩ := key y
    exact Filter.mem_of_superset hA fun y'' hy'' h0 =>
      hy (hAy y'' hy'' y (mem_of_mem_nhds hA) h0)
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, hz⟩) y

/-- **Injectivity of the map to one local group.**  Let `Y` be a preconnected space with locally
injective restriction maps (as in
`AlgebraicTopology.forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds`) and
such that a class of `H_n(Y; R)` vanishes as soon as its images in all the local groups
`H_n(Y, Y ∖ y; R)` vanish.  Then a class of `H_n(Y; R)` whose image in one local group
`H_n(Y, Y ∖ x; R)` vanishes is zero. -/
theorem eq_zero_of_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds
    [PreconnectedSpace Y] {n : ℕ}
    (hloc : ∀ y : Y, ∃ A ∈ 𝓝 y, ∀ w : relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) n,
      ∀ y' ∈ A, ∀ hm : Set.MapsTo (ContinuousMap.id Y) Aᶜ {y'}ᶜ,
        (relativeHomology.map R (ContinuousMap.id Y) (subset_univ Aᶜ) (subset_univ {y'}ᶜ)
          (mapsTo_univ _ _) hm n).hom w = 0 → w = 0)
    (hdet : ∀ z : (singularChainComplexB R (univ : Set Y)).homology n,
      (∀ y : Y, (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0) →
        z = 0)
    (x : Y) (z : (singularChainComplexB R (univ : Set Y)).homology n)
    (hz : (relativeHomology.fromAbsolute R (univ : Set Y) {x}ᶜ (subset_univ _) n).hom z = 0) :
    z = 0 :=
  hdet z (forall_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds R hloc x z hz)

/-- On a preconnected space with locally injective restriction maps and detection by the local
groups (the hypotheses of
`AlgebraicTopology.eq_zero_of_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds`),
the group `H_n(Y; R)` vanishes as soon as one local group `H_n(Y, Y ∖ b; R)` vanishes. -/
theorem subsingleton_homology_univ_of_isZero_compl_singleton [PreconnectedSpace Y] {n : ℕ}
    (hloc : ∀ y : Y, ∃ A ∈ 𝓝 y, ∀ w : relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) n,
      ∀ y' ∈ A, ∀ hm : Set.MapsTo (ContinuousMap.id Y) Aᶜ {y'}ᶜ,
        (relativeHomology.map R (ContinuousMap.id Y) (subset_univ Aᶜ) (subset_univ {y'}ᶜ)
          (mapsTo_univ _ _) hm n).hom w = 0 → w = 0)
    (hdet : ∀ z : (singularChainComplexB R (univ : Set Y)).homology n,
      (∀ y : Y, (relativeHomology.fromAbsolute R (univ : Set Y) {y}ᶜ (subset_univ _) n).hom z = 0) →
        z = 0)
    {b : Y} (hb : IsZero (relativeHomology R (univ : Set Y) {b}ᶜ (subset_univ _) n)) :
    Subsingleton ((singularChainComplexB R (univ : Set Y)).homology n) := by
  have hsub := ModuleCat.isZero_iff_subsingleton.1 hb
  have h0 : ∀ z : (singularChainComplexB R (univ : Set Y)).homology n, z = 0 := fun z =>
    eq_zero_of_fromAbsolute_compl_singleton_eq_zero_of_forall_exists_mem_nhds R hloc hdet b z
      (Subsingleton.elim _ _)
  exact ⟨fun z z' => (h0 z).trans (h0 z').symm⟩

end Propagation

section Boundary

variable {n : ℕ} [NeZero n]

/-- In the closed half space of `ℝⁿ`, the complement of a compact convex set which contains a
point of the boundary hyperplane is contractible. -/
theorem contractibleSpace_compl_of_convex_of_boundary {K : Set (EuclideanHalfSpace n)}
    (hK : IsCompact K) (hKc : Convex ℝ (Subtype.val '' K)) {p : EuclideanHalfSpace n}
    (hpK : p ∈ K) (hp : p.1 0 = 0) : ContractibleSpace ↥Kᶜ := by
  obtain ⟨r, hr⟩ := (hK.image continuous_subtype_val).isBounded.subset_ball p.1
  have hstar : StarConvex ℝ p.1 (Subtype.val '' K) := hKc.starConvex ⟨p, hpK, rfl⟩
  have h := StarConvex.contractibleSpace_halfSpace_diff
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (fun v => by simpa using PiLp.norm_apply_le v 0) (e := EuclideanSpace.single 0 1) (by simp)
    hstar ⟨p, hpK, rfl⟩ hp hr
  exact Homeomorph.contractibleSpace
    (Y := ↥{y : EuclideanSpace ℝ (Fin n) |
      0 ≤ (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y ∧
        y ∉ Subtype.val '' K})
    { toFun := fun y => ⟨y.1.1, y.1.2, fun ⟨k, hk, hky⟩ => y.2 (Subtype.ext hky ▸ hk)⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 ⟨_, h, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- **Local homology at the boundary vanishes.**  Let `φ` be a chart of a Hausdorff space `Y`: an
open embedding of an open subset `U` into the closed half space of `ℝⁿ`.  Let `K` be a compact
subset of the range of `φ` which is convex and contains a point of the boundary hyperplane, and
let `A ⊆ Y` be the corresponding subset of `U`.  Then `H_i(Y, Y ∖ A; R) = 0` in every degree `i`:
by excision the group is that of the half space relative to the complement of `K`, and both the
half space and this complement are contractible. -/
theorem relativeHomology.isZero_compl_of_convex_of_boundary [T2Space Y] {U : Set Y}
    (hU : IsOpen U) (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ)
    {K : Set (EuclideanHalfSpace n)} (hK : IsCompact K) (hKc : Convex ℝ (Subtype.val '' K))
    (hKU : K ⊆ range φ) (hb : ∃ p ∈ K, p.1 0 = 0) (i : ℕ) :
    IsZero (relativeHomology R (univ : Set Y) (Subtype.val '' (φ ⁻¹' K))ᶜ (subset_univ _) i) := by
  obtain ⟨p, hpK, hp⟩ := hb
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have hcompact : IsCompact (φ ⁻¹' K) := (hφ.isInducing.isCompact_preimage_iff hKU).2 hK
  have hA : IsClosed (Subtype.val '' (φ ⁻¹' K) : Set Y) :=
    (hcompact.image continuous_subtype_val).isClosed
  let g₂ : C(↥U, ULift.{u} (EuclideanHalfSpace n)) :=
    ⟨fun y => ULift.up (φ y), continuous_uliftUp.comp hφ.continuous⟩
  have hg₂ : Topology.IsOpenEmbedding g₂ :=
    (Homeomorph.ulift (X := EuclideanHalfSpace n)).symm.isOpenEmbedding.comp hφ
  refine relativeHomology.isZero_compl_of_isOpenEmbedding R
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, Y)) hU.isOpenEmbedding_subtypeVal g₂ hg₂ hA ?_
    (A₂ := ULift.down ⁻¹' K) (hK.isClosed.preimage continuous_uliftDown) ?_ ?_ i ?_
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨k⟩ hk
    obtain ⟨y, rfl⟩ := hKU hk
    exact ⟨y, rfl⟩
  · exact preimage_image_eq _ Subtype.val_injective
  · have := contractibleSpace_compl_of_convex_of_boundary hK hKc hpK hp
    have : ContractibleSpace ↥(ULift.down ⁻¹' K : Set (ULift.{u} (EuclideanHalfSpace n)))ᶜ :=
      Homeomorph.contractibleSpace (Y := ↥Kᶜ)
        { toFun := fun z => ⟨z.1.down, z.2⟩
          invFun := fun y => ⟨ULift.up y.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
    have : ContractibleSpace (EuclideanHalfSpace n) :=
      (EuclideanHalfSpace.convex (n := n)).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace ↥(univ : Set (ULift.{u} (EuclideanHalfSpace n))) :=
      ((Homeomorph.Set.univ _).trans Homeomorph.ulift).contractibleSpace
    exact relativeHomology.isZero_of_contractibleSpace R _ i

/-- **The local homology at a boundary point vanishes.**  If a chart of a Hausdorff space `Y` (an
open embedding of an open subset into the closed half space of `ℝⁿ`) sends the point `y` to the
boundary hyperplane, then `H_i(Y, Y ∖ y; R) = 0` in every degree. -/
theorem relativeHomology.isZero_compl_singleton_of_boundary [T2Space Y] {U : Set Y}
    (hU : IsOpen U) (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) (y : U)
    (hy : (φ y).1 0 = 0) (i : ℕ) :
    IsZero (relativeHomology R (univ : Set Y) {(y : Y)}ᶜ (subset_univ _) i) := by
  have h := relativeHomology.isZero_compl_of_convex_of_boundary R hU φ hφ
    (K := {φ y}) isCompact_singleton (by rw [image_singleton]; exact convex_singleton _)
    (by rintro _ rfl; exact mem_range_self y) ⟨φ y, rfl, hy⟩ i
  have hset : (Subtype.val '' (φ ⁻¹' {φ y}) : Set Y) = {(y : Y)} := by
    rw [← image_singleton, preimage_image_eq _ hφ.injective, image_singleton]
  simpa only [hset] using h

/-- **Small closed balls of a chart.**  Let `φ` be a chart of a space `Y` (an open embedding of an
open subset `U` into the closed half space of `ℝⁿ`) and `u` a point of `U`.  For every small
enough radius `r > 0` the part `K` of the half space in the closed ball of radius `r` about `φ u`
is a compact convex subset of the range of `φ`, and the corresponding subset of `U` is a
neighbourhood of `u` in `Y`. -/
theorem exists_pos_forall_closedBall_chart {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) (u : U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      IsCompact (Subtype.val ⁻¹' Metric.closedBall (φ u).1 r : Set (EuclideanHalfSpace n)) ∧
      Convex ℝ (Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (φ u).1 r :
        Set (EuclideanHalfSpace n))) ∧
      (Subtype.val ⁻¹' Metric.closedBall (φ u).1 r : Set (EuclideanHalfSpace n)) ⊆ range φ ∧
      (Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' Metric.closedBall (φ u).1 r)) : Set Y) ∈
        𝓝 (u : Y) := by
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hφ.isOpen_range
  have hmem : (φ u).1 ∈ O := by
    have h : φ u ∈ Subtype.val ⁻¹' O := hOeq ▸ mem_range_self u
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  refine ⟨ε, hε, fun r hr hrε => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hcl : Topology.IsClosedEmbedding
        (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
      IsClosed.isClosedEmbedding_subtypeVal
        (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin n)).continuous))
    exact hcl.isCompact_preimage (isCompact_closedBall _ _)
  · have himg : Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (φ u).1 r :
        Set (EuclideanHalfSpace n)) =
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x 0} ∩ Metric.closedBall (φ u).1 r := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.2, hk⟩
      · rintro ⟨hx, hxB⟩
        exact ⟨⟨x, hx⟩, hxB, rfl⟩
    rw [himg]
    exact (EuclideanHalfSpace.convex (n := n)).inter (convex_closedBall _ _)
  · intro k hk
    have h : k ∈ Subtype.val ⁻¹' O := hball (Metric.closedBall_subset_ball hrε hk)
    rwa [hOeq] at h
  · have hopen : IsOpen (Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' Metric.ball (φ u).1 r)) :
        Set Y) :=
      hU.isOpenMap_subtype_val _
        ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage hφ.continuous)
    exact Filter.mem_of_superset
      (hopen.mem_nhds ⟨u, Metric.mem_ball_self hr, rfl⟩)
      (image_mono (preimage_mono (preimage_mono Metric.ball_subset_closedBall)))

/-- **Half balls at the boundary.**  If a chart of a Hausdorff space `Y` (an open embedding of an
open subset into the closed half space of `ℝⁿ`) sends the point `y` to the boundary hyperplane,
then `y` has a compact neighbourhood `A` in `Y` with `H_i(Y, Y ∖ A; R) = 0` in every degree:
the part of the chart domain over a small closed ball about the image of `y`. -/
theorem exists_mem_nhds_isZero_compl_of_boundary [T2Space Y] {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) (y : U)
    (hy : (φ y).1 0 = 0) :
    ∃ A ∈ 𝓝 (y : Y), IsCompact A ∧
      ∀ i, IsZero (relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) i) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_closedBall_chart hU φ hφ y
  obtain ⟨hK, hKc, hKU, hnhds⟩ := h (ε / 2) (half_pos hε) (half_lt_self hε)
  exact ⟨_, hnhds, ((hφ.isInducing.isCompact_preimage_iff hKU).2 hK).image continuous_subtype_val,
    fun i => relativeHomology.isZero_compl_of_convex_of_boundary R hU φ hφ hK hKc hKU
      ⟨φ y, Metric.mem_closedBall_self (half_pos hε).le, hy⟩ i⟩

end Boundary

end AlgebraicTopology
