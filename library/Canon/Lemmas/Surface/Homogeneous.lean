/-
Disc families, point pushing and homogeneity of connected surfaces.
-/
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Discs around planar points, point pushing and homogeneity

This file has three parts, each in its own section and with its own introduction:

* families of disjoint discs around a planar point;
* homeomorphisms that push a point inside a disc and are the identity outside it;
* homogeneity: the homeomorphisms of a connected surface act transitively on the injective
  families of points with a given finite index set.

The definitions of this file are auxiliary constructions for its lemmas.
-/

section

/-
Around a planar point of a space there are arbitrarily many disjoint discs and further points.
-/

/-!
# Families of disjoint discs around a planar point

A planar point `x` of a topological space lies in the image of an open embedding of the whole
plane (`Surface.IsPlanarAt.exists_isOpenEmbedding`).  Composing it with translations of the plane
gives, for all `n` and `p`, open embeddings `D j`, `j < n`, of the plane whose images of the
closed unit disc are pairwise disjoint, together with `p` further points off these images
(`Surface.exists_discs_points`).  So open discs and points can be removed from a surface in any
number.
-/

open Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A planar point lies in the image of an open embedding of the whole plane. -/
theorem IsPlanarAt.exists_isOpenEmbedding {x : X} (hx : IsPlanarAt x) :
    ∃ ι : EuclideanSpace ℝ (Fin 2) → X, IsOpenEmbedding ι ∧ ι 0 = x := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  set φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall (e x) r with hφ
  have hsrc : φ.source = univ := OpenPartialHomeomorph.univBall_source (e x) r
  have htgt : φ.target = Metric.ball (e x) r := OpenPartialHomeomorph.univBall_target (e x) hr
  have hzero : φ 0 = e x := OpenPartialHomeomorph.univBall_apply_zero (e x) r
  have hsource : (φ.trans e.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, hsrc, univ_inter, eq_univ_iff_forall]
    intro v
    have hv : φ v ∈ φ.target := φ.map_source (hsrc ▸ mem_univ v)
    rw [htgt] at hv
    exact hball hv
  refine ⟨φ.trans e.symm, (φ.trans e.symm).isOpenEmbedding hsource, ?_⟩
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hzero]
  exact e.left_inv he

/-- The points `(3 k, 0)` of the plane, `k = 0, 1, 2, …`, which are at distance at least `3`
from one another. -/
noncomputable def gridPoint (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 * (k : ℝ), 0]

/-- Distinct grid points are at distance at least `3`. -/
theorem three_le_norm_gridPoint_sub {k l : ℕ} (hkl : k ≠ l) :
    3 ≤ ‖gridPoint k - gridPoint l‖ := by
  have h1 : ‖(gridPoint k - gridPoint l) 0‖ ≤ ‖gridPoint k - gridPoint l‖ :=
    PiLp.norm_apply_le (gridPoint k - gridPoint l) 0
  have h2 : (gridPoint k - gridPoint l) 0 = 3 * ((k : ℝ) - l) := by
    simp [gridPoint]
    ring
  rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
  have h3 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    rcases lt_or_gt_of_ne hkl with h | h
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  linarith

/-- Around a planar point of a space there are, for all `n` and `p`, open embeddings `D j`,
`j < n`, of the plane whose images of the closed unit disc are pairwise disjoint, and a set of `p`
further points off these images. -/
theorem exists_discs_points {x : X} (hx : IsPlanarAt x) (n p : ℕ) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → X) (P : Finset X),
      (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j =>
        Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)) ∧
      (∀ j, Disjoint (D j '' Metric.closedBall 0 1) (P : Set X)) ∧ P.card = p := by
  classical
  obtain ⟨ι, hι, -⟩ := hx.exists_isOpenEmbedding
  refine ⟨fun j v => ι (gridPoint j + v),
    Finset.image (fun k : Fin p => ι (gridPoint (n + k))) Finset.univ, fun j => ?_, ?_, ?_, ?_⟩
  · exact hι.comp (Homeomorph.addLeft (gridPoint j)).isOpenEmbedding
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have h1 : gridPoint j + w = gridPoint i + v := hι.injective hvw
    have h2 : gridPoint i - gridPoint j = w - v := by
      rw [sub_eq_sub_iff_add_eq_add, ← h1, add_comm]
    have h3 := three_le_norm_gridPoint_sub (fun h : (i : ℕ) = j => hij (Fin.ext h))
    rw [h2] at h3
    have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have := norm_sub_le w v
    linarith
  · intro j
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hP
    rw [Finset.mem_coe, Finset.mem_image] at hP
    obtain ⟨k, -, hk⟩ := hP
    have h1 : gridPoint (n + k) = gridPoint j + v := hι.injective hk
    have h2 : gridPoint (n + k) - gridPoint j = v := by
      rw [h1, add_sub_cancel_left]
    have h3 := three_le_norm_gridPoint_sub (show n + (k : ℕ) ≠ j from (Nat.lt_add_right _ j.2).ne')
    rw [h2] at h3
    have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    linarith
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro k l hkl
    have h1 : gridPoint (n + k) = gridPoint (n + l) := hι.injective hkl
    by_contra hne
    have h3 := three_le_norm_gridPoint_sub
      (show n + (k : ℕ) ≠ n + l from fun h => hne (Fin.ext (by omega)))
    rw [h1, sub_self, norm_zero] at h3
    linarith

end Surface


end

section

/-
Homeomorphisms of a surface that push a point inside a small disc.
-/

/-!
# Pushing a point inside a disc

For a point `a` of the open unit disc of the plane, the map `x ↦ x + (1 - ‖x‖) • a` on the closed
unit disc, extended by the identity, is a homeomorphism of the plane that moves the centre to `a`
and fixes every point outside the open unit disc (`Surface.pushHomeomorph`).  A homeomorphism of a
space `E` that is the identity outside a compact set can be transplanted along an open embedding
of `E` into a Hausdorff space `M`, extending it by the identity (`Surface.transplantHomeomorph`).
Together: inside the image of the open unit disc under an open embedding of the plane, any point
can be moved to any other by a homeomorphism of `M` that is the identity outside the image of the
closed unit disc (`Surface.exists_homeomorph_push`).
-/

open Topology Set

namespace Surface

/-- The map `x ↦ x + (1 - ‖x‖) • a` on the closed unit disc of the plane, extended by the
identity. -/
noncomputable def pushMap (a x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + max (1 - ‖x‖) 0 • a

/-- The push map is continuous. -/
theorem continuous_pushMap (a : EuclideanSpace ℝ (Fin 2)) : Continuous (pushMap a) :=
  continuous_id.add
    (((continuous_const.sub continuous_norm).max continuous_const).smul continuous_const)

/-- The push map moves the centre of the disc to `a`. -/
theorem pushMap_zero (a : EuclideanSpace ℝ (Fin 2)) : pushMap a 0 = a := by
  simp [pushMap]

/-- The push map fixes every point outside the open unit disc. -/
theorem pushMap_of_one_le_norm (a : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) : pushMap a x = x := by
  simp [pushMap, max_eq_right (sub_nonpos.2 hx)]

/-- For `a` in the open unit disc the push map is injective. -/
theorem injective_pushMap {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ < 1) :
    Function.Injective (pushMap a) := by
  intro x y hxy
  have h1 : x - y = (max (1 - ‖y‖) 0 - max (1 - ‖x‖) 0) • a := by
    have h : x + max (1 - ‖x‖) 0 • a = y + max (1 - ‖y‖) 0 • a := hxy
    rw [sub_smul, eq_sub_iff_add_eq, sub_add_eq_add_sub, h, add_sub_cancel_left]
  have h2 : |max (1 - ‖y‖) 0 - max (1 - ‖x‖) 0| ≤ ‖x - y‖ := by
    calc |max (1 - ‖y‖) 0 - max (1 - ‖x‖) 0| ≤ |(1 - ‖y‖) - (1 - ‖x‖)| :=
          abs_max_sub_max_le_abs _ _ _
      _ = |‖x‖ - ‖y‖| := by ring_nf
      _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h3 : ‖x - y‖ ≤ ‖x - y‖ * ‖a‖ := by
    calc ‖x - y‖ = |max (1 - ‖y‖) 0 - max (1 - ‖x‖) 0| * ‖a‖ := by
          conv_lhs => rw [h1, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith

/-- For `a` in the open unit disc the push map is surjective: its image is open by invariance of
domain, and closed. -/
theorem surjective_pushMap {a : EuclideanSpace ℝ (Fin 2)} (ha : ‖a‖ < 1) :
    Function.Surjective (pushMap a) := by
  have hopen : IsOpen (range (pushMap a)) := by
    rw [← image_univ]
    exact isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin isOpen_univ (continuous_pushMap a).continuousOn
      (injective_pushMap ha).injOn
  have hrange : range (pushMap a) =
      pushMap a '' Metric.closedBall 0 1 ∪ (Metric.ball 0 1)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : ‖x‖ ≤ 1
      · exact Or.inl ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩
      · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
        right
        rw [pushMap_of_one_le_norm a hx', mem_compl_iff, mem_ball_zero_iff]
        exact not_lt.2 hx'
    · rintro (⟨x, -, rfl⟩ | hy)
      · exact mem_range_self x
      · rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
        exact ⟨y, pushMap_of_one_le_norm a hy⟩
  have hclosed : IsClosed (range (pushMap a)) := by
    rw [hrange]
    exact ((isCompact_closedBall _ _).image (continuous_pushMap a)).isClosed.union
      Metric.isOpen_ball.isClosed_compl
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty _))

/-- For `a` in the open unit disc, the push map as a homeomorphism of the plane. -/
noncomputable def pushHomeomorph (a : EuclideanSpace ℝ (Fin 2)) (ha : ‖a‖ < 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Equiv.ofBijective (pushMap a)
    ⟨injective_pushMap ha, surjective_pushMap ha⟩).toHomeomorphOfContinuousOpen
    (continuous_pushMap a) (fun _ hU =>
      isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin
        finrank_euclideanSpace_fin hU (continuous_pushMap a).continuousOn
        (injective_pushMap ha).injOn)

/-- The push homeomorphism is the push map. -/
theorem pushHomeomorph_apply (a : EuclideanSpace ℝ (Fin 2)) (ha : ‖a‖ < 1)
    (x : EuclideanSpace ℝ (Fin 2)) : pushHomeomorph a ha x = pushMap a x :=
  rfl

section Transplant

variable {E M : Type*}

open Classical in
/-- The self-map of `M` that acts as `ψ` on the image of `ι : E → M`, read through `ι`, and is
the identity elsewhere. -/
noncomputable def transplant (ι : E → M) (ψ : E → E) (m : M) : M :=
  if h : m ∈ range ι then ι (ψ h.choose) else m

/-- On the image of an injective map `ι` the transplanted map is `ψ` read through `ι`. -/
theorem transplant_apply {ι : E → M} (hι : Function.Injective ι) (ψ : E → E) (x : E) :
    transplant ι ψ (ι x) = ι (ψ x) := by
  have h : ι x ∈ range ι := mem_range_self x
  rw [transplant, dif_pos h, hι h.choose_spec]

/-- Off the image of `ι` the transplanted map is the identity. -/
theorem transplant_of_notMem_range {ι : E → M} (ψ : E → E) {m : M} (hm : m ∉ range ι) :
    transplant ι ψ m = m :=
  dif_neg hm

/-- If `ψ` is the identity outside `K`, the transplanted map is the identity outside the image of
`K`. -/
theorem transplant_of_notMem_image {ι : E → M} (hι : Function.Injective ι) {ψ : E → E}
    {K : Set E} (hψ : ∀ x, x ∉ K → ψ x = x) {m : M} (hm : m ∉ ι '' K) : transplant ι ψ m = m := by
  by_cases h : m ∈ range ι
  · obtain ⟨x, rfl⟩ := h
    rw [transplant_apply hι, hψ x (fun hx => hm ⟨x, hx, rfl⟩)]
  · exact transplant_of_notMem_range ψ h

variable [TopologicalSpace E] [TopologicalSpace M]

/-- Transplanting a continuous map that is the identity outside a compact set along an open
embedding into a Hausdorff space gives a continuous map. -/
theorem continuous_transplant [T2Space M] {ι : E → M} (hι : IsOpenEmbedding ι) {ψ : E → E}
    (hψc : Continuous ψ) {K : Set E} (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) :
    Continuous (transplant ι ψ) := by
  rw [continuous_iff_continuousAt]
  intro m
  by_cases hm : m ∈ ι '' K
  · obtain ⟨x, -, rfl⟩ := hm
    rw [← hι.continuousAt_iff]
    have hcomp : transplant ι ψ ∘ ι = ι ∘ ψ := funext fun y => transplant_apply hι.injective ψ y
    rw [hcomp]
    exact (hι.continuous.comp hψc).continuousAt
  · have hopen : IsOpen (ι '' K)ᶜ := (hK.image hι.continuous).isClosed.isOpen_compl
    refine continuousAt_id.congr ?_
    filter_upwards [hopen.mem_nhds hm] with m' hm'
    exact (transplant_of_notMem_image hι.injective hψ hm').symm

/-- A homeomorphism of `E` that is the identity outside a compact set, transplanted along an open
embedding of `E` into a Hausdorff space `M` and extended by the identity, is a homeomorphism of
`M`. -/
noncomputable def transplantHomeomorph [T2Space M] {ι : E → M} (hι : IsOpenEmbedding ι)
    (ψ : E ≃ₜ E) {K : Set E} (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) : M ≃ₜ M where
  toFun := transplant ι ψ
  invFun := transplant ι ψ.symm
  left_inv m := by
    by_cases h : m ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [transplant_apply hι.injective, transplant_apply hι.injective, ψ.symm_apply_apply]
    · rw [transplant_of_notMem_range _ h, transplant_of_notMem_range _ h]
  right_inv m := by
    by_cases h : m ∈ range ι
    · obtain ⟨x, rfl⟩ := h
      rw [transplant_apply hι.injective, transplant_apply hι.injective, ψ.apply_symm_apply]
    · rw [transplant_of_notMem_range _ h, transplant_of_notMem_range _ h]
  continuous_toFun := continuous_transplant hι ψ.continuous hK hψ
  continuous_invFun := continuous_transplant hι ψ.symm.continuous hK
    (fun x hx => by rw [ψ.symm_apply_eq, hψ x hx])

/-- The transplanted homeomorphism is `ψ` read through `ι` on the image of `ι`. -/
theorem transplantHomeomorph_apply [T2Space M] {ι : E → M} (hι : IsOpenEmbedding ι)
    (ψ : E ≃ₜ E) {K : Set E} (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) (x : E) :
    transplantHomeomorph hι ψ hK hψ (ι x) = ι (ψ x) :=
  transplant_apply hι.injective ψ x

/-- The transplanted homeomorphism is the identity outside the image of the compact set. -/
theorem transplantHomeomorph_of_notMem [T2Space M] {ι : E → M} (hι : IsOpenEmbedding ι)
    (ψ : E ≃ₜ E) {K : Set E} (hK : IsCompact K) (hψ : ∀ x, x ∉ K → ψ x = x) {m : M}
    (hm : m ∉ ι '' K) : transplantHomeomorph hι ψ hK hψ m = m :=
  transplant_of_notMem_image hι.injective hψ hm

end Transplant

/-- Inside the image of the open unit disc under an open embedding `ι` of the plane into a
Hausdorff space `M`, any point can be moved to any other by a homeomorphism of `M` that is the
identity outside the image of the closed unit disc. -/
theorem exists_homeomorph_push {M : Type*} [TopologicalSpace M] [T2Space M]
    {ι : EuclideanSpace ℝ (Fin 2) → M} (hι : IsOpenEmbedding ι) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ h : M ≃ₜ M, h (ι a) = ι b ∧ ∀ m, m ∉ ι '' Metric.closedBall 0 1 → h m = m := by
  have hfix : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ((pushHomeomorph a ha).symm.trans (pushHomeomorph b hb)) x = x := by
    intro x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    have h1 : (pushHomeomorph a ha).symm x = x := by
      rw [Homeomorph.symm_apply_eq, pushHomeomorph_apply, pushMap_of_one_le_norm a hx.le]
    rw [Homeomorph.trans_apply, h1, pushHomeomorph_apply, pushMap_of_one_le_norm b hx.le]
  refine ⟨transplantHomeomorph hι ((pushHomeomorph a ha).symm.trans (pushHomeomorph b hb))
    (isCompact_closedBall 0 1) hfix, ?_, fun m hm => transplantHomeomorph_of_notMem hι _ _ hfix hm⟩
  rw [transplantHomeomorph_apply]
  congr 1
  have h1 : (pushHomeomorph a ha).symm a = 0 := by
    rw [Homeomorph.symm_apply_eq, pushHomeomorph_apply, pushMap_zero]
  rw [Homeomorph.trans_apply, h1, pushHomeomorph_apply, pushMap_zero]

end Surface


end

section

/-
The homeomorphisms of a connected surface act transitively on the injective families of points
with a given finite index set.
-/

/-!
# Homogeneity of connected surfaces

Let `M` be a connected Hausdorff space all of whose points are planar (a connected surface
without boundary).

* `Surface.exists_homeomorph_map_eq_of_finite`: any point can be moved to any other by a
  homeomorphism of `M` that fixes a given finite set avoiding both points.
* `Surface.exists_homeomorph_map_family`: any injective finite family of points can be moved to
  any other one with the same index set.
-/

open Topology Set

namespace Surface

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A planar point lies in the image of an open embedding of the plane contained in a given
neighbourhood. -/
theorem IsPlanarAt.exists_isOpenEmbedding_subset {x : M} (hx : IsPlanarAt x) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ ι : EuclideanSpace ℝ (Fin 2) → M, IsOpenEmbedding ι ∧ ι 0 = x ∧ range ι ⊆ O := by
  have hxO : x ∈ interior O := mem_interior_iff_mem_nhds.2 hO
  have hx' : IsPlanarAt (⟨x, hxO⟩ : interior O) := (isPlanarAt_subtype_iff isOpen_interior).1 hx
  obtain ⟨ι, hι, hι0⟩ := hx'.exists_isOpenEmbedding
  refine ⟨fun v => (ι v : M), isOpen_interior.isOpenEmbedding_subtypeVal.comp hι, ?_, ?_⟩
  · exact congrArg Subtype.val hι0
  · rintro _ ⟨v, rfl⟩
    exact interior_subset (ι v).2

variable [T2Space M]

/-- In a connected Hausdorff space all of whose points are planar, the complement of a finite
set is preconnected. -/
theorem isPreconnected_compl_of_finite [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x)
    {Q : Set M} (hQ : Q.Finite) : IsPreconnected Qᶜ := by
  have h := isConnected_compl_discs_union (M := M) (n := 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun i => i.elim0) hQ (fun x _ => hM x) (fun j => j.elim0)
  rw [iUnion_of_empty, empty_union] at h
  exact h.isPreconnected

/-- In a connected Hausdorff space all of whose points are planar, any point can be moved to any
other by a homeomorphism that fixes a given finite set avoiding both points. -/
theorem exists_homeomorph_map_eq_of_finite [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x)
    {Q : Set M} (hQ : Q.Finite) {x y : M} (hx : x ∉ Q) (hy : y ∉ Q) :
    ∃ h : M ≃ₜ M, h x = y ∧ ∀ q ∈ Q, h q = q := by
  -- every point off `Q` can be moved to all points of a neighbourhood
  have hloc : ∀ u, u ∉ Q → ∃ W : Set M, IsOpen W ∧ u ∈ W ∧
      ∀ w ∈ W, ∃ h : M ≃ₜ M, h u = w ∧ ∀ q ∈ Q, h q = q := by
    intro u hu
    obtain ⟨ι, hι, hι0, hιQ⟩ :=
      (hM u).exists_isOpenEmbedding_subset (hQ.isClosed.isOpen_compl.mem_nhds hu)
    refine ⟨ι '' Metric.ball 0 1, hι.isOpenMap _ Metric.isOpen_ball,
      ⟨0, Metric.mem_ball_self one_pos, hι0⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨h, h1, h2⟩ := exists_homeomorph_push hι (a := 0) (by simp) (mem_ball_zero_iff.1 hb)
    refine ⟨h, by rw [← hι0, h1], fun q hq => h2 q ?_⟩
    rintro ⟨v, -, rfl⟩
    exact hιQ (mem_range_self v) hq
  have hU₁ : IsOpen {v : M | ∃ h : M ≃ₜ M, h x = v ∧ ∀ q ∈ Q, h q = q} := by
    rw [isOpen_iff_forall_mem_open]
    rintro v ⟨h, hv, hhQ⟩
    have hvQ : v ∉ Q := by
      intro hvQ
      apply hx
      have : h x = h v := by rw [hv, hhQ v hvQ]
      rw [h.injective this]
      exact hvQ
    obtain ⟨W, hW, hvW, hWv⟩ := hloc v hvQ
    refine ⟨W, fun w hw => ?_, hW, hvW⟩
    obtain ⟨h', hw', hh'Q⟩ := hWv w hw
    exact ⟨h.trans h', by rw [Homeomorph.trans_apply, hv, hw'],
      fun q hq => by rw [Homeomorph.trans_apply, hhQ q hq, hh'Q q hq]⟩
  have hU₂ : IsOpen {v : M | v ∈ Qᶜ ∧ ¬ ∃ h : M ≃ₜ M, h x = v ∧ ∀ q ∈ Q, h q = q} := by
    rw [isOpen_iff_forall_mem_open]
    rintro v ⟨hvQ, hv⟩
    obtain ⟨W, hW, hvW, hWv⟩ := hloc v hvQ
    refine ⟨W ∩ Qᶜ, ?_, hW.inter hQ.isClosed.isOpen_compl, ⟨hvW, hvQ⟩⟩
    rintro w ⟨hw, hwQ⟩
    refine ⟨hwQ, ?_⟩
    rintro ⟨h, hxw, hhQ⟩
    obtain ⟨h', hw', hh'Q⟩ := hWv w hw
    apply hv
    refine ⟨h.trans h'.symm, ?_, fun q hq => ?_⟩
    · rw [Homeomorph.trans_apply, hxw, Homeomorph.symm_apply_eq, hw']
    · rw [Homeomorph.trans_apply, hhQ q hq, Homeomorph.symm_apply_eq, hh'Q q hq]
  have hsub := IsPreconnected.subset_left_of_subset_union hU₁ hU₂
    (by
      rw [Set.disjoint_left]
      exact fun v hv hv' => hv'.2 hv)
    (fun v hv => by
      by_cases h : ∃ h : M ≃ₜ M, h x = v ∧ ∀ q ∈ Q, h q = q
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩)
    ⟨x, hx, Homeomorph.refl M, rfl, fun _ _ => rfl⟩ (isPreconnected_compl_of_finite hM hQ)
  exact hsub hy

/-- In a connected Hausdorff space all of whose points are planar, any injective finite family of
points can be moved to any other injective family with the same index set by a homeomorphism. -/
theorem exists_homeomorph_map_family [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x)
    (ι : Type u) [Finite ι] : ∀ x y : ι → M, Function.Injective x → Function.Injective y →
      ∃ h : M ≃ₜ M, ∀ i, h (x i) = y i := by
  refine Finite.induction_empty_option (P := fun ι : Type u => ∀ x y : ι → M,
    Function.Injective x → Function.Injective y → ∃ h : M ≃ₜ M, ∀ i, h (x i) = y i)
    ?_ ?_ ?_ ι
  · intro α β e hα x y hx hy
    obtain ⟨h, hh⟩ := hα (x ∘ e) (y ∘ e) (hx.comp e.injective) (hy.comp e.injective)
    refine ⟨h, fun b => ?_⟩
    have := hh (e.symm b)
    simpa using this
  · intro x y _ _
    exact ⟨Homeomorph.refl M, fun i => i.elim⟩
  · intro α _ hα x y hx hy
    obtain ⟨h₀, hh₀⟩ := hα (x ∘ some) (y ∘ some) (hx.comp (Option.some_injective α))
      (hy.comp (Option.some_injective α))
    have hu : h₀ (x none) ∉ range (y ∘ some) := by
      rintro ⟨a, ha⟩
      have h1 : h₀ (x (some a)) = h₀ (x none) := by rw [← ha]; exact hh₀ a
      exact Option.some_ne_none a (hx (h₀.injective h1))
    have hv : y none ∉ range (y ∘ some) := by
      rintro ⟨a, ha⟩
      exact Option.some_ne_none a (hy ha)
    obtain ⟨h₁, hh₁, hh₁Q⟩ := exists_homeomorph_map_eq_of_finite hM (finite_range (y ∘ some)) hu hv
    refine ⟨h₀.trans h₁, fun i => ?_⟩
    cases i with
    | none => rw [Homeomorph.trans_apply, hh₁]
    | some a =>
      rw [Homeomorph.trans_apply]
      have h2 : h₀ (x (some a)) = y (some a) := hh₀ a
      rw [h2]
      exact hh₁Q _ (mem_range_self a)

end Surface


end
