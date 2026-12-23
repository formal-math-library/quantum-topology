/-
Boundary circles and punctures of a surface with discs and points removed, counted from its
topology.
-/
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Boundary circles and punctures of a surface

This file has three parts, each in its own section and with its own introduction:

* counting boundary circles: the points that are not planar form the boundary circles, and
  their number is a topological invariant;
* counting punctures: the number of removed points is a topological invariant;
* the manifold boundary of a surface: the boundary in the sense of Mathlib is the set of points
  that are not planar.

The definitions of this file are auxiliary constructions for its lemmas.
-/

section

/-
The boundary circles of a surface obtained by removing open discs and points are its points that
are not planar; their number is a topological invariant.
-/

/-!
# Counting boundary circles

Let `M` be a Hausdorff space that is planar at every point (a surface without boundary), let
`D j`, `j < n`, be injective continuous maps of the plane into `M` whose images of the closed
unit disc are pairwise disjoint, and `P` a finite set of points off these images.  Remove from
`M` the images of the open unit disc and the points of `P`.

## Main statements

* `Surface.not_isPlanarAt_compl_discs_iff`: a point of what is left is not planar exactly when it
  lies on one of the circles `D j '' Metric.sphere 0 1`.
* `Surface.nonplanarHomeomorphCircles`: the subspace of points that are not planar is the union
  of these circles.
* `Surface.card_connectedComponents_not_isPlanarAt_compl_discs`,
  `Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph`: it has exactly `n` connected
  components, and so has the corresponding subspace of every homeomorphic space.
* `Surface.forall_isPlanarAt_iff_of_homeomorph`: every point is planar exactly when `n = 0`.
-/

open Topology Set

namespace Surface

/-- The circles bounding the removed discs lie in what is left after removing the open discs and
the points. -/
theorem circles_subset_compl_discs {M : Type*} {n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin 2) → M)
    (P : Set M) (hinj : ∀ j, Function.Injective (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)))
    (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P) :
    (⋃ j, D j '' Metric.sphere 0 1) ⊆ ((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ := by
  intro x hx
  obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hx
  have hucl : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Metric.sphere_subset_closedBall hu
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  refine ⟨fun i => ?_, fun hp => (hDP j).le_bot ⟨mem_image_of_mem _ hucl, hp⟩⟩
  rintro ⟨v, hv, hvu⟩
  by_cases hij : i = j
  · subst hij
    have : v = u := hinj i hvu
    subst this
    rw [mem_ball_zero_iff] at hv
    rw [mem_sphere_zero_iff_norm] at hu
    exact absurd hu hv.ne
  · exact (hdisj hij).le_bot
      ⟨⟨v, Metric.ball_subset_closedBall hv, hvu⟩, mem_image_of_mem _ hucl⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
  (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j` be continuous maps of
the plane into `M` and `P` a finite set of points.  In the complement of the images of the open
unit disc and of `P`, the points that are not planar are exactly the points of the images of the
unit circle. -/
theorem not_isPlanarAt_compl_discs_iff (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hP : P.Finite) (x : ↥(((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ)) :
    ¬ IsPlanarAt x ↔ (x : M) ∈ ⋃ j, D j '' Metric.sphere 0 1 := by
  constructor
  · intro hx
    by_contra hcirc
    apply hx
    have hxX := x.2
    simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hxX
    have hO : IsOpen ((⋃ j, D j '' Metric.closedBall 0 1) ∪ P)ᶜ :=
      ((isClosed_iUnion_of_finite fun j =>
        ((isCompact_closedBall _ _).image (hD j)).isClosed).union hP.isClosed).isOpen_compl
    have hOX : ((⋃ j, D j '' Metric.closedBall 0 1) ∪ P)ᶜ ⊆
        ((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ := by
      apply compl_subset_compl.2
      apply union_subset_union_left
      exact iUnion_mono fun j => image_mono Metric.ball_subset_closedBall
    have hxO : (x : M) ∈ ((⋃ j, D j '' Metric.closedBall 0 1) ∪ P)ᶜ := by
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      refine ⟨fun j => ?_, hxX.2⟩
      rintro ⟨u, hu, hux⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      rcases hu1.lt_or_eq with h | h
      · exact hxX.1 j ⟨u, mem_ball_zero_iff.2 h, hux⟩
      · exact hcirc (mem_iUnion.2 ⟨j, u, mem_sphere_zero_iff_norm.2 h, hux⟩)
    exact IsPlanarAt.of_mem_interior (interior_maximal hOX hO hxO) (hM x)
  · intro hx
    obtain ⟨j, u, hu1, hu⟩ := mem_iUnion.1 hx
    refine not_isPlanarAt_of_mem_closure_compl x.2 (hM x) ?_
    rw [compl_compl, ← hu]
    have hucl : u ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact Metric.sphere_subset_closedBall hu1
    refine closure_mono ?_ (image_closure_subset_closure_image (hD j) ⟨u, hucl, rfl⟩)
    exact (subset_iUnion (fun j => D j '' Metric.ball 0 1) j).trans subset_union_left

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j` be injective
continuous maps of the plane into `M` whose images of the closed unit disc are pairwise disjoint,
and `P` a finite set of points off these images.  In the complement of the images of the open
unit disc and of `P`, the subspace of points that are not planar is the union of the images of
the unit circle. -/
def nonplanarHomeomorphCircles (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hinj : ∀ j, Function.Injective (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P) :
    {x : ↥(((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ) // ¬ IsPlanarAt x} ≃ₜ
      ↥(⋃ j, D j '' Metric.sphere 0 1) where
  toFun b := ⟨b.1.1, (not_isPlanarAt_compl_discs_iff D P hM hD hP b.1).1 b.2⟩
  invFun c := ⟨⟨c.1, circles_subset_compl_discs D P hinj hdisj hDP c.2⟩,
    (not_isPlanarAt_compl_discs_iff D P hM hD hP _).2 c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j`, `j < n`, be
injective continuous maps of the plane into `M` whose images of the closed unit disc are pairwise
disjoint, and `P` a finite set of points off these images.  In the complement of the images of
the open unit disc and of `P`, the set of points that are not planar has exactly `n` connected
components: the `n` boundary circles. -/
theorem card_connectedComponents_not_isPlanarAt_compl_discs (hM : ∀ x : M, IsPlanarAt x)
    (hD : ∀ j, Continuous (D j)) (hinj : ∀ j, Function.Injective (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P) :
    Nat.card (ConnectedComponents
      {x : ↥(((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ) // ¬ IsPlanarAt x}) = n := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have hs : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  rw [FinitePieces.card_connectedComponents_congr
      (nonplanarHomeomorphCircles D P hM hD hinj hdisj hP hDP),
    FinitePieces.card_connectedComponents (fun j => hs.image _ (hD j).continuousOn)
      (fun j => ((isCompact_sphere _ _).image (hD j)).isClosed)
      (fun i j hij => (hdisj hij).mono (image_mono Metric.sphere_subset_closedBall)
        (image_mono Metric.sphere_subset_closedBall)), Nat.card_fin]

/-- A space homeomorphic to the complement, in a Hausdorff space `M` all of whose points are
planar, of `n` open discs with pairwise disjoint closures and of finitely many points off the
closed discs has exactly `n` connected components of points that are not planar.  So the number
of discs is determined by the topology of the complement. -/
theorem card_connectedComponents_not_isPlanarAt_of_homeomorph {S : Type*} [TopologicalSpace S]
    (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hinj : ∀ j, Function.Injective (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P)
    (e : S ≃ₜ ↥(((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ)) :
    Nat.card (ConnectedComponents {s : S // ¬ IsPlanarAt s}) = n := by
  rw [FinitePieces.card_connectedComponents_congr (nonplanarHomeomorph e)]
  exact card_connectedComponents_not_isPlanarAt_compl_discs D P hM hD hinj hdisj hP hDP

/-- A space homeomorphic to the complement, in a Hausdorff space `M` all of whose points are
planar, of `n` open discs with pairwise disjoint closures and of finitely many points off the
closed discs is planar at every point exactly when `n = 0`. -/
theorem forall_isPlanarAt_iff_of_homeomorph {S : Type*} [TopologicalSpace S]
    (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, Continuous (D j))
    (hinj : ∀ j, Function.Injective (D j))
    (hdisj : Pairwise (fun i j =>
      Disjoint (D i '' Metric.closedBall 0 1) (D j '' Metric.closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P)
    (e : S ≃ₜ ↥(((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ)) :
    (∀ s : S, IsPlanarAt s) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨u, hu⟩ :=
      (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 2)) (x := 0) (r := 1)).2 zero_le_one
    have hx : D ⟨0, Nat.pos_of_ne_zero hn⟩ u ∈ ⋃ j, D j '' Metric.sphere 0 1 :=
      mem_iUnion.2 ⟨_, u, hu, rfl⟩
    have hnp := (not_isPlanarAt_compl_discs_iff D P hM hD hP
      ⟨_, circles_subset_compl_discs D P hinj hdisj hDP hx⟩).2 hx
    apply hnp
    have h1 := h (e.symm ⟨_, circles_subset_compl_discs D P hinj hdisj hDP hx⟩)
    rwa [← isPlanarAt_homeomorph_iff e, e.apply_symm_apply] at h1
  · intro hn s
    subst hn
    by_contra hs
    have hes : ¬ IsPlanarAt (e s) := fun h => hs ((isPlanarAt_homeomorph_iff e).1 h)
    obtain ⟨j, -⟩ := mem_iUnion.1 ((not_isPlanarAt_compl_discs_iff D P hM hD hP (e s)).1 hes)
    exact j.elim0

end Surface


end

section

/-
The punctures of a surface obtained by removing open discs and points are counted by its
compactifications.
-/

/-!
# Counting punctures

Let `U` be a subset with compact complement of a Hausdorff space `M` (for instance a union of
open discs in a closed surface) and `P` a finite set of planar points in the interior of the
complement of `U`.  The space `X` left after removing `U` and `P` has the complement of `U` as a
compactification with `P` as its set of new points.  This file shows that no Hausdorff
compactification of `X` by finitely many points has more new points, so that the number of
points of `P` is determined by the topology of `X`.

## Main statements

* `Surface.IsPlanarAt.exists_isOpen_isConnected_diff`: a planar point has small open
  neighbourhoods that stay connected when the point is removed.
* `Surface.ncard_compl_range_le`: the bound on the number of new points of a compactification.
* `Surface.ncard_eq_of_homeomorph`: homeomorphic complements have the same number of removed
  points.
* `Surface.ncard_eq_of_homeomorph_compl_discs`: the same for complements of open discs and
  points, the discs being images of the open unit disc under open embeddings of the plane.
-/

open Topology Set

namespace Surface

/-- A punctured open disc of the plane is connected. -/
theorem isConnected_ball_diff_center (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have h0 : IsConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isConnected_compl_singleton_of_one_lt_rank hrank 0
  set φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall c r with hφ
  have hsrc : ∀ u, u ∈ φ.source := fun u => by
    rw [hφ, OpenPartialHomeomorph.univBall_source]
    exact mem_univ u
  have htgt : φ.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hzero : φ 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have himg : φ '' {0}ᶜ = Metric.ball c r \ {c} := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← htgt]
        exact φ.map_source (hsrc u)
      · intro h
        rw [mem_singleton_iff, ← hzero] at h
        exact hu (φ.injOn (hsrc u) (hsrc 0) h)
    · rintro ⟨hv, hvc⟩
      rw [← htgt] at hv
      refine ⟨φ.symm v, ?_, φ.right_inv hv⟩
      intro h
      apply hvc
      rw [mem_singleton_iff] at h ⊢
      rw [← φ.right_inv hv, h, hzero]
  rw [← himg]
  exact h0.image _ (OpenPartialHomeomorph.continuous_univBall c r).continuousOn

variable {X : Type*} [TopologicalSpace X]

/-- A planar point has arbitrarily small open neighbourhoods that stay connected when the point
is removed. -/
theorem IsPlanarAt.exists_isOpen_isConnected_diff {x : X} (hx : IsPlanarAt x) {O : Set X}
    (hO : O ∈ 𝓝 x) : ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ IsConnected (N \ {x}) := by
  obtain ⟨e, he⟩ := hx
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' interior O) :=
    e.isOpen_inter_preimage_symm isOpen_interior
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' interior O := by
    refine ⟨e.map_source he, ?_⟩
    rw [mem_preimage, e.left_inv he]
    exact mem_interior_iff_mem_nhds.2 hO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r, e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨he, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyb⟩
    have := (hball hyb).2
    rw [mem_preimage, e.left_inv hy] at this
    exact interior_subset this
  · have himg : (e.source ∩ e ⁻¹' Metric.ball (e x) r) \ {x} =
        e.symm '' (Metric.ball (e x) r \ {e x}) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyb⟩, hyx⟩
        refine ⟨e y, ⟨hyb, fun h => hyx (e.injOn hy he h)⟩, e.left_inv hy⟩
      · rintro ⟨v, ⟨hv, hvx⟩, rfl⟩
        have hvt : v ∈ e.target := (hball hv).1
        refine ⟨⟨e.map_target hvt, ?_⟩, ?_⟩
        · rw [mem_preimage, e.right_inv hvt]
          exact hv
        · intro h
          apply hvx
          rw [mem_singleton_iff] at h ⊢
          rw [← e.right_inv hvt, h]
    rw [himg]
    refine (isConnected_ball_diff_center (e x) hr).image _ (e.continuousOn_symm.mono ?_)
    exact fun v hv => (hball hv.1).1

/-- A planar point is not isolated: every neighbourhood contains another point. -/
theorem IsPlanarAt.exists_mem_ne {x : X} (hx : IsPlanarAt x) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ y ∈ O, y ≠ x := by
  obtain ⟨N, -, -, hNO, hN⟩ := hx.exists_isOpen_isConnected_diff hO
  obtain ⟨y, hy, hyx⟩ := hN.nonempty
  exact ⟨y, hNO hy, hyx⟩

/-- The points of the complement of `U` that are not in the complement of `U ∪ P` are the
points of `P`. -/
theorem compl_range_inclusion_compl_union {M : Type*} {U P : Set M} :
    (range (inclusion (compl_subset_compl.2 subset_union_left) : ↥(U ∪ P)ᶜ → ↥Uᶜ))ᶜ =
      Subtype.val ⁻¹' P := by
  rw [range_inclusion]
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, mem_preimage, not_and, not_not]
  exact ⟨fun h => h x.2, fun h _ => h⟩

/-- In a compact space, the complement of finitely many open discs (images of the open unit disc
under open maps of the plane) is compact. -/
theorem isCompact_compl_discs {M : Type*} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (hD : ∀ j, IsOpenMap (D j)) :
    IsCompact (⋃ j, D j '' Metric.ball 0 1)ᶜ :=
  (isOpen_iUnion fun j => hD j _ Metric.isOpen_ball).isClosed_compl.isCompact

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Let `U` be a subset with compact complement of a Hausdorff space `M` and `P` a finite set of
planar points in the interior of the complement of `U`.  Every compact Hausdorff space that
contains the complement of `U ∪ P` as a dense open subspace with finitely many further points has
at most as many further points as `P` has points. -/
theorem ncard_compl_range_le {U P : Set M} (hU : IsCompact Uᶜ) (hP : P.Finite)
    (hPU : P ⊆ interior Uᶜ) (hplanar : ∀ x ∈ P, IsPlanarAt x)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {f : ↥(U ∪ P)ᶜ → Z}
    (hf : IsOpenEmbedding f) (hd : DenseRange f) (hfin : (range f)ᶜ.Finite) :
    (range f)ᶜ.ncard ≤ P.ncard := by
  classical
  obtain ⟨V, hV, hVdisj⟩ := hfin.t2_separation
  -- the part of `Z` away from the new points is a compact subset of the range
  have hCclosed : IsClosed (⋃ z ∈ (range f)ᶜ, V z)ᶜ :=
    (isOpen_biUnion fun z _ => (hV z).2).isClosed_compl
  have hCrange : (⋃ z ∈ (range f)ᶜ, V z)ᶜ ⊆ range f := by
    intro c hc
    by_contra hcr
    exact hc (mem_biUnion (show c ∈ (range f)ᶜ from hcr) (hV c).1)
  have hC' : IsCompact (f ⁻¹' (⋃ z ∈ (range f)ᶜ, V z)ᶜ) :=
    hf.isInducing.isCompact_preimage' hCclosed.isCompact hCrange
  have hC''closed : IsClosed ((Subtype.val : ↥(U ∪ P)ᶜ → M) '' (f ⁻¹' (⋃ z ∈ (range f)ᶜ, V z)ᶜ)) :=
    (hC'.image continuous_subtype_val).isClosed
  -- punctured neighbourhoods of the points of `P`
  have hN : ∀ x ∈ P, ∃ N : Set M, IsOpen N ∧ x ∈ N ∧
      N ⊆ interior Uᶜ ∩ ((Subtype.val : ↥(U ∪ P)ᶜ → M) ''
        (f ⁻¹' (⋃ z ∈ (range f)ᶜ, V z)ᶜ))ᶜ ∩ (P \ {x})ᶜ ∧ IsConnected (N \ {x}) := by
    intro x hx
    refine (hplanar x hx).exists_isOpen_isConnected_diff (IsOpen.mem_nhds
      ((isOpen_interior.inter hC''closed.isOpen_compl).inter
        (hP.subset sdiff_subset).isClosed.isOpen_compl) ⟨⟨hPU hx, ?_⟩, fun h => h.2 rfl⟩)
    rintro ⟨c, -, hc⟩
    exact c.2 (Or.inr (hc ▸ hx))
  choose! N hNo hNx hNsub hNconn using hN
  have hNU : ∀ x ∈ P, ∀ m ∈ N x, m ∉ U := fun x hx m hm hmU =>
    interior_subset (hNsub x hx hm).1.1 hmU
  have hNP : ∀ x ∈ P, ∀ m ∈ N x, m ∈ P → m = x := fun x hx m hm hmP => by
    by_contra hne
    exact (hNsub x hx hm).2 ⟨hmP, hne⟩
  -- the punctured neighbourhoods inside the subspace
  have himg : ∀ x ∈ P, (Subtype.val : ↥(U ∪ P)ᶜ → M) '' (Subtype.val ⁻¹' N x) = N x \ {x} := by
    intro x hx
    ext m
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, fun h => t.2 (Or.inr (h ▸ hx))⟩
    · rintro ⟨hm, hmx⟩
      refine ⟨⟨m, ?_⟩, hm, rfl⟩
      rintro (h | h)
      · exact hNU x hx m hm h
      · exact hmx (hNP x hx m hm h)
  have hN'conn : ∀ x ∈ P, IsConnected ((Subtype.val : ↥(U ∪ P)ᶜ → M) ⁻¹' N x) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm⟩ := (hNconn x hx).nonempty
      rw [← himg x hx] at hm
      obtain ⟨t, ht, -⟩ := hm
      exact ⟨t, ht⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image, himg x hx]
      exact (hNconn x hx).isPreconnected
  have hfN : ∀ x ∈ P, f '' (Subtype.val ⁻¹' N x) ⊆ ⋃ z ∈ (range f)ᶜ, V z := by
    rintro x hx _ ⟨t, ht, rfl⟩
    by_contra hcon
    exact (hNsub x hx ht).1.2 ⟨t, hcon, rfl⟩
  -- a punctured neighbourhood that meets one of the separating open sets lies inside it
  have hone : ∀ x ∈ P, ∀ z ∈ (range f)ᶜ, (f '' (Subtype.val ⁻¹' N x) ∩ V z).Nonempty →
      f '' (Subtype.val ⁻¹' N x) ⊆ V z := by
    intro x hx z hz hne
    refine IsPreconnected.subset_left_of_subset_union (hV z).2
      (isOpen_biUnion fun z' (_ : z' ∈ (range f)ᶜ \ {z}) => (hV z').2) ?_ ?_ hne
      (((hN'conn x hx).image _ hf.continuous.continuousOn).isPreconnected)
    · rw [disjoint_iUnion₂_right]
      intro z' hz'
      exact hVdisj hz hz'.1 (fun h => hz'.2 h.symm)
    · intro w hw
      obtain ⟨z', hz', hwz'⟩ := mem_iUnion₂.1 (hfN x hx hw)
      by_cases h : z' = z
      · exact Or.inl (h ▸ hwz')
      · exact Or.inr (mem_biUnion (show z' ∈ (range f)ᶜ \ {z} from ⟨hz', h⟩) hwz')
  -- every new point is approached through one of the punctured neighbourhoods
  have hex : ∀ z ∈ (range f)ᶜ, ∃ x ∈ P, (f '' (Subtype.val ⁻¹' N x) ∩ V z).Nonempty := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have hG : IsCompact (Uᶜ \ ⋃ x ∈ P, N x) := hU.diff (isOpen_biUnion fun x hx => hNo x hx)
    have hGsub : Uᶜ \ ⋃ x ∈ P, N x ⊆ range (Subtype.val : ↥(U ∪ P)ᶜ → M) := by
      rintro m ⟨hmU, hmN⟩
      rw [Subtype.range_coe]
      rintro (h | h)
      · exact hmU h
      · exact hmN (mem_biUnion h (hNx m h))
    have hG' : IsCompact ((Subtype.val : ↥(U ∪ P)ᶜ → M) ⁻¹' (Uᶜ \ ⋃ x ∈ P, N x)) :=
      IsInducing.subtypeVal.isCompact_preimage' hG hGsub
    have hsub : V z ∩ range f ⊆ f '' (Subtype.val ⁻¹' (Uᶜ \ ⋃ x ∈ P, N x)) := by
      rintro _ ⟨hw, t, rfl⟩
      refine ⟨t, ⟨fun h => t.2 (Or.inl h), ?_⟩, rfl⟩
      intro h
      obtain ⟨x, hx, htx⟩ := mem_iUnion₂.1 h
      have hmem : f t ∈ f '' (Subtype.val ⁻¹' N x) ∩ V z := ⟨⟨t, htx, rfl⟩, hw⟩
      rw [hcon x hx] at hmem
      exact hmem
    have hzcl : z ∈ closure (V z ∩ range f) := by
      rw [mem_closure_iff]
      intro o ho hzo
      have := hd.inter_open_nonempty (o ∩ V z) (ho.inter (hV z).2) ⟨z, hzo, (hV z).1⟩
      obtain ⟨w, ⟨hwo, hwV⟩, hwr⟩ := this
      exact ⟨w, hwo, hwV, hwr⟩
    have hzimg : z ∈ f '' (Subtype.val ⁻¹' (Uᶜ \ ⋃ x ∈ P, N x)) :=
      (hG'.image hf.continuous).isClosed.closure_subset_iff.2 hsub hzcl
    exact hz (image_subset_range _ _ hzimg)
  rcases (range f)ᶜ.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · rw [hemp, ncard_empty]
    exact Nat.zero_le _
  obtain ⟨x₀, -, -⟩ := hex z₀ hz₀
  have : Nonempty M := ⟨x₀⟩
  choose! σ hσP hσ using hex
  refine Set.ncard_le_ncard_of_injOn σ hσP ?_ hP
  intro z hz z' hz' hzz'
  by_contra hne
  have h1 := hone _ (hσP z hz) z hz (hσ z hz)
  have h2 := hone _ (hσP z' hz') z' hz' (hσ z' hz')
  rw [← hzz'] at h2
  obtain ⟨w, hw⟩ := ((hN'conn _ (hσP z hz)).image f hf.continuous.continuousOn).nonempty
  exact (hVdisj hz hz' hne).le_bot ⟨h1 hw, h2 hw⟩

/-- For a finite set `P` of points of a Hausdorff space, the complement of `U ∪ P` is an open
subspace of the complement of `U`. -/
theorem isOpenEmbedding_inclusion_compl_union {U P : Set M} (hP : P.Finite) :
    IsOpenEmbedding (inclusion (compl_subset_compl.2 subset_union_left) :
      ↥(U ∪ P)ᶜ → ↥Uᶜ) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  have : {x : ↥Uᶜ | (x : M) ∈ (U ∪ P)ᶜ} = Subtype.val ⁻¹' Pᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, mem_preimage]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [this]
  exact hP.isClosed.isOpen_compl.preimage continuous_subtype_val

/-- If the points of `P` are planar interior points of the complement of `U`, the complement of
`U ∪ P` is dense in the complement of `U`. -/
theorem denseRange_inclusion_compl_union {U P : Set M} (hP : P.Finite)
    (hPU : P ⊆ interior Uᶜ) (hplanar : ∀ x ∈ P, IsPlanarAt x) :
    DenseRange (inclusion (compl_subset_compl.2 subset_union_left) : ↥(U ∪ P)ᶜ → ↥Uᶜ) := by
  intro k
  by_cases hk : (k : M) ∈ P
  · rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨O, hO, hOt⟩ := (mem_nhds_subtype _ k t).1 ht
    have hO' : O ∩ interior Uᶜ ∩ (P \ {(k : M)})ᶜ ∈ 𝓝 (k : M) :=
      Filter.inter_mem (Filter.inter_mem hO (isOpen_interior.mem_nhds (hPU hk)))
        ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
    obtain ⟨y, ⟨⟨hyO, hyU⟩, hyP⟩, hyk⟩ := (hplanar _ hk).exists_mem_ne hO'
    have hyU' : y ∈ Uᶜ := interior_subset hyU
    have hyP' : y ∉ P := fun h => hyP ⟨h, hyk⟩
    refine ⟨⟨y, hyU'⟩, hOt hyO, ⟨⟨y, ?_⟩, rfl⟩⟩
    rintro (h | h)
    · exact hyU' h
    · exact hyP' h
  · refine subset_closure ⟨⟨k, ?_⟩, rfl⟩
    rintro (h | h)
    · exact k.2 h
    · exact hk h

/-- Half of `Surface.ncard_eq_of_homeomorph`. -/
theorem ncard_le_of_homeomorph {M' : Type*} [TopologicalSpace M'] [T2Space M'] {U P : Set M}
    {U' P' : Set M'} (hU : IsCompact Uᶜ) (hU' : IsCompact U'ᶜ) (hP : P.Finite) (hP' : P'.Finite)
    (hPU : P ⊆ interior Uᶜ) (hPU' : P' ⊆ interior U'ᶜ) (hplanar : ∀ x ∈ P, IsPlanarAt x)
    (hplanar' : ∀ x ∈ P', IsPlanarAt x) (e : ↥(U ∪ P)ᶜ ≃ₜ ↥(U' ∪ P')ᶜ) :
    P'.ncard ≤ P.ncard := by
  have : CompactSpace ↥U'ᶜ := isCompact_iff_compactSpace.1 hU'
  have hrange : range ((inclusion (compl_subset_compl.2 subset_union_left) :
      ↥(U' ∪ P')ᶜ → ↥U'ᶜ) ∘ e) = range (inclusion (compl_subset_compl.2 subset_union_left) :
      ↥(U' ∪ P')ᶜ → ↥U'ᶜ) := e.surjective.range_comp _
  have hcompl : (range ((inclusion (compl_subset_compl.2 subset_union_left) :
      ↥(U' ∪ P')ᶜ → ↥U'ᶜ) ∘ e))ᶜ = Subtype.val ⁻¹' P' := by
    rw [hrange, compl_range_inclusion_compl_union]
  have hsub : P' ⊆ range (Subtype.val : ↥U'ᶜ → M') := by
    rw [Subtype.range_coe]
    exact fun x hx => interior_subset (hPU' hx)
  have hle := ncard_compl_range_le hU hP hPU hplanar
    ((isOpenEmbedding_inclusion_compl_union hP').comp e.isOpenEmbedding)
    (by
      rw [DenseRange, hrange]
      exact denseRange_inclusion_compl_union hP' hPU' hplanar')
    (by
      rw [hcompl]
      exact hP'.preimage Subtype.val_injective.injOn)
  rwa [hcompl, ncard_preimage_of_injective_subset_range Subtype.val_injective hsub] at hle

/-- **The number of punctures is a topological invariant.**  Let `U`, `U'` be subsets with
compact complements of Hausdorff spaces `M`, `M'`, and `P`, `P'` finite sets of planar points in
the interiors of these complements.  If the complements of `U ∪ P` and of `U' ∪ P'` are
homeomorphic, then `P` and `P'` have the same number of points. -/
theorem ncard_eq_of_homeomorph {M' : Type*} [TopologicalSpace M'] [T2Space M'] {U P : Set M}
    {U' P' : Set M'} (hU : IsCompact Uᶜ) (hU' : IsCompact U'ᶜ) (hP : P.Finite) (hP' : P'.Finite)
    (hPU : P ⊆ interior Uᶜ) (hPU' : P' ⊆ interior U'ᶜ) (hplanar : ∀ x ∈ P, IsPlanarAt x)
    (hplanar' : ∀ x ∈ P', IsPlanarAt x) (e : ↥(U ∪ P)ᶜ ≃ₜ ↥(U' ∪ P')ᶜ) :
    P.ncard = P'.ncard :=
  le_antisymm (ncard_le_of_homeomorph hU' hU hP' hP hPU' hPU hplanar' hplanar e.symm)
    (ncard_le_of_homeomorph hU hU' hP hP' hPU hPU' hplanar hplanar' e)

section Discs

variable {n : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Points off the closed discs are interior points of the complement of the open discs. -/
theorem subset_interior_compl_discs (hD : ∀ j, Continuous (D j))
    (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P) :
    P ⊆ interior (⋃ j, D j '' Metric.ball 0 1)ᶜ := by
  have hO : IsOpen (⋃ j, D j '' Metric.closedBall 0 1)ᶜ :=
    (isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall _ _).image (hD j)).isClosed).isOpen_compl
  have hsub : (⋃ j, D j '' Metric.closedBall 0 1)ᶜ ⊆ (⋃ j, D j '' Metric.ball 0 1)ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun j => image_mono Metric.ball_subset_closedBall)
  intro x hx
  refine interior_maximal hsub hO ?_
  rw [mem_compl_iff, mem_iUnion]
  rintro ⟨j, hj⟩
  exact (hDP j).le_bot ⟨hj, hx⟩

/-- **The number of punctures is a topological invariant.**  Let `M`, `M'` be compact Hausdorff
spaces.  Remove from `M` the images of the open unit disc under finitely many open embeddings
`D j` of the plane and a finite set `P` of planar points off the images of the closed unit disc,
and likewise from `M'` with `D' j` and `P'`.  If what is left of `M` is homeomorphic to what is
left of `M'`, then `P` and `P'` have the same number of points. -/
theorem ncard_eq_of_homeomorph_compl_discs [CompactSpace M] {M' : Type*} [TopologicalSpace M']
    [T2Space M'] [CompactSpace M'] {n' : ℕ} (D' : Fin n' → EuclideanSpace ℝ (Fin 2) → M')
    (P' : Set M') (hD : ∀ j, IsOpenEmbedding (D j)) (hD' : ∀ j, IsOpenEmbedding (D' j))
    (hP : P.Finite) (hP' : P'.Finite)
    (hDP : ∀ j, Disjoint (D j '' Metric.closedBall 0 1) P)
    (hDP' : ∀ j, Disjoint (D' j '' Metric.closedBall 0 1) P')
    (hplanar : ∀ x ∈ P, IsPlanarAt x) (hplanar' : ∀ x ∈ P', IsPlanarAt x)
    (e : ↥((⋃ j, D j '' Metric.ball 0 1) ∪ P)ᶜ ≃ₜ ↥((⋃ j, D' j '' Metric.ball 0 1) ∪ P')ᶜ) :
    P.ncard = P'.ncard :=
  ncard_eq_of_homeomorph (isCompact_compl_discs D fun j => (hD j).isOpenMap)
    (isCompact_compl_discs D' fun j => (hD' j).isOpenMap) hP hP'
    (subset_interior_compl_discs D P (fun j => (hD j).continuous) hDP)
    (subset_interior_compl_discs D' P' (fun j => (hD' j).continuous) hDP') hplanar hplanar' e

end Discs

end Surface


end

section

/-
The boundary of a manifold modelled on a two-dimensional space is the set of its points that are
not planar.
-/

/-!
# The manifold boundary of a surface

For a space `S` with charts in a model with corners `I` on a real normed space of dimension two,
the interior points in the sense of Mathlib are the planar points, and the boundary `I.boundary S`
is the set of points that are not planar.  So the boundary does not depend on the charts, and
for a complement of open discs and points in a closed surface it is the union of the boundary
circles.

## Main statements

* `Surface.isPlanarAt_iff_isInteriorPoint`, `Surface.boundary_eq_setOf_not_isPlanarAt`.
-/

open Topology Set

open scoped Manifold

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- An interior point of a manifold modelled on a space of dimension two is planar. -/
theorem isPlanarAt_of_isInteriorPoint (hE : Module.finrank ℝ E = 2) {x : S}
    (hx : I.IsInteriorPoint x) : IsPlanarAt x := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (zero_lt_two.trans_eq hE.symm)
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  rw [ModelWithCorners.isInteriorPoint_iff] at hx
  refine ⟨
    { toFun := fun y => L (extChartAt I x y)
      invFun := fun v => (extChartAt I x).symm (L.symm v)
      source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target
      target := L.symm ⁻¹' interior (extChartAt I x).target
      map_source' := fun y hy => by
        rw [mem_preimage, L.symm_apply_apply]
        exact hy.2
      map_target' := fun v hv => by
        have hv' : L.symm v ∈ (extChartAt I x).target := interior_subset hv
        refine ⟨(extChartAt I x).map_target hv', ?_⟩
        rw [mem_preimage, (extChartAt I x).right_inv hv']
        exact hv
      left_inv' := fun y hy => by
        rw [L.symm_apply_apply]
        exact (extChartAt I x).left_inv hy.1
      right_inv' := fun v hv => by
        rw [(extChartAt I x).right_inv (interior_subset hv), L.apply_symm_apply]
      open_source := (continuousOn_extChartAt x).isOpen_inter_preimage
        (isOpen_extChartAt_source x) isOpen_interior
      open_target := isOpen_interior.preimage L.symm.continuous
      continuousOn_toFun := L.continuous.comp_continuousOn
        ((continuousOn_extChartAt x).mono inter_subset_left)
      continuousOn_invFun := (continuousOn_extChartAt_symm x).comp
        L.symm.continuous.continuousOn (fun v hv => interior_subset hv) }, ?_⟩
  exact ⟨mem_extChartAt_source x, hx⟩

/-- A boundary point of a manifold modelled on a space of dimension two is not planar.  This
rests on invariance of domain in the plane. -/
theorem not_isPlanarAt_of_isBoundaryPoint (hE : Module.finrank ℝ E = 2) {x : S}
    (hx : I.IsBoundaryPoint x) : ¬ IsPlanarAt x := by
  rintro ⟨ψ, hψ⟩
  set W : Set (EuclideanSpace ℝ (Fin 2)) := ψ.target ∩ ψ.symm ⁻¹' (extChartAt I x).source with hW
  have hWo : IsOpen W := ψ.isOpen_inter_preimage_symm (isOpen_extChartAt_source x)
  have hfc : ContinuousOn (fun v => extChartAt I x (ψ.symm v)) W :=
    (continuousOn_extChartAt x).comp (ψ.continuousOn_symm.mono inter_subset_left)
      (fun v hv => hv.2)
  have hfi : InjOn (fun v => extChartAt I x (ψ.symm v)) W := by
    intro v hv w hw hvw
    exact ψ.symm.injOn hv.1 hw.1 ((extChartAt I x).injOn hv.2 hw.2 hvw)
  have hopen : IsOpen ((fun v => extChartAt I x (ψ.symm v)) '' W) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin hE hWo hfc
      hfi
  have hsub : (fun v => extChartAt I x (ψ.symm v)) '' W ⊆ range I := by
    rintro _ ⟨v, hv, rfl⟩
    exact extChartAt_target_subset_range x ((extChartAt I x).map_source hv.2)
  have hmem : extChartAt I x x ∈ (fun v => extChartAt I x (ψ.symm v)) '' W := by
    refine ⟨ψ x, ⟨ψ.map_source hψ, ?_⟩, ?_⟩
    · rw [mem_preimage, ψ.left_inv hψ]
      exact mem_extChartAt_source x
    · simp only [ψ.left_inv hψ]
  have hint : extChartAt I x x ∈ interior (range I) := interior_maximal hsub hopen hmem
  exact disjoint_interior_frontier.le_bot ⟨hint, hx⟩

/-- In a manifold modelled on a space of dimension two, the planar points are the interior
points. -/
theorem isPlanarAt_iff_isInteriorPoint (hE : Module.finrank ℝ E = 2) {x : S} :
    IsPlanarAt x ↔ I.IsInteriorPoint x := by
  constructor
  · intro h
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => not_isPlanarAt_of_isBoundaryPoint I hE hb h
  · exact isPlanarAt_of_isInteriorPoint I hE

/-- The boundary of a manifold modelled on a space of dimension two is the set of its points
that are not planar. -/
theorem boundary_eq_setOf_not_isPlanarAt (hE : Module.finrank ℝ E = 2) :
    I.boundary S = {x : S | ¬ IsPlanarAt x} := by
  ext x
  change I.IsBoundaryPoint x ↔ ¬ IsPlanarAt x
  rw [isPlanarAt_iff_isInteriorPoint I hE, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    not_not]

/-- A manifold modelled on a space of dimension two has no boundary exactly when all its points
are planar. -/
theorem boundary_eq_empty_iff (hE : Module.finrank ℝ E = 2) :
    I.boundary S = ∅ ↔ ∀ x : S, IsPlanarAt x := by
  rw [boundary_eq_setOf_not_isPlanarAt I hE, eq_empty_iff_forall_notMem]
  exact forall_congr' fun x => not_not

end Surface


end
