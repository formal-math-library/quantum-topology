/-
The boundary, in the sense of charts, of a surface of type `(g, n, p)`.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.TopManifold.PlanarDomain

/-!
# The boundary of a surface of type `(g, n, p)`

A space of type `(g, n, p)` in the sense of `Surface.IsOfType` is a surface with boundary in the
sense of charts, its boundary points are the points of its `n` boundary circles, and so its
boundary is empty exactly when `n = 0`.

The only point is the half-plane chart at a point of a boundary circle.  The circle bounds an
embedded disc `D j`, and near the circle the surface is the image under `D j` of the outside of the
open unit disc of the plane, which the inversion in the unit circle carries to the closed unit
disc (`Canon.Lemmas.TopManifold.PlanarDomain`).

## Main statements

* `TopManifold.exists_openPartialHomeomorph_subtype_of_isOpenEmbedding`: subspaces that
  correspond under an open embedding are locally homeomorphic.
* `TopManifold.mem_boundary_iff_of_outside_disc`: a subspace that is locally the image of the
  outside of the open unit disc under an open embedding of the plane has the image of the unit
  circle as boundary there.
* `Surface.mem_boundary_compl_discs_iff`, `Surface.isTopologicalManifold_compl_discs`: the
  complement of open discs with disjoint closures and of finitely many points in a surface
  without boundary is a surface, and its boundary consists of the circles.
* `Surface.IsOfType.isTopologicalManifold`: a space of type `(g, n, p)` is a surface.
* `Surface.IsOfType.topManifold_boundary_eq_setOf_not_isPlanarAt`: its boundary points are the
  points without a planar neighbourhood.
* `Surface.IsOfType.topManifold_boundary_eq_empty_iff`: its boundary is empty exactly when
  `n = 0`.
-/

open Set Metric Topology

namespace TopManifold

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]

/-- **Subspaces that correspond under an open embedding are locally homeomorphic.**  Let `D` be an
open embedding of `Y` in `M`, and let `A ⊆ M` and `T ⊆ Y` be such that, for the points `y` with
`D y` in an open set `W`, the point `D y` lies in `A` exactly when `y` lies in `T`.  Then for
every `y` in `T` with `D y` in `W` there is a partial homeomorphism of the subspace `A` to the
subspace `T`, defined at `D y`, which sends `D y` to `y`. -/
theorem exists_openPartialHomeomorph_subtype_of_isOpenEmbedding {D : Y → M}
    (hD : IsOpenEmbedding D) {A W : Set M} {T : Set Y} (hW : IsOpen W)
    (h : ∀ y, D y ∈ W → (D y ∈ A ↔ y ∈ T)) {y : Y} (hy : y ∈ T) (hyW : D y ∈ W)
    (hA : D y ∈ A) :
    ∃ Ψ : OpenPartialHomeomorph A T, (⟨D y, hA⟩ : A) ∈ Ψ.source ∧ Ψ ⟨D y, hA⟩ = ⟨y, hy⟩ := by
  have : Nonempty Y := ⟨y⟩
  have hleft : ∀ y' : Y, (hD.toOpenPartialHomeomorph D).symm (D y') = y' := fun y' =>
    hD.toOpenPartialHomeomorph_left_inv D
  have hU : IsOpen (range D ∩ W) := hD.isOpen_range.inter hW
  have hsrc : D y ∈ range D ∩ W := ⟨⟨y, rfl⟩, hyW⟩
  refine ⟨subtypeChart (p := (· ∈ A)) (q := (· ∈ T)) (hD.toOpenPartialHomeomorph D).symm D
    (range D ∩ W) (D ⁻¹' W) ⟨D y, hA⟩ ⟨y, hy⟩ hU (hW.preimage hD.continuous) ?_ ?_ ?_ ?_ ?_
    hD.continuous.continuousOn, hsrc, Subtype.ext ?_⟩
  · rintro x hxA ⟨⟨y', rfl⟩, hxW⟩
    rw [hleft]
    exact ⟨(h y' hxW).1 hxA, hxW⟩
  · intro y' hy' hy'W
    exact ⟨(h y' hy'W).2 hy', ⟨y', rfl⟩, hy'W⟩
  · rintro x - ⟨⟨y', rfl⟩, -⟩
    rw [hleft]
  · intro y' _ _
    exact hleft y'
  · refine (hD.toOpenPartialHomeomorph D).continuousOn_symm.mono ?_
    rintro x ⟨-, hx, -⟩
    rwa [hD.toOpenPartialHomeomorph_target]
  · rw [subtypeChart_apply hsrc]
    exact hleft y

/-- Let `D` be an open embedding of the complex plane in `M` and let `A ⊆ M` be a set which, inside
an open set `W`, is the image under `D` of the outside of the open unit disc.  Then a point `D z`
of `A` in `W` is a boundary point of `A` exactly when `z` lies on the unit circle. -/
theorem mem_boundary_iff_of_outside_disc {D : ℂ → M} (hD : IsOpenEmbedding D) {A W : Set M}
    (hW : IsOpen W) (h : ∀ w, D w ∈ W → (D w ∈ A ↔ 1 ≤ ‖w‖)) {z : ℂ} (hzW : D z ∈ W)
    (hA : D z ∈ A) : (⟨D z, hA⟩ : A) ∈ boundary 2 A ↔ ‖z‖ = 1 := by
  have hz : z ∈ {w : ℂ | 1 ≤ ‖w‖} := (h z hzW).1 hA
  obtain ⟨Ψ, hsrc, hval⟩ := exists_openPartialHomeomorph_subtype_of_isOpenEmbedding
    (T := {w : ℂ | 1 ≤ ‖w‖}) hD hW h hz hzW hA
  rw [← mem_boundary_iff_of_mem_openPartialHomeomorph_source Ψ hsrc, hval,
    mem_boundary_iff_of_forall_mem_iff_le_norm_sub (a := 0) ⟨z, hz⟩ one_pos isOpen_univ
      (mem_univ _) (fun w _ => by simp), sub_zero]

end TopManifold

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ}
  (D : Fin n → EuclideanSpace ℝ (Fin 2) → M) (P : Set M)

/-- Let `M` be a Hausdorff space all of whose points are planar, let `D j` be open embeddings of
the plane in `M` whose images of the closed unit disc are pairwise disjoint, and `P` a finite set
of points off these images.  In the complement of the images of the open unit disc and of `P`,
the boundary points are exactly the points of the images of the unit circle. -/
theorem mem_boundary_compl_discs_iff (hM : ∀ x : M, IsPlanarAt x)
    (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P)
    (x : ↥(((⋃ j, D j '' ball 0 1) ∪ P)ᶜ)) :
    x ∈ TopManifold.boundary 2 ↥(((⋃ j, D j '' ball 0 1) ∪ P)ᶜ) ↔
      (x : M) ∈ ⋃ j, D j '' sphere 0 1 := by
  constructor
  · intro hx
    by_contra hcirc
    have hpl : IsPlanarAt x := by
      by_contra hnp
      exact hcirc
        ((not_isPlanarAt_compl_discs_iff D P hM (fun j => (hD j).continuous) hP x).1 hnp)
    obtain ⟨Ψ, hΨ⟩ := hpl
    exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ hx
  · intro hx
    obtain ⟨j, u, hu, hux⟩ := mem_iUnion.1 hx
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hucl : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := sphere_subset_closedBall hu
    -- the plane of the disc `D j`, as the complex plane
    let E : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
    have hDE : IsOpenEmbedding (D j ∘ E) := (hD j).comp E.toHomeomorph.isOpenEmbedding
    -- the complement of the other closed discs and of the points
    have hW : IsOpen ((⋃ i ∈ {i | i ≠ j}, D i '' closedBall 0 1) ∪ P)ᶜ :=
      (((toFinite {i | i ≠ j}).isClosed_biUnion fun i _ =>
        ((isCompact_closedBall _ _).image (hD i).continuous).isClosed).union
          hP.isClosed).isOpen_compl
    have hoff : ∀ w : ℂ, (D j ∘ E) w ∈ ((⋃ i ∈ {i | i ≠ j}, D i '' closedBall 0 1) ∪ P)ᶜ →
        ((D j ∘ E) w ∈ ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ ↔ 1 ≤ ‖w‖) := by
      intro w hw
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hw ⊢
      constructor
      · rintro ⟨hball, -⟩
        by_contra hlt
        refine hball j ⟨E w, ?_, rfl⟩
        rw [mem_ball_zero_iff, E.norm_map]
        exact not_le.1 hlt
      · intro h1
        refine ⟨fun i => ?_, hw.2⟩
        rintro ⟨v, hv, hvw⟩
        by_cases hij : i = j
        · subst hij
          have hvE : v = E w := (hD i).injective hvw
          rw [hvE, mem_ball_zero_iff, E.norm_map] at hv
          exact absurd h1 (not_le.2 hv)
        · exact hw.1 i hij ⟨v, ball_subset_closedBall hv, hvw⟩
    have hzE : (D j ∘ E) (E.symm u) = (x : M) := by
      change D j (E (E.symm u)) = _
      rw [E.apply_symm_apply, hux]
    have hzW : (D j ∘ E) (E.symm u) ∈ ((⋃ i ∈ {i | i ≠ j}, D i '' closedBall 0 1) ∪ P)ᶜ := by
      rw [hzE, ← hux]
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨fun i hij hi => (hdisj hij).le_bot ⟨hi, mem_image_of_mem _ hucl⟩,
        fun hp => (hDP j).le_bot ⟨mem_image_of_mem _ hucl, hp⟩⟩
    have hzA : (D j ∘ E) (E.symm u) ∈ ((⋃ j, D j '' ball 0 1) ∪ P)ᶜ := hzE ▸ x.2
    have hb := (TopManifold.mem_boundary_iff_of_outside_disc hDE hW hoff hzW hzA).2
      (by rw [E.symm.norm_map, hu1])
    have hxz : x = ⟨(D j ∘ E) (E.symm u), hzA⟩ := Subtype.ext hzE.symm
    rw [hxz]
    exact hb

/-- Let `M` be a second countable Hausdorff space all of whose points are planar, let `D j` be
open embeddings of the plane in `M` whose images of the closed unit disc are pairwise disjoint,
and `P` a finite set of points off these images.  The complement of the images of the open unit
disc and of `P` is a surface with boundary. -/
theorem isTopologicalManifold_compl_discs [SecondCountableTopology M]
    (hM : ∀ x : M, IsPlanarAt x) (hD : ∀ j, IsOpenEmbedding (D j))
    (hdisj : Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)))
    (hP : P.Finite) (hDP : ∀ j, Disjoint (D j '' closedBall 0 1) P) :
    TopManifold.IsTopologicalManifold 2 ↥(((⋃ j, D j '' ball 0 1) ∪ P)ᶜ) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  by_cases hx : (x : M) ∈ ⋃ j, D j '' sphere 0 1
  · exact Or.inr ⟨inferInstance, (mem_boundary_compl_discs_iff D P hM hD hdisj hP hDP x).2 hx⟩
  · refine Or.inl ?_
    by_contra hnp
    exact hx ((not_isPlanarAt_compl_discs_iff D P hM (fun j => (hD j).continuous) hP x).1 hnp)

variable {S : Type*} [TopologicalSpace S] {g p : ℕ}

/-- **A space of type `(g, n, p)` is a surface with boundary**: it is second countable and
Hausdorff, and every point has a neighbourhood homeomorphic to an open subset of the plane, or
to an open subset of the closed half-plane in which the point lies on the bounding line. -/
theorem IsOfType.isTopologicalManifold (h : IsOfType S g n p) :
    TopManifold.IsTopologicalManifold 2 S := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have hX := isTopologicalManifold_compl_discs D (P : Set (standard g))
    (fun x => StandardModel.exists_chart g x) hD hdisj P.finite_toSet hDP
  exact hX.of_homeomorph e.symm

/-- The boundary points of a space of type `(g, n, p)` are its points without a neighbourhood
homeomorphic to an open subset of the plane. -/
theorem IsOfType.topManifold_boundary_eq_setOf_not_isPlanarAt (h : IsOfType S g n p) :
    TopManifold.boundary 2 S = {s | ¬ IsPlanarAt s} :=
  Set.ext fun s => h.isTopologicalManifold.mem_boundary_iff s

/-- **The boundary of a surface of type `(g, n, p)` is empty exactly when `n = 0`.** -/
theorem IsOfType.topManifold_boundary_eq_empty_iff (h : IsOfType S g n p) :
    TopManifold.boundary 2 S = ∅ ↔ n = 0 := by
  rw [h.isTopologicalManifold.boundary_eq_empty_iff]
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  exact forall_isPlanarAt_iff_of_homeomorph D (P : Set (standard g))
    (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e

end Surface
