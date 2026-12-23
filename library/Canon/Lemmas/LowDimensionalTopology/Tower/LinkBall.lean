/-
A triangulated tetrahedron around closed polygons of space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# A ball around a link

Closed polygons of space lie inside a tetrahedron, and the tetrahedron has a triangulation of size
polynomial in the number of edges in which every edge of the polygons is a path of edges.

## Main results

* `LowDimensionalTopology.Tower.exists_basis_around`: a tetrahedron around a bounded set.
* `LowDimensionalTopology.Tower.exists_linkBall`: **the triangulated ball**.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A bounded set lies inside a large tetrahedron. -/
theorem exists_basis_around {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : Bornology.IsBounded X) :
    ∃ b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)),
      X ⊆ interior (convexHull ℝ (range b)) := by
  obtain ⟨b₀⟩ : Nonempty (AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  set z := Finset.univ.centroid ℝ b₀
  have hz : z ∈ interior (convexHull ℝ (range b₀)) := b₀.centroid_mem_interior_convexHull
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  obtain ⟨R, hR⟩ := hX.subset_closedBall z
  set s := (max R 0 + 1) / r with hs
  have hs0 : 0 < s := by positivity
  let f := AffineEquiv.homothetyUnitsMulHom z (Units.mk0 s hs0.ne')
  have hind : AffineIndependent ℝ (f ∘ b₀) :=
    b₀.ind.map' f.toAffineMap f.injective
  refine ⟨⟨f ∘ b₀, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩,
    fun x hx => ?_⟩
  show x ∈ interior (convexHull ℝ (range (f ∘ b₀)))
  rw [range_comp, show convexHull ℝ (f '' range b₀) = f '' convexHull ℝ (range b₀) from
    (f.toAffineMap.image_convexHull _).symm]
  refine interior_maximal (t := f '' Metric.ball z r) (image_mono hball) ?_ ?_
  · exact (f.toContinuousAffineEquiv.toHomeomorph.isOpen_image).2 Metric.isOpen_ball
  · refine ⟨z + s⁻¹ • (x - z), ?_, ?_⟩
    · have h := hR hx
      rw [Metric.mem_closedBall, dist_eq_norm] at h
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0, hs, div_mul_cancel₀ _ hr.ne']
      linarith [le_max_left R 0]
    · show AffineMap.homothety z s (z + s⁻¹ • (x - z)) = x
      simp [AffineMap.homothety_apply, smul_smul, hs0.ne']

/-- **The triangulated ball around closed polygons.**  Polygons with `n` edges in all lie inside a
tetrahedron with a triangulation of at most `(128 (n + 1) + 2) ^ 12` simplices in which every edge
is a union of simplices with at most two vertices. -/
theorem exists_linkBall {k m : ℕ} [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    ∃ (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
      (T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))),
      (∀ i t, polyCurve v i t ∈ interior (convexHull ℝ (range b))) ∧
      T.card ≤ (128 * (k * m + 1) + 2) ^ 12 ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
        AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
        ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      convexHull ℝ (range b) = ⋃ s ∈ T, convexHull ℝ (s : Set _) ∧
      (∀ x ∈ frontier (convexHull ℝ (range b)), ∃ s ∈ T,
        convexHull ℝ (s : Set _) ⊆ frontier (convexHull ℝ (range b)) ∧
          x ∈ convexHull ℝ (s : Set _)) ∧
      ∀ a, ∀ x ∈ segment ℝ (v a) (v (cyclicNext (Fin k) m a)), ∃ s ∈ T, s.card ≤ 2 ∧
        convexHull ℝ (s : Set _) ⊆ segment ℝ (v a) (v (cyclicNext (Fin k) m a)) ∧
          x ∈ convexHull ℝ (s : Set _) := by
  classical
  set e := cyclicNext (Fin k) m
  set X := ⋃ a, segment ℝ (v a) (v (e a)) with hX
  have hXb : Bornology.IsBounded X := by
    refine (isCompact_iUnion fun a => ?_).isBounded
    rw [← convexHull_pair]
    exact (toFinite _).isCompact_convexHull ℝ
  obtain ⟨b, hb⟩ := exists_basis_around hXb
  set C := convexHull ℝ (range b)
  let S : Option (Fin k × ZMod m) → Finset (EuclideanSpace ℝ (Fin 3)) :=
    fun j => j.elim (Finset.univ.image b) fun a => {v a, v (e a)}
  have hS : ∀ j, (S j).card ≤ 4 := by
    rintro (_ | a)
    · exact Finset.card_image_le.trans (Finset.card_fin 4).le
    · exact Finset.card_le_two.trans (by norm_num)
  obtain ⟨T, hcard, hT, hglue, hun, hsub, hfr⟩ :=
    exists_complex_of_hulls (d := 4) S hS (fun i : Fin 0 => i.elim0)
  have hnone : convexHull ℝ (S none : Set _) = C := by simp [S, C]
  have hsome : ∀ a, convexHull ℝ (S (some a) : Set _) = segment ℝ (v a) (v (e a)) := fun a => by
    simp [S]
  have hU : (⋃ j, convexHull ℝ (S j : Set _)) = C := by
    refine Subset.antisymm (iUnion_subset ?_) (hnone ▸ subset_iUnion (fun j => convexHull ℝ
      (S j : Set (EuclideanSpace ℝ (Fin 3)))) none)
    rintro (_ | a)
    · rw [hnone]
    · rw [hsome]
      exact ((subset_iUnion (fun a => segment ℝ (v a) (v (e a))) a).trans hb).trans interior_subset
  rw [hU] at hun hfr
  refine ⟨b, T, fun i t => hb (mem_iUnion.2 ⟨(i, ((⌊t⌋ : ℤ) : ZMod m)), ?_⟩), ?_, fun s hs => ?_,
    hglue, hun, hfr, fun a x hx => ?_⟩
  · rw [polyCurve_eq_edgePoint, edgePoint]
    exact ⟨_, _, sub_nonneg.2 (Int.fract_lt_one t).le, Int.fract_nonneg t, sub_add_cancel _ _, rfl⟩
  · refine hcard.trans ?_
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      finrank_euclideanSpace, add_zero]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
      (?_ : _ ≤ 128 * (k * m + 1) + 1) 3) 1).trans
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) three_ne_zero)) 4
    omega
  · obtain ⟨hne, h4, hind, hdown, -⟩ := hT s hs
    exact ⟨hne, by simpa using h4, hind, hdown⟩
  · obtain ⟨s, hs, hsX, hxs⟩ := hsub (some a) x (by rwa [hsome])
    rw [hsome] at hsX
    refine ⟨s, hs, ?_, hsX, hxs⟩
    have hind : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) := (hT s hs).2.2.1
    have hle : (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        affineSpan ℝ (({v a, v (e a)} : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun y hy => by
      have := hsX (subset_convexHull ℝ _ hy)
      rw [← convexHull_pair] at this
      rw [Finset.coe_pair]
      exact convexHull_subset_affineSpan _ this
    exact (hind.card_le_card_of_subset_affineSpan hle).trans Finset.card_le_two

end LowDimensionalTopology.Tower
