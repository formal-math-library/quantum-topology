/-
Relative framed links in the complement of a closed set, and a closed band around a chord of the
cylinder.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Relative framed links that miss a closed set

A relative framed link of a region `N` which does not meet a closed set `A` is a relative framed
link of the region `N \ A`, with the same framed points: off `A` the region `N \ A` has the
interior and the boundary of `N`.  This is used for the tangles of the cylinder `D² × I` that do
not meet a chord of it, the affine tangles.

The file also gives a closed band around such a chord: the flat annulus of the plane `y = 0`
between the circles of radii `1 / 8` and `1 / 4` about the point `(0, 0, 1 / 2)` is swept out by a
family of one band, so that it is a framed link of `ℝ³`.

## Main results

* `Skein.mem_regionBoundary_diff_iff`: off a closed set `A`, the boundary of `N \ A` is that of
  `N`.
* `Skein.Directed.IsRelLink.diff`: a relative framed link of `N` disjoint from a closed set `A` is a
  relative framed link of `N \ A`.
* `Skein.exists_framedLink_eq_annulus`: the flat annulus about `(0, 0, 1 / 2)` is a framed link.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- Off a closed set `A`, the boundary of the region `N \ A` is the boundary of `N`. -/
theorem mem_regionBoundary_diff_iff {N A : Set W} (hA : IsClosed A) {q : W} (hq : q ∉ A) :
    q ∈ regionBoundary I (N \ A) ↔ q ∈ regionBoundary I N := by
  have hint : q ∈ interior (N \ A) ↔ q ∈ interior N := by
    rw [Set.sdiff_eq, interior_inter, hA.isOpen_compl.interior_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩
  have hcl : q ∈ closure (N \ A) ↔ q ∈ closure N := by
    refine ⟨fun h => closure_mono sdiff_subset h, fun h => ?_⟩
    have := hA.isOpen_compl.inter_closure (t := N) ⟨hq, h⟩
    rwa [inter_comm, ← Set.sdiff_eq] at this
  unfold regionBoundary frontier
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hcl.1 h1, fun h => h2 (hint.2 h)⟩
    · exact Or.inr ⟨h1.1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hcl.2 h1, fun h => h2 (hint.1 h)⟩
    · exact Or.inr ⟨⟨h1, hq⟩, h2⟩

variable [T2Space W] [IsManifold I ∞ W]

/-- A relative framed link of a region `N` that does not meet a closed set `A` is a relative
framed link of the region `N \ A`, with the same framed points. -/
theorem Directed.IsRelLink.diff {N A : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}
    (h : Directed.IsRelLink I N ξ L) (hA : IsClosed A) (hLA : Disjoint L A) :
    Directed.IsRelLink I (N \ A) ξ L := by
  obtain ⟨n, m, b, a, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, rfl⟩ := h
  have hb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ A := fun i s t ht hmem =>
    Set.disjoint_left.1 hLA (Or.inl ⟨i, s, t, ht, rfl⟩) hmem
  have ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p ∉ A := fun j p hp hmem =>
    Set.disjoint_left.1 hLA (Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩) hmem
  refine ⟨n, m, b, a, ⟨h1, fun i s t ht => ?_, h3, h4, h5, h6, fun j p hp => ⟨⟨(h7 j p hp).1,
    ha j p hp⟩, ?_⟩, h8, h9⟩, rfl⟩
  · rw [Set.sdiff_eq, interior_inter, hA.isOpen_compl.interior_eq]
    exact ⟨h2 i s t ht, hb i s t ht⟩
  · rw [mem_regionBoundary_diff_iff hA (ha j p hp)]
    exact (h7 j p hp).2

end Diff

section Annulus

/-- The affine map `(x, y, z) ↦ (x / 8, z / 8, 1 / 2 + y / 8)` of `ℝ³`: it carries the plane
`z = 0` to the plane `y = 0` and the origin to the point `(0, 0, 1 / 2)`. -/
private def toAnnulus (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / 8, p 2 / 8, 1 / 2 + p 1 / 8]

/-- The inverse of `toAnnulus`. -/
private def ofAnnulus (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[8 * q 0, 8 * (q 2 - 1 / 2), 8 * q 1]

/-- The map `ofAnnulus` is a left inverse of `toAnnulus`. -/
private theorem ofAnnulus_toAnnulus (p : EuclideanSpace ℝ (Fin 3)) :
    ofAnnulus (toAnnulus p) = p := by
  ext i
  fin_cases i <;> simp [ofAnnulus, toAnnulus] <;> ring

/-- Each coordinate function of `EuclideanSpace ℝ (Fin 3)` is smooth. -/
private theorem contDiff_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
  contDiff_euclidean.1 contDiff_id i

/-- The map `toAnnulus` is smooth. -/
private theorem contDiff_toAnnulus : ContDiff ℝ ∞ toAnnulus := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [toAnnulus] using (contDiff_coord 0).div_const 8
  · simpa [toAnnulus] using (contDiff_coord 2).div_const 8
  · simpa [toAnnulus] using contDiff_const.add ((contDiff_coord 1).div_const 8)

/-- The map `ofAnnulus` is smooth. -/
private theorem contDiff_ofAnnulus : ContDiff ℝ ∞ ofAnnulus := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [ofAnnulus] using contDiff_const.mul (contDiff_coord 0)
  · simpa [ofAnnulus] using contDiff_const.mul ((contDiff_coord 2).sub contDiff_const)
  · simpa [ofAnnulus] using contDiff_const.mul (contDiff_coord 1)

/-- The map `toAnnulus` carries the standard annulus onto the annulus of the plane `y = 0` between
the circles of radii `1 / 8` and `1 / 4` about the point `(0, 0, 1 / 2)`. -/
private theorem image_toAnnulus_standardAnnulus :
    toAnnulus '' standardAnnulus =
      {p | p 1 = 0 ∧ 1 / 64 ≤ p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
        p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h2, h3, h4⟩, rfl⟩
    simp only [toAnnulus, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨by rw [h2]; norm_num, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨ofAnnulus q, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [ofAnnulus, h1]
    · simp only [ofAnnulus, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simp only [ofAnnulus, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · ext i
      fin_cases i <;> simp [ofAnnulus, toAnnulus, h1]

/-- **A closed band in the plane `y = 0`.**  The flat annulus of the plane `y = 0` between the
circles of radii `1 / 8` and `1 / 4` about the point `(0, 0, 1 / 2)` is a framed link of `ℝ³`. -/
theorem exists_framedLink_eq_annulus :
    ∃ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      (K : Set (EuclideanSpace ℝ (Fin 3))) =
        {p | p 1 = 0 ∧ 1 / 64 ≤ p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ∧
          p 0 ^ 2 + (p 2 - 1 / 2) ^ 2 ≤ 1 / 16} := by
  have hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun (_ : Fin 1) p => toAnnulus (tiltedBand 0 p)) := by
    refine (isBandFamily_tiltedBand 0).comp_of_injOn contDiff_toAnnulus.contMDiff
      (Function.LeftInverse.injective ofAnnulus_toAnnulus).injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    exact injective_mfderiv_of_leftInverse
      (contDiff_toAnnulus.contMDiff.mdifferentiableAt (by simp))
      (contDiff_ofAnnulus.contMDiff.mdifferentiableAt (by simp)) ofAnnulus_toAnnulus
  refine ⟨⟨_, 1, _, hb, rfl⟩, ?_⟩
  rw [← image_toAnnulus_standardAnnulus, ← bandSet_tiltedBand_zero]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨tiltedBand 0 (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

end Annulus

end Skein
