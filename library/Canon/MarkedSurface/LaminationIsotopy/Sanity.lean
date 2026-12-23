/-
Tests for isotopy of weighted collections of curves on a marked surface.
-/
import Canon.MarkedSurface.LaminationIsotopy
import Canon.MarkedSurface.Lamination.Sanity
import Canon.Lemmas.MarkedSurface.PlaneTranslation

/-!
# Tests for isotopic laminations

The relation is an equivalence relation; it is the relation "`ν` is `μ` with every curve moved
by the end of one isotopy"; for collections with a single curve it is ambient isotopy of the
curves together with equality of the weights.  Isotopic collections are integer laminations
together, and they label the same bangle, the same band and the same bracelet in the skein
algebra.  An isotopy of collections gives an isotopy for each curve, with a bijection between
the curves that keeps the weights.

Examples: the straight arc and the arc of a parabola between two marked points of the plane,
with the same weight; two arcs with a common end point, one of which is bent while the other
stays; two parallel loops of the torus; a collection of the plane without marked points and any
translate of it.  Non-examples: the same curve with two different weights; two
arcs with different marked end points; two disjoint circles of the plane and two circles that
cross, although each circle of the first pair is ambient isotopic to one of the second pair.
-/

namespace MarkedSurface

open LaminationSanity

variable {S : Type*} [TopologicalSpace S]

/-! ### An equivalence relation -/

/-- Every weighted collection is isotopic to itself, by the constant isotopy. -/
theorem laminationIsotopic_refl (M : Set S) (μ : Set S →₀ ℕ) : LaminationIsotopic M μ μ :=
  ⟨fun _ => Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ => rfl, fun C => by simp⟩

/-- Isotopy of weighted collections is symmetric: the reversed isotopy `t ↦ h (1 - t) ∘ (h 1)⁻¹`
carries the curves back. -/
theorem LaminationIsotopic.symm {M : Set S} {μ ν : Set S →₀ ℕ} (H : LaminationIsotopic M μ ν) :
    LaminationIsotopic M ν μ := by
  obtain ⟨h, hc, h0, hM, hμν⟩ := H
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_, ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext x
    simp
  · intro t x hx
    have h1 : (h 1).symm x = x := by
      rw [Homeomorph.symm_apply_eq]
      exact (hM 1 x hx).symm
    simp only [Homeomorph.trans_apply, h1]
    exact hM _ x hx
  · intro C
    have e : (h 1).symm.trans (h (unitInterval.symm 1)) '' C = (h 1).symm '' C := by
      simp [unitInterval.symm_one, h0]
    have e' : h 1 '' ((h 1).symm '' C) = C := by
      rw [Set.image_image]
      simp
    rw [e, ← hμν ((h 1).symm '' C), e']

/-- Isotopy of weighted collections is transitive: the isotopy `t ↦ h' t ∘ h t` carries the
curves of the first collection onto those of the third. -/
theorem LaminationIsotopic.trans {M : Set S} {μ ν ξ : Set S →₀ ℕ} (H : LaminationIsotopic M μ ν)
    (H' : LaminationIsotopic M ν ξ) : LaminationIsotopic M μ ξ := by
  obtain ⟨h, hc, h0, hM, hμν⟩ := H
  obtain ⟨h', hc', h0', hM', hνξ⟩ := H'
  refine ⟨fun t => (h t).trans (h' t), ?_, ?_, ?_, ?_⟩
  · exact hc'.comp (continuous_fst.prodMk hc)
  · ext x
    simp [h0, h0']
  · intro t x hx
    simp only [Homeomorph.trans_apply, hM t x hx, hM' t x hx]
  · intro C
    have e : (h 1).trans (h' 1) '' C = h' 1 '' (h 1 '' C) := by
      rw [Set.image_image]
      rfl
    rw [e, hνξ, hμν]

/-! ### The collection of the image curves -/

/-- The collection obtained by moving every curve by a bijection of the surface: its weight at
the image of a subset is the weight of that subset. -/
theorem mapDomain_image_apply (f : S ≃ₜ S) (μ : Set S →₀ ℕ) (C : Set S) :
    (μ.mapDomain fun C => f '' C) (f '' C) = μ C :=
  Finsupp.mapDomain_apply f.injective.image_injective μ C

/-- Two weighted collections are isotopic exactly when the second is the first with every curve
replaced by its image under the end of an isotopy of the marked surface. -/
theorem laminationIsotopic_iff_mapDomain {M : Set S} {μ ν : Set S →₀ ℕ} :
    LaminationIsotopic M μ ν ↔
      ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
        h 0 = Homeomorph.refl S ∧ (∀ t, ∀ x ∈ M, h t x = x) ∧
        (μ.mapDomain fun C => h 1 '' C) = ν := by
  constructor
  · rintro ⟨h, hc, h0, hM, hμν⟩
    refine ⟨h, hc, h0, hM, Finsupp.ext fun D => ?_⟩
    have e : h 1 '' ((h 1).symm '' D) = D := by
      rw [Set.image_image]
      simp
    rw [← e, mapDomain_image_apply, hμν]
  · rintro ⟨h, hc, h0, hM, rfl⟩
    exact ⟨h, hc, h0, hM, fun C => mapDomain_image_apply (h 1) μ C⟩

/-- The end of an isotopy of the marked surface maps the set of marked points onto itself. -/
theorem image_marked_of_fix {M : Set S} (f : S ≃ₜ S) (hf : ∀ x ∈ M, f x = x) : f '' M = M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hf y hy]
  · intro hx
    exact ⟨x, hx, hf x hx⟩

/-! ### Collections with one curve -/

/-- For collections with a single curve, isotopy is ambient isotopy of the curves together with
equality of the weights. -/
theorem laminationIsotopic_single_iff {M C C' : Set S} {a a' : ℕ} (ha : a ≠ 0) :
    LaminationIsotopic M (Finsupp.single C a) (Finsupp.single C' a') ↔
      a = a' ∧ AmbientIsotopic M C C' := by
  classical
  constructor
  · rintro ⟨h, hc, h0, hM, hμν⟩
    have h1 := hμν C
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at h1
    split_ifs at h1 with hC
    · exact ⟨h1.symm, h, hc, h0, hM, hC.symm⟩
    · exact absurd h1.symm ha
  · rintro ⟨rfl, h, hc, h0, hM, rfl⟩
    refine ⟨h, hc, h0, hM, fun D => ?_⟩
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases hD : C = D
    · rw [if_pos hD, if_pos (by rw [hD])]
    · rw [if_neg hD, if_neg fun e => hD ((h 1).injective.image_injective e)]

/-- The empty collection is isotopic only to itself. -/
theorem laminationIsotopic_zero_iff {M : Set S} {ν : Set S →₀ ℕ} :
    LaminationIsotopic M 0 ν ↔ ν = 0 := by
  constructor
  · rintro ⟨h, -, -, -, hμν⟩
    refine Finsupp.ext fun D => ?_
    have e : h 1 '' ((h 1).symm '' D) = D := by
      rw [Set.image_image]
      simp
    rw [← e, hμν]
    rfl
  · rintro rfl
    exact laminationIsotopic_refl M 0

/-- In the plane with the marked points `0` and `1`, the straight arc from `0` to `1` with
weight `1` is not isotopic to the same arc with weight `2`: an isotopy keeps the weights. -/
theorem not_laminationIsotopic_single_weights :
    ¬ LaminationIsotopic ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 1)
      (Finsupp.single (segment ℝ (0 : ℂ) 1) 2) := fun H =>
  absurd ((laminationIsotopic_single_iff one_ne_zero).1 H).1 (by decide)

/-! ### Laminations and the elements that they label -/

/-- A weighted collection isotopic to an integer lamination is an integer lamination. -/
theorem LaminationIsotopic.isIntegerLamination {M : Set S} {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M μ ν) (hμ : IsIntegerLamination M μ) : IsIntegerLamination M ν := by
  obtain ⟨h, -, -, hM, rfl⟩ := laminationIsotopic_iff_mapDomain.1 H
  exact isIntegerLamination_mapDomain_image (h 1) (image_marked_of_fix (h 1) (hM 1)) hμ

/-- Isotopic weighted collections are integer laminations together. -/
theorem LaminationIsotopic.isIntegerLamination_iff {M : Set S} {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M μ ν) : IsIntegerLamination M μ ↔ IsIntegerLamination M ν :=
  ⟨H.isIntegerLamination, H.symm.isIntegerLamination⟩

/-- A subset and its image under the end of an isotopy of the marked surface have the same
class in the skein algebra: the class of a diagram is an isotopy invariant, and a subset that
is no curve diagram is moved to such a subset, both with class `0`. -/
theorem mk_image_eq_of_isotopy {M : Set S} (h : unitInterval → S ≃ₜ S)
    (hc : Continuous (fun x : unitInterval × S => h x.1 x.2)) (h0 : h 0 = Homeomorph.refl S)
    (hM : ∀ t, ∀ x ∈ M, h t x = x) (K : Set S) :
    SkeinAlgebra.mk M K = SkeinAlgebra.mk M (h 1 '' K) := by
  have hiso : AmbientIsotopic M K (h 1 '' K) := ⟨h, hc, h0, hM, rfl⟩
  by_cases hK : IsCurveDiagram M K
  · exact SkeinAlgebra.mk_eq_of_ambientIsotopic hK (hiso.isCurveDiagram_iff.1 hK) hiso
  · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK,
      SkeinAlgebra.mk_of_not_isCurveDiagram fun hK' => hK (hiso.isCurveDiagram_iff.2 hK')]

/-- Isotopic weighted collections label the same bracelet, the same band and the same bangle:
the three families of elements of the skein algebra are indexed by the collections up to
isotopy. -/
theorem LaminationIsotopic.bracelet_band_bangle_eq {M : Set S} {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M μ ν) :
    bracelet M μ = bracelet M ν ∧ band M μ = band M ν ∧ bangle M μ = bangle M ν := by
  obtain ⟨h, hc, h0, hM, rfl⟩ := laminationIsotopic_iff_mapDomain.1 H
  exact bracelet_band_bangle_mapDomain_image (h 1) (image_marked_of_fix (h 1) (hM 1))
    (RingHom.id (SkeinAlgebra M)) (fun K => mk_image_eq_of_isotopy h hc h0 hM K) μ

/-- An isotopy of weighted collections gives a bijection between the curves of the two
collections that keeps the weights and pairs each curve with an ambient isotopic one. -/
theorem LaminationIsotopic.exists_equiv_support {M : Set S} {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M μ ν) :
    ∃ e : μ.support ≃ ν.support,
      ∀ C : μ.support, ν (e C) = μ C ∧ AmbientIsotopic M (C : Set S) (e C) := by
  obtain ⟨h, hc, h0, hM, hμν⟩ := H
  have hmem : ∀ C : Set S, h 1 '' C ∈ ν.support ↔ C ∈ μ.support := fun C => by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hμν]
  have hback : ∀ D : Set S, h 1 '' ((h 1).symm '' D) = D := fun D => by
    rw [Set.image_image]
    simp
  have hforth : ∀ C : Set S, (h 1).symm '' (h 1 '' C) = C := fun C => by
    rw [Set.image_image]
    simp
  refine ⟨⟨fun C => ⟨h 1 '' C, (hmem C).2 C.2⟩,
    fun D => ⟨(h 1).symm '' D, (hmem _).1 (by rw [hback]; exact D.2)⟩,
    fun C => Subtype.ext (hforth C), fun D => Subtype.ext (hback D)⟩, fun C => ?_⟩
  exact ⟨hμν C, h, hc, h0, hM, rfl⟩

/-- Isotopic weighted collections contain the same marked points on their curves: a curve and
its image under an isotopy of the marked surface meet the set of marked points in the same
set. -/
theorem LaminationIsotopic.exists_inter_marked_eq {M : Set S} {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M μ ν) (C : Set S) :
    ∃ D : Set S, ν D = μ C ∧ D ∩ M = C ∩ M := by
  obtain ⟨h, hc, h0, hM, hμν⟩ := H
  exact ⟨h 1 '' C, hμν C, (AmbientIsotopic.inter_marked_eq ⟨h, hc, h0, hM, rfl⟩).symm⟩

/-- Isotopy with respect to a set of marked points is isotopy with respect to every smaller
set. -/
theorem LaminationIsotopic.mono {M M' : Set S} (hM : M ⊆ M') {μ ν : Set S →₀ ℕ}
    (H : LaminationIsotopic M' μ ν) : LaminationIsotopic M μ ν := by
  obtain ⟨h, hc, h0, hfix, hμν⟩ := H
  exact ⟨h, hc, h0, fun t x hx => hfix t x (hM hx), hμν⟩

/-! ### Examples -/

/-- In the plane with the marked points `0` and `1`, the straight arc from `0` to `1` with
weight `2` and the arc of the parabola `y = x (1 - x)` with weight `2` are isotopic: two
different integer laminations that label the same elements of the skein algebra. -/
theorem laminationIsotopic_segment_parabola :
    LaminationIsotopic ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 2)
      (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2) :=
  (laminationIsotopic_single_iff two_ne_zero).2 ⟨rfl, ambientIsotopic_segment_parabola⟩

/-- The two isotopic collections of `laminationIsotopic_segment_parabola` are integer
laminations, they are different, and their bracelets agree. -/
theorem isIntegerLamination_segment_parabola_and_bracelet_eq :
    IsIntegerLamination ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 2) ∧
      IsIntegerLamination ({0, 1} : Set ℂ)
        (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2) ∧
      Finsupp.single (segment ℝ (0 : ℂ) 1) 2 ≠
        Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2 ∧
      bracelet ({0, 1} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 2) =
        bracelet ({0, 1} : Set ℂ)
          (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2) := by
  have h2 := isIntegerLamination_parabola (n := 2) two_ne_zero
  refine ⟨laminationIsotopic_segment_parabola.symm.isIntegerLamination h2, h2, fun e => ?_,
    laminationIsotopic_segment_parabola.bracelet_band_bangle_eq.1⟩
  exact segment_ne_parabola ((Finsupp.single_left_inj two_ne_zero).1 e)

/-- In the plane with the marked points `0`, `1` and `i`, the two straight arcs from `0` to `1`
and from `0` to `i`, with weights `2` and `3`, are isotopic to the arc of the parabola
`y = x (1 - x)` together with the same arc from `0` to `i`, with the same weights: the vertical
shears `z ↦ z + t x (1 - x) i`, where `x = re z`, bend the first arc, fix the second arc point
by point and fix the three marked points. -/
theorem laminationIsotopic_two_arcs :
    LaminationIsotopic ({0, 1, Complex.I} : Set ℂ)
      (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
        Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3)
      (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2 +
        Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) := by
  refine laminationIsotopic_iff_mapDomain.2
    ⟨fun t => shear (fun x => (t : ℝ) * (x * (1 - x))) (by fun_prop), ?_, ?_, ?_, ?_⟩
  · simp only [shear_apply]
    fun_prop
  · ext z
    simp [shear_apply]
  · rintro t x (rfl | rfl | rfl) <;> simp [shear_apply]
  · have e1 : shear (fun x => ((1 : unitInterval) : ℝ) * (x * (1 - x))) (by fun_prop) ''
        segment ℝ (0 : ℂ) 1 = {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} := by
      rw [← shear_image_segment]
      congr 1
      ext z
      simp [shear_apply]
    have e2 : shear (fun x => ((1 : unitInterval) : ℝ) * (x * (1 - x))) (by fun_prop) ''
        segment ℝ (0 : ℂ) Complex.I = segment ℝ (0 : ℂ) Complex.I := by
      have hfix : ∀ w ∈ segment ℝ (0 : ℂ) Complex.I,
          shear (fun x => ((1 : unitInterval) : ℝ) * (x * (1 - x))) (by fun_prop) w = w := by
        intro w hw
        rw [mem_segment_zero_I] at hw
        simp [shear_apply, hw.1]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [hfix w hw]
      · intro hz
        exact ⟨z, hz, hfix z hz⟩
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, e1, e2]

/-- The two isotopic collections of `laminationIsotopic_two_arcs` are integer laminations with
two curves each, and they have the same bangle. -/
theorem isIntegerLamination_two_arcs_and_bangle_eq :
    IsIntegerLamination ({0, 1, Complex.I} : Set ℂ)
        (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2 +
          Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) ∧
      bangle ({0, 1, Complex.I} : Set ℂ)
          (Finsupp.single (segment ℝ (0 : ℂ) 1) 2 +
            Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) =
        bangle ({0, 1, Complex.I} : Set ℂ)
          (Finsupp.single {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = z.re * (1 - z.re)} 2 +
            Finsupp.single (segment ℝ (0 : ℂ) Complex.I) 3) :=
  ⟨laminationIsotopic_two_arcs.isIntegerLamination isIntegerLamination_two_segments,
    laminationIsotopic_two_arcs.bracelet_band_bangle_eq.2.2⟩

/-- On the torus without marked points the loops `Circle × {1}` and `Circle × {-1}`, with the
same weight, are isotopic. -/
theorem laminationIsotopic_torus_loops {n : ℕ} (hn : n ≠ 0) :
    LaminationIsotopic (∅ : Set (Circle × Circle))
      (Finsupp.single {q : Circle × Circle | q.2 = 1} n)
      (Finsupp.single {q : Circle × Circle | q.2 = -1} n) :=
  (laminationIsotopic_single_iff hn).2 ⟨rfl, ambientIsotopic_torus_loops⟩

/-- In the plane without marked points every weighted collection is isotopic to each of its
translates. -/
theorem laminationIsotopic_plane_translate (b : ℂ) (μ : Set ℂ →₀ ℕ) :
    LaminationIsotopic (∅ : Set ℂ) μ (μ.mapDomain fun C => (fun z => z + b) '' C) := by
  obtain ⟨h, hc, h0, h1⟩ := exists_isotopy_plane_add b
  have e : (fun C : Set ℂ => (fun z => z + b) '' C) = fun C => h 1 '' C := by
    funext C
    exact Set.image_congr fun z _ => (h1 z).symm
  rw [e]
  exact laminationIsotopic_iff_mapDomain.2 ⟨h, hc, h0, fun _ _ hx => absurd hx (by simp), rfl⟩

/-! ### Non-examples -/

/-- In the plane with the marked points `0`, `1`, `2`, `3`, the straight arcs from `0` to `1`
and from `2` to `3` are not isotopic, although a translation of the plane carries the first
onto the second: an isotopy of the marked surface fixes the marked points. -/
theorem not_laminationIsotopic_segments_marked :
    ¬ LaminationIsotopic ({0, 1, 2, 3} : Set ℂ) (Finsupp.single (segment ℝ (0 : ℂ) 1) 1)
      (Finsupp.single (segment ℝ (2 : ℂ) 3) 1) := by
  intro H
  have hiso := ((laminationIsotopic_single_iff one_ne_zero).1 H).2
  have h0 : (0 : ℂ) ∈ segment ℝ (2 : ℂ) 3 :=
    hiso.mem_of_mem_marked (by simp) (left_mem_segment ℝ (0 : ℂ) 1)
  rw [mem_segment_iff_coord (by norm_num)] at h0
  norm_num at h0

/-- In the plane without marked points, the circle of radius `1` around `3` is ambient isotopic
to the circle of radius `1` around `1`, by a translation. -/
theorem ambientIsotopic_plane_circle_translate :
    AmbientIsotopic (∅ : Set ℂ) (Metric.sphere (3 : ℂ) 1) (Metric.sphere (1 : ℂ) 1) := by
  obtain ⟨h, hc, h0, h1⟩ := exists_isotopy_plane_add (-2)
  refine ⟨h, hc, h0, fun _ _ hx => absurd hx (by simp), ?_⟩
  rw [Set.image_congr fun z _ => h1 z, image_add_sphere]
  norm_num

/-- The unit circle meets the circle of radius `1` around `1`, and it does not meet the circle
of radius `1` around `3`. -/
theorem sphere_inter_sphere_plane :
    (Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere (1 : ℂ) 1).Nonempty ∧
      Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere (3 : ℂ) 1 = ∅ := by
  constructor
  · refine ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_mk]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ext z
    simp only [Set.mem_inter_iff, mem_sphere_iff_norm, Set.mem_empty_iff_false, iff_false,
      not_and, sub_zero]
    intro h0 h3
    have h5 := norm_sub_norm_le (3 : ℂ) z
    have h4 : ‖(3 : ℂ) - z‖ = 1 := by rw [norm_sub_rev, h3]
    rw [h4, h0] at h5
    norm_num at h5

/-- In the plane without marked points, the two disjoint circles of radius `1` around `0` and
`3` are not isotopic to the two crossing circles of radius `1` around `0` and `1`, with all
weights `1`, although the circles of the first pair are ambient isotopic to those of the second
pair one by one (`ambientIsotopic_plane_circle_translate`): a single isotopy moves disjoint
curves to disjoint curves. -/
theorem not_laminationIsotopic_crossing_circles :
    ¬ LaminationIsotopic (∅ : Set ℂ)
      (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 + Finsupp.single (Metric.sphere (3 : ℂ) 1) 1)
      (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 + Finsupp.single (Metric.sphere (1 : ℂ) 1) 1) := by
  classical
  rintro ⟨h, -, -, -, hμν⟩
  obtain ⟨hmeet, hdisj⟩ := sphere_inter_sphere_plane
  have hne03 : Metric.sphere (0 : ℂ) 1 ≠ Metric.sphere (3 : ℂ) 1 := by
    intro e
    have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere (3 : ℂ) 1 :=
      ⟨by simp, by rw [← e]; simp⟩
    rw [hdisj] at h1
    exact h1
  have hval : ∀ D : Set ℂ,
      (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 + Finsupp.single (Metric.sphere (1 : ℂ) 1) 1 :
        Set ℂ →₀ ℕ) D ≠ 0 → D = Metric.sphere (0 : ℂ) 1 ∨ D = Metric.sphere (1 : ℂ) 1 := by
    intro D hD
    by_contra hne
    rw [not_or] at hne
    exact hD (by simp [Ne.symm hne.1, Ne.symm hne.2])
  have h0 := hμν (Metric.sphere (0 : ℂ) 1)
  have h3 := hμν (Metric.sphere (3 : ℂ) 1)
  have hv0 : (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 +
      Finsupp.single (Metric.sphere (3 : ℂ) 1) 1 : Set ℂ →₀ ℕ) (Metric.sphere (0 : ℂ) 1) ≠ 0 := by
    simp [Finsupp.single_apply]
  have hv3 : (Finsupp.single (Metric.sphere (0 : ℂ) 1) 1 +
      Finsupp.single (Metric.sphere (3 : ℂ) 1) 1 : Set ℂ →₀ ℕ) (Metric.sphere (3 : ℂ) 1) ≠ 0 := by
    simp [Finsupp.single_apply]
  have hinj := (h 1).injective.image_injective
  have hdisj' : h 1 '' Metric.sphere (0 : ℂ) 1 ∩ h 1 '' Metric.sphere (3 : ℂ) 1 = ∅ := by
    rw [← Set.image_inter (h 1).injective, hdisj, Set.image_empty]
  have hne' : h 1 '' Metric.sphere (0 : ℂ) 1 ≠ h 1 '' Metric.sphere (3 : ℂ) 1 :=
    fun e => hne03 (hinj e)
  have hnonempty : ∀ a : ℂ, (Metric.sphere a 1).Nonempty := fun a =>
    NormedSpace.sphere_nonempty.2 zero_le_one
  rcases hval _ (h0 ▸ hv0) with e0 | e0 <;> rcases hval _ (h3 ▸ hv3) with e3 | e3
  · exact hne' (e0.trans e3.symm)
  · rw [e0, e3] at hdisj'
    exact hmeet.ne_empty hdisj'
  · rw [e0, e3, Set.inter_comm] at hdisj'
    exact hmeet.ne_empty hdisj'
  · exact hne' (e0.trans e3.symm)

end MarkedSurface
