/-
The order, around a marked point, of the ends of curves of the half-plane.
-/
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.HalfPlaneGraphArcs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Which of two ends at a marked point lies clockwise of the other

Two curves of an oriented surface that leave a point `p` are compared on the small circles
around `p`: the first lies clockwise of the second when, for points of the two curves at the same
distance from `p`, the vectors from `p` to the point of the first and to the point of the second
form a positively oriented basis.  This file proves the linear algebra behind this comparison,
makes it explicit in the half-plane, where it is the sign of a determinant, and works it out for
two examples: the two ends of the teardrop, and the near arc and the far arc that end at the
boundary point `(0, 9)`.

The statements are about bases and determinants only, so that they apply to every way of
writing the comparison down.

## Main statements

* `Skein.EndOrder.exists_basis_orientation_eq_reindex_iff`: a pair of vectors is a basis with a
  given orientation exactly when its determinant is positive.
* `Skein.EndOrder.not_exists_basis_swap`: if a pair of vectors is a positively oriented basis,
  the pair in the other order is not.
* `Skein.EndOrder.clockwise_halfPlane_iff`: in the half-plane with its standard orientation the
  comparison is the sign of `Skein.EndOrder.cross`.
* `Skein.EndOrder.not_clockwise_of_cross_pos`: the comparison is asymmetric for continuous
  curves.
* `Skein.EndOrder.clockwise_teardrop`, `Skein.EndOrder.not_clockwise_teardrop`: the end of the
  teardrop lies clockwise of its start.
* `Skein.HalfPlaneCrossing.clockwise_near_far`,
  `Skein.HalfPlaneCrossing.not_clockwise_far_near`: at `(0, 9)` the near arc lies clockwise of
  the far arc, for all parametrisations of the two arcs.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Skein.EndOrder

/-! ### Positively oriented pairs of vectors -/

/-- A pair of vectors is, along the order isomorphism of `Fin 2` and `Fin n`, a basis with the
orientation of the basis `b₀`, carried to the index type `Fin n`, exactly when its determinant
in the basis `b₀` is positive. -/
theorem exists_basis_orientation_eq_reindex_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (h : 2 = n) (b₀ : Basis (Fin 2) ℝ V) (a b : V) :
    (∃ (e : Fin 2 ≃o Fin n) (β : Basis (Fin n) ℝ V),
        β.orientation = Orientation.reindex ℝ V (finCongr h) b₀.orientation ∧
          β (e 0) = a ∧ β (e 1) = b) ↔ 0 < b₀.det ![a, b] := by
  subst h
  have hc : finCongr (rfl : 2 = 2) = Equiv.refl (Fin 2) := by
    ext i
    rfl
  have hre : Orientation.reindex ℝ V (finCongr (rfl : 2 = 2)) b₀.orientation =
      b₀.orientation := by
    rw [hc, ← Basis.orientation_reindex]
    congr 1
    ext i
    simp
  rw [hre]
  constructor
  · rintro ⟨e, β, hβ, rfl, rfl⟩
    have he : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
    subst he
    have h1 := (Basis.orientation_eq_iff_det_pos b₀ β).1 hβ.symm
    have h2 : (![β ((OrderIso.refl (Fin 2)) 0), β ((OrderIso.refl (Fin 2)) 1)] : Fin 2 → V) =
        β := by
      ext i
      fin_cases i <;> rfl
    rw [h2]
    exact h1
  · intro hpos
    obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det b₀).2 (IsUnit.mk0 _ hpos.ne')
    refine ⟨OrderIso.refl (Fin 2), Basis.mk hli hsp.ge, ?_, ?_, ?_⟩
    · rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
      exact hpos
    · rw [Basis.coe_mk]
      rfl
    · rw [Basis.coe_mk]
      rfl

/-- If the pair `(a, b)` is, along the order isomorphism of `Fin 2` and `Fin n`, a basis with the
orientation `w`, then the pair `(b, a)` is not. -/
theorem not_exists_basis_swap {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (w : Orientation ℝ V (Fin n)) (a b : V)
    (h : ∃ (e : Fin 2 ≃o Fin n) (β : Basis (Fin n) ℝ V),
      β.orientation = w ∧ β (e 0) = a ∧ β (e 1) = b) :
    ¬ ∃ (e : Fin 2 ≃o Fin n) (β : Basis (Fin n) ℝ V),
      β.orientation = w ∧ β (e 0) = b ∧ β (e 1) = a := by
  obtain ⟨e, β, rfl, rfl, rfl⟩ := h
  have hn : 2 = n := by
    have := Fintype.card_congr e.toEquiv
    simpa using this
  subst hn
  have he : e = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  subst he
  rintro ⟨e', β', hβ', h0, h1⟩
  have he' : e' = OrderIso.refl (Fin 2) := Subsingleton.elim _ _
  subst he'
  have hpos := (Basis.orientation_eq_iff_det_pos β β').1 hβ'.symm
  have h2 : (β' : Fin 2 → V) = ![β 1, β 0] := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  rw [h2] at hpos
  have h3 : β.det ![β 1, β 0] = -1 := by
    have := β.det.map_swap (v := β) (i := 0) (j := 1) (by decide)
    have h4 : (β : Fin 2 → V) ∘ Equiv.swap (0 : Fin 2) 1 = ![β 1, β 0] := by
      ext i
      fin_cases i <;> simp
    rw [h4, Basis.det_self] at this
    exact this
  rw [h3] at hpos
  norm_num at hpos

/-- A pair of vectors that is, along an order isomorphism of `Fin 2` and `Fin n`, a basis
indexed by `Fin n` exists only for `n = 2`. -/
theorem eq_two_of_orderIso {n : ℕ} (e : Fin 2 ≃o Fin n) : n = 2 := by
  have := Fintype.card_congr e.toEquiv
  simpa using this.symm

/-! ### The half-plane -/

open HalfPlaneBand

/-- The determinant of the vectors from the point `p` of the half-plane to its points `x` and
`y`, in this order: it is positive when the turn from the first vector to the second is
counterclockwise. -/
def cross (p x y : EuclideanHalfSpace 2) : ℝ :=
  (x.val 0 - p.val 0) * (y.val 1 - p.val 1) - (x.val 1 - p.val 1) * (y.val 0 - p.val 0)

/-- The square of the distance from the point `p` of the half-plane to its point `x`. -/
def sqDist (p x : EuclideanHalfSpace 2) : ℝ :=
  (x.val 0 - p.val 0) ^ 2 + (x.val 1 - p.val 1) ^ 2

/-- The determinant changes its sign when the two points are exchanged. -/
theorem cross_swap (p x y : EuclideanHalfSpace 2) : cross p y x = -cross p x y := by
  unfold cross
  ring

/-- The square of the distance to `p` is continuous. -/
theorem continuous_sqDist (p : EuclideanHalfSpace 2) : Continuous (sqDist p) := by
  have h : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  unfold sqDist
  exact (((h 0).sub continuous_const).pow 2).add (((h 1).sub continuous_const).pow 2)

/-- The distance to `p` vanishes at `p` only. -/
theorem sqDist_eq_zero_iff {p x : EuclideanHalfSpace 2} : sqDist p x = 0 ↔ x = p := by
  unfold sqDist
  constructor
  · intro h
    have ha := sq_nonneg (x.val 0 - p.val 0)
    have hb := sq_nonneg (x.val 1 - p.val 1)
    have h0 : x.val 0 - p.val 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h1 : x.val 1 - p.val 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact sub_eq_zero.1 h0
    · exact sub_eq_zero.1 h1
  · rintro rfl
    simp

/-- The square of the distance to `p` is nonnegative. -/
theorem sqDist_nonneg (p x : EuclideanHalfSpace 2) : 0 ≤ sqDist p x := by
  unfold sqDist
  positivity

/-- In the chart of the half-plane at any point, a point is its pair of coordinates. -/
theorem extChartAt_halfPlane (p x : EuclideanHalfSpace 2) : extChartAt (𝓡∂ 2) p x = x.val := by
  rw [extChartAt_self_eq]
  rfl

/-- The norm of the vector from `p` to `x`, read in the chart at `p`. -/
theorem norm_extChartAt_sub_sq (p x : EuclideanHalfSpace 2) :
    ‖extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p‖ ^ 2 = sqDist p x := by
  rw [extChartAt_halfPlane, extChartAt_halfPlane, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, sqDist, PiLp.sub_apply]

/-- Two points are at the same distance from `p`, read in the chart at `p`, exactly when the
squares of their distances to `p` agree. -/
theorem norm_extChartAt_sub_eq_iff (p x y : EuclideanHalfSpace 2) :
    ‖extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p‖ =
        ‖extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p‖ ↔ sqDist p x = sqDist p y := by
  rw [← norm_extChartAt_sub_sq, ← norm_extChartAt_sub_sq,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- In the half-plane with its standard orientation a pair of vectors is, along the order
isomorphism of `Fin 2` and the index type of the orientation, a positively oriented basis
exactly when its determinant is positive. -/
theorem exists_basis_halfPlaneOrientation_iff (p : EuclideanHalfSpace 2)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    (∃ (e : Fin 2 ≃o Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
        (β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p)),
        β.orientation = halfPlaneOrientation.toFun p ∧ β (e 0) = a ∧ β (e 1) = b) ↔
      0 < a 0 * b 1 - a 1 * b 0 := by
  have key := exists_basis_orientation_eq_reindex_iff
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis a b
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a, b] =
      a 0 * b 1 - a 1 * b 0 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    simp
    ring
  rw [hdet] at key
  exact key

/-- In the half-plane with its standard orientation, the vectors from `p` to `x` and from `p`
to `y`, read in the chart at `p`, form a positively oriented basis exactly when their
determinant `Skein.EndOrder.cross p x y` is positive. -/
theorem exists_basis_extChartAt_iff (p x y : EuclideanHalfSpace 2) :
    (∃ (e : Fin 2 ≃o Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
        (β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p)),
        β.orientation = halfPlaneOrientation.toFun p ∧
          β (e 0) = extChartAt (𝓡∂ 2) p x - extChartAt (𝓡∂ 2) p p ∧
          β (e 1) = extChartAt (𝓡∂ 2) p y - extChartAt (𝓡∂ 2) p p) ↔ 0 < cross p x y := by
  rw [exists_basis_halfPlaneOrientation_iff, extChartAt_halfPlane, extChartAt_halfPlane,
    extChartAt_halfPlane]
  rfl

/-- **Clockwise in the half-plane.**  Let `c` and `c'` be two curves of the half-plane with its
standard orientation.  For all small positive parameters at which the two curves are at the
same distance from `p`, the vectors from `p` to the point of `c` and to the point of `c'` form a
positively oriented basis, exactly when at these parameters the determinant
`Skein.EndOrder.cross` of the two points is positive. -/
theorem clockwise_halfPlane_iff (p : EuclideanHalfSpace 2) (c c' : ℝ → EuclideanHalfSpace 2) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
        ‖extChartAt (𝓡∂ 2) p (c s) - extChartAt (𝓡∂ 2) p p‖ =
            ‖extChartAt (𝓡∂ 2) p (c' s') - extChartAt (𝓡∂ 2) p p‖ →
          ∃ (e : Fin 2 ≃o Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))
            (β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p)),
            β.orientation = halfPlaneOrientation.toFun p ∧
              β (e 0) = extChartAt (𝓡∂ 2) p (c s) - extChartAt (𝓡∂ 2) p p ∧
              β (e 1) = extChartAt (𝓡∂ 2) p (c' s') - extChartAt (𝓡∂ 2) p p) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
        sqDist p (c s) = sqDist p (c' s') → 0 < cross p (c s) (c' s') := by
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun s hs s' hs' hd => (exists_basis_extChartAt_iff p _ _).1
      (h s hs s' hs' ((norm_extChartAt_sub_eq_iff p _ _).2 hd))⟩
  · rintro ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun s hs s' hs' hd => (exists_basis_extChartAt_iff p _ _).2
      (h s hs s' hs' ((norm_extChartAt_sub_eq_iff p _ _).1 hd))⟩

/-! ### Points at the same distance -/

/-- Two continuous functions on `[0, δ]` that vanish at `0` and are positive on `(0, δ]` take a
common value at two positive parameters. -/
theorem exists_eq_of_continuousOn {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (hg : ContinuousOn g (Icc 0 δ)) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) (hfpos : ∀ s ∈ Ioc 0 δ, 0 < f s) (hgpos : ∀ s ∈ Ioc 0 δ, 0 < g s) :
    ∃ s ∈ Ioc 0 δ, ∃ s' ∈ Ioc 0 δ, f s = g s' := by
  have hfδ := hfpos δ ⟨hδ, le_rfl⟩
  have hgδ := hgpos δ ⟨hδ, le_rfl⟩
  rcases le_total (f δ) (g δ) with h | h
  · obtain ⟨s', hs', e⟩ := intermediate_value_Icc hδ.le hg ⟨by rw [hg0]; exact hfδ.le, h⟩
    have hs'0 : s' ≠ 0 := by
      rintro rfl
      rw [hg0] at e
      exact hfδ.ne e
    exact ⟨δ, ⟨hδ, le_rfl⟩, s', ⟨lt_of_le_of_ne hs'.1 (Ne.symm hs'0), hs'.2⟩, e.symm⟩
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc hδ.le hf ⟨by rw [hf0]; exact hgδ.le, h⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [hf0] at e
      exact hgδ.ne e
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩, δ, ⟨hδ, le_rfl⟩, e⟩

/-- **The comparison is asymmetric.**  Let `c` and `c'` be two curves of the half-plane that are
continuous on `[0, δ]`, start at `p` and do not come back to `p` on `(0, δ]`.  If the determinant
of the points of `c` and of `c'` is positive whenever the two points are at the same distance
from `p`, then it is not true that, for all small parameters, the determinant of the points of
`c'` and of `c` at the same distance from `p` is positive: there are such points for arbitrarily
small parameters, and their determinant is negative. -/
theorem not_clockwise_of_cross_pos {p : EuclideanHalfSpace 2} {c c' : ℝ → EuclideanHalfSpace 2}
    {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn c (Icc 0 δ)) (hc' : ContinuousOn c' (Icc 0 δ))
    (h0 : c 0 = p) (h0' : c' 0 = p) (hne : ∀ s ∈ Ioc 0 δ, c s ≠ p)
    (hne' : ∀ s ∈ Ioc 0 δ, c' s ≠ p)
    (hpos : ∀ s ∈ Ioc 0 δ, ∀ s' ∈ Ioc 0 δ, sqDist p (c s) = sqDist p (c' s') →
      0 < cross p (c s) (c' s')) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist p (c' s) = sqDist p (c s') → 0 < cross p (c' s) (c s') := by
  rintro ⟨ε, hε, h⟩
  have hδ' : 0 < min δ (ε / 2) := lt_min hδ (by positivity)
  have hsub : Icc 0 (min δ (ε / 2)) ⊆ Icc 0 δ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hpos' : ∀ {k : ℝ → EuclideanHalfSpace 2}, (∀ s ∈ Ioc 0 δ, k s ≠ p) →
      ∀ s ∈ Ioc 0 (min δ (ε / 2)), 0 < sqDist p (k s) := fun hk s hs =>
    lt_of_le_of_ne (sqDist_nonneg _ _) fun e =>
      hk s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ (sqDist_eq_zero_iff.1 e.symm)
  obtain ⟨s, hs, s', hs', e⟩ := exists_eq_of_continuousOn hδ'
    ((continuous_sqDist p).comp_continuousOn (hc.mono hsub))
    ((continuous_sqDist p).comp_continuousOn (hc'.mono hsub))
    (by change sqDist p (c 0) = 0; rw [h0]; exact sqDist_eq_zero_iff.2 rfl)
    (by change sqDist p (c' 0) = 0; rw [h0']; exact sqDist_eq_zero_iff.2 rfl)
    (hpos' hne) (hpos' hne')
  have hlt : ∀ {u : ℝ}, u ∈ Ioc 0 (min δ (ε / 2)) → u ∈ Ioo 0 ε := fun hu =>
    ⟨hu.1, lt_of_le_of_lt (hu.2.trans (min_le_right _ _)) (by linarith)⟩
  have hle : ∀ {u : ℝ}, u ∈ Ioc 0 (min δ (ε / 2)) → u ∈ Ioc 0 δ := fun hu =>
    ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have h1 := hpos s (hle hs) s' (hle hs') e
  have h2 := h s' (hlt hs') s (hlt hs) e.symm
  rw [cross_swap] at h2
  linarith

/-! ### The teardrop -/

/-- The start of the teardrop curve is the boundary point `(0, 0)`. -/
theorem arch_teardropCoord_zero_val (i : Fin 2) : (arch teardropCoord 0).val i = 0 := by
  fin_cases i <;> simp [arch_val_zero, arch_val_one, teardropCoord]

/-- The determinant of a point near the end of the teardrop curve and a point near its start is
positive: the end of the teardrop lies clockwise of its start. -/
theorem cross_teardrop_pos {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2))
    (hs' : s' ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < cross (arch teardropCoord 0) (arch teardropCoord (1 - s)) (arch teardropCoord s') := by
  have h1 : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
  have h2 : 0 < s' * (1 - s') := mul_pos hs'.1 (by linarith [hs'.2])
  have e1 : max ((1 - s) * (1 - (1 - s))) 0 = s * (1 - s) := by
    rw [max_eq_left (by nlinarith)]
    ring
  have e2 : max (s' * (1 - s')) 0 = s' * (1 - s') := max_eq_left h2.le
  unfold cross
  rw [arch_teardropCoord_zero_val, arch_teardropCoord_zero_val, arch_val_zero, arch_val_zero,
    arch_val_one, arch_val_one, e1, e2]
  unfold teardropCoord
  have h3 : 0 < 1 - 2 * s := by linarith [hs.2]
  have h4 : 0 < 1 - 2 * s' := by linarith [hs'.2]
  nlinarith [mul_pos h1 h2, mul_pos (mul_pos h1 h2) h3, mul_pos (mul_pos h1 h2) h4]

/-- The end of the teardrop lies clockwise of its start: for all small parameters the
determinant of a point near the end and a point near the start is positive. -/
theorem clockwise_teardrop :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (arch teardropCoord 0) (arch teardropCoord (1 - s)) =
          sqDist (arch teardropCoord 0) (arch teardropCoord s') →
        0 < cross (arch teardropCoord 0) (arch teardropCoord (1 - s)) (arch teardropCoord s') :=
  ⟨1 / 2, by norm_num, fun _ hs _ hs' _ => cross_teardrop_pos hs hs'⟩

/-- The teardrop curve is continuous. -/
theorem continuous_arch_teardropCoord : Continuous (arch teardropCoord) := by
  have h : Continuous fun t : ℝ => (!₂[max (t * (1 - t)) 0, teardropCoord t] :
      EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).max continuous_const
    · exact contDiff_teardropCoord.continuous
  exact h.subtype_mk _

/-- The start of the teardrop does not lie clockwise of its end. -/
theorem not_clockwise_teardrop :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (arch teardropCoord 0) (arch teardropCoord s) =
          sqDist (arch teardropCoord 0) (arch teardropCoord (1 - s')) →
        0 < cross (arch teardropCoord 0) (arch teardropCoord s) (arch teardropCoord (1 - s')) := by
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, arch teardropCoord u ≠ arch teardropCoord 0 := by
    intro u hu e
    rcases arch_teardropCoord_eq ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩ e with h | h | h
    · exact hu.1.ne' h
    · exact hu.1.ne' h.1
    · exact hu.2.ne h.1
  refine not_clockwise_of_cross_pos (c := fun s => arch teardropCoord (1 - s))
    (c' := fun s => arch teardropCoord s) (δ := 1 / 4) (by norm_num)
    (continuous_arch_teardropCoord.comp (continuous_const.sub continuous_id)).continuousOn
    continuous_arch_teardropCoord.continuousOn ?_ rfl ?_ ?_ ?_
  · rw [sub_zero]
    exact arch_teardropCoord_zero_eq_one.symm
  · intro s hs
    exact hne (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · intro s hs
    exact hne s ⟨hs.1, by linarith [hs.2]⟩
  · intro s hs s' hs' _
    exact cross_teardrop_pos ⟨hs.1, by linarith [hs.2]⟩ ⟨hs'.1, by linarith [hs'.2]⟩

/-! ### Elements that commute up to a scalar -/

/-- Two elements `a` and `b` of an algebra with `a * b = q • (b * a)` have powers that commute
up to a power of `q`: `a ^ j * b ^ k = q ^ (j * k) • (b ^ k * a ^ j)`. -/
theorem pow_mul_pow_eq_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {a b : A}
    {q : R} (h : a * b = q • (b * a)) (j k : ℕ) :
    a ^ j * b ^ k = q ^ (j * k) • (b ^ k * a ^ j) := by
  have h1 : ∀ k : ℕ, a * b ^ k = q ^ k • (b ^ k * a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ, ← pow_succ]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, h1, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ]
    congr 1
    ring

/-! ### Collections of two curves -/

/-- A collection of two different curves `C` and `C'` with non-zero weights `a` and `b`: the
weights of the two curves are `a` and `b`, and the two lists `C, C'` and `C', C` list the curves
of the collection once each. -/
theorem single_add_single {α : Type*} {C C' : α} (hne : C ≠ C') {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    (Finsupp.single C a + Finsupp.single C' b) C = a ∧
      (Finsupp.single C a + Finsupp.single C' b) C' = b ∧
      (List.ofFn ![C, C']).Perm (Finsupp.single C a + Finsupp.single C' b).support.toList ∧
      (List.ofFn ![C', C]).Perm (Finsupp.single C a + Finsupp.single C' b).support.toList := by
  classical
  have hμC : (Finsupp.single C a + Finsupp.single C' b) C = a := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
  have hμC' : (Finsupp.single C a + Finsupp.single C' b) C' = b := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, zero_add]
  have hsupp : ∀ D, D ∈ (Finsupp.single C a + Finsupp.single C' b).support ↔
      D = C ∨ D = C' := by
    intro D
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    constructor
    · intro h
      by_contra hD
      rw [not_or] at hD
      rw [Finsupp.single_eq_of_ne hD.1, Finsupp.single_eq_of_ne hD.2] at h
      exact h rfl
    · rintro (rfl | rfl)
      · rw [← Finsupp.add_apply, hμC]
        exact ha
      · rw [← Finsupp.add_apply, hμC']
        exact hb
  have hperm : ∀ l : List α, l.Nodup → (∀ D, D ∈ l ↔ D = C ∨ D = C') →
      l.Perm (Finsupp.single C a + Finsupp.single C' b).support.toList :=
    fun l hnd hmem => (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun D => by
      rw [hmem, Finset.mem_toList, hsupp]
  refine ⟨hμC, hμC', hperm _ ?_ ?_, hperm _ ?_ ?_⟩
  · simp [List.ofFn_succ, hne]
  · simp [List.ofFn_succ]
  · simp [List.ofFn_succ, hne.symm]
  · simp [List.ofFn_succ, or_comm]

end Skein.EndOrder

/-! ### The near arc and the far arc -/

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand EndOrder

/-- The parametrisation of the near arc of the half-plane: the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁` over `-8 ≤ x₁ ≤ 9`, run from the boundary point
`(0, -8)` to the boundary point `(0, 9)`. -/
def nearParam : ℝ → EuclideanHalfSpace 2 :=
  curve (fun w => Real.exp (-smoothAbs w)) (fun w => w) (-8) 9

/-- The parametrisation of the far arc of the half-plane: the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁` over `-10 ≤ x₁ ≤ 9`, run from the boundary point
`(0, -10)` to the boundary point `(0, 9)`. -/
def farParam : ℝ → EuclideanHalfSpace 2 :=
  curve (fun w => Real.exp (smoothAbs w)) (fun w => w) (-10) 9

/-- The near arc of the half-plane, as a curve: the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁` over `-8 ≤ x₁ ≤ 9`, from the boundary point `(0, -8)`
to the boundary point `(0, 9)`. -/
def nearSet : Set (EuclideanHalfSpace 2) :=
  nearParam '' Icc 0 1

/-- The far arc of the half-plane, as a curve: the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁` over `-10 ≤ x₁ ≤ 9`, from the boundary point
`(0, -10)` to the boundary point `(0, 9)`. -/
def farSet : Set (EuclideanHalfSpace 2) :=
  farParam '' Icc 0 1

/-- **The near arc lies clockwise of the far arc.**  For a point `x` of the near arc and a point
`y` of the far arc, other than the common end point `(0, 9)`, at the same distance from `(0, 9)`,
the determinant of the vectors from `(0, 9)` to `x` and to `y` is positive: at a given distance
the near arc has moved further along the boundary line and less far into the half-plane than
the far arc. -/
theorem cross_near_far_pos {x y : EuclideanHalfSpace 2} (hx : x ∈ nearSet) (hy : y ∈ farSet)
    (hy9 : y ≠ pt 0 9) (hd : sqDist (pt 0 9) x = sqDist (pt 0 9) y) :
    0 < cross (pt 0 9) x y := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', rfl⟩ := hy
  have hw := param_mem_Icc (p := -8) (q := 9) (by norm_num) ht
  have hw' := param_mem_Icc (p := -10) (q := 9) (by norm_num) ht'
  have hne : param (-10) 9 t' ≠ 9 := by
    intro e
    have ht1 : t' = 1 := param_injective (p := -10) (q := 9) (by norm_num)
      (e.trans (param_one _ _).symm)
    rw [ht1] at hy9
    exact hy9 (curve_one _ _ _ _)
  unfold cross sqDist at *
  unfold nearParam farParam at *
  rw [curve_val_zero (fun _ => (Real.exp_pos _).le), curve_val_one,
    curve_val_zero (fun _ => (Real.exp_pos _).le), curve_val_one, pt_val_zero, pt_val_one,
    max_self] at *
  generalize param (-8) 9 t = w at *
  generalize param (-10) 9 t' = w' at *
  have hw'9 : w' < 9 := lt_of_le_of_ne hw'.2 hne
  have hA := one_le_smoothAbs w
  have hA' := one_le_smoothAbs w'
  have hcut : cut (-8) 9 w ≤ Real.smoothTransition (9 - w) := by
    rw [cut]
    exact mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hc0 : 0 ≤ Real.exp (-smoothAbs w) * cut (-8) 9 w :=
    mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _ _)
  have hc1 : Real.exp (-smoothAbs w) * cut (-8) 9 w ≤ Real.smoothTransition (9 - w) := by
    have h1 : Real.exp (-smoothAbs w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Real.exp (-smoothAbs w) * cut (-8) 9 w ≤ 1 * cut (-8) 9 w :=
          mul_le_mul_of_nonneg_right h1 (cut_nonneg _ _ _)
      _ ≤ Real.smoothTransition (9 - w) := by rw [one_mul]; exact hcut
  have hC0 : 0 ≤ Real.exp (smoothAbs w') * cut (-10) 9 w' :=
    mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _ _)
  generalize Real.exp (-smoothAbs w) * cut (-8) 9 w = c at *
  by_cases hfar : w' < -9
  · exfalso
    have hc2 : c ≤ 1 := hc1.trans (Real.smoothTransition.le_one _)
    nlinarith [hw.1, hw.2, sq_nonneg (Real.exp (smoothAbs w') * cut (-10) 9 w')]
  · have hw'9' : -9 ≤ w' := not_lt.1 hfar
    have hpos : 0 < Real.smoothTransition (9 - w') :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have hC1 : Real.smoothTransition (9 - w') < Real.exp (smoothAbs w') * cut (-10) 9 w' := by
      have h1 : 1 < Real.exp (smoothAbs w') := Real.one_lt_exp_iff.2 (by linarith)
      rw [cut, Real.smoothTransition.one_of_one_le (x := w' - -10) (by linarith), one_mul]
      nlinarith
    generalize Real.exp (smoothAbs w') * cut (-10) 9 w' = C at *
    have hlt : w < w' := by
      by_contra hle
      have hle' : w' ≤ w := not_lt.1 hle
      have hmono : Real.smoothTransition (9 - w) ≤ Real.smoothTransition (9 - w') :=
        Real.smoothTransition.monotone (by linarith)
      have hcC : c < C := lt_of_le_of_lt (hc1.trans hmono) hC1
      nlinarith [hw.2]
    have hcC : c < C := by
      by_contra hle
      have hle' : C ≤ c := not_lt.1 hle
      nlinarith [hw.2]
    nlinarith [mul_pos (sub_pos.2 hcC) (sub_pos.2 (lt_trans hlt hw'9)),
      mul_nonneg hc0 (sub_pos.2 hlt).le]

/-- The near arc lies clockwise of the far arc at `(0, 9)`, for every way of running through the
two arcs: if the curve `c` stays in the near arc and the curve `c'` stays in the far arc, away
from `(0, 9)`, for the parameters in `(0, 1)`, then for these parameters the determinant of a
point of `c` and a point of `c'` at the same distance from `(0, 9)` is positive. -/
theorem clockwise_near_far {c c' : ℝ → EuclideanHalfSpace 2}
    (hc : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ nearSet)
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, c' s ∈ farSet ∧ c' s ≠ pt 0 9) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (pt 0 9) (c s) = sqDist (pt 0 9) (c' s') → 0 < cross (pt 0 9) (c s) (c' s') :=
  ⟨1, one_pos, fun s hs s' hs' hd => cross_near_far_pos (hc s hs) (hc' s' hs').1 (hc' s' hs').2 hd⟩

/-- The far arc does not lie clockwise of the near arc at `(0, 9)`: if `c` and `c'` are
continuous on `[0, 1]`, start at `(0, 9)` and stay in the near arc and in the far arc, away from
`(0, 9)`, for the parameters in `(0, 1)`, then it is not true that for all small parameters the
determinant of a point of `c'` and a point of `c` at the same distance from `(0, 9)` is
positive. -/
theorem not_clockwise_far_near {c c' : ℝ → EuclideanHalfSpace 2}
    (hcc : ContinuousOn c (Icc 0 1)) (hcc' : ContinuousOn c' (Icc 0 1)) (h0 : c 0 = pt 0 9)
    (h0' : c' 0 = pt 0 9) (hc : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ nearSet ∧ c s ≠ pt 0 9)
    (hc' : ∀ s ∈ Ioo (0 : ℝ) 1, c' s ∈ farSet ∧ c' s ≠ pt 0 9) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (pt 0 9) (c' s) = sqDist (pt 0 9) (c s') → 0 < cross (pt 0 9) (c' s) (c s') := by
  have hI : ∀ s ∈ Ioc (0 : ℝ) (1 / 2), s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by norm_num)
  exact not_clockwise_of_cross_pos (δ := 1 / 2) (by norm_num) (hcc.mono hsub) (hcc'.mono hsub)
    h0 h0' (fun s hs => (hc s (hI s hs)).2) (fun s hs => (hc' s (hI s hs)).2)
    (fun s hs s' hs' hd => cross_near_far_pos (hc s (hI s hs)).1 (hc' s' (hI s' hs')).1
      (hc' s' (hI s' hs')).2 hd)

/-- The near arc is run from the boundary point `(0, -8)`. -/
theorem nearParam_zero : nearParam 0 = pt 0 (-8) :=
  curve_zero _ _ _ _

/-- The near arc is run to the boundary point `(0, 9)`. -/
theorem nearParam_one : nearParam 1 = pt 0 9 :=
  curve_one _ _ _ _

/-- The far arc is run from the boundary point `(0, -10)`. -/
theorem farParam_zero : farParam 0 = pt 0 (-10) :=
  curve_zero _ _ _ _

/-- The far arc is run to the boundary point `(0, 9)`. -/
theorem farParam_one : farParam 1 = pt 0 9 :=
  curve_one _ _ _ _

/-- The parametrisation of the near arc passes through no point twice on `[0, 1]`. -/
theorem injOn_nearParam : InjOn nearParam (Icc 0 1) :=
  injOn_curve_graph (by norm_num)

/-- The parametrisation of the far arc passes through no point twice on `[0, 1]`. -/
theorem injOn_farParam : InjOn farParam (Icc 0 1) :=
  injOn_curve_graph (by norm_num)

/-- The parametrisation of the near arc is continuous. -/
theorem continuous_nearParam : Continuous nearParam :=
  (contMDiff_curve (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => (Real.exp_pos _).le)
    contDiff_id (-8) 9).continuous

/-- The parametrisation of the far arc is continuous. -/
theorem continuous_farParam : Continuous farParam :=
  (contMDiff_curve (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => (Real.exp_pos _).le)
    contDiff_id (-10) 9).continuous

/-- Run backwards from the common end `(0, 9)`, the near arc stays in the near arc and away from
`(0, 9)` for the parameters in `(0, 1)`. -/
theorem nearParam_one_sub_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    nearParam (1 - s) ∈ nearSet ∧ nearParam (1 - s) ≠ pt 0 9 := by
  have hmem : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨⟨_, hmem, rfl⟩, fun e => ?_⟩
  have := injOn_nearParam hmem (right_mem_Icc.2 zero_le_one) (e.trans nearParam_one.symm)
  linarith [hs.1]

/-- Run backwards from the common end `(0, 9)`, the far arc stays in the far arc and away from
`(0, 9)` for the parameters in `(0, 1)`. -/
theorem farParam_one_sub_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    farParam (1 - s) ∈ farSet ∧ farParam (1 - s) ≠ pt 0 9 := by
  have hmem : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨⟨_, hmem, rfl⟩, fun e => ?_⟩
  have := injOn_farParam hmem (right_mem_Icc.2 zero_le_one) (e.trans farParam_one.symm)
  linarith [hs.1]

/-- The near arc, run backwards from the common end `(0, 9)`, lies clockwise of the far arc, run
backwards from `(0, 9)`: for all small parameters the determinant of a point of the near arc and
a point of the far arc at the same distance from `(0, 9)` is positive. -/
theorem clockwise_nearParam_farParam :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (pt 0 9) (nearParam (1 - s)) = sqDist (pt 0 9) (farParam (1 - s')) →
        0 < cross (pt 0 9) (nearParam (1 - s)) (farParam (1 - s')) :=
  clockwise_near_far (c := fun s => nearParam (1 - s)) (c' := fun s => farParam (1 - s))
    (fun _ hs => (nearParam_one_sub_mem hs).1) fun _ hs => farParam_one_sub_mem hs

/-- The far arc, run backwards from the common end `(0, 9)`, does not lie clockwise of the near
arc, run backwards from `(0, 9)`. -/
theorem not_clockwise_farParam_nearParam :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, ∀ s' ∈ Ioo 0 ε,
      sqDist (pt 0 9) (farParam (1 - s)) = sqDist (pt 0 9) (nearParam (1 - s')) →
        0 < cross (pt 0 9) (farParam (1 - s)) (nearParam (1 - s')) :=
  not_clockwise_far_near (c := fun s => nearParam (1 - s)) (c' := fun s => farParam (1 - s))
    (continuous_nearParam.comp (continuous_const.sub continuous_id)).continuousOn
    (continuous_farParam.comp (continuous_const.sub continuous_id)).continuousOn
    (by rw [sub_zero, nearParam_one]) (by rw [sub_zero, farParam_one])
    (fun _ hs => nearParam_one_sub_mem hs) fun _ hs => farParam_one_sub_mem hs

/-- The near arc and the far arc are different sets: the point `(0, -8)` of the near arc is not
a point of the far arc. -/
theorem nearSet_ne_farSet : nearSet ≠ farSet := by
  intro e
  have h8 : pt 0 (-8) ∈ nearSet := ⟨0, left_mem_Icc.2 zero_le_one, nearParam_zero⟩
  have hne : pt 0 (-8) ≠ pt 0 9 := fun h => by
    rw [pt_eq_iff] at h
    norm_num at h
  have hpos := cross_near_far_pos h8 (e ▸ h8) hne rfl
  rw [cross] at hpos
  linarith

end Skein.HalfPlaneCrossing
