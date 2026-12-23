/-
The cells which undo the swap of the corner model are oriented balls.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapFloor
import Canon.Lemmas.Skein.ChebyshevFrobenius.TriangularChart
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The cells which undo the swap of the corner model

The cells of the three moves which undo the swap of the corner model
(`Canon/Lemmas/Skein/ChebyshevFrobenius/UnswapModel.lean`) are slabs over the square
`[-3, 3]²`: the two maps of the plane `Skein.KCF.unswapAxisPlan` and `Skein.KCF.unswapTurnPlan`
map the square onto itself and preserve the orientation, and the floors lie below the ceilings.
Hence the three cells are oriented coordinate balls inside the standard ball, and the points of
a cell are the points over the square between its floor and its ceiling.  The middle layers of
the second and of the third cell are flat over the two ends of the square.

## Main results

* `Skein.KCF.mem_slab_image_iff`: the points of a slab cell over a plan which maps the square
  onto itself.
* `Skein.KCF.isOrientedBall_unswapCellOne`, `Skein.KCF.mem_unswapCellOne_image`: the cell of
  the first move.
* `Skein.KCF.isOrientedBall_unswapCellTwo`, `Skein.KCF.mem_unswapCellTwo_image`,
  `Skein.KCF.unswapCellTwo_flat`: the cell of the second move.
* `Skein.KCF.isOrientedBall_unswapCellThree`, `Skein.KCF.mem_unswapCellThree_image`,
  `Skein.KCF.unswapCellThree_flat`: the cell of the third move.
-/

open scoped Manifold ContDiff Topology
open Set
open Skein.DiscArc (plateau contDiff_plateau plateau_nonneg plateau_le_one plateau_of_le
  plateau_of_ge)

noncomputable section

namespace Skein.KCF

/-! ### Slabs over the square -/

/-- The points of a slab cell over a plan which maps the square `[-3, 3]²` onto itself: the
points over the square between the floor and the ceiling. -/
theorem mem_slab_image_iff {R : ℝ × ℝ → ℝ × ℝ} {f g : ℝ × ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ q, f q < g q)
    (hsq : R '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) '' standardBall ↔
      |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ f (x 0, x 1) ≤ x 2 ∧ x 2 ≤ g (x 0, x 1) := by
  rw [(isOrientedBall_slab hR hRinj hRdet hf hg hfg).2.2 x, hsq, mem_prod, mem_Icc, mem_Icc,
    abs_le, abs_le, and_assoc]

/-- A slab cell over a plan which maps the square `[-3, 3]²` onto itself, between a floor and a
ceiling with values in `[-3, 3]`, lies in the standard ball. -/
theorem slab_image_subset_standardBall {R : ℝ × ℝ → ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
    (hR : ContDiff ℝ ∞ R) (hRinj : Function.Injective R)
    (hRdet : ∀ q, 0 < (fderiv ℝ R q (1, 0)).1 * (fderiv ℝ R q (0, 1)).2 -
      (fderiv ℝ R q (1, 0)).2 * (fderiv ℝ R q (0, 1)).1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ q, f q < g q)
    (hsq : R '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)
    (hf3 : ∀ q, -3 ≤ f q) (hg3 : ∀ q, g q ≤ 3) :
    triangularChart R (betweenHeight (f ∘ R) (g ∘ R)) '' standardBall ⊆ standardBall := by
  intro x hx
  obtain ⟨h0, h1, hlo, hhi⟩ := (mem_slab_image_iff hR hRinj hRdet hf hg hfg hsq).1 hx
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact abs_le.2 ⟨(hf3 _).trans hlo, hhi.trans (hg3 _)⟩

/-! ### The two maps of the plane -/

/-- The map `unswapAxisPlan` of the plane is smooth. -/
theorem contDiff_unswapAxisPlan : ContDiff ℝ ∞ unswapAxisPlan :=
  (contDiff_unswapLength.comp contDiff_fst).prodMk contDiff_snd

/-- The map `unswapAxisPlan` of the plane is injective. -/
theorem injective_unswapAxisPlan : Function.Injective unswapAxisPlan := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [unswapAxisPlan, Prod.mk.injEq] at h
  rw [strictMono_unswapLength.injective h.1, h.2]

/-- At `q` the derivative of `unswapAxisPlan` is `(a, b) ↦ (deriv unswapLength q.1 * a, b)`. -/
theorem hasFDerivAt_unswapAxisPlan (q : ℝ × ℝ) :
    HasFDerivAt unswapAxisPlan
      ((deriv unswapLength q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  ((hasDerivAt_unswapLength q.1).differentiableAt.hasDerivAt.comp_hasFDerivAt q
    hasFDerivAt_fst).prodMk hasFDerivAt_snd

/-- The derivative of the map of the plane of the first and of the third cell. -/
theorem fderiv_unswapAxisPlan (q : ℝ × ℝ) :
    fderiv ℝ unswapAxisPlan q (1, 0) = (deriv unswapLength q.1, 0) ∧
      fderiv ℝ unswapAxisPlan q (0, 1) = (0, 1) := by
  rw [(hasFDerivAt_unswapAxisPlan q).fderiv]
  simp

/-- The Jacobian determinant of `unswapAxisPlan` is positive at every point. -/
theorem unswapAxisPlan_det_pos (q : ℝ × ℝ) :
    0 < (fderiv ℝ unswapAxisPlan q (1, 0)).1 * (fderiv ℝ unswapAxisPlan q (0, 1)).2 -
      (fderiv ℝ unswapAxisPlan q (1, 0)).2 * (fderiv ℝ unswapAxisPlan q (0, 1)).1 := by
  rw [(fderiv_unswapAxisPlan q).1, (fderiv_unswapAxisPlan q).2]
  have := deriv_unswapLength_ge q.1
  simp only [mul_one, mul_zero, sub_zero]
  linarith

/-- The map `unswapAxisPlan` sends the square `[-3, 3] × [-3, 3]` onto itself. -/
theorem unswapAxisPlan_image_square :
    unswapAxisPlan '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩
    simp only [unswapAxisPlan, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨unswapLength_image ▸ mem_image_of_mem _ ht, hs⟩
  · rintro ⟨hx, hy⟩
    rw [← unswapLength_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩

/-- The map `unswapTurnPlan` of the plane is smooth. -/
theorem contDiff_unswapTurnPlan : ContDiff ℝ ∞ unswapTurnPlan :=
  contDiff_snd.neg.prodMk (contDiff_unswapLength.comp contDiff_fst)

/-- The map `unswapTurnPlan` of the plane is injective. -/
theorem injective_unswapTurnPlan : Function.Injective unswapTurnPlan := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [unswapTurnPlan, Prod.mk.injEq, neg_inj] at h
  rw [strictMono_unswapLength.injective h.2, h.1]

/-- At `q` the derivative of `unswapTurnPlan` is `(a, b) ↦ (-b, deriv unswapLength q.1 * a)`. -/
theorem hasFDerivAt_unswapTurnPlan (q : ℝ × ℝ) :
    HasFDerivAt unswapTurnPlan
      ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (deriv unswapLength q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
  hasFDerivAt_snd.neg.prodMk
    ((hasDerivAt_unswapLength q.1).differentiableAt.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst)

/-- The derivative of the map of the plane of the second cell. -/
theorem fderiv_unswapTurnPlan (q : ℝ × ℝ) :
    fderiv ℝ unswapTurnPlan q (1, 0) = (0, deriv unswapLength q.1) ∧
      fderiv ℝ unswapTurnPlan q (0, 1) = (-1, 0) := by
  rw [(hasFDerivAt_unswapTurnPlan q).fderiv]
  simp

/-- The Jacobian determinant of `unswapTurnPlan` is positive at every point. -/
theorem unswapTurnPlan_det_pos (q : ℝ × ℝ) :
    0 < (fderiv ℝ unswapTurnPlan q (1, 0)).1 * (fderiv ℝ unswapTurnPlan q (0, 1)).2 -
      (fderiv ℝ unswapTurnPlan q (1, 0)).2 * (fderiv ℝ unswapTurnPlan q (0, 1)).1 := by
  rw [(fderiv_unswapTurnPlan q).1, (fderiv_unswapTurnPlan q).2]
  have := deriv_unswapLength_ge q.1
  simp only [mul_zero, mul_neg, mul_one, zero_sub, neg_neg]
  linarith

/-- The map `unswapTurnPlan` sends the square `[-3, 3] × [-3, 3]` onto itself. -/
theorem unswapTurnPlan_image_square :
    unswapTurnPlan '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3) = Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, h⟩
    simp only [unswapTurnPlan, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, unswapLength_image ▸ mem_image_of_mem _ ht⟩
  · rintro ⟨hx, hy⟩
    rw [← unswapLength_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨(t, -x), ⟨ht, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩, by simp [unswapTurnPlan]⟩

/-! ### The cell of the first move -/

/-- The floor `unswapFloorOne` of the cell of the first move is smooth. -/
theorem contDiff_unswapFloorOne : ContDiff ℝ ∞ unswapFloorOne := by
  unfold unswapFloorOne
  have := contDiff_hill
  fun_prop

/-- The ceiling `unswapCeilOne` of the cell of the first move is smooth. -/
theorem contDiff_unswapCeilOne : ContDiff ℝ ∞ unswapCeilOne := by
  unfold unswapCeilOne
  have := contDiff_hill
  have := contDiff_unswapArch
  fun_prop

/-- The floor of the cell of the first move lies strictly below its ceiling. -/
theorem unswapFloorOne_lt_unswapCeilOne (q : ℝ × ℝ) : unswapFloorOne q < unswapCeilOne q := by
  have h1 := hill_nonneg q.1
  have h2 := hill_nonneg q.2
  have h3 := unswapArch_nonneg q.1
  simp only [unswapFloorOne, unswapCeilOne]
  linarith

/-- The points of the cell of the first move. -/
theorem mem_unswapCellOne_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart unswapAxisPlan unswapHeightOne '' standardBall ↔
      |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ unswapFloorOne (x 0, x 1) ≤ x 2 ∧
        x 2 ≤ unswapCeilOne (x 0, x 1) :=
  mem_slab_image_iff contDiff_unswapAxisPlan injective_unswapAxisPlan unswapAxisPlan_det_pos
    contDiff_unswapFloorOne contDiff_unswapCeilOne unswapFloorOne_lt_unswapCeilOne
    unswapAxisPlan_image_square

/-- The cell of the first move is an oriented coordinate ball, injective, inside the standard
ball. -/
theorem isOrientedBall_unswapCellOne :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
        (triangularChart unswapAxisPlan unswapHeightOne) ∧
      Function.Injective (triangularChart unswapAxisPlan unswapHeightOne) ∧
      triangularChart unswapAxisPlan unswapHeightOne '' standardBall ⊆ standardBall := by
  obtain ⟨h1, h2, -⟩ := isOrientedBall_slab contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapFloorOne contDiff_unswapCeilOne
    unswapFloorOne_lt_unswapCeilOne
  refine ⟨h1, h2, slab_image_subset_standardBall contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapFloorOne contDiff_unswapCeilOne
    unswapFloorOne_lt_unswapCeilOne unswapAxisPlan_image_square (fun q => ?_) fun q => ?_⟩
  · have h1 := hill_nonneg q.1
    have h2 := hill_le_one q.2
    simp only [unswapFloorOne]
    linarith
  · have h1 := hill_le_one q.1
    have h2 := hill_le_one q.2
    have h3 := unswapArch_le_one q.1
    simp only [unswapCeilOne]
    linarith

/-! ### The cell of the second move -/

/-- The ceiling `unswapCeilTwo` of the cell of the second move is smooth. -/
theorem contDiff_unswapCeilTwo : ContDiff ℝ ∞ unswapCeilTwo := by
  unfold unswapCeilTwo
  have := contDiff_plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2)
  have := contDiff_plateau (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5)
  have := contDiff_unswapArch
  fun_prop

/-- The ceiling of the cell of the second move is a convex combination of `2` and of a number
between `-1/100` and `1/2`. -/
theorem unswapCeilTwo_mem (q : ℝ × ℝ) : -(1 / 100) ≤ unswapCeilTwo q ∧ unswapCeilTwo q ≤ 2 := by
  have h1 := plateau_nonneg (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2
  have h2 := plateau_le_one (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2
  have h3 := plateau_nonneg (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) q.1
  have h4 := plateau_le_one (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) q.1
  have h5 := unswapArch_nonneg q.1
  have h6 := unswapArch_le_one q.1
  simp only [unswapCeilTwo]
  constructor <;> nlinarith

/-- The ceiling `unswapCeilTwo` of the cell of the second move is strictly above its floor `-2`. -/
theorem neg_two_lt_unswapCeilTwo (q : ℝ × ℝ) : -2 < unswapCeilTwo q := by
  have := (unswapCeilTwo_mem q).1
  linarith

/-- The ceiling `unswapCeilTwo` of the cell of the second move is at most `2`. -/
theorem unswapCeilTwo_le (q : ℝ × ℝ) : unswapCeilTwo q ≤ 2 :=
  (unswapCeilTwo_mem q).2

/-- The points of the cell of the second move. -/
theorem mem_unswapCellTwo_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart unswapTurnPlan unswapHeightTwo '' standardBall ↔
      |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ -2 ≤ x 2 ∧ x 2 ≤ unswapCeilTwo (x 0, x 1) :=
  mem_slab_image_iff contDiff_unswapTurnPlan injective_unswapTurnPlan unswapTurnPlan_det_pos
    contDiff_const contDiff_unswapCeilTwo neg_two_lt_unswapCeilTwo unswapTurnPlan_image_square

/-- The cell of the second move is an oriented coordinate ball, injective, inside the standard
ball. -/
theorem isOrientedBall_unswapCellTwo :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
        (triangularChart unswapTurnPlan unswapHeightTwo) ∧
      Function.Injective (triangularChart unswapTurnPlan unswapHeightTwo) ∧
      triangularChart unswapTurnPlan unswapHeightTwo '' standardBall ⊆ standardBall := by
  obtain ⟨h1, h2, -⟩ := isOrientedBall_slab contDiff_unswapTurnPlan injective_unswapTurnPlan
    unswapTurnPlan_det_pos contDiff_const contDiff_unswapCeilTwo neg_two_lt_unswapCeilTwo
  refine ⟨h1, h2, slab_image_subset_standardBall contDiff_unswapTurnPlan injective_unswapTurnPlan
    unswapTurnPlan_det_pos contDiff_const contDiff_unswapCeilTwo neg_two_lt_unswapCeilTwo
    unswapTurnPlan_image_square (fun q => by norm_num) fun q => ?_⟩
  have := unswapCeilTwo_le q
  linarith

/-- The middle layer of the cell of the second move is flat over the two ends of the square. -/
theorem unswapCellTwo_flat {t s : ℝ} (ht : 2 ≤ |t|) :
    triangularChart unswapTurnPlan unswapHeightTwo !₂[t, s / 4, 0] =
      !₂[-(s / 4), unswapLength t, 0] := by
  have hx : 29 / 10 ≤ |unswapLength t| := le_abs_unswapLength_iff.2 ht
  have h1 : plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) (unswapLength t) = 0 := by
    rcases le_abs'.1 hx with h | h
    · exact plateau_of_le (by norm_num) (by linarith)
    · exact plateau_of_ge (by norm_num) (by linarith)
  rw [unswapHeightTwo, triangularChart_betweenHeight_middle]
  simp only [unswapTurnPlan, unswapCeilTwo, h1]
  congr 1
  ring_nf

/-! ### The cell of the third move -/

/-- The points of the cell of the third move. -/
theorem mem_unswapCellThree_image {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ triangularChart unswapAxisPlan unswapHeightThree '' standardBall ↔
      |x 0| ≤ 3 ∧ |x 1| ≤ 3 ∧ unswapSep (x 0, x 1) ≤ x 2 ∧
        x 2 ≤ unswapCeilThree (x 0, x 1) :=
  mem_slab_image_iff contDiff_unswapAxisPlan injective_unswapAxisPlan unswapAxisPlan_det_pos
    contDiff_unswapSep contDiff_unswapCeilThree unswapSep_lt_unswapCeilThree
    unswapAxisPlan_image_square

/-- The cell of the third move is an oriented coordinate ball, injective, inside the standard
ball. -/
theorem isOrientedBall_unswapCellThree :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
        (triangularChart unswapAxisPlan unswapHeightThree) ∧
      Function.Injective (triangularChart unswapAxisPlan unswapHeightThree) ∧
      triangularChart unswapAxisPlan unswapHeightThree '' standardBall ⊆ standardBall := by
  obtain ⟨h1, h2, -⟩ := isOrientedBall_slab contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapSep contDiff_unswapCeilThree
    unswapSep_lt_unswapCeilThree
  refine ⟨h1, h2, slab_image_subset_standardBall contDiff_unswapAxisPlan injective_unswapAxisPlan
    unswapAxisPlan_det_pos contDiff_unswapSep contDiff_unswapCeilThree
    unswapSep_lt_unswapCeilThree unswapAxisPlan_image_square (fun q => ?_) fun q => ?_⟩
  · have := (unswapSep_mem q).1
    linarith
  · have := unswapCeilThree_le q
    linarith

/-- The middle layer of the cell of the third move is flat over the two ends of the square,
near the axis of the moving band. -/
theorem unswapCellThree_flat {t s : ℝ} (ht : 2 ≤ |t|) (hs : |s| ≤ 5 / 4) :
    triangularChart unswapAxisPlan unswapHeightThree !₂[t, s / 4, 0] =
      !₂[unswapLength t, s / 4, 0] := by
  have hx : 29 / 10 ≤ |unswapLength t| := le_abs_unswapLength_iff.2 ht
  have hy : |s / 4| ≤ 3 / 8 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith
  have h := unswapSep_add_unswapCeilThree (q := (unswapLength t, s / 4)) hx hy
  rw [unswapHeightThree, triangularChart_betweenHeight_middle]
  simp only [unswapAxisPlan, h, zero_div]

end Skein.KCF
