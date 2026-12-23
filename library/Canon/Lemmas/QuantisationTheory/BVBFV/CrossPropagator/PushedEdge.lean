/-
Pairs pushed off the corner of a seam, read in the two orders.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# Pushed pairs read in the two orders

A pair of points off the corner of a seam is read with the first point mirrored back, in either
order.  A velocity which scales the pair then scales the separation of the two points, so it is
tame for an edge between them.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.mirrorFst`: mirroring back the first point.
* `QuantisationTheory.BVBFV.CrossPropagator.readOrder`: the two orders of a mirrored pair.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_isDirectTame_readOrder`

This file contains lemmas and auxiliary definitions only.
-/

open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- Mirroring back the first of two points. -/
def mirrorFst : Coord (n + 1) × Coord (n + 1) →L[ℝ]
    Coord (n + 1) × Coord (n + 1) :=
  mirror.prodMap (ContinuousLinearMap.id ℝ (Coord (n + 1)))

/-- A pair with the first point mirrored back, read forwards, or backwards if `o`. -/
def readOrder (o : Bool) : Coord (n + 1) × Coord (n + 1) →L[ℝ] Coord (n + 1) × Coord (n + 1) :=
  cond o (((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)).comp mirrorFst)
    mirrorFst

/-- Mirroring back a pushed pair at most doubles its size. -/
theorem norm_mirror_sub_le {yA yB : Coord (n + 1)} (h : 0 ≤ yA 0 + yB 0) :
    ‖mirror yA - yB‖ ≤ 2 * pairSize yA yB := by
  have h0 : (mirror yA - yB) 0 = -(yA 0 + yB 0) := by simp; ring
  have h1 : horizontal (mirror yA - yB) = horizontal yA - horizontal yB := by
    ext i; simp
  have hsq := norm_sq_height_horizontal (mirror yA - yB)
  rw [h0, h1, neg_sq] at hsq
  have hm1 : ‖horizontal yA - horizontal yB‖ ≤ pairSize yA yB := le_max_left _ _
  have hm2 : yA 0 + yB 0 ≤ pairSize yA yB := le_max_right _ _
  nlinarith [norm_nonneg (mirror yA - yB), norm_nonneg (horizontal yA - horizontal yB), h]

/-- The pair read in an order, with the sizes, distinctness and effect on the seam. -/
theorem readOrder_properties (o : Bool) (y : Coord (n + 1) × Coord (n + 1)) :
    (∀ B, ‖y.1‖ ≤ B → ‖y.2‖ ≤ B → ‖(readOrder o y).1‖ ≤ B ∧ ‖(readOrder o y).2‖ ≤ B) ∧
      (0 < y.1 0 → 0 < y.2 0 → (readOrder o y).1 ≠ (readOrder o y).2) ∧
      ∀ t : EuclideanSpace ℝ (Fin n),
        readOrder o (seamInclusion t, seamInclusion t) = (seamInclusion t, seamInclusion t) := by
  have hne : 0 < y.1 0 → 0 < y.2 0 → mirror y.1 ≠ y.2 := fun h1 h2 he => by
    have e := congrArg (fun x : Coord (n + 1) => x 0) he
    simp only [mirror_zero] at e
    linarith
  refine ⟨fun B h1 h2 => ?_, fun h1 h2 => ?_, fun t => ?_⟩
  · cases o <;> simp [readOrder, mirrorFst, h1, h2]
  · cases o
    · simpa [readOrder, mirrorFst] using hne h1 h2
    · simpa [readOrder, mirrorFst] using (hne h1 h2).symm
  · cases o <;> simp [readOrder, mirrorFst, mirror_eq_self (seamInclusion_zero t)]

/-- A velocity scaling a separation scales it in the other order. -/
theorem exists_isDirectTame_swap (C B : ℝ) : ∃ C', 0 ≤ C' ∧ C ≤ C' ∧
    ∀ (ya yb : Coord (n + 1)), ‖ya - yb‖ ≤ B → ∀ v : Coord (n + 1) × Coord (n + 1) × Coord (n + 1),
      IsDirectTame C ya yb v → IsDirectTame C' yb ya (v.1, v.2.2, v.2.1) := by
  refine ⟨3 * max C 0 + max C 0 * max B 0, by positivity, ?_,
    fun ya yb hB v ⟨h1, h2, lam, hlam, h3, h4⟩ => ?_⟩
  · have := mul_nonneg (le_max_right C 0) (le_max_right B 0)
    linarith [le_max_left C 0, le_max_right C 0]
  have hC : C ≤ 3 * max C 0 + max C 0 * max B 0 := by
    have := mul_nonneg (le_max_right C 0) (le_max_right B 0)
    linarith [le_max_left C 0, le_max_right C 0]
  have hd : ‖lam • (ya - yb)‖ ≤ C := by rwa [norm_smul, Real.norm_of_nonneg hlam]
  refine ⟨h1.trans hC, ?_, lam, hlam, by rw [norm_sub_rev]; exact h3.trans hC, ?_⟩
  · rw [show v.2.1 = v.2.1 - v.2.2 - lam • (ya - yb) + v.2.2 + lam • (ya - yb) by abel]
    refine norm_add₃_le.trans ?_
    have h5 : C * ‖ya - yb‖ ≤ max C 0 * max B 0 := mul_le_mul (le_max_left _ _)
      (hB.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    linarith [le_max_left C 0, le_max_right C 0]
  · rw [norm_sub_rev yb ya, show v.2.2 - v.2.1 - lam • (yb - ya) =
      -(v.2.1 - v.2.2 - lam • (ya - yb)) by simp [smul_sub]; abel, norm_neg]
    exact h4.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- A velocity scaling a pushed pair scales the separation of the points, the first mirrored. -/
theorem exists_isDirectTame_pushed (C : ℝ) : ∃ C', 0 ≤ C' ∧
    ∀ (yA yB : Coord (n + 1)), 0 < yA 0 → 0 < yB 0 → ∀ lam : ℝ, 0 ≤ lam →
      ∀ v : EuclideanSpace ℝ (Fin n) × Coord (n + 1) × Coord (n + 1),
        IsPairScaled C yA yB lam v →
          IsDirectTame C' (mirror yA) yB (seamInclusion v.1, mirror v.2.1, v.2.2) := by
  refine ⟨max C 0 * 5, by positivity, fun yA yB hA hB' lam hlam v hv => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  have hle : C ≤ max C 0 * 5 :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right _ _) (by linarith))
  refine ⟨by simpa using h1.trans hle, h2.trans hle, lam, hlam, ?_, ?_⟩
  · have hnB := norm_mirror_sub_le (yA := yA) (yB := yB) (by linarith)
    rw [abs_of_nonneg hlam] at h3
    calc lam * ‖mirror yA - yB‖ ≤ lam * (2 * pairSize yA yB) :=
          mul_le_mul_of_nonneg_left hnB hlam
      _ ≤ max C 0 * 5 := by linarith [h3.trans (le_max_left C 0), le_max_right C 0]
  · set d := mirror v.2.1 - v.2.2 - lam • (mirror yA - yB)
    have hd0 : d 0 = -(v.2.1 0 - lam * yA 0) - (v.2.2 0 - lam * yB 0) := by
      simp [d]; ring
    have hdh : horizontal d = horizontal v.2.1 - horizontal v.2.2 -
        lam • (horizontal yA - horizontal yB) := by
      ext i; simp [d]
    have hsep : pairSize yA yB ≤ ‖mirror yA - yB‖ := by
      refine max_le ?_ ?_
      · refine le_trans (le_of_eq (congrArg norm ?_)) (norm_horizontal_le _)
        ext i; simp
      · have e := abs_apply_zero_le (mirror yA - yB)
        simp only [PiLp.sub_apply, mirror_zero] at e
        linarith [neg_le_abs (-yA 0 - yB 0)]
    have hd : ‖d‖ ≤ 3 * (max C 0 * pairSize yA yB) := by
      have hC : C * pairSize yA yB ≤ max C 0 * pairSize yA yB :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (norm_nonneg _))
      have hb0 : |d 0| ≤ 2 * (max C 0 * pairSize yA yB) := by
        rw [hd0]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
        linarith
      rw [← hdh] at h4
      conv_lhs => rw [eq_height_add_horizontal d]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_seamInclusion, norm_normalVector, mul_one, Real.norm_eq_abs]
      linarith
    calc ‖d‖ ≤ 3 * (max C 0 * pairSize yA yB) := hd
      _ ≤ max C 0 * 5 * pairSize yA yB := by
          rw [← mul_assoc, mul_comm (3 : ℝ)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _))
            (le_max_of_le_left (norm_nonneg _))
      _ ≤ max C 0 * 5 * ‖mirror yA - yB‖ :=
          mul_le_mul_of_nonneg_left hsep (by positivity)

/-- A velocity scaling a pushed pair scales its separation in either order. -/
theorem exists_isDirectTame_readOrder (o : Bool) (C B : ℝ) : ∃ C', 0 ≤ C' ∧
    ∀ y : Coord (n + 1) × Coord (n + 1), 0 < y.1 0 → 0 < y.2 0 → ‖y.1‖ ≤ B → ‖y.2‖ ≤ B →
      ∀ lam : ℝ, 0 ≤ lam → ∀ (b : EuclideanSpace ℝ (Fin n))
        (v : Coord (n + 1) × Coord (n + 1)), IsPairScaled C y.1 y.2 lam (b, v) →
          IsDirectTame C' (readOrder o y).1 (readOrder o y).2 (seamInclusion b, readOrder o v) := by
  obtain ⟨C₁, hC₁, htame⟩ := exists_isDirectTame_pushed (n := n) C
  obtain ⟨C', hC', -, hswap⟩ := exists_isDirectTame_swap (n := n) C₁ (B + B)
  cases o
  · refine ⟨C₁, hC₁, fun y hA hB _ _ lam hlam b v hv => ?_⟩
    have h := htame y.1 y.2 hA hB lam hlam (b, v.1, v.2) hv
    simpa [readOrder, mirrorFst, Prod.map] using h
  · refine ⟨C', hC', fun y hA hB h1 h2 lam hlam b v hv => ?_⟩
    have h := htame y.1 y.2 hA hB lam hlam (b, v.1, v.2) hv
    have h' := hswap (mirror y.1) y.2 ((norm_sub_le _ _).trans (by
      rw [norm_mirror]
      exact add_le_add h1 h2)) (seamInclusion b, mirror v.1, v.2) h
    simpa [readOrder, mirrorFst, Prod.map] using h'

end QuantisationTheory.BVBFV.CrossPropagator

end
