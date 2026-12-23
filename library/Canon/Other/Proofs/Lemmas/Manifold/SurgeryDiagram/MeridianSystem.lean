import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Circles
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandledSphere

/-!
# The meridians as a cut system

The meridians of the letters are disjoint, each bounds a disc in the closed low side, and they are
the meridians of the handles, run from the first crossing in the direction of the code: each
crosses the rim of its handle once and together they are a cut system.

## Main results

* `Canon.SurgeryDiagram.disjoint_meridianCurve`, `Canon.SurgeryDiagram.exists_disc_meridianCurve`,
  `Canon.SurgeryDiagram.isCutSystem_meridianCurve`;
* `Canon.SurgeryDiagram.isBounded_lowSide`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.SurgeryDiagram

open RegularFunction (incl unitLoop lowSide)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The low side is bounded. -/
theorem isBounded_lowSide : Bornology.IsBounded (surfaceFunction w).lowSide :=
  (isBounded_closedBall (x := (0 : E3)) (r := 3)).subset fun p (hp : surfaceFun w p < 0) => by
    rw [mem_closedBall, dist_zero_right]
    have := norm_sq_le_nine w hp.le
    nlinarith [norm_nonneg p]

variable [NeZero w.length]

/-- Meridians of different letters are disjoint. -/
theorem disjoint_meridianCurve :
    Pairwise fun t t' => Disjoint (meridianCurve w t).range (meridianCurve w t').range :=
  fun t t' h => disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
    h (Spot.box_inj (inBox_meridianLoop w t a) (inBox_meridianLoop w t' b)
      (congrArg incl (ha.trans hb.symm))).1

/-- A meridian bounds a disc in the closed low side. -/
theorem exists_disc_meridianCurve (t : Fin (codeWord w).length) :
    ∃ D : ℂ → E3, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure (surfaceFunction w).lowSide) ∧
      ∀ s : ℝ, D (Complex.exp (2 * π * Complex.I * s)) = incl (meridianCurve w t s) := by
  set ε := handleSign (codeWord w) t with hεdef
  set rot : ℂ → ℂ := fun z => unitLoop (meridianStart w t) * (z.re + ε * z.im * Complex.I) with hrot
  have hnorm : ∀ z, ‖rot z‖ = ‖z‖ := fun z => by
    rw [hrot, norm_mul, norm_unitLoop, one_mul, Complex.norm_def, Complex.norm_def,
      Complex.normSq_apply, Complex.normSq_apply]
    congr 1
    simp
    linear_combination z.im * z.im * handleSign_sq (codeWord w) t
  refine ⟨fun z => stripPoint w (toStrip w (t : ℕ) (meridianDisc (rot z))), ?_, fun z hz => ?_,
    fun s => ?_⟩
  · refine (((contDiff_stripPoint w).comp ((contDiff_toStrip w _).comp
      contDiff_meridianDisc)).continuous.comp ?_).continuousOn
    fun_prop
  · rw [mem_closedBall, dist_zero_right, ← hnorm] at hz
    obtain ⟨⟨hX1, hX2⟩, ⟨hW1, hW2⟩, hH1, hH2⟩ :=
      meridianDisc_mem_core hz
    have hfun : surfaceFun w (stripPoint w (toStrip w (t : ℕ) (meridianDisc (rot z)))) =
        handleScale * (bump (meridianDisc (rot z)).1 (meridianDisc (rot z)).2.1
          (meridianDisc (rot z)).2.2 - (meridianDisc (rot z)).2.2) := by
      rw [← handlePoint_eq]
      exact surfaceFun_handlePoint w t ⟨by
        have := abs_lt.2 ⟨hX1, hX2⟩
        have := abs_lt.2 ⟨hW1, hW2⟩
        linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    rcases hz.lt_or_eq with hlt | heq
    · refine subset_closure (show surfaceFun w _ < 0 from ?_)
      rw [hfun, bump_sub_eq (by linarith [sq_meridianDisc_le hz]),
        show (meridianDisc (rot z)).1 = 0 from rfl, meridianDisc_sub hz]
      exact mul_neg_of_pos_of_neg handleScale_pos (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.2 (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero)) (meridianFactor_pos _))
        (by norm_num))
    · refine frontier_subset_closure ?_
      rw [RegularFunction.frontier_lowSide]
      refine ⟨⟨_, ?_⟩, rfl⟩
      exact hfun.trans (by rw [bump_meridianDisc_rim heq, sub_self, mul_zero])
  · show _ = stripPoint w (toStrip w (t : ℕ) (meridianLoop w t s))
    refine congrArg (fun z => stripPoint w (toStrip w (t : ℕ) (meridianDisc z))) ?_
    rw [hrot, show (2 * π * Complex.I * s : ℂ) = ((2 * π * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    simp only [RegularFunction.unitLoop, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← hεdef]
    rw [show ((Real.cos (2 * π * s) : ℝ) : ℂ) + (ε : ℂ) * ((Real.sin (2 * π * s) : ℝ) : ℂ) *
      Complex.I = Complex.exp (((2 * π * (ε * s) : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hεdef, handleSign]
        split_ifs <;> simp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

variable {w} {D : HandledSphere (surfaceFunction w) (codeWord w).length}
  (hD : ∀ t, D.handle t = handlePoint w t)
include hD

/-- The meridian of a letter has the points of the meridian of its handle. -/
theorem range_meridianCurve (t : Fin (codeWord w).length) :
    (meridianCurve w t).range = (D.meridian t).range := by
  set ε := handleSign (codeWord w) t
  have key : ∀ s, meridianCurve w t s = D.meridian t (ε * s + meridianStart w t) := fun s =>
    RegularFunction.isEmbedding_incl.injective (by
      rw [D.incl_meridian, hD, handlePoint_eq]; rfl)
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (key s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨ε * (s - meridianStart w t), (key _).trans (congrArg _ ?_)⟩
    linear_combination (s - meridianStart w t) * handleSign_sq (codeWord w) t

/-- A meridian crosses the rim of its handle once. -/
theorem meetsOnce_meridianCurve_rim (t : Fin (codeWord w).length) :
    (meridianCurve w t).MeetsOnce (D.rim t) :=
  (D.meetsOnce_meridian_rim t).of_range_eq (range_meridianCurve hD t).symm

/-- A meridian misses the rims of the other handles. -/
theorem disjoint_meridianCurve_rim {t t' : Fin (codeWord w).length} (h : t ≠ t') :
    Disjoint (meridianCurve w t).range (D.rim t').range :=
  range_meridianCurve hD t ▸ D.disjoint_of_ne h (D.incl_meridian_mem t) (D.incl_rim_mem t')

/-- The meridians are a cut system. -/
theorem isCutSystem_meridianCurve [ConnectedSpace (surfaceFunction w).ZeroSet]
    (o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet) :
    IsCutSystem (meridianCurve w) :=
  isCutSystem_of_meetsOnce o (disjoint_meridianCurve w) (meetsOnce_meridianCurve_rim hD)
    fun _ _ h => disjoint_meridianCurve_rim hD h

end Canon.SurgeryDiagram
