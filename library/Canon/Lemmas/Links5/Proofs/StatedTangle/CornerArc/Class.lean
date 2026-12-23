/-
The classes of vertical arcs around a marked boundary point.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Chart
import Canon.Lemmas.Links5.Proofs.StatedTangle.CornerArc.Upright
import Canon.Lemmas.QuantumTrace.BadArc.CornerArcLocal

/-!
# The classes of vertical arcs around a marked boundary point

## Main result

* `Links5.tangleClassEquiv_eq_cornerArc`: a vertical arc that rises from the edge after a marked
  boundary point to the edge before it, near this point, is the rising half circle of each chart
  there.
-/

noncomputable section

open Set Skein
open Canon.Skein (IsCornerChart TangleClass cornerBand)
open scoped Manifold ContDiff Topology

namespace Links5

variable {S : Canon.MarkedSurface} {p : S.carrier} {φ : EuclideanHalfSpace 2 → S.carrier}

/-- The points and the framing of the rising half circle. -/
theorem cornerArc_apply (hφ : IsCornerChart S p φ) (ε ε' : ℤˣ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((hφ.cornerArc ε ε').arc (0 : Fin 1) t).proj.1 : S.carrier) =
        φ (halfPlanePt (Real.sin (Real.pi * t) / 2) (-Real.cos (Real.pi * t) / 2)) ∧
      ((hφ.cornerArc ε ε').arc (0 : Fin 1) t).proj.2 = 1 / 2 - Real.cos (Real.pi * t) / 4 ∧
      ((hφ.cornerArc ε ε').arc (0 : Fin 1) t).vector = (0, 1) := by
  simp only [projIcc_of_mem _ ht]
  refine ⟨rfl, ?_, ?_⟩
  · show (Canon.Skein.insertPoint φ (1 / 2) (1 / 2) (cornerBand t)).proj.2 = _
    simp [Canon.Skein.insertPoint, Canon.Skein.insertMap, cornerBand, Canon.Skein.verticalPoint]
  · show (Canon.Skein.insertPoint φ (1 / 2) (1 / 2) (cornerBand t)).vector = _
    rw [hφ.isFreeColumn.vector_insertPoint, Canon.Skein.vector_cornerBand]
    exact Prod.ext (map_zero _) (by norm_num)

/-- **Vertical arcs near a marked boundary point.**  A vertical arc that rises from the edge after
a marked boundary point to the edge before it, inside a chart at this point, has the class of the
rising half circle of the chart. -/
theorem tangleClassEquiv_eq_cornerArc (hφ : IsCornerChart S p φ) {ε ε' : ℤˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} {q₁ q₂ : S.punctured × ℝ}
    (hT : T.IsVerticalArc q₁ q₂ ε ε')
    (hsub : ∀ q ∈ T.1.1, ∃ x ∈ cornerSquare, (q.1 : S.carrier) = φ x) {a b : ℝ}
    (ha : a ∈ Ioo (-3 : ℝ) 0) (hb : b ∈ Ioo (0 : ℝ) 3)
    (h₁ : (q₁.1 : S.carrier) = φ (halfPlanePt 0 a))
    (h₂ : (q₂.1 : S.carrier) = φ (halfPlanePt 0 b)) (hlt : q₁.2 < q₂.2) :
    tangleClassEquiv (puncturedOrientation S) (Quot.mk _ T) =
      TangleClass.mk (hφ.cornerArc ε ε') := by
  obtain ⟨χ, hχ, hs, ho, hc, hbd⟩ := exists_puncturedChart hφ
  have hinj : InjOn χ cornerSquare := fun x hx y hy e => congrArg Subtype.val
    (hc.injective (a₁ := ⟨x, fun k => (hx.2 k).le, hx.1⟩) (a₂ := ⟨y, fun k => (hy.2 k).le, hy.1⟩) e)
  have hne : ∀ c : ℝ, c ≠ 0 → halfPlanePt 0 c ≠ 0 := fun c hc h =>
    hc (congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h)
  have hcirc : InjOn (fun t => ((hφ.cornerArc ε ε').arc (0 : Fin 1) t).proj.1) (Icc 0 1) := by
    intro s hs t ht e
    have e1 := hφ.chart.1.injective ((cornerArc_apply hφ ε ε' hs).1.symm.trans
      ((congrArg Subtype.val e).trans (cornerArc_apply hφ ε ε' ht).1))
    have e2 : -Real.cos (Real.pi * s) / 2 = -Real.cos (Real.pi * t) / 2 :=
      congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) e1
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨by nlinarith [hs.1, Real.pi_pos], by nlinarith [hs.2, Real.pi_pos]⟩
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩ (by linarith))
  obtain ⟨T', hα, hT', hsub'⟩ := exists_thickens_isVerticalArc (hφ.cornerArc ε ε').isTangleBand
    (hφ.cornerArc ε ε').state (fun t ht => ⟨1, one_pos, (cornerArc_apply hφ ε ε' ht).2.2⟩) hcirc
  obtain ⟨p0, h0, -⟩ := cornerArc_apply hφ ε ε' (left_mem_Icc.2 zero_le_one)
  obtain ⟨p1, h1, -⟩ := cornerArc_apply hφ ε ε' (right_mem_Icc.2 zero_le_one)
  rw [← tangleClassEquiv_mk _ hα]
  refine congrArg _ (StatedTangle.class_eq_of_isVerticalArc_cornerSquare hs ho hinj hbd hT hT'
    (fun q hq => ?_) (fun q hq => ?_) (a := a) (b := b) (a' := -(1 / 2)) (b' := 1 / 2)
    (abs_lt.2 ⟨ha.1, by linarith [ha.2]⟩) (abs_lt.2 ⟨by linarith [hb.1], hb.2⟩)
    (by norm_num [abs_lt]) (by norm_num [abs_lt]) (mul_neg_of_neg_of_pos ha.2 hb.1)
    (mul_pos_of_neg_of_neg ha.2 (by norm_num)) (mul_pos hb.1 (by norm_num))
    (Subtype.ext (h₁.trans (hχ _ (hne a ha.2.ne)).symm))
    (Subtype.ext (h₂.trans (hχ _ (hne b hb.1.ne')).symm))
    (Subtype.ext (Eq.trans ?_ (hχ _ (hne _ (by norm_num))).symm))
    (Subtype.ext (Eq.trans ?_ (hχ _ (hne _ (by norm_num))).symm)) fun _ => ?_)
  · obtain ⟨x, hx, e⟩ := hsub q hq
    exact ⟨x, hx, Subtype.ext ((hχ x hx.1).trans e.symm)⟩
  · obtain ⟨t, ht, e⟩ := hsub' q hq
    have hx := halfPlanePt_mem_cornerSquare
      (x := !₂[Real.sin (Real.pi * t) / 2, -Real.cos (Real.pi * t) / 2])
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
        (by nlinarith [ht.2, Real.pi_pos])) zero_le_two) (fun h => ?_) fun k => ?_
    · exact ⟨_, hx, Subtype.ext ((hχ _ hx.1).trans ((cornerArc_apply hφ ε ε' ht).1.symm.trans
        (congrArg Subtype.val e).symm))⟩
    · have e0 : Real.sin (Real.pi * t) / 2 = 0 :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      have e1 : -Real.cos (Real.pi * t) / 2 = 0 :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    · have hs := abs_le.1 (Real.abs_sin_le_one (Real.pi * t))
      have hc := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
      fin_cases k
      · exact abs_lt.2 ⟨by show -3 < Real.sin (Real.pi * t) / 2; linarith,
          by show Real.sin (Real.pi * t) / 2 < 3; linarith⟩
      · exact abs_lt.2 ⟨by show -3 < -Real.cos (Real.pi * t) / 2; linarith,
          by show -Real.cos (Real.pi * t) / 2 < 3; linarith⟩
  · exact p0.trans (congrArg φ (congrArg₂ halfPlanePt (by simp) (by simp [neg_div])))
  · exact p1.trans (congrArg φ (congrArg₂ halfPlanePt (by simp) (by simp)))
  · rw [h0, h1]
    simp
    linarith

end Links5
