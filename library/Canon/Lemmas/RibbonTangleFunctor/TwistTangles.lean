import Canon.Lemmas.RibbonTangleFunctor.StraightBands
import Canon.Lemmas.RibbonTangleFunctor.Twist

/-!
# Full twists of ribbons are read as full twists

The ribbon tangle of one standard twisted strip is read as the full twist of a letter.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isReadAs_twist`: the statement.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB RibbonTangle
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor RibbonTangle

universe v u

/-- The angle by which the standard twisted strip has turned at the height `z`. It turns between the
heights `1 / 3` and `2 / 3`. -/
def twistAngle (z : ℝ) : ℝ := 2 * Real.pi * stdStep (3 / 2 * z - 1 / 4)

/-- The standard twisted strip, run up if `d` is true and down otherwise. -/
def twistStrip (d : Bool) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (twistAngle (stdCrossHeight d p.1)) * (outward d * stdOffset p.2),
    Real.sin (twistAngle (stdCrossHeight d p.1)) * (outward d * stdOffset p.2),
    stdCrossHeight d p.1)

/-- The direction to the back of the standard twisted strip at the height `p.2.2`. -/
def twistNormal (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (twistAngle p.2.2), -Real.cos (twistAngle p.2.2), 0)

/-- The angle of the standard twisted strip is smooth. -/
theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul (contDiff_stdStep.comp (by fun_prop))

/-- Below the height `1 / 3` the strip has not turned. -/
theorem twistAngle_of_le {z : ℝ} (h : z ≤ 1 / 3) : twistAngle z = 0 := by
  rw [twistAngle, stdStep_of_le (by linarith), mul_zero]

/-- Above the height `2 / 3` the strip has turned once. -/
theorem twistAngle_of_ge {z : ℝ} (h : 2 / 3 ≤ z) : twistAngle z = 2 * Real.pi := by
  rw [twistAngle, stdStep_of_ge (by linarith), mul_one]

/-- Below the middle the strip has turned by less than half a turn. -/
theorem twistAngle_mem_Ico {z : ℝ} (h : z < 1 / 2) : twistAngle z ∈ Ico 0 Real.pi := by
  have h1 := stdStep_nonneg (3 / 2 * z - 1 / 4)
  have h2 := stdStep_lt_half (show 3 / 2 * z - 1 / 4 < 1 / 2 by linarith)
  constructor <;> unfold twistAngle <;> nlinarith [Real.pi_pos]

/-- The upper half of the strip turns as the lower one does. -/
theorem twistAngle_one_sub (z : ℝ) : twistAngle (1 - z) = 2 * Real.pi - twistAngle z := by
  rw [twistAngle, twistAngle, show 3 / 2 * (1 - z) - 1 / 4 = 1 - (3 / 2 * z - 1 / 4) by ring,
    stdStep_one_sub, mul_sub, mul_one]

variable {V : Type u} {K : RibbonTangle V}

/-- The edge of the standard twisted strip, and its normal. -/
theorem edge_twistStrip {b : Fin K.bands} {d : Bool}
    (h : ∀ p : I × I, K.toFun (.inl (b, p)) = twistStrip d (p.1, p.2)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    K.edge (.inl b) t = (Real.cos (twistAngle (stdCrossHeight d t)) * (-outward d / 4),
      Real.sin (twistAngle (stdCrossHeight d t)) * (-outward d / 4), stdCrossHeight d t) ∧
      det3 (deriv (K.edge (.inl b)) t) (K.side (.inl b) t)
        (twistNormal (K.edge (.inl b) t)) < 0 := by
  have hh := hasDerivAt_stdCrossHeight d t
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt (fun t => f (stdCrossHeight d t))
      (deriv f (stdCrossHeight d t) * outward d) t := fun hf =>
    ((hf.differentiable (by simp)) _).hasDerivAt.comp t hh
  have hc : ContDiff ℝ ∞ fun z => Real.cos (twistAngle z) :=
    Real.contDiff_cos.comp contDiff_twistAngle
  have hs : ContDiff ℝ ∞ fun z => Real.sin (twistAngle z) :=
    Real.contDiff_sin.comp contDiff_twistAngle
  have hg : ContDiff ℝ ∞ (twistStrip d) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => stdCrossHeight d p.1 :=
      (contDiff_stdCrossHeight d).comp contDiff_fst
    unfold twistStrip stdOffset
    exact ((hc.comp h1).mul (by fun_prop)).prodMk (((hs.comp h1).mul (by fun_prop)).prodMk h1)
  have hv : HasDerivAt (fun t => twistStrip d (t, 0)) _ t :=
    ((hd hc).mul_const (outward d * stdOffset 0)).prodMk
      (((hd hs).mul_const (outward d * stdOffset 0)).prodMk hh)
  have hw : HasDerivAt (fun s => twistStrip d (t, s)) _ 0 :=
    (((hasDerivAt_stdOffset 0).const_mul (outward d)).const_mul
      (Real.cos (twistAngle (stdCrossHeight d t)))).prodMk
      ((((hasDerivAt_stdOffset 0).const_mul (outward d)).const_mul
        (Real.sin (twistAngle (stdCrossHeight d t)))).prodMk
        (hasDerivAt_const 0 (stdCrossHeight d t)))
  obtain ⟨h1, h2, h3⟩ := edge_of_strip (hg.differentiable (by simp)) h ht hv hw
  have h4 : K.edge (.inl b) t = (Real.cos (twistAngle (stdCrossHeight d t)) * (-outward d / 4),
      Real.sin (twistAngle (stdCrossHeight d t)) * (-outward d / 4), stdCrossHeight d t) := by
    rw [h1]
    simp only [twistStrip, stdOffset]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
  refine ⟨h4, ?_⟩
  rw [h4, h2, h3]
  have h5 := Real.sin_sq_add_cos_sq (twistAngle (stdCrossHeight d t))
  simp only [det3, twistNormal]
  cases d <;> norm_num [outward] <;> nlinarith

/-- The direction to the back of the standard twisted strip is a normal field. -/
theorem isNormalField_twist (hK : K.annuli = 0) (h : ∀ b, ∃ d, ∀ p : I × I,
    K.toFun (.inl (b, p)) = twistStrip d (p.1, p.2)) : K.IsNormalField twistNormal where
  contDiff := (Real.contDiff_sin.comp (contDiff_twistAngle.comp contDiff_snd.snd)).prodMk
    ((Real.contDiff_cos.comp (contDiff_twistAngle.comp contDiff_snd.snd)).neg.prodMk contDiff_const)
  det_neg := isNormalField_det_neg_iff.2 fun c t ht => by
    rcases c with b | j
    · obtain ⟨d, hd⟩ := h b
      exact (edge_twistStrip hd ht).2
    · exact (Fin.cast hK j).elim0
  levels := by
    refine ⟨1 / 4, by norm_num, fun p hp => ?_⟩
    rcases hp with hp | hp
    · simp [twistNormal, twistAngle_of_le (show p.2.2 ≤ 1 / 3 by linarith)]
    · simp [twistNormal, twistAngle_of_ge (show 2 / 3 ≤ p.2.2 by linarith)]

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Full twists.** The standard full twist of a ribbon is read as the full twist of a letter. -/
theorem isReadAs_twist {x : V × Bool} (hs : K.source = [x]) (ht : K.target = [x])
    (hK : K.annuli = 0) (e : Fin 1 ≃ Fin K.bands)
    (h : ∀ i (p : I × I), K.toFun (.inl (e i, p)) = twistStrip x.2 (p.1, p.2))
    {u : ℝ × ℝ → ℝ} (hu : IsChart K.source K.target
      (boundary (FreeMonoidalCategory.of (x.1, !x.2)))
      (boundary (FreeMonoidalCategory.of (x.1, !x.2))) u) :
    IsReadAs K (.twist (FreeMonoidalCategory.of (x.1, !x.2))) := by
  have hN := isNormalField_twist hK fun b => ⟨x.2, by
    obtain ⟨i, rfl⟩ := e.surjective b
    exact h i⟩
  obtain ⟨W, hW, hc, hW'⟩ := exists_movingPoints hu hN (fun _ => rfl) hK e (fun _ => x.2)
    fun i t ht => by rw [(edge_twistStrip (h i) ht).1]
  have hDW := (figure_diagram hu hN).trans hW.symm
  obtain ⟨D', hD'⟩ := isDrawn_twist (FreeMonoidalCategory.of (x.1, !x.2))
  have hlab : K.label (.inl (e 0)) = x.1 := by
    obtain ⟨hk, h1⟩ := getElem_of_end (K := K) (b := e 0) (e := !x.2) (top := false) (k := 0) (by
      rw [h]
      obtain ⟨a, d⟩ := x
      cases d <;> norm_num [twistStrip, stdCrossHeight, twistAngle_of_le, ribbonEnd, outward,
        stdOffset, level])
    exact congrArg Prod.fst (h1.symm.trans (List.getElem_of_eq hs hk))
  have hchart : ∀ {top : Bool}, IsLevelChart [x] (boundary (FreeMonoidalCategory.of (x.1, !x.2)))
      top u → u (edgeEnd 0 x.2, level top) = 1 / 2 := fun {top} h1 => by
    have h2 := (eq_word_of_isLevelChart h1 (hu.strictMono _)).2 0 (by simp) (by simp [places])
    simpa [places, Block.app_one] using h2
  let r : ℝ → ℝ := fun w => 1 / (1 + (Real.pi * (Real.sin (twistAngle w) * (-outward x.2 / 4))) ^ 2)
  let r' : ℝ → ℝ := fun w => fderiv ℝ u (Real.cos (twistAngle w) * (-outward x.2 / 4), w) (1, 0)
  have hq : ∀ z (w : ℝ), w = projIcc (0 : ℝ) 1 zero_le_one z → W.pos 0 z =
      (slabDepth (Real.sin (twistAngle w) * (-outward x.2 / 4)),
        u (Real.cos (twistAngle w) * (-outward x.2 / 4), w)) ∧
      W.frame 0 z = (r w * Real.cos (twistAngle w), r' w * Real.sin (twistAngle w)) := by
    rintro z _ rfl
    have h1 := (edge_twistStrip (h 0) (paramAt_mem x.2 z)).1
    rw [paramAt, stdCrossHeight_stdCrossHeight] at h1
    obtain ⟨h2, h3⟩ := hW' 0 z _ rfl
    rw [h2, h3, paramAt, h1]
    refine ⟨rfl, Prod.ext ?_ ?_⟩
    · simp only [twistNormal, r]
      ring
    · simp only [twistNormal, r']
      ring
  have hp0 : (0 : ℝ) = (projIcc (0 : ℝ) 1 zero_le_one 0 : Icc (0 : ℝ) 1) := by simp
  have hp1 : (1 : ℝ) = (projIcc (0 : ℝ) 1 zero_le_one 1 : Icc (0 : ℝ) 1) := by simp
  have hθ0 : twistAngle 0 = 0 := twistAngle_of_le (by norm_num)
  have hθ1 : twistAngle 1 = 2 * Real.pi := twistAngle_of_ge (by norm_num)
  refine ⟨K.diagram hu hN.isFramedStrands, D', ⟨u, _, hu, hN, figure_diagram hu hN⟩, hD',
    isDeformableTo_twist (x.1, !x.2) ((hc 0).1.trans hlab) (hc 0).2 ?_ ?_ ?_ hDW hD'⟩
  · obtain ⟨h1, h2⟩ := hq 0 0 hp0
    have h3 := hchart (hs ▸ hu.bottom)
    rw [h1, h2]
    simp only [hθ0, Real.sin_zero, Real.cos_zero, r, r', zero_mul, mul_zero, slabDepth_zero,
      one_mul]
    refine ⟨Prod.ext rfl ?_, by norm_num⟩
    rw [← h3, edgeEnd, level, if_neg Bool.false_ne_true, Nat.cast_zero, zero_sub, neg_div]
  · obtain ⟨h1, h2⟩ := hq 1 1 hp1
    have h3 := hchart (ht ▸ hu.top)
    rw [h1, h2]
    simp only [hθ1, Real.sin_two_pi, Real.cos_two_pi, r, r', zero_mul, mul_zero, slabDepth_zero,
      one_mul]
    refine ⟨Prod.ext rfl ?_, by norm_num⟩
    rw [← h3, edgeEnd, level, if_pos rfl, Nat.cast_zero, zero_sub, neg_div]
  · have h1 : W.frame 0 = fun t => (r (projIcc (0 : ℝ) 1 zero_le_one t) *
        Real.cos (twistAngle (projIcc (0 : ℝ) 1 zero_le_one t)),
        r' (projIcc (0 : ℝ) 1 zero_le_one t) *
          Real.sin (twistAngle (projIcc (0 : ℝ) 1 zero_le_one t))) :=
      funext fun t => (hq t _ rfl).2
    rw [h1]
    refine turnsOnce_of_angle (fun t => ⟨by positivity, hu.increasing _⟩) (fun t ht => ?_) ?_
      fun t ht => ?_
    · exact twistAngle_mem_Ico (by
        rw [coe_projIcc]
        exact max_lt (by norm_num) ((min_le_right _ _).trans_lt ht))
    · have h2 : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2) : Icc (0 : ℝ) 1) : ℝ) = 1 / 2 := by
        rw [coe_projIcc]
        norm_num
      have h3 := twistAngle_one_sub (1 / 2)
      rw [h2]
      norm_num at h3
      linarith
    · have h2 := twistAngle_mem_Ico (z := 1 - projIcc (0 : ℝ) 1 zero_le_one t) (by
        rw [coe_projIcc]
        have h3 := (lt_min (show (1 / 2 : ℝ) < 1 by norm_num) ht).trans_le
          (le_max_right 0 (min 1 t))
        linarith)
      rw [twistAngle_one_sub] at h2
      constructor <;> linarith [h2.1, h2.2]

end ComparisonTheorems.RibbonTangleFunctor

end
