import Canon.Models.TangleStacking.SurjectiveExtension
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

/-- The smoothed corner is differentiable. -/
theorem differentiable_corner (w : ℝ) : Differentiable ℝ (corner w) :=
  fun x => (hasDerivAt_corner w x).differentiableAt

/-- The smoothed corner lies above `x - w / 2`. -/
theorem sub_le_corner {w : ℝ} (hw : 0 < w) (x : ℝ) : x - w / 2 ≤ corner w x := by
  have hd : ∀ y, HasDerivAt (fun y => corner w y - y) (Real.smoothTransition (y / w) - 1) y :=
    fun y => (hasDerivAt_corner w y).sub (hasDerivAt_id y)
  have hanti : Antitone fun y => corner w y - y :=
    antitone_of_deriv_nonpos (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]
      linarith [Real.smoothTransition.le_one (y / w)]
  rcases le_or_gt w x with hx | hx
  · rw [corner_of_ge hw hx]
  · have := hanti hx.le
    simp only at this
    rw [corner_of_ge hw le_rfl] at this
    linarith

/-- The smooth maximum `a + corner w (b - a + w / 2)`. -/
def cornerMax (w a b : ℝ) : ℝ := a + corner w (b - a + w / 2)

/-- The smooth minimum `a - corner w (a - b + w / 2)`. -/
def cornerMin (w a b : ℝ) : ℝ := a - corner w (a - b + w / 2)

/-- The smooth maximum is `a` where `b ≤ a - w / 2`. -/
theorem cornerMax_of_le {w a b : ℝ} (hw : 0 < w) (h : b ≤ a - w / 2) : cornerMax w a b = a := by
  unfold cornerMax
  rw [corner_of_nonpos hw (by linarith)]
  ring

/-- The smooth maximum is `b` where `b ≥ a + w / 2`. -/
theorem cornerMax_of_ge {w a b : ℝ} (hw : 0 < w) (h : a + w / 2 ≤ b) : cornerMax w a b = b := by
  unfold cornerMax
  rw [corner_of_ge hw (by linarith)]
  ring

/-- The smooth minimum is `a` where `a ≤ b - w / 2`. -/
theorem cornerMin_of_le {w a b : ℝ} (hw : 0 < w) (h : a ≤ b - w / 2) : cornerMin w a b = a := by
  unfold cornerMin
  rw [corner_of_nonpos hw (by linarith)]
  ring

/-- The smooth minimum never exceeds `b`. -/
theorem cornerMin_le {w : ℝ} (hw : 0 < w) (a b : ℝ) : cornerMin w a b ≤ b := by
  unfold cornerMin
  linarith [sub_le_corner hw (a - b + w / 2)]

/-- The smooth maximum of two increasing functions has a positive derivative. -/
theorem hasDerivAt_cornerMax {w : ℝ} {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (ha : 0 < a) (hb : 0 < b) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => cornerMax w (f t) (g t)) d t := by
  set s := Real.smoothTransition ((g t - f t + w / 2) / w)
  have hin : HasDerivAt (fun t => g t - f t + w / 2) (b - a) t := (hg.sub hf).add_const (w / 2)
  have hc := HasDerivAt.comp t (hasDerivAt_corner w (g t - f t + w / 2)) hin
  have hd := hf.add hc
  refine ⟨a + s * (b - a), ?_, hd⟩
  have h0 := Real.smoothTransition.nonneg ((g t - f t + w / 2) / w)
  have h1 := Real.smoothTransition.le_one ((g t - f t + w / 2) / w)
  nlinarith [mul_nonneg h0 hb.le, mul_nonneg (sub_nonneg.2 h1) ha.le]

/-- The smooth minimum of two increasing functions has a positive derivative. -/
theorem hasDerivAt_cornerMin {w : ℝ} {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (ha : 0 < a) (hb : 0 < b) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => cornerMin w (f t) (g t)) d t := by
  set s := Real.smoothTransition ((f t - g t + w / 2) / w)
  have hin : HasDerivAt (fun t => f t - g t + w / 2) (a - b) t := (hf.sub hg).add_const (w / 2)
  have hc := HasDerivAt.comp t (hasDerivAt_corner w (f t - g t + w / 2)) hin
  have hd := hf.sub hc
  refine ⟨a - s * (a - b), ?_, hd⟩
  have h0 := Real.smoothTransition.nonneg ((f t - g t + w / 2) / w)
  have h1 := Real.smoothTransition.le_one ((f t - g t + w / 2) / w)
  nlinarith [mul_nonneg h0 hb.le, mul_nonneg (sub_nonneg.2 h1) ha.le]

/-- The smooth maximum of two smooth maps is smooth. -/
theorem contDiff_cornerMax (w : ℝ) {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => cornerMax w (F p) (G p) :=
  hF.add ((contDiff_corner w).comp ((hG.sub hF).add contDiff_const))

/-- The smooth minimum of two smooth maps is smooth. -/
theorem contDiff_cornerMin (w : ℝ) {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p => cornerMin w (F p) (G p) :=
  hF.sub ((contDiff_corner w).comp ((hF.sub hG).add contDiff_const))

/-- A smooth map has positive horizontal slope at `(x, h)` when its derivative along the level
is positive there. -/
theorem fderiv_pos_of_hasDerivAt {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {x h d : ℝ} (hd : HasDerivAt (fun x => F (x, h)) d x) (hpos : 0 < d) :
    0 < fderiv ℝ F (x, h) (1, 0) := by
  rw [(hasDerivAt_level (differentiable_of_top hF) x h).unique hd]
  exact hpos

/-- The smooth maximum of two maps with positive horizontal slope has positive horizontal
slope. -/
theorem fderiv_cornerMax_pos (w : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hFp : ∀ p, 0 < fderiv ℝ F p (1, 0)) (hGp : ∀ p, 0 < fderiv ℝ G p (1, 0)) (p : ℝ × ℝ) :
    0 < fderiv ℝ (fun p => cornerMax w (F p) (G p)) p (1, 0) := by
  obtain ⟨x, h⟩ := p
  obtain ⟨d, hd, hder⟩ := hasDerivAt_cornerMax (w := w)
    (hasDerivAt_level (differentiable_of_top hF) x h)
    (hasDerivAt_level (differentiable_of_top hG) x h) (hFp _) (hGp _)
  exact fderiv_pos_of_hasDerivAt (contDiff_cornerMax w hF hG) hder hd

/-- The smooth minimum of two maps with positive horizontal slope has positive horizontal
slope. -/
theorem fderiv_cornerMin_pos (w : ℝ) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hFp : ∀ p, 0 < fderiv ℝ F p (1, 0)) (hGp : ∀ p, 0 < fderiv ℝ G p (1, 0)) (p : ℝ × ℝ) :
    0 < fderiv ℝ (fun p => cornerMin w (F p) (G p)) p (1, 0) := by
  obtain ⟨x, h⟩ := p
  obtain ⟨d, hd, hder⟩ := hasDerivAt_cornerMin (w := w)
    (hasDerivAt_level (differentiable_of_top hF) x h)
    (hasDerivAt_level (differentiable_of_top hG) x h) (hFp _) (hGp _)
  exact fderiv_pos_of_hasDerivAt (contDiff_cornerMin w hF hG) hder hd

/-- A smooth `f` with positive horizontal slope, read through the level inverse of a smooth `K`
with slope bounded below: `A (K (x, h), h) = f (x, h)`, and `A` is smooth with positive horizontal
slope. -/
theorem exists_comp_levelInverse {f K : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfp : ∀ p, 0 < fderiv ℝ f p (1, 0)) (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) {m : ℝ}
    (hm : 0 < m) (hKp : ∀ p, m ≤ fderiv ℝ K p (1, 0)) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A ∧ (∀ p, 0 < fderiv ℝ A p (1, 0)) ∧
      ∀ x h, A (K (x, h), h) = f (x, h) := by
  obtain ⟨L, hL, hLK, hKL⟩ := exists_smooth_levelInverse hK hm hKp
  have hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => f (L p, p.2) :=
    hf.comp (hL.prodMk contDiff_snd)
  refine ⟨fun p => f (L p, p.2), hA, fun p => ?_, fun x h => by simp only [hLK]⟩
  obtain ⟨u, h⟩ := p
  have hLd := hasDerivAt_level (differentiable_of_top hL) u h
  have hKd := hasDerivAt_level (differentiable_of_top hK) (L (u, h)) h
  have hfd := hasDerivAt_level (differentiable_of_top hf) (L (u, h)) h
  have hid := HasDerivAt.comp u hKd hLd
  have hone : fderiv ℝ K (L (u, h), h) (1, 0) * fderiv ℝ L (u, h) (1, 0) = 1 := by
    have e : ((fun y => K (y, h)) ∘ fun u => L (u, h)) = id := funext fun u => hKL u h
    rw [e] at hid
    exact hid.unique (hasDerivAt_id u)
  have hk := (hm.trans_le (hKp (L (u, h), h)))
  have hl : 0 < fderiv ℝ L (u, h) (1, 0) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hc]
  have hcomp := HasDerivAt.comp u hfd hLd
  exact fderiv_pos_of_hasDerivAt hA hcomp (mul_pos (hfp _) hl)

variable {Lab : Type w}

/-- The position-and-height map of the points of a tangle is continuous. -/
theorem continuous_fst_height (T : RibbonTangle Lab) :
    Continuous fun x => ((T.toFun x).1, (T.toFun x).2.2) :=
  (continuous_fst.comp T.toFun.continuous).prodMk
    (continuous_snd.comp (continuous_snd.comp T.toFun.continuous))

/-- A strict inequality of two continuous functions on the points of a tangle holds with a
uniform margin. -/
theorem exists_margin (T : RibbonTangle Lab) {F G : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hG : Continuous G)
    (h : ∀ x, F ((T.toFun x).1, (T.toFun x).2.2) < G ((T.toFun x).1, (T.toFun x).2.2)) :
    ∃ η, 0 < η ∧
      ∀ x, F ((T.toFun x).1, (T.toFun x).2.2) + η ≤ G ((T.toFun x).1, (T.toFun x).2.2) := by
  set D := fun x => G ((T.toFun x).1, (T.toFun x).2.2) - F ((T.toFun x).1, (T.toFun x).2.2)
  have hD : Continuous D :=
    (hG.comp (continuous_fst_height T)).sub (hF.comp (continuous_fst_height T))
  rcases isEmpty_or_nonempty ((Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) with he | hne
  · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hD.continuousOn
    refine ⟨D x₀, sub_pos.2 (h x₀), fun x => ?_⟩
    have := isMinOn_iff.1 hx₀ x (mem_univ x)
    simp only [D] at this
    linarith

/-- A continuous function is bounded on the points of a tangle. -/
theorem exists_abs_le_on (T : RibbonTangle Lab) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∃ C, 0 ≤ C ∧ ∀ x, |F ((T.toFun x).1, (T.toFun x).2.2)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => F ((T.toFun x).1, (T.toFun x).2.2))
    (hF.comp (continuous_fst_height T)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have := hC x (mem_univ _)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- A polynomial is smooth. -/
theorem contDiff_polyEval (P : Polynomial ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun h : ℝ => P.eval h := by
  simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) P
    ((⊤ : ℕ∞) : WithTop ℕ∞)

end TangleStacking
