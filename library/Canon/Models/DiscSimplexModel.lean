/-
The simplex that runs once over the disc, for examples.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The simplex over the disc

`JHolomorphic.discSimplex` is continuous and injective, has norm `1 - 3 min t`, so that it sends
the boundary of the simplex to the circle, and covers the disc.  The collapse of the circle is
continuous on the disc.
-/

noncomputable section

open Set Metric Filter Complex
open scoped Topology
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne
  continuous_sphereInv)

namespace Canon.Models.DiscSimplexModel

open JHolomorphic

/-- The three cube roots of unity `1, e^{2πi/3}, e^{4πi/3}` in this order. -/
def root : Fin 3 → ℂ := ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- The vertices of the triangle are the cube roots of unity. -/
theorem exp_eq_root (k : Fin 3) :
    Complex.exp (2 * Real.pi * ((k : ℕ) : ℂ) / 3 * I) = root k := by
  have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h3 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have h4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add,
      Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
    ring
  have e : ∀ x : ℝ, Complex.exp ((x : ℂ) * I) = ⟨Real.cos x, Real.sin x⟩ := fun x =>
    Complex.ext (exp_ofReal_mul_I_re x) (exp_ofReal_mul_I_im x)
  have e0 : Complex.exp (2 * Real.pi * ((0 : ℕ) : ℂ) / 3 * I) = root 0 := by simp [root]
  have e1 : Complex.exp (2 * Real.pi * ((1 : ℕ) : ℂ) / 3 * I) = root 1 := by
    rw [show (2 * Real.pi * ((1 : ℕ) : ℂ) / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) by simp, e, h1, h2]
    rfl
  have e2 : Complex.exp (2 * Real.pi * ((2 : ℕ) : ℂ) / 3 * I) = root 2 := by
    rw [show (2 * Real.pi * ((2 : ℕ) : ℂ) / 3) = ((4 * Real.pi / 3 : ℝ) : ℂ) by simp; ring, e,
      h3, h4]
    rfl
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- The point of the triangle with the given barycentric coordinates. -/
def bary (t : stdSimplex ℝ (Fin 3)) : ℂ := ∑ k, (t.1 k : ℂ) * root k

/-- The smallest barycentric coordinate. -/
def least (t : stdSimplex ℝ (Fin 3)) : ℝ := min (t.1 0) (min (t.1 1) (t.1 2))

/-- The simplex is the radial stretching of the triangle. -/
theorem discSimplex_eq (t : stdSimplex ℝ (Fin 3)) :
    discSimplex t = ((1 - 3 * least t) / ‖bary t‖) • bary t := by
  simp only [discSimplex, least, bary, exp_eq_root]

/-- The coordinates of a point of the triangle. -/
theorem bary_re_im (t : stdSimplex ℝ (Fin 3)) :
    (bary t).re = t.1 0 - (t.1 1 + t.1 2) / 2 ∧
      (bary t).im = Real.sqrt 3 / 2 * (t.1 1 - t.1 2) := by
  constructor <;>
  · simp [bary, root, Fin.sum_univ_three]
    ring

/-- The point determines the barycentric coordinates. -/
theorem coord_eq (t : stdSimplex ℝ (Fin 3)) :
    t.1 0 = 1 / 3 + 2 / 3 * (bary t).re ∧
      t.1 1 = 1 / 3 - (bary t).re / 3 + (bary t).im / Real.sqrt 3 ∧
      t.1 2 = 1 / 3 - (bary t).re / 3 - (bary t).im / Real.sqrt 3 := by
  obtain ⟨hre, him⟩ := bary_re_im t
  have hs : t.1 0 + t.1 1 + t.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using t.2.2
  have h3 : (bary t).im / Real.sqrt 3 = (t.1 1 - t.1 2) / 2 := by
    rw [him]
    field_simp
  refine ⟨?_, ?_, ?_⟩ <;> rw [hre] <;> (try rw [h3]) <;> linarith

/-- The least coordinate lies between `0` and `1 / 3`. -/
theorem least_mem (t : stdSimplex ℝ (Fin 3)) : 0 ≤ least t ∧ 3 * least t ≤ 1 := by
  have hs : t.1 0 + t.1 1 + t.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using t.2.2
  refine ⟨le_min (t.2.1 0) (le_min (t.2.1 1) (t.2.1 2)), ?_⟩
  have a : least t ≤ t.1 0 := min_le_left _ _
  have b : least t ≤ t.1 1 := (min_le_right _ _).trans (min_le_left _ _)
  have c : least t ≤ t.1 2 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- The simplex has norm `1 - 3 min t`. -/
theorem norm_discSimplex (t : stdSimplex ℝ (Fin 3)) : ‖discSimplex t‖ = 1 - 3 * least t := by
  rw [discSimplex_eq]
  have hl := least_mem t
  by_cases h : bary t = 0
  · obtain ⟨h0, h1, h2⟩ := coord_eq t
    simp only [h, zero_re, zero_im, mul_zero, zero_div, add_zero, sub_zero] at h0 h1 h2
    simp [h, least, h0, h1, h2]
  · have : (0 : ℝ) < ‖bary t‖ := norm_pos_iff.2 h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) this.le),
      div_mul_cancel₀ _ this.ne']

/-- The simplex lies in the closed disc. -/
theorem discSimplex_mem (t : stdSimplex ℝ (Fin 3)) : discSimplex t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_discSimplex]
  linarith [(least_mem t).1]

/-- A point with a vanishing coordinate goes to the circle. -/
theorem discSimplex_mem_sphere {t : stdSimplex ℝ (Fin 3)} {k : Fin 3} (h : t.1 k = 0) :
    discSimplex t ∈ sphere (0 : ℂ) 1 := by
  have : least t = 0 := by
    refine le_antisymm ?_ (least_mem t).1
    rw [← h]
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  simp [norm_discSimplex, this]

/-- The least coordinate is continuous. -/
theorem continuous_least : Continuous least := by
  have h : ∀ k : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  exact (h 0).min ((h 1).min (h 2))

/-- The point of the triangle is continuous. -/
theorem continuous_bary : Continuous bary :=
  continuous_finsetSum _ fun k _ =>
    (continuous_ofReal.comp ((continuous_apply k).comp continuous_subtype_val)).mul continuous_const

/-- The simplex is continuous. -/
theorem continuous_discSimplex : Continuous discSimplex := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : bary t = 0
  · have hz : discSimplex t = 0 := by simp [discSimplex_eq, h]
    rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_discSimplex]
    have := ((continuous_const (y := (1 : ℝ))).sub
      ((continuous_const (y := (3 : ℝ))).mul continuous_least)).tendsto t
    have h0 : (1 : ℝ) - 3 * least t = 0 := by
      rw [← norm_discSimplex, hz, norm_zero]
    simp only [Pi.sub_apply, Pi.mul_apply, h0] at this
    exact this
  · have e : discSimplex = fun s => ((1 - 3 * least s) / ‖bary s‖) • bary s :=
      funext discSimplex_eq
    rw [e]
    exact (((continuous_const.sub (continuous_const.mul continuous_least)).continuousAt).div
      continuous_bary.norm.continuousAt (norm_ne_zero_iff.2 h)).smul continuous_bary.continuousAt

/-- The simplex is injective. -/
theorem injective_discSimplex : Function.Injective discSimplex := by
  intro t t' h
  have hn : least t = least t' := by
    have := congrArg norm h
    rw [norm_discSimplex, norm_discSimplex] at this
    linarith
  have ext : bary t = bary t' → t = t' := fun hb => by
    obtain ⟨a0, a1, a2⟩ := coord_eq t
    obtain ⟨b0, b1, b2⟩ := coord_eq t'
    refine Subtype.ext (funext fun k => ?_)
    fin_cases k <;> simp [a0, a1, a2, b0, b1, b2, hb]
  obtain ⟨a0, a1, a2⟩ := coord_eq t
  obtain ⟨b0, b1, b2⟩ := coord_eq t'
  by_cases h0 : 1 - 3 * least t = 0
  · refine Subtype.ext (funext fun k => ?_)
    have hs : t.1 0 + t.1 1 + t.1 2 = 1 := by simpa [Fin.sum_univ_three] using t.2.2
    have hs' : t'.1 0 + t'.1 1 + t'.1 2 = 1 := by simpa [Fin.sum_univ_three] using t'.2.2
    have l : ∀ s : stdSimplex ℝ (Fin 3), ∀ k, least s ≤ s.1 k := fun s k => by
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have := l t 0; have := l t 1; have := l t 2
    have := l t' 0; have := l t' 1; have := l t' 2
    fin_cases k <;> simp <;> linarith
  · have hd : 0 < 1 - 3 * least t := lt_of_le_of_ne (by linarith [(least_mem t).2]) (Ne.symm h0)
    have hb : bary t ≠ 0 := fun hb => h0 (by
      rw [← norm_discSimplex, discSimplex_eq, hb, smul_zero, norm_zero])
    have hb' : bary t' ≠ 0 := fun hb => h0 (by
      rw [hn, ← norm_discSimplex, discSimplex_eq, hb, smul_zero, norm_zero])
    rw [discSimplex_eq, discSimplex_eq, ← hn] at h
    set r : ℝ := ‖bary t‖ / ‖bary t'‖ with hr
    have hr0 : 0 < r := div_pos (norm_pos_iff.2 hb) (norm_pos_iff.2 hb')
    have e : bary t = r • bary t' := by
      have := congrArg (fun z : ℂ => (‖bary t‖ / (1 - 3 * least t)) • z) h
      simp only [smul_smul] at this
      rw [show ‖bary t‖ / (1 - 3 * least t) * ((1 - 3 * least t) / ‖bary t‖) = 1 by
          field_simp, one_smul,
        show ‖bary t‖ / (1 - 3 * least t) * ((1 - 3 * least t) / ‖bary t'‖) = r by
          rw [hr]; field_simp] at this
      exact this
    have hk : least t - 1 / 3 = r * (least t' - 1 / 3) := by
      simp only [least, min_sub_sub_right (a := t.1 0), ← min_sub_sub_right,
        mul_min_of_nonneg _ _ hr0.le]
      rw [a0, a1, a2, b0, b1, b2, e]
      simp only [smul_re, smul_im, smul_eq_mul]
      congr 1 <;> [skip; congr 1] <;> ring
    rw [← hn] at hk
    have : r = 1 := by
      by_contra hr1
      have hprod : (least t - 1 / 3) * (1 - r) = 0 := by linarith
      rcases mul_eq_zero.1 hprod with h' | h'
      · linarith
      · exact hr1 (by linarith)
    exact ext (by rw [e, this, one_smul])

/-- The simplex covers the closed disc. -/
theorem exists_discSimplex_eq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ t : stdSimplex ℝ (Fin 3), discSimplex t = z := by
  by_cases h0 : z = 0
  · refine ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, ?_⟩
    subst h0
    apply norm_eq_zero.1
    simp [norm_discSimplex, least]
  set a : Fin 3 → ℝ := ![2 / 3 * z.re, -z.re / 3 + z.im / Real.sqrt 3,
    -z.re / 3 - z.im / Real.sqrt 3] with ha
  set μ : ℝ := min (a 0) (min (a 1) (a 2)) with hμdef
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hsum : a 0 + a 1 + a 2 = 0 := by simp [ha]; ring
  have hle0 : μ ≤ a 0 := min_le_left _ _
  have hle1 : μ ≤ a 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hle2 : μ ≤ a 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hμ : μ < 0 := by
    by_contra hneg
    push Not at hneg
    have e0 : a 0 = 0 := by linarith
    have e1 : a 1 = 0 := by linarith
    have hre : z.re = 0 := by simp [ha] at e0; linarith
    have him : z.im = 0 := by
      simp [ha, hre] at e1
      exact e1
    exact h0 (Complex.ext hre him)
  set s : ℝ := ‖z‖ / (-3 * μ) with hsdef
  have hs0 : 0 < s := div_pos (norm_pos_iff.2 h0) (by linarith)
  have hsμ : s * μ = -‖z‖ / 3 := by
    rw [hsdef]
    have : μ ≠ 0 := hμ.ne
    field_simp
  have ht : ∀ k, 0 ≤ 1 / 3 + s * a k := fun k => by
    have : μ ≤ a k := by fin_cases k <;> assumption
    have : s * μ ≤ s * a k := mul_le_mul_of_nonneg_left this hs0.le
    linarith
  refine ⟨⟨fun k => 1 / 3 + s * a k, ht, ?_⟩, ?_⟩
  · simp only [Fin.sum_univ_three]
    linear_combination s * hsum
  · have hb : bary ⟨fun k => 1 / 3 + s * a k, ht, by
        simp only [Fin.sum_univ_three]; linear_combination s * hsum⟩ = s • z := by
      apply Complex.ext
      · rw [(bary_re_im _).1, smul_re, smul_eq_mul]
        simp [ha]; ring
      · rw [(bary_re_im _).2, smul_im, smul_eq_mul]
        simp [ha]; field_simp; ring
    have hl : least ⟨fun k => 1 / 3 + s * a k, ht, by
        simp only [Fin.sum_univ_three]; linear_combination s * hsum⟩ = 1 / 3 + s * μ := by
      simp only [least, hμdef, mul_min_of_nonneg _ _ hs0.le, min_add_add_left]
    rw [discSimplex_eq, hb, hl, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, smul_smul, hsμ]
    have : (1 - 3 * (1 / 3 + -‖z‖ / 3)) / (s * ‖z‖) * s = 1 := by
      field_simp [norm_ne_zero_iff.2 h0]
      ring
    rw [this, one_smul]

/-- The collapse with a parameter `τ`: `z ↦ z / (1 - τ |z|)`, and `∞` where `τ |z| = 1`. -/
def collapseFamily (p : ℝ × ℂ) : OnePoint ℂ :=
  if p.1 * ‖p.2‖ < 1 then ((p.2 / (1 - p.1 * ‖p.2‖ : ℝ) : ℂ) : OnePoint ℂ) else OnePoint.infty

/-- At `τ = 1` the family is the collapse of the disc. -/
theorem collapseFamily_one (z : ℂ) : collapseFamily (1, z) = discCollapse z := by
  simp [collapseFamily, discCollapse]

/-- At `τ = 0` the family is the inclusion of the plane. -/
theorem collapseFamily_zero (z : ℂ) : collapseFamily (0, z) = (z : OnePoint ℂ) := by
  simp [collapseFamily]

/-- The family is continuous where `τ |z| ≤ 1`. -/
theorem continuousOn_collapseFamily :
    ContinuousOn collapseFamily {p : ℝ × ℂ | p.1 * ‖p.2‖ ≤ 1} := by
  intro p hp
  have hm : Continuous fun q : ℝ × ℂ => q.1 * ‖q.2‖ :=
    continuous_fst.mul (continuous_norm.comp continuous_snd)
  have hp' : p.1 * ‖p.2‖ ≤ 1 := hp
  rcases lt_or_eq_of_le hp' with h | h
  · have hc : ContinuousAt (fun q : ℝ × ℂ => ((q.2 / (1 - q.1 * ‖q.2‖ : ℝ) : ℂ) : OnePoint ℂ))
        p := by
      refine OnePoint.continuous_coe.continuousAt.comp (continuousAt_snd.div
        (continuous_ofReal.comp (continuous_const.sub hm)).continuousAt ?_)
      simp only [Function.comp_apply, ne_eq, ofReal_eq_zero]
      linarith
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_Iio.preimage hm).mem_nhds (show p.1 * ‖p.2‖ < 1 from h)] with q hq
    simp only [collapseFamily, if_pos (show q.1 * ‖q.2‖ < 1 from hq)]
  · have hz : p.2 ≠ 0 := fun hz => by simp [hz] at h
    have hc : ContinuousAt
        (fun q : ℝ × ℂ => sphereInv ((((1 - q.1 * ‖q.2‖ : ℝ) : ℂ) / q.2 : ℂ) : OnePoint ℂ))
        p :=
      continuous_sphereInv.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp
        ((continuous_ofReal.comp (continuous_const.sub hm)).continuousAt.div continuousAt_snd hz))
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds (show p.2 ≠ 0 from hz)),
        self_mem_nhdsWithin] with q hq hq1
      have hq2 : q.1 * ‖q.2‖ ≤ 1 := hq1
      rcases lt_or_eq_of_le hq2 with h' | h'
      · have : ((1 - q.1 * ‖q.2‖ : ℝ) : ℂ) ≠ 0 := by
          rw [ne_eq, ofReal_eq_zero]; linarith
        rw [collapseFamily, if_pos h', sphereInv_coe_of_ne (div_ne_zero this hq), inv_div]
      · simp [collapseFamily, h', sphereInv_zero]
    · simp [collapseFamily, h, sphereInv_zero]

/-- The collapse is continuous on the disc. -/
theorem continuousOn_discCollapse : ContinuousOn discCollapse (closedBall (0 : ℂ) 1) := by
  have : discCollapse = collapseFamily ∘ fun z => ((1 : ℝ), z) :=
    funext fun z => (collapseFamily_one z).symm
  rw [this]
  refine continuousOn_collapseFamily.comp
    (continuous_const.prodMk continuous_id).continuousOn fun z hz => ?_
  simpa using hz

/-- The collapsed simplex is continuous. -/
theorem continuous_collapsed : Continuous fun t => discCollapse (discSimplex t) :=
  continuousOn_discCollapse.comp_continuous continuous_discSimplex discSimplex_mem

end Canon.Models.DiscSimplexModel
