/-
The domains of the counted classes with disks of the crossed diagram of the shell, for all paths.
-/
import Canon.Models.FloerTheory.SuturedShellCount.ModTwo
import Canon.Lemmas.Sutured.CountedNonneg
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# The domains of the counted classes for every path

Off the circles a point is in an outer region, in the bigon about `1` or in that about `- 1`.  The
corners of a domain at `- i` give that a counted class from `- i` to `i` has multiplicities with
sum one in the bigons.  With a disk they are not negative, so its domain is one of the bigons.

## Main results

* `FloerTheory.SuturedShellCount.exists_domain_eq_indicator`: the domains with disks.
* `FloerTheory.SuturedShellCount.domain_eq_of_outer`: the three kinds of regions.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

/-- The sign of the cosine of the argument in a bigon. -/
abbrev bigonSign (s : Bool) : ℝ := if s then -1 else 1

/-- A point with `|u| ≠ |cos θ|` is off both circles. -/
theorem mem_offCurves_of_ne {q : Equator} (h : |logRadius (q : ℂ)| ≠ |cosArg (q : ℂ)|) :
    q ∈ FloerAnalysis.offCurves lowerSet upperSet := by
  rw [upperSet_eq]
  rintro (h' | h') <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h' <;>
    exact h (by rw [mem_range_equatorCircle.1 hk]; simp)

/-- A point off both circles has `|u| ≠ |cos θ|`. -/
theorem ne_of_mem_offCurves {q : Equator} (h : q ∈ FloerAnalysis.offCurves lowerSet upperSet) :
    |logRadius (q : ℂ)| ≠ |cosArg (q : ℂ)| := fun e => by
  rw [upperSet_eq] at h
  rcases abs_eq_abs.1 e with e | e
  · exact h (Or.inl (mem_iUnion.2 ⟨0, mem_range_equatorCircle.2 (by rw [e]; ring)⟩))
  · exact h (Or.inr (mem_iUnion.2 ⟨0, mem_range_equatorCircle.2 (by rw [e]; ring)⟩))

/-- The open bigon over `|θ| < π / 2` in logarithmic coordinates is convex. -/
theorem convex_planeBigon :
    Convex ℝ {w : ℂ | |w.re| < Real.cos w.im ∧ w.im ∈ Icc (-(π / 2)) (π / 2)} := by
  rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ a b ha hb hab
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 hv' hw' ha hb hab
  refine ⟨?_, by simpa using convex_Icc (-(π / 2)) (π / 2) hv' hw' ha hb hab⟩
  simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hc ⊢
  refine (abs_add_le _ _).trans_lt (lt_of_lt_of_le ?_ hc)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with h | h
  · obtain rfl : b = 1 := by linarith
    subst h
    simpa using hw
  · linarith [mul_lt_mul_of_pos_left hv h, mul_le_mul_of_nonneg_left hw.le hb]

variable {x y : SymmetricProductSpace Equator 1}
  {φ : WhitneyClass (torus lowerSet) (torus upperSet) x y} {f : Equator → ℤ}

/-- **A domain is constant in each bigon.** -/
theorem domain_eq_centre (hf : FloerAnalysis.IsDomain lowerSet upperSet φ f) {s : Bool}
    {q : Equator} (hq : |logRadius (q : ℂ)| < bigonSign s * cosArg (q : ℂ)) :
    f q = f (centre s) := by
  set W : Set ℂ := {w | |w.re| < Real.cos w.im ∧ w.im ∈ Icc (-(π / 2)) (π / 2)}
  set w₀ := Complex.log (flip s (q : ℂ))
  have hne : flip s (q : ℂ) ≠ 0 := by
    cases s
    · exact q.ne_zero
    · simp [flip, q.ne_zero]
  have he : expPoint (turn s w₀) = q := Subtype.ext (by
    show Complex.exp (turn s w₀) = _
    rw [exp_turn, Complex.exp_log hne, flip_flip])
  have hkey : |w₀.re| = |logRadius (q : ℂ)| ∧
      Real.cos w₀.im = bigonSign s * cosArg (q : ℂ) := by
    rw [← he, logRadius_expPoint, cosArg_expPoint]
    cases s <;>
      simp [turn, bigonSign, Real.cos_sub_pi]
  have hw₀ : w₀ ∈ W := by
    refine ⟨by rwa [hkey.1, hkey.2], abs_le.1 (le_of_not_gt fun hlt => ?_)⟩
    have h1 : Real.cos w₀.im ≤ 0 := by
      rw [← Real.cos_abs]
      refine Real.cos_nonpos_of_pi_div_two_le_of_le hlt.le ?_
      have := Complex.abs_arg_le_pi (flip s (q : ℂ))
      rw [← Complex.log_im] at this
      linarith [Real.pi_pos]
    rw [hkey.2] at h1
    linarith [abs_nonneg (logRadius (q : ℂ))]
  refine hf.eq_of_mem_connectedComponentIn (fun _ => isClosed_circle _ _)
    (fun _ => isClosed_circle _ _) (shape_mem_offCurves s (by simp)) ?_
  refine (convex_planeBigon.isPreconnected.image (fun w => expPoint (turn s w))
    ((Complex.continuous_exp.comp (continuous_turn s)).subtype_mk _).continuousOn
    ).subset_connectedComponentIn ⟨0, ?_, ?_⟩ ?_ ⟨w₀, hw₀, he⟩
  · exact ⟨by simp, by simp; positivity⟩
  · show expPoint (turn s 0) = expPoint (turn s (planeShape 0))
    rw [planeShape_zero]
  · rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
    refine mem_offCurves_of_ne (ne_of_lt ?_)
    rw [logRadius_expPoint, cosArg_expPoint]
    cases s
    · exact hw.trans_le (le_abs_self _)
    · have : Real.cos (-w.im - π) = -Real.cos w.im := by rw [Real.cos_sub_pi, Real.cos_neg]
      simpa [turn, this] using hw.trans_le (le_abs_self _)

/-- **The three kinds of regions**: a domain that vanishes outside the bigons is given by its
values at their centres. -/
theorem domain_eq_of_outer (hf : FloerAnalysis.IsDomain lowerSet upperSet φ f)
    (hout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → f q = 0)
    {q : Equator} (hq : q ∈ FloerAnalysis.offCurves lowerSet upperSet) :
    f q = (if |logRadius (q : ℂ)| < cosArg (q : ℂ) then f (centre false) else 0) +
      if |logRadius (q : ℂ)| < -cosArg (q : ℂ) then f (centre true) else 0 := by
  have h0 := abs_nonneg (logRadius (q : ℂ))
  by_cases h₁ : |logRadius (q : ℂ)| < cosArg (q : ℂ)
  · rw [if_pos h₁, if_neg (by linarith), add_zero]
    exact domain_eq_centre hf (s := false) (by simpa [bigonSign] using h₁)
  by_cases h₂ : |logRadius (q : ℂ)| < -cosArg (q : ℂ)
  · rw [if_neg h₁, if_pos h₂, zero_add]
    exact domain_eq_centre hf (s := true) (by simpa [bigonSign] using h₂)
  rw [if_neg h₁, if_neg h₂, add_zero]
  refine hout q (lt_of_le_of_ne ?_ (ne_of_mem_offCurves hq).symm)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The sum of the multiplicities of a counted class at the two centres is one. -/
theorem add_centres_eq_one
    {φ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint}
    (hf : FloerAnalysis.IsDomain lowerSet upperSet φ f)
    (hout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → f q = 0) :
    f (centre false) + f (centre true) = 1 := by
  classical
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_domain false
  obtain ⟨g', hg', hg'₁, hg'₀⟩ := exists_domain true
  have houtg : ∀ (s : Bool) (g : Equator → ℤ), FloerAnalysis.IsDomain lowerSet upperSet
      (bigonClass s) g → ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → g q = 0 :=
    fun s g hg q hq => (hasClassMultiplicity_outer_iff s hq _).1
      ((hg q (mem_offCurves_of_ne hq.ne') _).2 rfl)
  have hc : ∀ s, centre s ∈ FloerAnalysis.offCurves lowerSet upperSet := fun s =>
    shape_mem_offCurves s (by simp)
  have hin : ∀ s, centre s ∈ shape s '' ball 0 1 := fun s => ⟨0, by simp, rfl⟩
  set e : Equator := expPoint (((-(π / 2) : ℝ) : ℂ) * I)
  have he : e ∈ (FloerTheory.SuturedShellCount.curvePair).crossings :=
    FloerAnalysis.Cells.CurvePair.mem_crossings_of_mem_points (P := curvePair)
      (z := startPoint) (point_mem_inter (by simp))
      (SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩)
  set p : curvePair.Crossing := ⟨e, he⟩
  have hcount : ((SymmetricProductSpace.points finishPoint).count (p : Equator) : ℤ) -
      (SymmetricProductSpace.points startPoint).count (p : Equator) = -1 := by
    have h1 : SymmetricProductSpace.points startPoint = e ::ₘ 0 := by
      simp [point, e, SymmetricProductSpace.points_mk]
    have h2 : e ∉ SymmetricProductSpace.points finishPoint := by
      simp only [point, SymmetricProductSpace.mem_points_mk, not_exists]
      intro _ h
      exact startGenerator_ne (Subtype.ext (congrArg SymmetricProductSpace.mk
        (funext fun _ => h.symm)))
    rw [Multiset.count_eq_zero_of_notMem h2, h1]
    simp [p]
  have key : ∀ {g : Equator → ℤ}
      {ψ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint},
      FloerAnalysis.IsDomain lowerSet upperSet ψ g →
      (∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → g q = 0) → ∀ j,
      curvePair.dartValue g (p, j) =
        g (centre false) * (if |logRadius (curvePair.cornerPoint (p, j) : ℂ)| <
          cosArg (curvePair.cornerPoint (p, j) : ℂ) then 1 else 0) +
        g (centre true) * (if |logRadius (curvePair.cornerPoint (p, j) : ℂ)| <
          -cosArg (curvePair.cornerPoint (p, j) : ℂ) then 1 else 0) := fun hg hout j => by
    rw [FloerAnalysis.Cells.CurvePair.dartValue,
      domain_eq_of_outer hg hout (curvePair.cornerPoint_mem_off (p, j))]
    split_ifs <;> simp
  have hd : ∀ {g : Equator → ℤ}
      {ψ : WhitneyClass (torus lowerSet) (torus upperSet) startPoint finishPoint},
      FloerAnalysis.IsDomain lowerSet upperSet ψ g →
      curvePair.dartValue g (p, 1) + curvePair.dartValue g (p, 3) -
        curvePair.dartValue g (p, 0) - curvePair.dartValue g (p, 2) = -1 := fun hg =>
    (curvePair.dartValue_defect hg p).trans (by convert hcount)
  have e₁ := hd hg
  have e₂ := hd hg'
  have e₃ := hd hf
  simp only [key hg (houtg false g hg), hg₁ _ (hc false) (hin false),
    hg₀ _ (hc true) (centre_notMem true)] at e₁
  simp only [key hg' (houtg true g' hg'), hg'₁ _ (hc true) (hin true),
    hg'₀ _ (hc false) (centre_notMem false)] at e₂
  simp only [key hf hout] at e₃
  linear_combination f (centre false) * e₁ + f (centre true) * e₂ - e₃

/-- The indicator of an open bigon is the value of a domain that is one at its centre and zero
at the other and outside. -/
theorem indicator_shape_ball {s : Bool} (hf : FloerAnalysis.IsDomain lowerSet upperSet φ f)
    (hout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → f q = 0)
    (h₁ : f (centre s) = 1) (h₀ : f (centre !s) = 0) {q : Equator}
    (hq : q ∈ FloerAnalysis.offCurves lowerSet upperSet) :
    f q = (shape s '' ball 0 1).indicator 1 q := by
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_domain s
  have hc : ∀ t, centre t ∈ FloerAnalysis.offCurves lowerSet upperSet := fun t =>
    shape_mem_offCurves t (by simp)
  have hgs : g (centre s) = 1 := hg₁ _ (hc s) ⟨0, by simp, rfl⟩
  have hgn : g (centre !s) = 0 := hg₀ _ (hc _) (by simpa using centre_notMem (!s))
  have hgout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → g q = 0 := fun q hq =>
    (hasClassMultiplicity_outer_iff s hq _).1 ((hg q (mem_offCurves_of_ne hq.ne') _).2 rfl)
  have heq : f q = g q := by
    rw [domain_eq_of_outer hf hout hq, domain_eq_of_outer hg hgout hq]
    cases s <;> simp_all
  rw [heq]
  by_cases h : q ∈ shape s '' ball 0 1
  · rw [indicator_of_mem h, hg₁ q hq h, Pi.one_apply]
  · rw [indicator_of_notMem h]
    refine hg₀ q hq ?_
    rintro ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq'
    · exact h ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
    · rw [upperSet_eq] at hq
      rcases le_total 0 z.re with hre | hre
      · exact hq (Or.inl (mem_iUnion.2 ⟨0, (shape_boundary s heq').1 hre⟩))
      · exact hq (Or.inr (mem_iUnion.2 ⟨0, (shape_boundary s heq').2 hre⟩))

variable {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)} (J : T.Path)

/-- **The domains with disks.**  For every path a counted class with a disk goes from `- i` to `i`
and its domain is the indicator of one of the open bigons. -/
theorem exists_domain_eq_indicator {a b : crossed.Generator}
    {φ : WhitneyClass (torus (range ∘ crossed.lower)) (torus (range ∘ crossed.upper))
      (a : crossed.SymProduct) b}
    (hc : crossed.IsCounted a b φ)
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin crossed.size → ℂ) J.1 (torus (range ∘ crossed.lower))
      (torus (range ∘ crossed.upper)) (a : crossed.SymProduct) (b : crossed.SymProduct)
      φ).Nonempty)
    {f : crossed.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ crossed.lower) (range ∘ crossed.upper) φ f) :
    (a = startGenerator ∧ b = finishGenerator) ∧ ∃ s : Bool, f (centre s) = 1 ∧
      f (centre !s) = 0 ∧ ∀ q ∈ FloerAnalysis.offCurves lowerSet upperSet,
        f q = (shape s '' ball 0 1).indicator 1 q := by
  obtain ⟨rfl, rfl⟩ := eq_of_isCounted hc
  have hout : ∀ q : Equator, |cosArg (q : ℂ)| < |logRadius (q : ℂ)| → f q = 0 := fun q hq =>
    (hc.2 q (mem_outerRegions_iff.2 hq) _).1
      ((hf q (mem_offCurves_of_ne hq.ne') _).2 rfl)
  have hsum := add_centres_eq_one hf hout
  have hpos : ∀ s, 0 ≤ f (centre s) := fun s =>
    BalancedDiagram.domain_nonneg J hne hf fun h =>
      shape_mem_offCurves s (z := 0) (by simp) h
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  have h₀ := hpos false
  have h₁ := hpos true
  rcases (show f (centre false) = 0 ∨ f (centre false) = 1 by omega) with h | h
  · exact ⟨true, by omega, h, fun q hq =>
      indicator_shape_ball (s := true) hf hout (by omega) h hq⟩
  · exact ⟨false, h, show f (centre true) = 0 by omega, fun q hq =>
      indicator_shape_ball (s := false) hf hout h (show f (centre true) = 0 by omega) hq⟩

/-- A point of an outer region. -/
abbrev outerPoint : Equator := expPoint 2

/-- The chosen point is outside both bigons. -/
theorem abs_cosArg_outerPoint_lt :
    |cosArg (outerPoint : ℂ)| < |logRadius (outerPoint : ℂ)| := by
  rw [cosArg_expPoint, logRadius_expPoint]
  norm_num

end FloerTheory.SuturedShellCount
