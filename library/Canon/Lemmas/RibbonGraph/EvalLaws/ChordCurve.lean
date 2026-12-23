/-
The arc of a cut along a chord, in the coordinates of its square.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordInsert
import Canon.Lemmas.RibbonGraph.EvalLaws.CutOfArc
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The arc of a chord in the coordinates of the square

Let `x` be a cut of a ribbon diagram `D` whose arc is a chord of its square. The arc is the
chord as a set only; the ribbon runs along it at its own speed. This file reads the arc in the
coordinates of the square: there is a smooth function `u` on the line such that, for the
parameters `θ` of the arc, the point of the ribbon is the point of the chord at the height
`u θ`, and `u` rises or falls along the arc with nowhere vanishing derivative.

* `RibbonGraphB.exists_contDiff_eqOn_of_comp_eq`: a function on a closed interval whose
  composite with a smooth embedded arc is a smooth curve is the restriction of a smooth
  function.
* `RibbonGraphB.Diagram.Cut.IsChord.exists_chordParam`: the height along the arc of a chord.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Reading a curve on an embedded arc -/

/-- A smooth function of one variable with a nonzero derivative at a point has, near the point,
a left inverse that is smooth near the value at the point. -/
theorem exists_leftInverse_contDiffAt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {v₀ : ℝ}
    (hd : deriv g v₀ ≠ 0) :
    ∃ L : ℝ → ℝ, (∀ᶠ v in 𝓝 v₀, L (g v) = v) ∧ ∀ᶠ y in 𝓝 (g v₀), ContDiffAt ℝ ∞ L y := by
  have hstrict : HasStrictDerivAt g (deriv g v₀) v₀ :=
    hg.contDiffAt.hasStrictDerivAt (by simp)
  have hs := hstrict.hasStrictFDerivAt_equiv hd
  set e := hs.toOpenPartialHomeomorph g with he
  have hv₀ : v₀ ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hcoe : ⇑e = g := hs.toOpenPartialHomeomorph_coe
  refine ⟨e.symm, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hv₀] with v hv
    rw [← hcoe]
    exact e.left_inv hv
  · have hS : IsOpen (e.source ∩ {v | deriv g v ≠ 0}) :=
      e.open_source.inter ((hg.continuous_deriv (by simp)).isOpen_preimage _
        isOpen_compl_singleton)
    have hmem : g v₀ ∈ e.target ∩ e.symm ⁻¹' (e.source ∩ {v | deriv g v ≠ 0}) := by
      rw [← hcoe]
      exact ⟨e.map_source hv₀, by rw [mem_preimage, e.left_inv hv₀]; exact ⟨hv₀, hd⟩⟩
    filter_upwards [(e.isOpen_inter_preimage_symm hS).mem_nhds hmem] with y hy
    refine e.contDiffAt_symm_deriv hy.2.2 hy.1 ?_ ?_
    · rw [hcoe]
      exact (hg.differentiable (by simp) _).hasDerivAt
    · rw [hcoe]
      exact hg.contDiffAt

/-- A function that near every point of a closed interval agrees, on the interval, with a
function smooth near the point is the restriction to the interval of a smooth function. -/
theorem exists_contDiff_eqOn_of_locally {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ θ₀ ∈ Icc a b, ∃ f : ℝ → ℝ, (∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ ∞ f θ) ∧
      ∀ᶠ θ in 𝓝[Icc a b] θ₀, u θ = f θ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ EqOn w u (Icc a b) := by
  obtain ⟨fa, hfa, hua⟩ := h a (left_mem_Icc.2 hab.le)
  obtain ⟨fb, hfb, hub⟩ := h b (right_mem_Icc.2 hab.le)
  -- a radius for both ends
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 hfa
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 hfb
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.mem_nhdsWithin_iff.1 hua
  obtain ⟨ε₄, hε₄, h4⟩ := Metric.mem_nhdsWithin_iff.1 hub
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ b - a :=
    ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (b - a)),
      lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) (sub_pos.2 hab)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hε1, hε2, hε3, hε4, hε5⟩ := hεle
  have hfa' : ∀ θ, |θ - a| < ε → ContDiffAt ℝ ∞ fa θ := fun θ hθ =>
    h1 (by rw [Real.dist_eq]; exact hθ.trans_le hε1)
  have hfb' : ∀ θ, |θ - b| < ε → ContDiffAt ℝ ∞ fb θ := fun θ hθ =>
    h2 (by rw [Real.dist_eq]; exact hθ.trans_le hε2)
  have hua' : ∀ θ, a ≤ θ → θ < a + ε → u θ = fa θ := fun θ h1 h2 =>
    h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith,
      h1, by linarith⟩
  have hub' : ∀ θ, b - ε < θ → θ ≤ b → u θ = fb θ := fun θ h1 h2 =>
    h4 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith,
      by linarith, h2⟩
  -- the function continued beyond the two ends
  set w₀ : ℝ → ℝ := fun θ => if θ < a then fa θ else if θ ≤ b then u θ else fb θ with hw₀
  have hw₀u : EqOn w₀ u (Icc a b) := fun θ hθ => by
    rw [hw₀]
    simp only
    rw [if_neg (not_lt.2 hθ.1), if_pos hθ.2]
  have hw₀s : ∀ θ ∈ Ioo (a - ε) (b + ε), ContDiffAt ℝ ∞ w₀ θ := by
    intro θ hθ
    rcases lt_trichotomy θ a with hlt | rfl | hgt
    · -- before the interval
      refine (hfa' θ (by rw [abs_lt]; constructor <;> linarith [hθ.1])).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with θ' hθ'
      rw [hw₀]
      simp only
      rw [if_pos (mem_Iio.1 hθ')]
    · -- the left end
      refine (hfa' θ (by simpa using hε)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show θ < θ + ε by linarith)] with θ' hθ'
      rw [hw₀]
      simp only
      split_ifs with h5 h6
      · rfl
      · exact hua' θ' (not_lt.1 h5) hθ'
      · exact absurd (by linarith [mem_Iio.1 hθ'] : θ' ≤ b) h6
    · rcases lt_trichotomy θ b with hlt' | rfl | hgt'
      · -- inside
        obtain ⟨f, hf, huf⟩ := h θ ⟨hgt.le, hlt'.le⟩
        rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hgt hlt')] at huf
        refine hf.self_of_nhds.congr_of_eventuallyEq ?_
        filter_upwards [huf, Ioo_mem_nhds hgt hlt'] with θ' h5 h6
        rw [← h5, hw₀]
        simp only
        rw [if_neg (not_lt.2 h6.1.le), if_pos h6.2.le]
      · -- the right end
        refine (hfb' θ (by simpa using hε)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show θ - ε < θ by linarith)] with θ' hθ'
        rw [hw₀]
        simp only
        split_ifs with h5 h6
        · exact absurd h5 (not_lt.2 (by linarith [mem_Ioi.1 hθ']))
        · exact hub' θ' hθ' h6
        · rfl
      · -- after the interval
        refine (hfb' θ (by rw [abs_lt]; constructor <;> linarith [hθ.2])).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt'] with θ' hθ'
        rw [hw₀]
        simp only
        rw [if_neg (not_lt.2 (hab.le.trans (mem_Ioi.1 hθ').le)),
          if_neg (not_le.2 (mem_Ioi.1 hθ'))]
  -- cut off outside a neighbourhood of the interval
  set ψ : ℝ → ℝ := fun θ =>
    smoothStep (a - ε / 2) (a - ε / 4) θ * (1 - smoothStep (b + ε / 4) (b + ε / 2) θ) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  refine ⟨fun θ => ψ θ * w₀ θ, contDiff_iff_contDiffAt.2 fun θ => ?_, fun θ hθ => ?_⟩
  · by_cases hθ : θ ∈ Ioo (a - ε) (b + ε)
    · exact hψs.contDiffAt.mul (hw₀s θ hθ)
    · rcases not_and_or.1 hθ with h5 | h5
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds (show θ < a - ε / 2 by linarith [not_lt.1 h5])] with θ' hθ'
        show ψ θ' * w₀ θ' = 0
        rw [hψ]
        simp only
        rw [smoothStep_of_le (by linarith) (mem_Iio.1 hθ').le, zero_mul, zero_mul]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show b + ε / 2 < θ by linarith [not_lt.1 h5])] with θ' hθ'
        show ψ θ' * w₀ θ' = 0
        rw [hψ]
        simp only
        rw [smoothStep_of_ge (a := b + ε / 4) (by linarith) (mem_Ioi.1 hθ').le, sub_self,
          mul_zero, zero_mul]
  · show ψ θ * w₀ θ = u θ
    rw [hw₀u hθ, hψ]
    simp only
    rw [smoothStep_of_ge (by linarith) (by linarith [hθ.1]),
      smoothStep_of_le (by linarith) (by linarith [hθ.2]), sub_zero, one_mul, one_mul]

/-- **Reading a curve on an embedded arc.** Let `c` be a smooth curve that is injective on
`[0, 1]` with nowhere vanishing velocity there, and `γ` a smooth curve. A function `u` with
values in `[0, 1]` on a closed interval such that `γ θ = c (u θ)` there is the restriction to
the interval of a smooth function. -/
theorem exists_contDiff_eqOn_of_comp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c γ : ℝ → E} (hc : ContDiff ℝ ∞ c) (hγ : ContDiff ℝ ∞ γ) (hinj : InjOn c (Icc 0 1))
    (hc' : ∀ v ∈ Icc (0 : ℝ) 1, deriv c v ≠ 0) {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ∀ θ ∈ Icc a b, u θ ∈ Icc (0 : ℝ) 1 ∧ γ θ = c (u θ)) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ EqOn w u (Icc a b) := by
  have hcont : ContinuousOn u (Icc a b) :=
    continuousOn_of_comp_injOn isCompact_Icc hc.continuous.continuousOn hinj
      (fun θ hθ => (hu θ hθ).1)
      (hγ.continuous.continuousOn.congr fun θ hθ => ((hu θ hθ).2).symm)
  refine exists_contDiff_eqOn_of_locally hab fun θ₀ hθ₀ => ?_
  have hv₀ := (hu θ₀ hθ₀).1
  obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ (deriv c (u θ₀)) (norm_ne_zero_iff.2 (hc' _ hv₀))
  have hg : ContDiff ℝ ∞ fun v => φ (c v) := φ.contDiff.comp hc
  have hgd : deriv (fun v => φ (c v)) (u θ₀) ≠ 0 := by
    have h1 : HasDerivAt (fun v => φ (c v)) (φ (deriv c (u θ₀))) (u θ₀) :=
      φ.hasFDerivAt.comp_hasDerivAt _ (hc.differentiable (by simp) _).hasDerivAt
    rw [h1.deriv, hφ]
    simpa using hc' _ hv₀
  obtain ⟨L, hL, hLs⟩ := exists_leftInverse_contDiffAt hg hgd
  refine ⟨fun θ => L (φ (γ θ)), ?_, ?_⟩
  · have h1 : Tendsto (fun θ => φ (γ θ)) (𝓝 θ₀) (𝓝 (φ (c (u θ₀)))) := by
      rw [← (hu θ₀ hθ₀).2]
      exact (φ.continuous.comp hγ.continuous).continuousAt
    filter_upwards [h1.eventually hLs] with θ hθ
    exact hθ.comp θ (φ.contDiff.comp hγ).contDiffAt
  · have h1 : Tendsto u (𝓝[Icc a b] θ₀) (𝓝 (u θ₀)) := hcont θ₀ hθ₀
    filter_upwards [h1.eventually hL, self_mem_nhdsWithin] with θ hθ hθI
    rw [(hu θ hθI).2]
    exact hθ.symm

/-- A chord is a smooth curve. -/
theorem contDiff_chord (x₀ x₁ : ℝ) : ContDiff ℝ ∞ (chord x₀ x₁) :=
  (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_id

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} {x : D.Cut}

/-- The chord of the square of a cut is a smooth curve in space. -/
theorem contDiff_square_chord (x : D.Cut) :
    ContDiff ℝ ∞ fun v => x.square (chord x.xbot x.xtop v) :=
  x.square_contDiff.comp (contDiff_chord _ _)

/-- The chord of the square of a cut is injective. -/
theorem injOn_square_chord (x : D.Cut) :
    InjOn (fun v => x.square (chord x.xbot x.xtop v)) (Icc 0 1) := fun _ hv _ hv' h =>
  chord_injective _ _ (x.square_injOn (chord_mem_unitSquare x.xbot_mem x.xtop_mem hv)
    (chord_mem_unitSquare x.xbot_mem x.xtop_mem hv') h)

/-- The velocity of the chord of the square of a cut. -/
theorem hasDerivAt_square_chord (x : D.Cut) (v : ℝ) :
    HasDerivAt (fun v => x.square (chord x.xbot x.xtop v))
      (fderiv ℝ x.square (chord x.xbot x.xtop v) (x.xtop - x.xbot, 1)) v :=
  ((x.square_contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt v
    (hasDerivAt_chord _ _ v)

/-- The chord of the square of a cut has nowhere vanishing velocity. -/
theorem deriv_square_chord_ne_zero (x : D.Cut) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    deriv (fun v => x.square (chord x.xbot x.xtop v)) v ≠ 0 := by
  rw [(x.hasDerivAt_square_chord v).deriv]
  intro h
  have h1 := x.square_immersion _ (chord_mem_unitSquare x.xbot_mem x.xtop_mem hv)
    (h.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h1)

/-- The chord of the square of a cut begins at the point at which the ribbon enters the square
and ends at the point at which it leaves it, or the other way round. -/
theorem square_chord_level (x : D.Cut) :
    x.square (chord x.xbot x.xtop (level (!x.up))) = D.strand x.r x.lo ∧
      x.square (chord x.xbot x.xtop (level x.up)) = D.strand x.r x.hi := by
  rw [chord_level, chord_level, ← x.square_entry, ← x.square_exit]
  unfold xbot xtop
  cases x.up <;> simp

/-- **The height along the arc of a chord.** Let the arc of a cut be a chord of its square.
There is a smooth function `u` on the line such that for every parameter `θ` of the arc the
point of the ribbon is the point of the chord at the height `u θ ∈ [0, 1]`: it begins at the
base by which the ribbon enters the square and ends at the other base, and its derivative
vanishes nowhere on the arc: it is positive if the ribbon crosses the square from the bottom
base to the top base, and negative otherwise. -/
theorem IsChord.exists_chordParam (hx : x.IsChord) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u x.lo = level (!x.up) ∧ u x.hi = level x.up ∧
      ∀ θ ∈ Icc x.lo x.hi, u θ ∈ Icc (0 : ℝ) 1 ∧
        D.strand x.r θ = x.square (chord x.xbot x.xtop (u θ)) ∧
        0 < outward x.up * deriv u θ := by
  have hlt := x.lo_lt_hi
  -- the height of every point of the arc
  have hex : ∀ θ ∈ Icc x.lo x.hi, ∃ v ∈ Icc (0 : ℝ) 1,
      D.strand x.r θ = x.square (chord x.xbot x.xtop v) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · exact ⟨_, level_mem_Icc _, x.square_chord_level.1.symm⟩
    rcases eq_or_lt_of_le hθ.2 with rfl | h2
    · exact ⟨_, level_mem_Icc _, x.square_chord_level.2.symm⟩
    obtain ⟨q, hq, hqθ⟩ : D.strand x.r θ ∈
        (fun q => x.square (chord x.xbot x.xtop q)) '' Ioo 0 1 := by
      rw [← hx.arc_eq]
      exact mem_image_of_mem _ ⟨h1, h2⟩
    exact ⟨q, Ioo_subset_Icc_self hq, hqθ.symm⟩
  classical
  set u₀ : ℝ → ℝ := fun θ => if h : θ ∈ Icc x.lo x.hi then (hex θ h).choose else 0 with hu₀
  have hu₀s : ∀ θ ∈ Icc x.lo x.hi, u₀ θ ∈ Icc (0 : ℝ) 1 ∧
      D.strand x.r θ = x.square (chord x.xbot x.xtop (u₀ θ)) := by
    intro θ hθ
    rw [hu₀]
    simp only
    rw [dif_pos hθ]
    exact (hex θ hθ).choose_spec
  obtain ⟨u, hu, huu₀⟩ := exists_contDiff_eqOn_of_comp_eq x.contDiff_square_chord
    (D.strand_contDiff x.r) x.injOn_square_chord (fun v hv => x.deriv_square_chord_ne_zero hv)
    hlt hu₀s
  have hus : ∀ θ ∈ Icc x.lo x.hi, u θ ∈ Icc (0 : ℝ) 1 ∧
      D.strand x.r θ = x.square (chord x.xbot x.xtop (u θ)) := fun θ hθ => by
    rw [huu₀ hθ]
    exact hu₀s θ hθ
  have hlo : u x.lo = level (!x.up) :=
    x.injOn_square_chord (hus _ (left_mem_Icc.2 hlt.le)).1 (level_mem_Icc _)
      ((hus _ (left_mem_Icc.2 hlt.le)).2.symm.trans x.square_chord_level.1.symm)
  have hhi : u x.hi = level x.up :=
    x.injOn_square_chord (hus _ (right_mem_Icc.2 hlt.le)).1 (level_mem_Icc _)
      ((hus _ (right_mem_Icc.2 hlt.le)).2.symm.trans x.square_chord_level.2.symm)
  -- the derivative does not vanish on the arc
  have hud : ∀ θ, HasDerivAt u (deriv u θ) θ := fun θ =>
    (hu.differentiable (by simp) θ).hasDerivAt
  have hne : ∀ θ ∈ Icc x.lo x.hi, deriv u θ ≠ 0 := by
    intro θ hθ h0
    have h1 : HasDerivWithinAt (D.strand x.r) (deriv (D.strand x.r) θ) (Icc x.lo x.hi) θ :=
      ((D.strand_contDiff x.r).differentiable (by simp) θ).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (D.strand x.r)
        (deriv u θ • fderiv ℝ x.square (chord x.xbot x.xtop (u θ)) (x.xtop - x.xbot, 1))
        (Icc x.lo x.hi) θ :=
      ((x.hasDerivAt_square_chord (u θ)).scomp θ (hud θ)).hasDerivWithinAt.congr
        (fun θ' hθ' => (hus θ' hθ').2) (hus θ hθ).2
    have h3 := (uniqueDiffOn_Icc hlt θ hθ).eq_deriv _ h1 h2
    rw [h0, zero_smul] at h3
    have h4 := D.framing_independent x.r θ
      ⟨x.lo_pos.le.trans hθ.1, hθ.2.trans x.hi_lt_one.le⟩
    exact h4.ne_zero 0 (by simpa using h3)
  -- its sign is that of the mean slope
  have hcont : Continuous fun θ => outward x.up * deriv u θ :=
    continuous_const.mul (hu.continuous_deriv (by simp))
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope u hlt hu.continuous.continuousOn
    fun θ _ => (hu.differentiable (by simp) θ).differentiableWithinAt
  have hξpos : 0 < outward x.up * deriv u ξ := by
    rw [hξd, hlo, hhi]
    have h1 : outward x.up * (level x.up - level (!x.up)) = 1 := by
      cases x.up <;> simp [outward, level]
    rw [← mul_div_assoc, h1]
    exact one_div_pos.2 (sub_pos.2 hlt)
  refine ⟨u, hu, hlo, hhi, fun θ hθ => ⟨(hus θ hθ).1, (hus θ hθ).2, ?_⟩⟩
  by_contra hneg
  have h0 : (0 : ℝ) ∈ uIcc (outward x.up * deriv u θ) (outward x.up * deriv u ξ) :=
    mem_uIcc_of_le (not_lt.1 hneg) hξpos.le
  obtain ⟨ζ, hζ, hζ0⟩ := intermediate_value_uIcc hcont.continuousOn h0
  have hζI : ζ ∈ Icc x.lo x.hi := uIcc_subset_Icc hθ (Ioo_subset_Icc_self hξ) hζ
  rcases mul_eq_zero.1 hζ0 with h1 | h1
  · cases hup : x.up <;> simp [outward, hup] at h1
  · exact hne ζ hζI h1

end Cut

end Diagram

end RibbonGraphB

end
