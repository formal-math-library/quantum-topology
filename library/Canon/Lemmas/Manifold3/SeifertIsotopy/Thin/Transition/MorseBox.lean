/-
A Morse chart around the critical orbit of a band and a periodic bump supported in it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Basic
import Canon.Lemmas.Port.Manifold.MorseLemmaTwo
import Mathlib.Algebra.Order.Round

/-!
# A box around a critical orbit

Around the critical point of a band of heights a chart writes the height as its value plus two
signed squares.  A bump which depends only on the square radius of the chart, repeated along the
strip, pushes the critical value off a level without making any new critical point on it.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsMorseBox`
* `Manifold3.SeifertIsotopy.Thin.boxDisc`: the translates of a disc of the chart.
* `Manifold3.SeifertIsotopy.Thin.boxBump`: the periodic bump.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isMorseBox`
* `Manifold3.SeifertIsotopy.Thin.IsMorseBox.exists_push`
-/

open Set Function Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The square of the Euclidean radius. -/
def sqRadius (q : ℝ × ℝ) : ℝ :=
  q.1 ^ 2 + q.2 ^ 2

/-- The translate along the strip nearest to `z₀`. -/
def nearest (z₀ z : ℝ × ℝ) : ℝ × ℝ :=
  z + (0, -(round (z.2 - z₀.2) : ℝ))

/-- A chart around `z₀`, inside the strip and apart from its translates, which writes the height
as `g z₀` plus two signed squares and holds the disc of radius `2 * d`. -/
structure IsMorseBox (g : ℝ × ℝ → ℝ) (t₀ t₁ : ℝ) (z₀ : ℝ × ℝ)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (σ τ d : ℝ) : Prop where
  pos : 0 < d
  center_mem : z₀ ∈ e.source
  center : e z₀ = 0
  smooth : ContDiffOn ℝ ∞ e e.source
  smooth_symm : ContDiffOn ℝ ∞ e.symm e.target
  sign_fst : σ = 1 ∨ σ = -1
  sign_snd : τ = 1 ∨ τ = -1
  height : ∀ z ∈ e.source, g z = g z₀ + σ * (e z).1 ^ 2 + τ * (e z).2 ^ 2
  inside : ∀ z ∈ e.source, |z.1| < 1
  near : ∀ z ∈ e.source, |z.2 - z₀.2| < 1 / 4
  band : ∀ z ∈ e.source, g z ∈ Ioo t₀ t₁
  disc : ∀ q, sqRadius q ≤ 4 * d ^ 2 → q ∈ e.target

/-- The translates of the closed disc of square radius `R`. -/
def boxDisc (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (R : ℝ) : Set (ℝ × ℝ) :=
  {z | nearest z₀ z ∈ e.source ∧ sqRadius (e (nearest z₀ z)) ≤ R}

/-- The profile, one up to half of `d ^ 2` and zero from `d ^ 2`. -/
def profile (d r : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * r / d ^ 2)

/-- The profile in the chart, repeated along the strip. -/
def boxBump (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ) (z : ℝ × ℝ) : ℝ :=
  e.source.indicator (fun y => profile d (sqRadius (e y))) (nearest z₀ z)

/-- The height pushed by a multiple of the bump, less a level. -/
def boxPush (g : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (d ε v : ℝ) (z : ℝ × ℝ) : ℝ :=
  g z + ε * boxBump z₀ e d z - v

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ p σ τ d : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

/-- The square radius is smooth. -/
theorem contDiff_sqRadius : ContDiff ℝ ∞ sqRadius :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

/-- The profile is smooth. -/
theorem contDiff_profile (d : ℝ) : ContDiff ℝ ∞ (profile d) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

/-- The profile is one up to half of the square. -/
theorem profile_of_le (hd : 0 < d) {r : ℝ} (hr : r ≤ d ^ 2 / 2) : profile d r = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith)

/-- The profile vanishes from the square on. -/
theorem profile_of_ge (hd : 0 < d) {r : ℝ} (hr : d ^ 2 ≤ r) : profile d r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    linarith)

/-- The nearest translate repeats along the strip. -/
theorem nearest_add_int (z₀ z : ℝ × ℝ) (k : ℤ) :
    nearest z₀ (z + (0, (k : ℝ))) = nearest z₀ z := by
  simp only [nearest, Prod.snd_add, show z.2 + (k : ℝ) - z₀.2 = z.2 - z₀.2 + k by ring,
    round_add_intCast, Int.cast_add]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add]
  ring

/-- The bump repeats along the strip. -/
theorem boxBump_add_int (z₀ : ℝ × ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (d : ℝ)
    (z : ℝ × ℝ) (k : ℤ) : boxBump z₀ e d (z + (0, (k : ℝ))) = boxBump z₀ e d z := by
  simp [boxBump, nearest_add_int]

namespace IsMorseBox

variable (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
include hB

/-- A point of the chart is its own nearest translate, also after moving it by an integer. -/
theorem nearest_eq {y : ℝ × ℝ} (hy : y ∈ e.source) (k : ℤ) :
    nearest z₀ (y + (0, (k : ℝ))) = y := by
  rw [nearest_add_int]
  have h := abs_lt.1 (hB.near y hy)
  have hr : round (y.2 - z₀.2) = 0 := by
    rw [round_eq_zero_iff]
    constructor <;> linarith
  simp [nearest, hr, Prod.mk_zero_zero]

/-- Near every point the nearest translate is a translation, or lies out of the chart. -/
theorem eventually_nearest (z : ℝ × ℝ) :
    (∃ k : ℤ, ∀ᶠ y in 𝓝 z, nearest z₀ y = y + (0, (k : ℝ))) ∨
      ∀ᶠ y in 𝓝 z, nearest z₀ y ∉ e.source := by
  set k := round (z.2 - z₀.2)
  rcases (abs_sub_round (z.2 - z₀.2)).lt_or_eq with hlt | heq
  · refine Or.inl ⟨-k, ?_⟩
    have hev : ∀ᶠ y in 𝓝 z, |y.2 - z₀.2 - k| < 1 / 2 :=
      (Continuous.abs ((continuous_snd.sub continuous_const).sub continuous_const)).continuousAt
        |>.eventually (gt_mem_nhds hlt)
    filter_upwards [hev] with y hy
    rw [abs_lt] at hy
    have : round (y.2 - z₀.2) = k := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith
    simp [nearest, this]
  · refine Or.inr ?_
    have hev : ∀ᶠ y in 𝓝 z, |y.2 - z.2| < 1 / 8 :=
      (Continuous.abs (continuous_snd.sub continuous_const)).continuousAt
        |>.eventually (gt_mem_nhds (show |z.2 - z.2| < 1 / 8 by simp))
    filter_upwards [hev] with y hy hmem
    have h := hB.near _ hmem
    simp only [nearest, Prod.snd_add] at h
    set j := round (y.2 - z₀.2)
    have hjk : |((j - k : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt] at h hy ⊢
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 heq with h' | h' <;> constructor <;>
        simp only [k] at * <;> linarith
    have hjk' : j = k := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast hjk))
    rw [hjk', abs_lt] at h
    rw [abs_lt] at hy
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 heq with h' | h' <;>
      simp only [k] at * <;> linarith

/-- The discs are closed. -/
theorem isClosed_boxDisc {R : ℝ} (hR : R ≤ 4 * d ^ 2) : IsClosed (boxDisc z₀ e R) := by
  have hK : IsCompact (e.symm '' {q | sqRadius q ≤ R}) := by
    refine IsCompact.image_of_continuousOn ?_
      (e.continuousOn_symm.mono fun q hq => hB.disc q (hq.trans hR))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) (|R| + 1))
      (isClosed_le contDiff_sqRadius.continuous continuous_const) fun q hq => ?_
    simp only [mem_ofPred_eq, sqRadius] at hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (q.1 - 1), sq_nonneg (q.1 + 1), sq_nonneg (q.2 - 1),
        sq_nonneg (q.2 + 1), le_abs_self R]
  have hmem : ∀ y, nearest z₀ y ∈ e.source ∧ sqRadius (e (nearest z₀ y)) ≤ R ↔
      nearest z₀ y ∈ e.symm '' {q | sqRadius q ≤ R} := fun y => by
    constructor
    · exact fun h => ⟨e (nearest z₀ y), h.2, e.left_inv h.1⟩
    · rintro ⟨q, hq, he⟩
      have ht := hB.disc q (le_trans (show sqRadius q ≤ R from hq) hR)
      rw [← he, e.right_inv ht]
      exact ⟨e.map_target ht, hq⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  rcases hB.eventually_nearest z with ⟨k, hk⟩ | hout
  · have h1 : z + (0, (k : ℝ)) ∉ e.symm '' {q | sqRadius q ≤ R} := by
      rw [← hk.self_of_nhds, ← hmem]
      exact hz
    have hc : Continuous fun y : ℝ × ℝ => y + (0, (k : ℝ)) := continuous_id.add continuous_const
    filter_upwards [hk, hc.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds h1)]
      with y hy hy' hin
    exact hy' (hy ▸ (hmem y).1 hin)
  · filter_upwards [hout] with y hy hin using hy hin.1

/-- The bump vanishes off the disc of square radius `d ^ 2`. -/
theorem boxBump_of_notMem {z : ℝ × ℝ} (hz : z ∉ boxDisc z₀ e (d ^ 2)) :
    boxBump z₀ e d z = 0 := by
  by_cases h : nearest z₀ z ∈ e.source
  · rw [boxBump, indicator_of_mem h]
    exact profile_of_ge hB.pos (not_le.1 fun h' => hz ⟨h, h'⟩).le
  · exact indicator_of_notMem h _

/-- The bump vanishes near each point off its disc. -/
theorem boxBump_eventuallyEq_zero {z : ℝ × ℝ} (hz : z ∉ boxDisc z₀ e (d ^ 2)) :
    boxBump z₀ e d =ᶠ[𝓝 z] 0 := by
  filter_upwards [(hB.isClosed_boxDisc
    (by nlinarith [hB.pos] : d ^ 2 ≤ 4 * d ^ 2)).isOpen_compl.mem_nhds hz]
    with y hy using hB.boxBump_of_notMem hy

/-- Near a translate of a point of the chart the bump is the profile in the chart. -/
theorem boxBump_eventuallyEq {z : ℝ × ℝ} (hz : nearest z₀ z ∈ e.source) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 z, nearest z₀ y = y + (0, (k : ℝ)) ∧ y + (0, (k : ℝ)) ∈ e.source ∧
      boxBump z₀ e d y = profile d (sqRadius (e (y + (0, (k : ℝ))))) := by
  rcases hB.eventually_nearest z with ⟨k, hk⟩ | hout
  · refine ⟨k, ?_⟩
    have hc : Continuous fun y : ℝ × ℝ => y + (0, (k : ℝ)) := continuous_id.add continuous_const
    filter_upwards [hk, hc.continuousAt.eventually
      (e.open_source.mem_nhds (hk.self_of_nhds ▸ hz : z + (0, (k : ℝ)) ∈ e.source))] with y hy hy'
    exact ⟨hy, hy', by rw [boxBump, hy, indicator_of_mem hy']⟩
  · exact absurd hz hout.self_of_nhds

/-- The bump is smooth. -/
theorem contDiff_boxBump : ContDiff ℝ ∞ (boxBump z₀ e d) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ boxDisc z₀ e (d ^ 2)
  · obtain ⟨k, hk⟩ := hB.boxBump_eventuallyEq hz.1
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hk.mono fun y hy => hy.2.2)
    exact (((contDiff_profile d).comp contDiff_sqRadius).contDiffAt.comp z
      (((hB.smooth.contDiffAt (e.open_source.mem_nhds hk.self_of_nhds.2.1))).comp z
        (contDiff_id.add contDiff_const).contDiffAt))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hB.boxBump_eventuallyEq_zero hz)

/-- The discs lie inside the strip. -/
theorem abs_lt_of_mem {R : ℝ} {z : ℝ × ℝ} (hz : z ∈ boxDisc z₀ e R) : |z.1| < 1 := by
  simpa [nearest] using hB.inside _ hz.1

/-- The bump vanishes on the edges. -/
theorem boxBump_edge {z : ℝ × ℝ} (hz : |z.1| = 1) : boxBump z₀ e d z = 0 :=
  hB.boxBump_of_notMem fun h => (hB.abs_lt_of_mem h).ne hz

end IsMorseBox

/-- **A band with a critical point inside has a box around it.** -/
theorem exists_isMorseBox (h : IsSimpleBand g t₀ t₁ p z₀) (hz : |z₀.1| < 1)
    (hgz : g z₀ ∈ Ioo t₀ t₁) (hcrit : fderiv ℝ g z₀ = 0) :
    ∃ e σ τ d, IsMorseBox g t₀ t₁ z₀ e σ τ d ∧ (σ = τ ∨ σ = 1 ∧ τ = -1) := by
  have hg := h.low.smooth
  obtain ⟨ψ, σ, τ, φ, hpψ, -, hψp, hσ, hτ, hs, hs', -, hφ, hψ⟩ :=
    Port.exists_morse_chart_family (P := ℝ) (G := fun u => g u.2) isOpen_univ
      (hg.comp contDiff_snd).contDiffOn (p := (0, z₀)) (mem_univ _) hcrit
      ((injective_iff_map_eq_zero _).2 fun u hu => by
        by_contra hu0
        obtain ⟨v, hv⟩ := h.nondegenerate hz hcrit u hu0
        exact hv (by rw [show fderiv ℝ (fderiv ℝ g) z₀ u = 0 from hu]; rfl))
  -- the slice of the chart
  let e₀ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := fun z => (ψ (0, z)).2
      invFun := fun q => (ψ.symm (0, q)).2
      source := {z | ((0 : ℝ), z) ∈ ψ.source}
      target := {q | ((0 : ℝ), q) ∈ ψ.target}
      map_source' := fun z hz => by
        have h1 := ψ.map_source hz
        rwa [show ψ (0, z) = ((0 : ℝ), (ψ (0, z)).2) from Prod.ext (hψ _ hz).1 rfl] at h1
      map_target' := fun q hq => by
        have h1 := ψ.map_target hq
        have h2 := (hψ _ h1).1
        rw [ψ.right_inv hq] at h2
        rwa [show ψ.symm (0, q) = ((0 : ℝ), (ψ.symm (0, q)).2) from Prod.ext h2.symm rfl] at h1
      left_inv' := fun z hz => by
        show (ψ.symm ((0 : ℝ), (ψ (0, z)).2)).2 = z
        rw [show ((0 : ℝ), (ψ (0, z)).2) = ψ (0, z) from Prod.ext (hψ _ hz).1.symm rfl,
          ψ.left_inv hz]
      right_inv' := fun q hq => by
        have h2 := (hψ _ (ψ.map_target hq)).1
        rw [ψ.right_inv hq] at h2
        show (ψ ((0 : ℝ), (ψ.symm (0, q)).2)).2 = q
        rw [show ((0 : ℝ), (ψ.symm (0, q)).2) = ψ.symm (0, q) from Prod.ext h2 rfl,
          ψ.right_inv hq]
      open_source := ψ.open_source.preimage (Continuous.prodMk_right (0 : ℝ))
      open_target := ψ.open_target.preimage (Continuous.prodMk_right (0 : ℝ))
      continuousOn_toFun := continuous_snd.comp_continuousOn (ψ.continuousOn.comp
        (Continuous.prodMk_right (0 : ℝ)).continuousOn fun z hz => hz)
      continuousOn_invFun := continuous_snd.comp_continuousOn (ψ.continuousOn_symm.comp
        (Continuous.prodMk_right (0 : ℝ)).continuousOn fun q hq => hq) }
  have hse : ContDiffOn ℝ ∞ e₀ e₀.source := contDiff_snd.comp_contDiffOn
    (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz)
  have hse' : ContDiffOn ℝ ∞ e₀.symm e₀.target := contDiff_snd.comp_contDiffOn
    (hs'.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz)
  have he0 : e₀ z₀ = 0 := by
    show (ψ (0, z₀)).2 = 0
    rw [hψp]
  have hheight : ∀ z ∈ e₀.source, g z = g z₀ + σ * (e₀ z).1 ^ 2 + τ * (e₀ z).2 ^ 2 :=
    fun z hz' => by
      obtain ⟨-, h2⟩ := hψ (0, z) hz'
      rw [show φ (0 : ℝ) = g z₀ from hφ] at h2
      exact h2
  set V : Set (ℝ × ℝ) := {z | |z.1| < 1} ∩ {z | |z.2 - z₀.2| < 1 / 4} ∩ g ⁻¹' Ioo t₀ t₁
  have hV : IsOpen V := ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)).inter
      (isOpen_Ioo.preimage hg.continuous)
  have hzV : z₀ ∈ V := ⟨⟨hz, by simp⟩, hgz⟩
  set e₁ := e₀.restrOpen V hV
  have h01 : z₀ ∈ e₁.source := ⟨hpψ, hzV⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e₁.open_target _ (e₁.map_source h01)
  rw [show e₁ z₀ = 0 from he0] at hball
  have hdisc : ∀ q, sqRadius q ≤ 4 * (δ / 4) ^ 2 → q ∈ e₁.target := fun q hq => hball (by
    simp only [sqRadius] at hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2])
  have hbox : IsMorseBox g t₀ t₁ z₀ e₁ σ τ (δ / 4) :=
    ⟨by positivity, h01, he0, hse.mono fun z hz => hz.1, hse'.mono fun q hq => hq.1, hσ, hτ,
      fun z hz => hheight z hz.1, fun z hz => hz.2.1.1, fun z hz => hz.2.1.2,
      fun z hz => hz.2.2, hdisc⟩
  rcases eq_or_ne σ τ with heq | hne
  · exact ⟨e₁, σ, τ, _, hbox, Or.inl heq⟩
  by_cases hσ1 : σ = 1
  · exact ⟨e₁, σ, τ, _, hbox, Or.inr ⟨hσ1, hτ.resolve_left fun h' => hne (hσ1.trans h'.symm)⟩⟩
  -- otherwise the coordinates change places
  have hσ' : σ = -1 := hσ.resolve_left hσ1
  have hτ' : τ = 1 := hτ.resolve_right fun h' => hne (hσ'.trans h'.symm)
  refine ⟨e₁.transHomeomorph (Homeomorph.prodComm ℝ ℝ), τ, σ, δ / 4,
    ⟨by positivity, h01, by simp [show e₁ z₀ = 0 from he0], ?_, ?_, hτ, hσ, fun z hz => ?_,
      fun z hz => hz.2.1.1, fun z hz => hz.2.1.2, fun z hz => hz.2.2, fun q hq => ?_⟩,
    Or.inr ⟨hτ', hσ'⟩⟩
  · exact (contDiff_snd.prodMk contDiff_fst).comp_contDiffOn hbox.smooth
  · exact hbox.smooth_symm.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq => hq
  · have := hbox.height z hz
    show g z = g z₀ + τ * (e₁ z).2 ^ 2 + σ * (e₁ z).1 ^ 2
    linarith
  · refine hdisc (q.2, q.1) ?_
    simp only [sqRadius] at hq ⊢
    linarith

/-- The parameters of a push from a level up to a higher value meet the conditions for
regularity. -/
theorem push_segment_mem {t v ε ε₀ s : ℝ} (htv : t < v) (hε : ε ∈ Ioc 0 ε₀)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    s * ε ∈ Icc 0 ε₀ ∧ t + s * (v - t) ∈ Icc t v ∧ (0 < s * ε ∨ t + s * (v - t) < v) := by
  refine ⟨⟨mul_nonneg hs.1 hε.1.le, (mul_le_of_le_one_left hε.1.le hs.2).trans hε.2⟩,
    ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 htv.le)),
      by nlinarith [mul_le_of_le_one_left (sub_nonneg.2 htv.le) hs.2]⟩, ?_⟩
  rcases hs.1.eq_or_lt with h | h
  · exact Or.inr (by rw [← h]; simpa using htv)
  · exact Or.inl (mul_pos h hε.1)

/-- **The push makes the levels up to the critical value regular.** -/
theorem IsMorseBox.exists_push (hB : IsMorseBox g t₀ t₁ z₀ e σ τ d)
    (h : IsSimpleBand g t₀ t₁ p z₀) :
    ∃ ε₀ > 0, ε₀ ≤ d ^ 2 / 2 ∧ (∀ r ∈ Icc (0 : ℝ) (2 * d ^ 2), ε₀ * |deriv (profile d) r| < 1) ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ T ∈ Icc t₀ (g z₀), 0 < ε ∨ T < g z₀ →
        IsRegularLevel (boxPush g z₀ e d ε T) 0 := by
  have hd := hB.pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * d ^ 2)).bddAbove_image
    ((contDiff_profile d).continuous_deriv (by simp)).abs.continuousOn
  set ε₀ := min (d ^ 2 / 2) (1 / (|M| + 1))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hsmall : ∀ r ∈ Icc (0 : ℝ) (2 * d ^ 2), ε₀ * |deriv (profile d) r| < 1 := fun r hr => by
    have h1 : |deriv (profile d) r| ≤ |M| := (hM ⟨r, hr, rfl⟩).trans (le_abs_self M)
    calc ε₀ * |deriv (profile d) r| ≤ 1 / (|M| + 1) * |M| :=
          mul_le_mul (min_le_right _ _) h1 (abs_nonneg _) (by positivity)
      _ < 1 := by rw [one_div, inv_mul_lt_one₀ (by positivity)]; linarith
  refine ⟨ε₀, hε₀, min_le_left _ _, hsmall, fun ε hε T hT hor => ?_⟩
  have hg := h.low.smooth
  have hvb := hB.band z₀ hB.center_mem
  set G := boxPush g z₀ e d (ε) T
  have hG : ContDiff ℝ ∞ G :=
    (hg.add (contDiff_const.mul hB.contDiff_boxBump)).sub contDiff_const
  have hout : ∀ z, z ∉ boxDisc z₀ e (d ^ 2) → G z = 0 →
      g z ∈ Icc t₀ t₁ ∧ fderiv ℝ G z = fderiv ℝ g z := by
    intro z hz h0
    refine ⟨?_, ?_⟩
    · simp only [G, boxPush, hB.boxBump_of_notMem hz, mul_zero, add_zero, sub_eq_zero] at h0
      rw [h0]
      exact ⟨hT.1, hT.2.trans hvb.2.le⟩
    · rw [show fderiv ℝ g z = fderiv ℝ (fun y => g y - T) z from (fderiv_sub_const _).symm]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hB.boxBump_eventuallyEq_zero hz] with y hy
      simp [G, boxPush, show boxBump z₀ e d y = 0 from hy]
  refine ⟨hG, fun z => ?_, fun z hz h0 hd0 => ?_, fun z hz h0 => ?_⟩
  · have h1 := boxBump_add_int z₀ e d z 1
    simp only [Int.cast_one] at h1
    simp only [G, boxPush, h1, h.low.period]
  · by_cases hmem : z ∈ boxDisc z₀ e (d ^ 2)
    · obtain ⟨k, hk⟩ := hB.boxBump_eventuallyEq hmem.1
      obtain ⟨hnk, hys, -⟩ := hk.self_of_nhds
      set q := e (z + (0, (k : ℝ)))
      set H : ℝ × ℝ → ℝ := fun q =>
        g z₀ + σ * q.1 ^ 2 + τ * q.2 ^ 2 + ε * profile d (sqRadius q) - T
      have hper : Periodic g ((0, 1) : ℝ × ℝ) := h.low.period
      have hkey : ∀ᶠ y in 𝓝 z, G y = H (e (y + (0, (k : ℝ)))) := by
        filter_upwards [hk] with y hy
        have h1 : g y = g z₀ + σ * (e (y + (0, (k : ℝ)))).1 ^ 2 +
            τ * (e (y + (0, (k : ℝ)))).2 ^ 2 := by
          rw [← hB.height _ hy.2.1]
          simpa using (hper.zsmul k y).symm
        simp only [G, boxPush, H, hy.2.2, h1]
      -- moved into the chart, the push is `H`
      have hqt : q ∈ e.target := e.map_source hys
      set Y : ℝ × ℝ → ℝ × ℝ := fun x => e.symm x + (0, -(k : ℝ))
      have hYq : Y q = z := by
        simp only [Y, q, e.left_inv hys]
        exact Prod.ext (by simp) (by simp)
      have hYd : DifferentiableAt ℝ Y q :=
        ((hB.smooth_symm.differentiableOn (by simp)).differentiableAt
          (e.open_target.mem_nhds hqt)).add_const _
      have hHG : (fun x => G (Y x)) =ᶠ[𝓝 q] H := by
        filter_upwards [hYd.continuousAt.eventually (hYq.symm ▸ hkey :
          ∀ᶠ y in 𝓝 (Y q), G y = H (e (y + (0, (k : ℝ))))), e.open_target.mem_nhds hqt]
          with x hx hxt
        rw [hx, show Y x + (0, (k : ℝ)) = e.symm x from Prod.ext (by simp [Y]) (by simp [Y]),
          e.right_inv hxt]
      have hzero : HasFDerivAt H (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
        have h1 : HasFDerivAt G (0 : ℝ × ℝ →L[ℝ] ℝ) (Y q) := by
          rw [hYq, ← hd0]
          exact (hG.differentiable (by simp) z).hasFDerivAt
        simpa using (h1.comp q hYd.hasFDerivAt).congr_of_eventuallyEq hHG.symm
      have hrq : sqRadius q ≤ d ^ 2 := by
        have := hmem.2
        rwa [hnk] at this
      have hcoef : ∀ c : ℝ, (c = 1 ∨ c = -1) →
          c + ε * deriv (profile d) (sqRadius q) ≠ 0 := by
        intro c hc h0'
        have h1 := hsmall (sqRadius q) ⟨by simp only [sqRadius]; positivity, by nlinarith⟩
        have h2 : |ε * deriv (profile d) (sqRadius q)| = 1 := by
          rw [show ε * deriv (profile d) (sqRadius q) = -c by linarith]
          rcases hc with rfl | rfl <;> simp
        rw [abs_mul, abs_of_nonneg hε.1] at h2
        have h3 : ε ≤ ε₀ := hε.2
        have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (deriv (profile d) (sqRadius q)))
        linarith
      have hPd : ∀ r, HasDerivAt (profile d) (deriv (profile d) r) r := fun r =>
        ((contDiff_profile d).differentiable (by simp) r).hasDerivAt
      have hu : q.1 = 0 := by
        have h1 := hzero.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
        have h2 : HasDerivAt (fun u => H (u, q.2))
            (2 * q.1 * (σ + ε * deriv (profile d) (sqRadius q))) q.1 := by
          have hsq := (hasDerivAt_id q.1).pow 2
          have hr := ((hsq.add_const (q.2 ^ 2)))
          refine ((((hsq.const_mul σ).const_add (g z₀)).add_const (τ * q.2 ^ 2)).add
            (((hPd (sqRadius q)).comp q.1 hr).const_mul (ε)) |>.sub_const T).congr_deriv ?_
          simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
          ring
        have h3 := h2.unique h1
        simp only [zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h3
        exact h3.resolve_right (hcoef σ hB.sign_fst)
      have hw : q.2 = 0 := by
        have h1 := hzero.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        have h2 : HasDerivAt (fun w => H (q.1, w))
            (2 * q.2 * (τ + ε * deriv (profile d) (sqRadius q))) q.2 := by
          have hsq := (hasDerivAt_id q.2).pow 2
          have hr := hsq.const_add (q.1 ^ 2)
          refine (((hsq.const_mul τ).const_add (g z₀ + σ * q.1 ^ 2)).add
            (((hPd (sqRadius q)).comp q.2 hr).const_mul (ε)) |>.sub_const T).congr_deriv ?_
          simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
          ring
        have h3 := h2.unique h1
        simp only [zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h3
        exact h3.resolve_right (hcoef τ hB.sign_snd)
      have hq0 : H q = 0 := (hkey.self_of_nhds).symm.trans h0
      simp only [H, hu, hw, sqRadius, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, profile_of_le hd (show (0 : ℝ) ≤ d ^ 2 / 2 by positivity), mul_one] at hq0
      rcases hor with hpos | hlt
      · linarith [hT.2]
      · linarith [hε.1]
    · obtain ⟨h1, h2⟩ := hout z hmem h0
      rw [h2] at hd0
      rcases hz.eq_or_lt with he | he
      · exact h.edge z he h1 (by simp [hd0])
      obtain ⟨k, rfl⟩ := h.critical z he h1 hd0
      exact hmem ⟨(hB.nearest_eq hB.center_mem k).symm ▸ hB.center_mem, by
        rw [hB.nearest_eq hB.center_mem k, hB.center]
        simp [sqRadius, sq_nonneg]⟩
  · have hmem : z ∉ boxDisc z₀ e (d ^ 2) := fun hm => (hB.abs_lt_of_mem hm).ne hz
    obtain ⟨h1, h2⟩ := hout z hmem h0
    rw [h2]
    exact h.edge z hz h1

end Manifold3.SeifertIsotopy.Thin
