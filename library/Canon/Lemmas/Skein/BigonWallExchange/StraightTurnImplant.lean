/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.LevelCut
import Canon.Lemmas.Skein.BigonWallExchange.FixedLevelImplant
import Canon.Lemmas.Skein.BigonWallExchange.StraightenPlan
import Canon.Lemmas.Skein.CapCoordDeriv
import Canon.Lemmas.Skein.BandWiden

/-!
# The turn of an exchange of the strip is straightened near the wall of its chart

After the cap of an exchange of states has been moved to the wall of its chart
(`Skein.Bigon.exists_isImplantWindow_chartTurn`), the band of the germ is, on an implant window,
the squeeze of the turn `Skein.KRel.chartTurn ξ μ 1` of the chart `(ψ, f)` of the picture.  This
file straightens it near the wall (`Skein.Bigon.straightTurn`): at a rate `θ` which is a
function of the level, the second coordinate of every point of the band is moved, at fixed
level, towards the segment between the second coordinates of the two points `(0, -1)`, `(0, 1)`
of the wall at which the two strands of the picture end, ruled by the coordinate `x₁` of the
chart, and the transversals are moved towards the transversals ruled in the same way between
those of the two straight strands.  On the two lines `x₁ = -1`, `x₁ = 1` of the strands this is the straightening of a
strand at fixed level; where the rate is `1` the band is ruled between two straight bands.

The bands of the family stay embedded because the plan view of the straightening is injective
and immersed near the wall (`Skein.Bigon.injOn_straighten`,
`Skein.Bigon.straighten_deriv_ne_zero`), on the part `0 < x₀ ≤ ρ₀`, `|x₁| ≤ 1` of the chart on
which the mixed Jacobians of the level and of the second coordinate of the chart are positive;
the rate vanishes on the levels of the rest of the turn.

## Main definitions

* `Skein.KRel.turnPlan ξ μ p`: the point of the chart under the point of parameter `p` of the
  turn.

## Main statements

* `Skein.Bigon.fderiv_chartLevel_chartSecond_ne_zero`: a chart of the strip at a wall is an
  immersion off the wall, in coordinates.
* `Skein.Bigon.exists_isImplantWindow_straightTurn`: the turn is straightened by a family of
  germs; the window and its free region are kept.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The model of an implant window may be replaced by a smooth map which coincides with it on
the window. -/
theorem IsImplantWindow.congr_model {s₀ ℓ x₁ x₂ τ : ℝ} {M M' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {P : Set (S × ℝ)} (hw : IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ M P) (hM' : ContDiff ℝ ∞ M')
    (h : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ → M' (x, t) = M (x, t)) :
    IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ M' P :=
  { pos := hw.pos
    lt := hw.lt
    tau_pos := hw.tau_pos
    lt_x := hw.lt_x
    mem := hw.mem
    smooth := hM'
    std := fun x hx t ht => by rw [h x hx t ht]; exact hw.std x hx t ht
    free := hw.free }

/-- The point of the chart under the point of parameter `p` of the turn `chartTurn ξ μ 1`. -/
def turnPlan (ξ μ p : ℝ) : ℝ × ℝ :=
  (turnDepth ξ μ 1 p, capCoord p)

variable {ξ μ : ℝ}

theorem contDiff_turnPlan (ξ μ : ℝ) : ContDiff ℝ ∞ (turnPlan ξ μ) :=
  ((contDiff_turnDepth ξ μ).comp (contDiff_const.prodMk contDiff_id)).prodMk contDiff_capCoord

theorem turnPlan_fst_pos (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) (p : ℝ) :
    0 < (turnPlan ξ μ p).1 :=
  turnDepth_pos ⟨zero_le_one, le_rfl⟩ hξ hξ' hμ hμ' p

theorem turnPlan_fst_le (hξ' : ξ ≤ 3 / 2) (hμ' : μ ≤ 1) (p : ℝ) :
    (turnPlan ξ μ p).1 ≤ 3 / 2 + p ^ 2 :=
  turnDepth_le zero_le_one hξ' hμ' p

theorem abs_turnPlan_snd_le (ξ μ p : ℝ) : |(turnPlan ξ μ p).2| ≤ 1 := by
  change |capCoord p| ≤ 1
  rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
  exact capProfile_le_one _

theorem injective_turnPlan (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    Injective (turnPlan ξ μ) := by
  intro p p' h
  refine injective_chartTurn_core (u := 1) ⟨zero_le_one, le_rfl⟩ hξ' hμ hμ' ?_
  have h1 : turnDepth ξ μ 1 p = turnDepth ξ μ 1 p' := congrArg Prod.fst h
  have h2 : capCoord p = capCoord p' := congrArg Prod.snd h
  simp only [chartTurn, turnHeight, h1, h2]

/-- The velocity of the plan view of the turn. -/
theorem hasDerivAt_turnPlan (ξ μ p : ℝ) :
    HasDerivAt (turnPlan ξ μ) (p * turnSlope ξ μ 1 p, deriv capCoord p) p :=
  (hasDerivAt_turnDepth ξ μ 1 p).prodMk
    (contDiff_capCoord.differentiable (by simp)).differentiableAt.hasDerivAt

/-- The velocity of the plan view of the turn does not vanish. -/
theorem turnPlan_deriv_ne_zero (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) (p : ℝ) :
    ((p * turnSlope ξ μ 1 p, deriv capCoord p) : ℝ × ℝ) ≠ 0 := by
  intro h
  have h1 : p * turnSlope ξ μ 1 p = 0 := congrArg Prod.fst h
  have h2 : deriv capCoord p = 0 := congrArg Prod.snd h
  have hp : p = 0 := (mul_eq_zero.1 h1).resolve_right
    (turnSlope_pos ⟨zero_le_one, le_rfl⟩ hξ' hμ hμ' p).ne'
  rw [hp, deriv_capCoord_zero] at h2
  norm_num at h2

end Skein.KRel

namespace Skein.Bigon


variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- A chart of the strip at a wall is an immersion off the wall, in coordinates: the derivatives
of its level and of its second coordinate in a direction `v ≠ 0` do not both vanish. -/
theorem fderiv_chartLevel_chartSecond_ne_zero (hψ : IsOrientedHalfDisc orientation ψ)
    {q : ℝ × ℝ} (hq : 0 < q.1) {v : ℝ × ℝ} (hv : v ≠ 0) :
    ¬(fderiv ℝ (chartLevel ψ) q v = 0 ∧ fderiv ℝ (chartSecond ψ) q v = 0) := by
  rintro ⟨h1, h2⟩
  have hU : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hLd : DifferentiableAt ℝ (chartLevel ψ) q :=
    ((contDiffOn_chartLevel hψ).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hSd : DifferentiableAt ℝ (chartSecond ψ) q :=
    ((contDiffOn_chartSecond hψ).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  obtain ⟨hψs, hψo, -, -⟩ := hψ
  have hinj := injective_fderiv_collarChart (f := id) (z := (q, 0)) hψs
    (injective_mfderiv_of_preserves hψo) contDiff_id (fun h => by simp) hq
  have hV : IsOpen {z : (ℝ × ℝ) × ℝ | 0 < z.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  have hΦd : DifferentiableAt ℝ (collarChart ψ id) (q, 0) :=
    ((contDiffOn_collarChart hψs contDiff_id).contDiffAt
      (mem_nhds_iff.2 ⟨{z | 0 < z.1.1}, fun z (hz : 0 < z.1.1) => (le_of_lt hz : (0 : ℝ) ≤ z.1.1),
        hV, hq⟩)).differentiableAt (by simp)
  have hG : HasFDerivAt (fun x : ℝ × ℝ => collarChart ψ id (x, 0))
      ((fderiv ℝ (collarChart ψ id) (q, 0)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) q :=
    HasFDerivAt.comp q (f := fun x : ℝ × ℝ => ((x, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) hΦd.hasFDerivAt
      (hasFDerivAt_prodMk_left q (0 : ℝ))
  have key : fderiv ℝ (collarChart ψ id) (q, 0) (v, 0) = 0 := by
    ext i
    have hi := ((hasFDerivWithinAt_euclidean.1 hG.hasFDerivWithinAt) i).hasFDerivAt (s := univ)
      Filter.univ_mem
    fin_cases i
    · have h0 : HasFDerivAt (fun x : ℝ × ℝ => collarChart ψ id (x, 0) 0)
          ((1 / 3 : ℝ) • fderiv ℝ (chartLevel ψ) q) q := by
        have := (hLd.hasFDerivAt.add_const 1).const_mul (1 / 3 : ℝ)
        refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        simp only [collarChart_apply_zero]
        ring
      have := DFunLike.congr_fun (hi.unique h0) v
      simpa [h1] using this
    · have h0 : HasFDerivAt (fun x : ℝ × ℝ => collarChart ψ id (x, 0) 1)
          (fderiv ℝ (chartSecond ψ) q) q := hSd.hasFDerivAt
      have := DFunLike.congr_fun (hi.unique h0) v
      simpa [h2] using this
    · have h0 : HasFDerivAt (fun x : ℝ × ℝ => collarChart ψ id (x, 0) 2)
          (0 : ℝ × ℝ →L[ℝ] ℝ) q := hasFDerivAt_const _ _
      have := DFunLike.congr_fun (hi.unique h0) v
      simpa using this
  have h0 : ((v, (0 : ℝ)) : (ℝ × ℝ) × ℝ) = 0 := hinj (by rw [key, map_zero])
  exact hv (congrArg Prod.fst h0)

/-- The inner window of a window of the cap run through from `-9/10` to `9/10` or back: the
parameters between `-7/8` and `7/8`. -/
theorem exists_turn_window {ρ : ℝ → ℝ} (hρ : Continuous ρ) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (hends : (Monotone ρ ∧ ρ x₁ = -(9 / 10) ∧ ρ x₂ = 9 / 10) ∨
      (Antitone ρ ∧ ρ x₁ = 9 / 10 ∧ ρ x₂ = -(9 / 10))) :
    ∃ z₁ z₂ : ℝ, x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ (∀ x, x ∉ Ioo z₁ z₂ → 49 / 64 ≤ ρ x ^ 2) ∧
      ∀ x ∈ Icc x₁ x₂, ρ x ^ 2 ≤ 81 / 100 := by
  -- the monotone case
  have key : ∀ r : ℝ → ℝ, Continuous r → Monotone r → r x₁ = -(9 / 10) → r x₂ = 9 / 10 →
      ∃ z₁ z₂ : ℝ, x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ (∀ x, x ∉ Ioo z₁ z₂ → 49 / 64 ≤ r x ^ 2) ∧
        ∀ x ∈ Icc x₁ x₂, r x ^ 2 ≤ 81 / 100 := by
    intro r hr hmono h₁ h₂
    obtain ⟨z₁, hz₁, hrz₁⟩ : (-(7 / 8) : ℝ) ∈ r '' Ioo x₁ x₂ :=
      intermediate_value_Ioo hx.le hr.continuousOn ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num⟩
    obtain ⟨z₂, hz₂, hrz₂⟩ : (7 / 8 : ℝ) ∈ r '' Ioo x₁ x₂ :=
      intermediate_value_Ioo hx.le hr.continuousOn ⟨by rw [h₁]; norm_num, by rw [h₂]; norm_num⟩
    have h12 : z₁ < z₂ := by
      by_contra hle
      have := hmono (not_lt.1 hle)
      rw [hrz₁, hrz₂] at this
      norm_num at this
    refine ⟨z₁, z₂, hz₁.1, h12, hz₂.2, fun x hx => ?_, fun x hx => ?_⟩
    · rcases le_or_gt x z₁ with h | h
      · have := hmono h
        rw [hrz₁] at this
        nlinarith
      · have hx2 : z₂ ≤ x := not_lt.1 fun h' => hx ⟨h, h'⟩
        have := hmono hx2
        rw [hrz₂] at this
        nlinarith
    · have ha := hmono hx.1
      have hb := hmono hx.2
      rw [h₁] at ha
      rw [h₂] at hb
      nlinarith
  rcases hends with ⟨hmono, h₁, h₂⟩ | ⟨hanti, h₁, h₂⟩
  · exact key ρ hρ hmono h₁ h₂
  · obtain ⟨z₁, z₂, h1, h2, h3, h4, h5⟩ := key (fun x => -ρ x) hρ.neg hanti.neg
      (by simp only [h₁]) (by simp only [h₂, neg_neg])
    exact ⟨z₁, z₂, h1, h2, h3, fun x hx => by simpa using h4 x hx,
      fun x hx => by simpa using h5 x hx⟩


variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **The turn of an exchange of the strip is straightened near the wall of its chart.**  Let
`(ψ, f)` be the chart of a picture at a wall of the thickened strip, and let the germ `(c, a)`
have, in the wall chart of the strip which is the identity over the middle levels, an implant
window whose model is the squeeze of the turn `chartTurn ξ μ 1` of the picture, run through by a
monotone or antitone parameter `ρ`, with nonvanishing derivative on the window, from `-9/10` to
`9/10` or back, and whose free region contains the squeeze of the part `x₀ ≤ 231/100` of the
half-ball of the picture.  Let `ρ₀ ≤ 3/2` be a depth such that, on the part `0 < x₀ ≤ ρ₀`,
`|x₁| ≤ 1` of the chart: the mixed Jacobians of the level and of the second coordinate of `ψ`
are positive; the level varies with `x₀` in the direction given by the order of the second
coordinates of the two points `(0, 1)`, `(0, -1)` of the wall; and the points of the thickened
strip at the level of a point `q` of this part, whose second coordinate lies between that of
`ψ q` and those of the two points of the wall, and whose height lies in `[f 0, f 1]`, are
points of the part `x₀ ≤ 231/100` of the half-ball.  Let the rate `θ`, smooth with values in
`[0, 1]`, vanish on the levels of the part `ρ₀ ≤ x₀ ≤ 231/100`, `|x₁| ≤ 1` of the chart.  Then
there is a family of germs from `(c, a)` to a germ which coincides with `(c, a)` off an inner
window and has the implant window with the same parameters, a third of the width, the same
free region, and the turn straightened at the rate `θ` as its model; the core of this model
lies in the free region. -/
theorem exists_isImplantWindow_straightTurn {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    {W X : Set (Icc (0 : ℝ) 1 × ℝ)}
    {e : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × ℝ) (EuclideanSpace ℝ (Fin 2))}
    (hW : IsWallChart orientation W e (stripChart (stripMid ε)))
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X c a) (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {s₀ ℓ x₁ x₂ τ : ℝ}
    (hρ' : ∀ x ∈ Icc x₁ x₂, deriv ρ x ≠ 0)
    (hends : (Monotone ρ ∧ ρ x₁ = -(9 / 10) ∧ ρ x₂ = 9 / 10) ∨
      (Antitone ρ ∧ ρ x₁ = 9 / 10 ∧ ρ x₂ = -(9 / 10)))
    {P : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} {ξ μ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ)
    (hμ' : μ ≤ 1)
    (hw : IsImplantWindow (stripChart (stripMid ε)) c a k₀ s₀ ℓ x₁ x₂ τ
      (fun p => collarChart ψ f (chartTurn ξ μ 1 (ρ p.1, p.2))) P)
    (hP : collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) ⊆ P)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ≤ 3 / 2)
    (hJ : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ η ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) * fderiv ℝ (chartSecond ψ) η (0, 1) -
        fderiv ℝ (chartLevel ψ) ζ (0, 1) * fderiv ℝ (chartSecond ψ) η (1, 0))
    (hD : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < fderiv ℝ (chartLevel ψ) ζ (1, 0) * (chartSecond ψ (0, 1) - chartSecond ψ (0, -1)))
    (hB : ∀ q ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1, ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      (p.1.1 : ℝ) = chartLevel ψ q →
      min (chartSecond ψ q) (min (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) ≤ p.1.2 →
      p.1.2 ≤ max (chartSecond ψ q) (max (chartSecond ψ (0, 1)) (chartSecond ψ (0, -1))) →
      p.2 ∈ Icc (f 0) (f 1) →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ01 : ∀ v, θ v ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ q ∈ Icc ρ₀ (231 / 100) ×ˢ Icc (-1 : ℝ) 1, θ ((chartLevel ψ q + 1) / 3) = 0) :
    ∃ (y₁ y₂ : ℝ) (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂ ∧ IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) X C A ∧
      C 0 = c ∧ A 0 = a ∧ EqOffArc (C 1) c (A 1) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      IsImplantWindow (stripChart (stripMid ε)) (C 1) (A 1) k₀ s₀ ℓ x₁ x₂ (τ / 3)
        (fun p => straightTurn θ ψ f ξ μ (ρ p.1, p.2)) P ∧
      ∀ x ∈ Icc x₁ x₂, stripChart (stripMid ε) (straightTurn θ ψ f ξ μ (ρ x, 0)) ∈ P := by
  have hψ0 := hψ
  obtain ⟨hψs, hψo, hψinj, -⟩ := hψ
  have hUopen : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hLevd : ∀ q : ℝ × ℝ, 0 < q.1 → DifferentiableAt ℝ (chartLevel ψ) q := fun q hq =>
    ((contDiffOn_chartLevel hψ0).contDiffAt (hUopen.mem_nhds hq)).differentiableAt (by simp)
  have hSecd : ∀ q : ℝ × ℝ, 0 < q.1 → DifferentiableAt ℝ (chartSecond ψ) q := fun q hq =>
    ((contDiffOn_chartSecond hψ0).contDiffAt (hUopen.mem_nhds hq)).differentiableAt (by simp)
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  -- the two points of the wall
  set y₀ : ℝ := chartSecond ψ (0, 1) with hy₀
  set y₁ : ℝ := chartSecond ψ (0, -1) with hy₁
  -- the plan view of the turn
  set Q : ℝ → ℝ × ℝ := fun x => turnPlan ξ μ (ρ x) with hQ
  have hQsm : ContDiff ℝ ∞ Q := (contDiff_turnPlan ξ μ).comp hρ
  have hQpos : ∀ x, 0 < (Q x).1 := fun x => turnPlan_fst_pos hξ hξ' hμ hμ' (ρ x)
  have hQle : ∀ x, (Q x).1 ≤ 3 / 2 + ρ x ^ 2 := fun x => turnPlan_fst_le hξ' hμ' (ρ x)
  have hQabs : ∀ x, (Q x).2 ∈ Icc (-1 : ℝ) 1 := fun x =>
    abs_le.1 (abs_turnPlan_snd_le ξ μ (ρ x))
  -- the window
  obtain ⟨z₁, z₂, hz₁, hz₁₂, hz₂, hout, hin⟩ := exists_turn_window hρ.continuous hw.lt_x hends
  have hρinj : InjOn ρ (Icc x₁ x₂) := by
    have hlt : ∀ x ∈ Icc x₁ x₂, ∀ y ∈ Icc x₁ x₂, x < y → ρ x ≠ ρ y := by
      intro x hx y hy hxy hEq
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hxy hρ.continuous.continuousOn hEq
      exact hρ' z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz0
    intro x hx y hy hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt x hx y hy h hEq
    · exact hlt y hy x hx h hEq.symm
  obtain ⟨χ, hχsm, hχ0, hχ1, hχin, hχout⟩ :=
    exists_contDiff_plateau_Ioo (a := (x₁ + z₁) / 2) (a' := z₁) (b' := z₂) (b := (z₂ + x₂) / 2)
      (by linarith) (by linarith)
  -- the coordinates of the band
  set L : ℝ → ℝ := fun x => (chartLevel ψ (Q x) + 1) / 3 with hL
  set Y₀ : ℝ → ℝ := fun x => chartSecond ψ (Q x) with hY₀
  set Y₁ : ℝ → ℝ := fun x => (1 - capCoord (ρ x)) / 2 * y₁ + (1 + capCoord (ρ x)) / 2 * y₀
    with hY₁
  set H₀ : ℝ × ℝ → ℝ := fun p => f (turnHeight ξ μ 1 (ρ p.1) + p.2 / 4) with hH₀
  set H₁ : ℝ × ℝ → ℝ := fun p =>
    (1 - capCoord (ρ p.1)) / 2 * f (1 + p.2 / 4) + (1 + capCoord (ρ p.1)) / 2 * f (p.2 / 4)
    with hH₁
  set β : ℝ → ℝ := fun x => θ (L x) * χ x with hβ
  have hLsm : ContDiff ℝ ∞ L :=
    (((contDiffOn_chartLevel hψ0).comp_contDiff hQsm hQpos).add contDiff_const).div_const 3
  have hY₀sm : ContDiff ℝ ∞ Y₀ := (contDiffOn_chartSecond hψ0).comp_contDiff hQsm hQpos
  have hcap : ContDiff ℝ ∞ fun x => capCoord (ρ x) := contDiff_capCoord.comp hρ
  have hY₁sm : ContDiff ℝ ∞ Y₁ :=
    (((contDiff_const.sub hcap).div_const 2).mul contDiff_const).add
      (((contDiff_const.add hcap).div_const 2).mul contDiff_const)
  have hH₀sm : ContDiff ℝ ∞ H₀ := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => chartTurn ξ μ 1 (ρ p.1, p.2) :=
      (contDiff_chartTurn ξ μ).comp
        (contDiff_const.prodMk ((hρ.comp contDiff_fst).prodMk contDiff_snd))
    exact hf.1.comp (contDiff_snd.comp h1)
  have hH₁sm : ContDiff ℝ ∞ H₁ := by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => capCoord (ρ p.1) := hcap.comp contDiff_fst
    have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 / 4 := contDiff_snd.div_const 4
    exact (((contDiff_const.sub hc).div_const 2).mul (hf.1.comp (contDiff_const.add ht))).add
      (((contDiff_const.add hc).div_const 2).mul (hf.1.comp ht))
  have hβsm : ContDiff ℝ ∞ β := (hθ.comp hLsm).mul hχsm
  have hΦP : stripChart (stripMid ε) '' (collarChart ψ f '' turnZone (231 / 100)) ⊆ P :=
    (image_collarChart_turnZone_subset hε hε3 ψ f (by norm_num)).trans hP
  have hzone : ∀ x ∈ Icc x₁ x₂, chartTurn ξ μ 1 (ρ x, 0) ∈ turnZone (231 / 100) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := chartTurn_core_mem (u := 1) ⟨zero_le_one, le_rfl⟩ hξ hξ' hμ hμ' (ρ x)
    exact ⟨h1, by linarith [hin x hx], h3, h4⟩
  -- where the rate does not vanish the turn is in the region of the estimates
  have hF1 : ∀ x ∈ Icc x₁ x₂, θ (L x) ≠ 0 →
      Q x ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1 ∧ x ∈ Ioo z₁ z₂ := by
    intro x hx hne
    have hd : (Q x).1 ≤ 231 / 100 := by linarith [hQle x, hin x hx]
    have hlt : (Q x).1 < ρ₀ := by
      by_contra hge
      exact hne (hθ0 (Q x) ⟨⟨not_lt.1 hge, hd⟩, hQabs x⟩)
    refine ⟨⟨⟨hQpos x, hlt.le⟩, hQabs x⟩, ?_⟩
    by_contra hxz
    have h49 := hout x hxz
    have h3 : (Q x).1 = 3 / 2 + ρ x ^ 2 := turnDepth_of_ge ξ μ 1 h49
    nlinarith [sq_nonneg (ρ x)]
  have hβwin : ∀ x ∈ Icc x₁ x₂, β x = θ (L x) := by
    intro x hx
    by_cases h0 : θ (L x) = 0
    · simp only [hβ, h0, zero_mul]
    · simp only [hβ, hχin x ⟨(hF1 x hx h0).2.1.le, (hF1 x hx h0).2.2.le⟩, mul_one]
  -- the velocity of the plan view
  set V : ℝ → ℝ × ℝ := fun x =>
    deriv ρ x • ((ρ x * turnSlope ξ μ 1 (ρ x), deriv capCoord (ρ x)) : ℝ × ℝ) with hV
  have hρd : ∀ x, HasDerivAt ρ (deriv ρ x) x := fun x =>
    (hρ.differentiable (by simp) x).hasDerivAt
  have hQd : ∀ x, HasDerivAt Q (V x) x := fun x =>
    (hasDerivAt_turnPlan ξ μ (ρ x)).scomp x (hρd x)
  have hVne : ∀ x ∈ Icc x₁ x₂, V x ≠ 0 := fun x hx =>
    smul_ne_zero (hρ' x hx) (turnPlan_deriv_ne_zero hξ' hμ hμ' (ρ x))
  have hLd : ∀ x, HasDerivAt L (fderiv ℝ (chartLevel ψ) (Q x) (V x) / 3) x := fun x =>
    (((hLevd (Q x) (hQpos x)).hasFDerivAt.comp_hasDerivAt x (hQd x)).add_const 1).div_const 3
  have hY₀d : ∀ x, HasDerivAt Y₀ (fderiv ℝ (chartSecond ψ) (Q x) (V x)) x := fun x =>
    (hSecd (Q x) (hQpos x)).hasFDerivAt.comp_hasDerivAt x (hQd x)
  have hY₁d : ∀ x, HasDerivAt Y₁ ((y₀ - y₁) / 2 * (V x).2) x := fun x => by
    have hc : HasDerivAt (fun x => capCoord (ρ x)) (V x).2 x :=
      ((contDiff_capCoord.differentiable (by simp) (ρ x)).hasDerivAt).scomp x (hρd x)
    exact ((((hc.const_sub 1).div_const 2).mul_const y₁).add
      (((hc.const_add 1).div_const 2).mul_const y₀)).congr_deriv (by ring)
  -- off the inner window the band is not moved
  have hoff : ∀ x, x ∉ Ioo ((x₁ + z₁) / 2) ((z₂ + x₂) / 2) →
      β x = 0 ∨ Y₁ x = Y₀ x ∧ ∀ t, H₁ (x, t) = H₀ (x, t) := fun x hx =>
    Or.inl (by simp only [hβ, hχout x hx, mul_zero])
  have hβ1 : ∀ x, β x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (hθ01 _).1 (hχ0 x), mul_le_one₀ (hθ01 _).2 (hχ0 x) (hχ1 x)⟩
  -- the transversals go up
  have hup : ∀ x ∈ Icc ((x₁ + z₁) / 2) ((z₂ + x₂) / 2),
      0 < deriv (fun t => H₀ (x, t)) 0 ∧ 0 < deriv (fun t => H₁ (x, t)) 0 := by
    intro x _
    have hlin : ∀ b : ℝ, HasDerivAt (fun t : ℝ => b + t / 4) (1 / 4) 0 := fun b =>
      ((hasDerivAt_id (0 : ℝ)).div_const 4).const_add b
    have hcomp : ∀ b : ℝ,
        HasDerivAt (fun t : ℝ => f (b + t / 4)) (deriv f (b + 0 / 4) * (1 / 4)) 0 :=
      fun b => (hfd _).hasDerivAt.comp 0 (hlin b)
    have hc := hQabs x
    constructor
    · rw [(hcomp (turnHeight ξ μ 1 (ρ x))).deriv]
      exact mul_pos (hf.2 _) (by norm_num)
    · have h1 : HasDerivAt (fun t : ℝ => H₁ (x, t))
          ((1 - capCoord (ρ x)) / 2 * (deriv f (1 + 0 / 4) * (1 / 4)) +
            (1 + capCoord (ρ x)) / 2 * (deriv f (0 + 0 / 4) * (1 / 4))) 0 := by
        have h2 := ((hcomp 1).const_mul ((1 - capCoord (ρ x)) / 2)).add
          ((hcomp 0).const_mul ((1 + capCoord (ρ x)) / 2))
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        simp only [hH₁, zero_add, Pi.add_apply]
      rw [h1.deriv]
      have e : (1 - capCoord (ρ x)) / 2 * (deriv f (1 + 0 / 4) * (1 / 4)) +
          (1 + capCoord (ρ x)) / 2 * (deriv f (0 + 0 / 4) * (1 / 4)) =
          ((1 - (1 + capCoord (ρ x)) / 2) * deriv f (1 + 0 / 4) +
            (1 + capCoord (ρ x)) / 2 * deriv f (0 + 0 / 4)) / 4 := by ring
      rw [e]
      have hc1 : (-1 : ℝ) ≤ capCoord (ρ x) := hc.1
      have hc2 : capCoord (ρ x) ≤ 1 := hc.2
      exact div_pos (mix_pos (by linarith) (by linarith) (hf.2 _) (hf.2 _)) (by norm_num)
  -- the bands are immersed along their cores
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc ((x₁ + z₁) / 2) ((z₂ + x₂) / 2),
      deriv L x ≠ 0 ∨ deriv (fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x)) x ≠ 0 := by
    intro u hu x hx
    have hxw : x ∈ Icc x₁ x₂ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    by_cases hL0 : deriv L x = 0
    swap
    · exact Or.inl hL0
    right
    have hΛ0 : fderiv ℝ (chartLevel ψ) (Q x) (V x) = 0 := by
      rw [(hLd x).deriv] at hL0
      linarith
    -- the rate is stationary
    have hβd : HasDerivAt β 0 x := by
      by_cases h0 : θ (L x) = 0
      · have hmin : IsLocalMin β x := Filter.Eventually.of_forall fun y => by
          have hβx : β x = 0 := by simp only [hβ, h0, zero_mul]
          rw [hβx]
          exact mul_nonneg (hθ01 _).1 (hχ0 y)
        rw [← hmin.deriv_eq_zero]
        exact (hβsm.differentiable (by simp) x).hasDerivAt
      · obtain ⟨-, hxz⟩ := hF1 x hxw h0
        have h1 : HasDerivAt (fun y => θ (L y))
            (deriv θ (L x) * (fderiv ℝ (chartLevel ψ) (Q x) (V x) / 3)) x :=
          ((hθ.differentiable (by simp) (L x)).hasDerivAt).comp x (hLd x)
        rw [hΛ0, zero_div, mul_zero] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxz.1 hxz.2] with y hy
        simp only [hβ, hχin y ⟨hy.1.le, hy.2.le⟩, mul_one]
    have hmix : HasDerivAt (fun x => Y₀ x + u * β x * (Y₁ x - Y₀ x))
        ((1 - u * β x) * fderiv ℝ (chartSecond ψ) (Q x) (V x) +
          u * β x * ((y₀ - y₁) / 2 * (V x).2)) x :=
      ((hY₀d x).add ((hβd.const_mul u).mul ((hY₁d x).sub (hY₀d x)))).congr_deriv (by ring)
    rw [hmix.deriv, hβwin x hxw]
    by_cases h0 : θ (L x) = 0
    · rw [h0]
      simp only [mul_zero, sub_zero, one_mul, zero_mul, add_zero]
      intro hS0
      exact fderiv_chartLevel_chartSecond_ne_zero hψ0 (hQpos x) (hVne x hxw) ⟨hΛ0, hS0⟩
    · intro hS0
      refine straighten_deriv_ne_zero (Λ' := fun q => fderiv ℝ (chartLevel ψ) q)
        (Y' := fun q => fderiv ℝ (chartSecond ψ) q) hJ hD (hF1 x hxw h0).1 (ϑ := u * θ (L x))
        ⟨mul_nonneg hu.1 (hθ01 _).1, mul_le_one₀ hu.2 (hθ01 _).1 (hθ01 _).2⟩ 0 (hVne x hxw)
        ⟨hΛ0, ?_⟩
      rw [hΛ0, mul_zero, add_zero, ← hS0]
      ring
  -- the cores are injective on the window
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => (L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
      H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0)))) (Icc x₁ x₂) := by
    intro u hu x hx x' hx' heq
    have e1 : L x = L x' := congrArg Prod.fst heq
    have e2 : Y₀ x + u * β x * (Y₁ x - Y₀ x) = Y₀ x' + u * β x' * (Y₁ x' - Y₀ x') :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
    have e3 : H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0)) =
        H₀ (x', 0) + u * β x' * (H₁ (x', 0) - H₀ (x', 0)) :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    rw [hβwin x hx, hβwin x' hx', ← e1] at e2 e3
    have hlev : chartLevel ψ (Q x) = chartLevel ψ (Q x') := by
      have h3 : (chartLevel ψ (Q x) + 1) / 3 = (chartLevel ψ (Q x') + 1) / 3 := e1
      linarith
    by_cases h0 : θ (L x) = 0
    · -- the turn is not moved at this level
      rw [h0] at e2 e3
      simp only [mul_zero, zero_mul, add_zero] at e2 e3
      have hcc : collarChart ψ f (chartTurn ξ μ 1 (ρ x, 0)) =
          collarChart ψ f (chartTurn ξ μ 1 (ρ x', 0)) := by
        change (!₂[L x, Y₀ x, H₀ (x, 0)] : EuclideanSpace ℝ (Fin 3)) = !₂[L x', Y₀ x', H₀ (x', 0)]
        rw [e1, e2, e3]
      exact hρinj hx hx' (injective_chartTurn_core ⟨zero_le_one, le_rfl⟩ hξ' hμ hμ'
        (injOn_collarChart hψinj hf.2 (by norm_num) (hzone x hx) (hzone x' hx') hcc))
    · -- both points are in the region of the estimates
      have hq := (hF1 x hx h0).1
      have hq' := (hF1 x' hx' (e1 ▸ h0)).1
      have key := injOn_straighten ((convex_Ioc (0 : ℝ) ρ₀).prod (convex_Icc (-1 : ℝ) 1))
        (Λ := chartLevel ψ) (Y := chartSecond ψ) (Λ' := fun q => fderiv ℝ (chartLevel ψ) q)
        (Y' := fun q => fderiv ℝ (chartSecond ψ) q)
        (fun q hq => (hLevd q hq.1.1).hasFDerivAt.hasFDerivWithinAt)
        (fun q hq => (hSecd q hq.1.1).hasFDerivAt.hasFDerivWithinAt) hJ hD
        (ϑ := fun v => u * θ ((v + 1) / 3))
        (fun v => ⟨mul_nonneg hu.1 (hθ01 _).1, mul_le_one₀ hu.2 (hθ01 _).1 (hθ01 _).2⟩)
      have hQQ : Q x = Q x' := by
        refine key hq hq' (Prod.ext hlev ?_)
        change straightenY (chartSecond ψ) y₀ y₁ (u * θ ((chartLevel ψ (Q x) + 1) / 3)) (Q x) =
          straightenY (chartSecond ψ) y₀ y₁ (u * θ ((chartLevel ψ (Q x') + 1) / 3)) (Q x')
        rw [← hlev]
        have e2' : chartSecond ψ (Q x) + u * θ ((chartLevel ψ (Q x) + 1) / 3) *
            ((1 - (Q x).2) / 2 * y₁ + (1 + (Q x).2) / 2 * y₀ - chartSecond ψ (Q x)) =
            chartSecond ψ (Q x') + u * θ ((chartLevel ψ (Q x) + 1) / 3) *
              ((1 - (Q x').2) / 2 * y₁ + (1 + (Q x').2) / 2 * y₀ - chartSecond ψ (Q x')) := e2
        simp only [straightenY]
        linear_combination e2'
      exact hρinj hx hx' (injective_turnPlan hξ' hμ hμ' hQQ)
  -- the cores stay in the free region
  have hbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂,
      stripChart (stripMid ε) !₂[L x, Y₀ x + u * β x * (Y₁ x - Y₀ x),
        H₀ (x, 0) + u * β x * (H₁ (x, 0) - H₀ (x, 0))] ∈ P := by
    intro u hu x hx
    rw [hβwin x hx]
    by_cases h0 : θ (L x) = 0
    · rw [h0]
      simp only [mul_zero, zero_mul, add_zero]
      exact hΦP ⟨_, ⟨_, hzone x hx, rfl⟩, rfl⟩
    · have hq := (hF1 x hx h0).1
      have hr0 : 0 ≤ u * θ (L x) := mul_nonneg hu.1 (hθ01 _).1
      have hr1 : u * θ (L x) ≤ 1 := mul_le_one₀ hu.2 (hθ01 _).1 (hθ01 _).2
      have hlm := chartLevel_mem ψ (Q x)
      have hLmem : L x ∈ Icc ε (1 - ε) := by
        constructor
        · change ε ≤ (chartLevel ψ (Q x) + 1) / 3
          linarith [hlm.1]
        · change (chartLevel ψ (Q x) + 1) / 3 ≤ 1 - ε
          linarith [hlm.2]
      have hc1 : (-1 : ℝ) ≤ capCoord (ρ x) := (hQabs x).1
      have hc2 : capCoord (ρ x) ≤ 1 := (hQabs x).2
      rw [stripChart_stripMid_mk hε hLmem]
      refine hP ⟨((⟨chartLevel ψ (Q x), hlm⟩, Y₀ x + u * θ (L x) * (Y₁ x - Y₀ x)),
        H₀ (x, 0) + u * θ (L x) * (H₁ (x, 0) - H₀ (x, 0))), hB (Q x) hq _ rfl ?_ ?_ ?_, ?_⟩
      · -- the second coordinate stays in the hull
        set mn : ℝ := min (chartSecond ψ (Q x)) (min y₀ y₁) with hmn
        have m1 : mn ≤ chartSecond ψ (Q x) := min_le_left _ _
        have m2 : mn ≤ y₀ := (min_le_right _ _).trans (min_le_left _ _)
        have m3 : mn ≤ y₁ := (min_le_right _ _).trans (min_le_right _ _)
        change mn ≤ chartSecond ψ (Q x) + u * θ (L x) *
          ((1 - capCoord (ρ x)) / 2 * y₁ + (1 + capCoord (ρ x)) / 2 * y₀ - chartSecond ψ (Q x))
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 m1),
          mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hc2)) (sub_nonneg.2 m3),
          mul_nonneg (mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 + capCoord (ρ x)))
            (sub_nonneg.2 m2)]
      · set mx : ℝ := max (chartSecond ψ (Q x)) (max y₀ y₁) with hmx
        have m1 : chartSecond ψ (Q x) ≤ mx := le_max_left _ _
        have m2 : y₀ ≤ mx := (le_max_left _ _).trans (le_max_right _ _)
        have m3 : y₁ ≤ mx := (le_max_right _ _).trans (le_max_right _ _)
        change chartSecond ψ (Q x) + u * θ (L x) *
          ((1 - capCoord (ρ x)) / 2 * y₁ + (1 + capCoord (ρ x)) / 2 * y₀ - chartSecond ψ (Q x)) ≤
            mx
        nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 m1),
          mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hc2)) (sub_nonneg.2 m3),
          mul_nonneg (mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 + capCoord (ρ x)))
            (sub_nonneg.2 m2)]
      · -- the heights stay between the heights of the two strands
        have hth := turnHeight_mem_Icc ξ μ 1 (ρ x)
        have hf0 : f 0 ≤ f (turnHeight ξ μ 1 (ρ x)) := hfmono.monotone hth.1
        have hf1 : f (turnHeight ξ μ 1 (ρ x)) ≤ f 1 := hfmono.monotone hth.2
        have hf01 : f 0 ≤ f 1 := hfmono.monotone zero_le_one
        change f 0 ≤ f (turnHeight ξ μ 1 (ρ x) + 0 / 4) + u * θ (L x) *
            ((1 - capCoord (ρ x)) / 2 * f (1 + 0 / 4) + (1 + capCoord (ρ x)) / 2 * f (0 / 4) -
              f (turnHeight ξ μ 1 (ρ x) + 0 / 4)) ∧
          f (turnHeight ξ μ 1 (ρ x) + 0 / 4) + u * θ (L x) *
            ((1 - capCoord (ρ x)) / 2 * f (1 + 0 / 4) + (1 + capCoord (ρ x)) / 2 * f (0 / 4) -
              f (turnHeight ξ μ 1 (ρ x) + 0 / 4)) ≤ f 1
        simp only [zero_div, add_zero]
        constructor
        · nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hf0),
            mul_nonneg (mul_nonneg hr0 (sub_nonneg.2 hc2)) (sub_nonneg.2 hf01)]
        · nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hf1),
            mul_nonneg (mul_nonneg hr0 (by linarith : (0 : ℝ) ≤ 1 + capCoord (ρ x)))
              (sub_nonneg.2 hf01)]
      · -- the point is the squeeze of this point
        simp only [collarPt, stripPt, squeeze]
        norm_num
        rfl
  -- the implant
  have hw' : IsImplantWindow (stripChart (stripMid ε)) c a k₀ s₀ ℓ x₁ x₂ τ
      (fun p => (!₂[L p.1, Y₀ p.1, H₀ p] : EuclideanSpace ℝ (Fin 3))) P := hw
  obtain ⟨C, A, hfam, hC, hA, hall⟩ := hw'.exists_linear_step hW hg
    (y₁ := (x₁ + z₁) / 2) (y₂ := (z₂ + x₂) / 2) ⟨by linarith, by linarith, by linarith⟩
    hLsm hY₀sm hY₁sm hH₀sm hH₁sm hβsm hoff hβ1 hup himm hinj hbox
  obtain ⟨hoffArc, hwin⟩ := hall 1 ⟨zero_le_one, le_rfl⟩
  -- the straightened turn in the coordinates of the band
  have hST : ∀ x t, straightTurn θ ψ f ξ μ (ρ x, t) =
      !₂[L x, Y₀ x + 1 * θ (L x) * (Y₁ x - Y₀ x),
        H₀ (x, t) + 1 * θ (L x) * (H₁ (x, t) - H₀ (x, t))] := by
    intro x t
    have e1 : (1 - θ (L x)) * Y₀ x + θ (L x) *
        ((1 - (1 + capCoord (ρ x)) / 2) * y₁ + (1 + capCoord (ρ x)) / 2 * y₀) =
        Y₀ x + 1 * θ (L x) * (Y₁ x - Y₀ x) := by
      change _ = Y₀ x + 1 * θ (L x) *
        ((1 - capCoord (ρ x)) / 2 * y₁ + (1 + capCoord (ρ x)) / 2 * y₀ - Y₀ x)
      ring
    have e2 : (1 - θ (L x)) * H₀ (x, t) + θ (L x) *
        ((1 - (1 + capCoord (ρ x)) / 2) * f (1 + t / 4) + (1 + capCoord (ρ x)) / 2 * f (t / 4)) =
        H₀ (x, t) + 1 * θ (L x) * (H₁ (x, t) - H₀ (x, t)) := by
      change _ = H₀ (x, t) + 1 * θ (L x) *
        ((1 - capCoord (ρ x)) / 2 * f (1 + t / 4) + (1 + capCoord (ρ x)) / 2 * f (t / 4) -
          H₀ (x, t))
      ring
    rw [← e1, ← e2]
    rfl
  refine ⟨(x₁ + z₁) / 2, (z₂ + x₂) / 2, C, A, by linarith, by linarith, by linarith, hfam, hC,
    hA, hoffArc, hwin.congr_model ?_ fun x hx t _ => ?_, fun x hx => ?_⟩
  · have h1 := (contDiff_linearBand hLsm hY₀sm hY₁sm hH₀sm hH₁sm (hθ.comp hLsm)).comp
      ((contDiff_const (c := (1 : ℝ))).prodMk (contDiff_id (E := ℝ × ℝ)))
    have e : (fun p : ℝ × ℝ => straightTurn θ ψ f ξ μ (ρ p.1, p.2)) =
        (fun q : ℝ × ℝ × ℝ => (!₂[L q.2.1, Y₀ q.2.1 + q.1 * (θ ∘ L) q.2.1 * (Y₁ q.2.1 - Y₀ q.2.1),
          H₀ q.2 + q.1 * (θ ∘ L) q.2.1 * (H₁ q.2 - H₀ q.2)] : EuclideanSpace ℝ (Fin 3))) ∘
          fun p : ℝ × ℝ => ((1 : ℝ), id p) := by
      funext p
      exact hST p.1 p.2
    rw [e]
    exact h1
  · rw [hST x t, hβwin x hx]
  · have h := hbox 1 ⟨zero_le_one, le_rfl⟩ x hx
    rw [hβwin x hx] at h
    rw [hST x 0]
    exact h

end Skein.Bigon
