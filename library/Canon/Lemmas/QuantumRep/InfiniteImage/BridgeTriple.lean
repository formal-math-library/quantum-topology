/-
The three annuli of the middle link of the block, made straight across the bridge.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeStrands
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockAnnuli
import Canon.Lemmas.Skein.BandLengthwise
import Canon.Lemmas.Skein.CrossingFlip

/-!
# Three straight strands across the bridge

The middle link of the three-dimensional block of the standard handlebody of genus `g` is the
lift to the upper sheet of three round annuli: `v₁` and `v₁'` about the hole `0` and `v₂` about
the hole `1`.  All three cross the bridge between the two holes.  This file moves the link, by
isotopies in an open set containing the closed handlebody, to a link which crosses the chart of
the bridge arm in three straight strips at the corners of a triangle: in the chart coordinates
`(Y, W, X)` the strips lie in the planes `W = 0`, `W = -1/(5g)` and `W = 0` about the lines
`X = -3/(20g)`, `X = 0` and `X = 3/(20g)`, with any half-width `η ≤ 1/(100g)`, for
`|Y| ≤ 1/(10g)`.  The new link comes with bands which run through the three strips at constant
speed, all three in the direction of `Y`, with straight cross-sections in the direction of `X`.

The annuli are given a straight side in two steps (first `v₁'` and `v₂`, then `v₁`, so that the
regions in which they move stay disjoint); then
`Surface.StandardModel.exists_bent_straight_link` applies, and the bands are run through anew
lengthwise.

## Main statements

* `Surface.StandardModel.exists_bridge_triple_cores`: the link with three straight strands, with
  the core lines of its bands.
* `Surface.StandardModel.exists_bridge_triple`: the same without the core lines.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-! ### Auxiliary estimates -/

/-- The lengthwise parameter at which a band with a straight side about a hole, whose height
is `2ρ` times the tangent of the angle, is run through at constant speed: the angle, in full
turns, whose tangent is `3x/5`. -/
def bridgeParam (x : ℝ) : ℝ :=
  Real.arctan (3 / 5 * x) / (2 * Real.pi)

/-- The parameter of constant speed is smooth. -/
theorem contDiff_bridgeParam : ContDiff ℝ ∞ bridgeParam :=
  (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _

/-- The parameter of constant speed is increasing. -/
theorem deriv_bridgeParam_pos (x : ℝ) : 0 < deriv bridgeParam x := by
  have h1 : HasDerivAt bridgeParam (1 / (1 + (3 / 5 * x) ^ 2) * (3 / 5 * 1) / (2 * Real.pi)) x :=
    (((hasDerivAt_id x).const_mul (3 / 5 : ℝ)).arctan).div_const _
  rw [h1.deriv]
  have := Real.pi_pos
  positivity

/-- The parameter of constant speed stays within a quarter of a full turn. -/
theorem abs_bridgeParam_lt (x : ℝ) : |bridgeParam x| < 1 / 4 := by
  have hπ := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (3 / 5 * x)
  have h2 := Real.arctan_lt_pi_div_two (3 / 5 * x)
  unfold bridgeParam
  rw [abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- The tangent of the angle of the parameter of constant speed. -/
theorem tan_bridgeParam (x : ℝ) : Real.tan (2 * Real.pi * bridgeParam x) = 3 / 5 * x := by
  have hπ := Real.pi_pos
  unfold bridgeParam
  rw [mul_div_cancel₀ _ (by positivity), Real.tan_arctan]

/-- The cosine of the angle of the parameter of constant speed is at least `4/5` up to a
quarter. -/
theorem cos_bridgeParam {x : ℝ} (hx : |x| ≤ 1 / 4) :
    4 / 5 ≤ Real.cos (2 * Real.pi * bridgeParam x) := by
  have hπ := Real.pi_pos
  unfold bridgeParam
  rw [mul_div_cancel₀ _ (by positivity), Real.cos_arctan]
  have h1 : (3 / 5 * x) ^ 2 ≤ 9 / 400 := by
    have h2 : x ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    nlinarith
  have h3 : √(1 + (3 / 5 * x) ^ 2) ≤ 5 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h4 : 0 < √(1 + (3 / 5 * x) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ h4]
  linarith

/-- The inner edge of a ring band made wider, for curves with a straight side. -/
theorem bulge_sub_mul_sub (e r₁ r₂ d₁ d₂ s : ℝ) :
    bulge e r₁ d₁ s - 3 / 10 * (bulge e r₂ d₂ s - bulge e r₁ d₁ s) =
      bulge e (r₁ - 3 / 10 * (r₂ - r₁)) (d₁ - 3 / 10 * (d₂ - d₁)) s := by
  unfold bulge
  ring

/-- The outer edge of a ring band made wider, for curves with a straight side. -/
theorem bulge_add_mul_sub (e r₁ r₂ d₁ d₂ s : ℝ) :
    bulge e r₂ d₂ s + 3 / 10 * (bulge e r₂ d₂ s - bulge e r₁ d₁ s) =
      bulge e (r₂ + 3 / 10 * (r₂ - r₁)) (d₂ + 3 / 10 * (d₂ - d₁)) s := by
  unfold bulge
  ring

/-! ### Three annuli across the bridge -/

/-- The centres of the three annuli `v₁`, `v₁'` and `v₂`: the centre of the hole `0` twice and
the centre of the hole `1`. -/
def tripleCentre (g : ℕ) : Fin 3 → ℂ :=
  ![(sideCentre g 1 : ℂ), (sideCentre g 1 : ℂ), (sideCentre g (-1) : ℂ)]

/-- The lower bounds of the regions of the three annuli: the middle one is bounded below by the
curve `M`. -/
def tripleLower (g : ℕ) (M : ℝ → ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 11 / 10 * holeRadius g, M, fun _ => 11 / 10 * holeRadius g]

/-- The upper bounds of the regions of the three annuli: the first one is bounded above by the
curve `M`. -/
def tripleUpper (g : ℕ) (M : ℝ → ℝ) : Fin 3 → ℝ → ℝ :=
  ![M, bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g),
    bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)]

/-- The regions of the three annuli are star-shaped regions, for every smooth closed curve `M`
between the circle of radius `3ρ/2` about the centre of the hole `0` and the outer bound. -/
theorem isStarRegion_triple (hg : 2 ≤ g) {M : ℝ → ℝ} (hM : ContDiff ℝ ∞ M)
    (hMp : ∀ s, M (s + 1) = M s) (hM1 : ∀ s, 3 / 2 * holeRadius g ≤ M s)
    (hM2 : ∀ s, M s < bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s) :
    IsStarRegion (tripleCentre g) (tripleLower g M) (tripleUpper g M) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hB2 : ∀ s, 3 / 2 * holeRadius g ≤
      bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s := fun s =>
    le_bulge (by rw [abs_neg, abs_one]) (by positivity) (by linarith) s
  -- the regions about the hole `0` lie to the left of those about the hole `1`
  have hleft : ∀ (s ρ' : ℝ), 0 ≤ ρ' →
      ρ' ≤ bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s →
      ((sideCentre g 1 : ℂ) + (ρ' : ℂ) * curve s).re ≤ neckCentre g + 1 / 10 * holeRadius g := by
    intro s ρ' h0 h1
    have h2 := side_mul_re_sub_le (g := g) abs_one
      (by positivity : (0 : ℝ) ≤ 19 / 10 * holeRadius g) (by linarith) h0 h1
    unfold sideCentre at h2 ⊢
    linarith
  have hright : ∀ (s ρ' : ℝ), 0 ≤ ρ' →
      ρ' ≤ bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s →
      neckCentre g + 3 / 10 * holeRadius g ≤ ((sideCentre g (-1) : ℂ) + (ρ' : ℂ) * curve s).re := by
    intro s ρ' h0 h1
    have h2 := side_mul_re_sub_le (g := g) (e := -1) (by rw [abs_neg, abs_one])
      (by positivity : (0 : ℝ) ≤ 3 / 2 * holeRadius g) (by linarith) h0 h1
    unfold sideCentre at h2 ⊢
    linarith
  have hlr : ∀ (s s' ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ →
      ρ₁ ≤ bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s → 0 ≤ ρ₂ →
      ρ₂ ≤ bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s' →
      (sideCentre g 1 : ℂ) + (ρ₁ : ℂ) * curve s ≠
        (sideCentre g (-1) : ℂ) + (ρ₂ : ℂ) * curve s' := by
    intro s s' ρ₁ ρ₂ h0 h1 h0' h1' e
    have h2 := hleft s ρ₁ h0 h1
    have h3 := hright s' ρ₂ h0' h1'
    rw [e] at h2
    linarith
  -- two regions about the hole `0` are separated by the curve `M`
  have hmid : ∀ (s s' ρ₁ ρ₂ : ℝ), 0 < ρ₁ → ρ₁ < M s → M s' < ρ₂ →
      (sideCentre g 1 : ℂ) + (ρ₁ : ℂ) * curve s ≠ (sideCentre g 1 : ℂ) + (ρ₂ : ℂ) * curve s' := by
    intro s s' ρ₁ ρ₂ h0 h1 h2 e
    have h0' : 0 < ρ₂ := by linarith [hM1 s']
    have hn := congrArg (fun w => ‖w - (sideCentre g 1 : ℂ)‖) e
    simp only [norm_add_mul_curve_sub _ h0.le, norm_add_mul_curve_sub _ h0'.le] at hn
    subst hn
    have hc : curve s = curve s' := by
      have e' := add_left_cancel e
      exact mul_left_cancel₀ (by exact_mod_cast h0.ne' : (ρ₁ : ℂ) ≠ 0) e'
    obtain ⟨k, hk⟩ := curve_eq_imp hc
    have hper : Function.Periodic M 1 := hMp
    have h3 : M s' = M s := by
      rw [hk]
      simpa using hper.int_mul k s
    linarith
  refine ⟨fun i => ?_, fun i => ?_, fun i s => ?_, fun i s => ?_, fun i s => ?_, fun i s => ?_,
    fun i j s s' ρ₁ ρ₂ h1 h2 h1' h2' e => ?_⟩
  · fin_cases i
    · exact contDiff_const
    · exact hM
    · exact contDiff_const
  · fin_cases i
    · exact hM
    · exact contDiff_bulge _ _ _
    · exact contDiff_bulge _ _ _
  · fin_cases i
    · rfl
    · exact hMp s
    · rfl
  · fin_cases i
    · exact hMp s
    · exact bulge_add_one _ _ _ s
    · exact bulge_add_one _ _ _ s
  · fin_cases i
    · show 0 ≤ 11 / 10 * holeRadius g
      positivity
    · show 0 ≤ M s
      linarith [hM1 s]
    · show 0 ≤ 11 / 10 * holeRadius g
      positivity
  · fin_cases i
    · show 11 / 10 * holeRadius g < M s
      linarith [hM1 s]
    · exact hM2 s
    · show 11 / 10 * holeRadius g < bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s
      linarith [hB2 s]
  · fin_cases i <;> fin_cases j
    · rfl
    · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ₁ := h1
      exact absurd e (hmid s s' ρ₁ ρ₂ (by linarith) h2 h1')
    · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ₁ := h1
      have h4 : ρ₁ < M s := h2
      have h3' : (11 : ℝ) / 10 * holeRadius g < ρ₂ := h1'
      exact absurd e (hlr s s' ρ₁ ρ₂ (by linarith) (by linarith [hM2 s]) (by linarith) h2'.le)
    · have h3' : (11 : ℝ) / 10 * holeRadius g < ρ₂ := h1'
      exact absurd e.symm (hmid s' s ρ₂ ρ₁ (by linarith) h2' h1)
    · rfl
    · have h3 : M s < ρ₁ := h1
      have h3' : (11 : ℝ) / 10 * holeRadius g < ρ₂ := h1'
      exact absurd e (hlr s s' ρ₁ ρ₂ (by linarith [hM1 s]) h2.le (by linarith) h2'.le)
    · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ₁ := h1
      have h3' : (11 : ℝ) / 10 * holeRadius g < ρ₂ := h1'
      have h4' : ρ₂ < M s' := h2'
      exact absurd e.symm (hlr s' s ρ₂ ρ₁ (by linarith) (by linarith [hM2 s']) (by linarith) h2.le)
    · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ₁ := h1
      have h3' : M s' < ρ₂ := h1'
      exact absurd e.symm (hlr s' s ρ₂ ρ₁ (by linarith [hM1 s']) h2'.le (by linarith) h2.le)
    · rfl

/-- The regions of the three annuli lie in the region of the sheets, at most `5ρ` from the real
axis. -/
theorem tripleRegion_mem (hg : 2 ≤ g) {M : ℝ → ℝ} (hM1 : ∀ s, 3 / 2 * holeRadius g ≤ M s)
    (hM2 : ∀ s, M s < bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s)
    (i : Fin 3) (s ρ' : ℝ) (h1 : tripleLower g M i s < ρ') (h2 : ρ' < tripleUpper g M i s) :
    tripleCentre g i + (ρ' : ℂ) * curve s ∈ sheetRegion g ∧
      |(tripleCentre g i + (ρ' : ℂ) * curve s).im| ≤ 5 * holeRadius g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have key : ∀ (e rb db : ℝ), |e| = 1 → 0 ≤ rb → rb ≤ 2 * holeRadius g → rb ≤ db →
      db ≤ 31 / 10 * holeRadius g → holeRadius g < ρ' → ρ' < bulge e rb db s →
      (sideCentre g e : ℂ) + (ρ' : ℂ) * curve s ∈ sheetRegion g ∧
        |((sideCentre g e : ℂ) + (ρ' : ℂ) * curve s).im| ≤ 5 * holeRadius g := by
    intro e rb db he h0 hrb hrd hdb h3 h4
    refine ⟨sideCentre_add_mem_sheetRegion hg he h0 hrb hrd hdb h3 h4, ?_⟩
    have h5 := abs_im_sideCentre_add_le (g := g) (e := e) h0 hrd (hρ.le.trans h3.le) h4.le
    linarith
  fin_cases i
  · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ' := h1
    have h4 : ρ' < M s := h2
    exact key 1 _ _ abs_one (by positivity) (by linarith) (by linarith) le_rfl (by linarith)
      (h4.trans (hM2 s))
  · have h3 : M s < ρ' := h1
    exact key 1 _ _ abs_one (by positivity) (by linarith) (by linarith) le_rfl
      (by linarith [hM1 s]) h2
  · have h3 : (11 : ℝ) / 10 * holeRadius g < ρ' := h1
    exact key (-1) _ _ (by rw [abs_neg, abs_one]) (by positivity) (by linarith) (by linarith)
      (by linarith) (by linarith) h2

/-- The sides of the three annuli: the first two are about the hole `0`, the third about the
hole `1`. -/
def tripleSide : Fin 3 → ℝ :=
  ![1, 1, -1]

/-- The inner radii of the three round annuli `v₁`, `v₁'` and `v₂`. -/
def tripleInner (g : ℕ) : Fin 3 → ℝ :=
  ![6 / 5 * holeRadius g, 8 / 5 * holeRadius g, 6 / 5 * holeRadius g]

/-- The outer radii of the three round annuli `v₁`, `v₁'` and `v₂`. -/
def tripleOuter (g : ℕ) : Fin 3 → ℝ :=
  ![7 / 5 * holeRadius g, 9 / 5 * holeRadius g, 7 / 5 * holeRadius g]

/-- The distances from the centres of the holes of the near edges of the three strips of
half-width `η`. -/
def tripleNear (g : ℕ) (η : ℝ) : Fin 3 → ℝ :=
  ![51 / 20 * holeRadius g - η, 3 * holeRadius g - η, 51 / 20 * holeRadius g - η]

/-- The distances from the centres of the holes of the far edges of the three strips of
half-width `η`. -/
def tripleFar (g : ℕ) (η : ℝ) : Fin 3 → ℝ :=
  ![51 / 20 * holeRadius g + η, 3 * holeRadius g + η, 51 / 20 * holeRadius g + η]

/-- The levels of the three strips: the middle one is lowered. -/
def tripleLevel (g : ℕ) : Fin 3 → ℝ :=
  ![1, 1 - 6 / 5 * holeRadius g, 1]

/-- The inner curves of the three annuli after the first step: the middle annulus and the one
about the hole `1` have a straight side. -/
def tripleMidInner (g : ℕ) (η : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 6 / 5 * holeRadius g, bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - η),
    bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η)]

/-- The outer curves of the three annuli after the first step. -/
def tripleMidOuter (g : ℕ) (η : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 7 / 5 * holeRadius g, bulge 1 (9 / 5 * holeRadius g) (3 * holeRadius g + η),
    bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η)]

/-- The centres of the three annuli are the centres of the holes on their sides. -/
theorem tripleCentre_eq (g : ℕ) (i : Fin 3) :
    tripleCentre g i = (sideCentre g (tripleSide i) : ℂ) := by
  fin_cases i <;> rfl

/-- The three annuli with straight sides are straightened by the column factor of the
bridge. -/
theorem isStraightSide_triple (hg : 0 < g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 3 / 100 * holeRadius g) (i : Fin 3) :
    IsStraightSide g (bridgeFactor g) (tripleSide i) (tripleInner g i) (tripleOuter g i)
      (tripleNear g η i) (tripleFar g η i) := by
  have hρ := holeRadius_pos hg
  fin_cases i
  · exact isStraightSide_bridgeFactor_one hg (le_refl _)
      (show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g by linarith)
      (show 7 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g - η by linarith)
      (show 51 / 20 * holeRadius g - η < 51 / 20 * holeRadius g + η by linarith)
      (show 5 / 2 * holeRadius g ≤ 51 / 20 * holeRadius g - η by linarith)
      (show 51 / 20 * holeRadius g + η ≤ 31 / 10 * holeRadius g by linarith)
  · exact isStraightSide_bridgeFactor_one hg
      (show 6 / 5 * holeRadius g ≤ 8 / 5 * holeRadius g by linarith)
      (show 8 / 5 * holeRadius g < 9 / 5 * holeRadius g by linarith)
      (show 9 / 5 * holeRadius g ≤ 3 * holeRadius g - η by linarith)
      (show 3 * holeRadius g - η < 3 * holeRadius g + η by linarith)
      (show 5 / 2 * holeRadius g ≤ 3 * holeRadius g - η by linarith)
      (show 3 * holeRadius g + η ≤ 31 / 10 * holeRadius g by linarith)
  · exact isStraightSide_bridgeFactor_neg_one hg (le_refl _)
      (show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g by linarith)
      (show 7 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g - η by linarith)
      (show 51 / 20 * holeRadius g - η < 51 / 20 * holeRadius g + η by linarith)
      (show 5 / 2 * holeRadius g ≤ 51 / 20 * holeRadius g - η by linarith)
      (show 51 / 20 * holeRadius g + η ≤ 13 / 5 * holeRadius g by linarith)

/-- The three round annuli lie in their regions when the curve `M` lies between the circles of
radii `7ρ/5` and `8ρ/5` about the centre of the hole `0`. -/
theorem isStarRadii_triple_round (hg : 0 < g) {M : ℝ → ℝ} (hMa : ∀ s, 7 / 5 * holeRadius g < M s)
    (hMb : ∀ s, M s < 8 / 5 * holeRadius g) :
    IsStarRadii (tripleLower g M) (tripleUpper g M) (fun i _ => tripleInner g i)
      fun i _ => tripleOuter g i := by
  have hρ := holeRadius_pos hg
  refine isStarRadii_const (fun i s => ?_) (fun i => ?_) (fun i s => ?_)
  · fin_cases i
    · show 11 / 10 * holeRadius g < 6 / 5 * holeRadius g
      linarith
    · exact hMb s
    · show 11 / 10 * holeRadius g < 6 / 5 * holeRadius g
      linarith
  · fin_cases i
    · show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g
      linarith
    · show 8 / 5 * holeRadius g < 9 / 5 * holeRadius g
      linarith
    · show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g
      linarith
  · fin_cases i
    · exact hMa s
    · show 9 / 5 * holeRadius g < bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s
      have := le_bulge (e := 1) abs_one (by positivity : (0 : ℝ) ≤ 19 / 10 * holeRadius g)
        (by linarith : 19 / 10 * holeRadius g ≤ 31 / 10 * holeRadius g) s
      linarith
    · show 7 / 5 * holeRadius g < bulge (-1) (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s
      have := le_bulge (e := -1) (by rw [abs_neg, abs_one])
        (by positivity : (0 : ℝ) ≤ 3 / 2 * holeRadius g)
        (by linarith : 3 / 2 * holeRadius g ≤ 27 / 10 * holeRadius g) s
      linarith

/-- The three annuli after the first step lie in their regions when the curve `M` lies between
the circle of radius `7ρ/5` about the centre of the hole `0` and the inner curve of the middle
annulus. -/
theorem isStarRadii_triple_mid (hg : 0 < g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 3 / 100 * holeRadius g) {M : ℝ → ℝ} (hMa : ∀ s, 7 / 5 * holeRadius g < M s)
    (hMb : ∀ s, M s < bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - η) s) :
    IsStarRadii (tripleLower g M) (tripleUpper g M) (tripleMidInner g η) (tripleMidOuter g η) := by
  have hρ := holeRadius_pos hg
  refine ⟨fun i => ?_, fun i => ?_, fun i s => ?_, fun i s => ?_, fun i s => ?_, fun i s => ?_,
    fun i s => ?_⟩
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_bulge _ _ _
    · exact contDiff_bulge _ _ _
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_bulge _ _ _
    · exact contDiff_bulge _ _ _
  · fin_cases i
    · rfl
    · exact bulge_add_one _ _ _ s
    · exact bulge_add_one _ _ _ s
  · fin_cases i
    · rfl
    · exact bulge_add_one _ _ _ s
    · exact bulge_add_one _ _ _ s
  · fin_cases i
    · show 11 / 10 * holeRadius g < 6 / 5 * holeRadius g
      linarith
    · exact hMb s
    · show 11 / 10 * holeRadius g <
        bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η) s
      have := le_bulge (e := -1) (by rw [abs_neg, abs_one])
        (by positivity : (0 : ℝ) ≤ 6 / 5 * holeRadius g)
        (by linarith : 6 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g - η) s
      linarith
  · fin_cases i
    · show 6 / 5 * holeRadius g < 7 / 5 * holeRadius g
      linarith
    · exact bulge_lt_bulge (by linarith) (by linarith) s
    · exact bulge_lt_bulge (by linarith) (by linarith) s
  · fin_cases i
    · exact hMa s
    · exact bulge_lt_bulge (by linarith) (by linarith) s
    · exact bulge_lt_bulge (by linarith) (by linarith) s

/-- The three annuli with straight sides lie in their regions, with room, when the curve `M` is
the curve with a straight side at the distance `27ρ/10`. -/
theorem isStarRadii_triple_straight (hg : 0 < g) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 3 / 100 * holeRadius g) :
    IsStarRadii (tripleLower g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)))
      (tripleUpper g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)))
      (fun i => bulge (tripleSide i) (tripleInner g i) (tripleNear g η i))
      (fun i => bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i)) ∧
    ∀ i s, tripleLower g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) i s <
        bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s -
          3 / 10 * (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s -
            bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s) ∧
      bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s +
          3 / 10 * (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s -
            bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s) <
        tripleUpper g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) i s := by
  have hρ := holeRadius_pos hg
  have hfat : ∀ i s, tripleLower g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) i s <
        bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s -
          3 / 10 * (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s -
            bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s) ∧
      bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s +
          3 / 10 * (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s -
            bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s) <
        tripleUpper g (bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g)) i s := by
    intro i s
    rw [bulge_sub_mul_sub, bulge_add_mul_sub]
    fin_cases i
    · constructor
      · show 11 / 10 * holeRadius g < bulge 1 (6 / 5 * holeRadius g - 3 / 10 *
          (7 / 5 * holeRadius g - 6 / 5 * holeRadius g)) (51 / 20 * holeRadius g - η - 3 / 10 *
          (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η))) s
        have := le_bulge (e := 1) abs_one (by linarith : (0 : ℝ) ≤ 6 / 5 * holeRadius g -
          3 / 10 * (7 / 5 * holeRadius g - 6 / 5 * holeRadius g))
          (by linarith : 6 / 5 * holeRadius g - 3 / 10 *
            (7 / 5 * holeRadius g - 6 / 5 * holeRadius g) ≤ 51 / 20 * holeRadius g - η - 3 / 10 *
            (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η))) s
        linarith
      · exact bulge_lt_bulge (show 7 / 5 * holeRadius g + 3 / 10 *
          (7 / 5 * holeRadius g - 6 / 5 * holeRadius g) < 3 / 2 * holeRadius g by linarith)
          (show 51 / 20 * holeRadius g + η + 3 / 10 *
            (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η)) <
              27 / 10 * holeRadius g by linarith) s
    · constructor
      · exact bulge_lt_bulge (show 3 / 2 * holeRadius g < 8 / 5 * holeRadius g - 3 / 10 *
          (9 / 5 * holeRadius g - 8 / 5 * holeRadius g) by linarith)
          (show 27 / 10 * holeRadius g < 3 * holeRadius g - η - 3 / 10 *
            (3 * holeRadius g + η - (3 * holeRadius g - η)) by linarith) s
      · exact bulge_lt_bulge (show 9 / 5 * holeRadius g + 3 / 10 *
          (9 / 5 * holeRadius g - 8 / 5 * holeRadius g) < 19 / 10 * holeRadius g by linarith)
          (show 3 * holeRadius g + η + 3 / 10 *
            (3 * holeRadius g + η - (3 * holeRadius g - η)) < 31 / 10 * holeRadius g by
              linarith) s
    · constructor
      · show 11 / 10 * holeRadius g < bulge (-1) (6 / 5 * holeRadius g - 3 / 10 *
          (7 / 5 * holeRadius g - 6 / 5 * holeRadius g)) (51 / 20 * holeRadius g - η - 3 / 10 *
          (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η))) s
        have := le_bulge (e := -1) (by rw [abs_neg, abs_one])
          (by linarith : (0 : ℝ) ≤ 6 / 5 * holeRadius g -
          3 / 10 * (7 / 5 * holeRadius g - 6 / 5 * holeRadius g))
          (by linarith : 6 / 5 * holeRadius g - 3 / 10 *
            (7 / 5 * holeRadius g - 6 / 5 * holeRadius g) ≤ 51 / 20 * holeRadius g - η - 3 / 10 *
            (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η))) s
        linarith
      · exact bulge_lt_bulge (show 7 / 5 * holeRadius g + 3 / 10 *
          (7 / 5 * holeRadius g - 6 / 5 * holeRadius g) < 3 / 2 * holeRadius g by linarith)
          (show 51 / 20 * holeRadius g + η + 3 / 10 *
            (51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η)) <
              27 / 10 * holeRadius g by linarith) s
  have hlt : ∀ i s, bulge (tripleSide i) (tripleInner g i) (tripleNear g η i) s <
      bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i) s := by
    intro i s
    have h := isStraightSide_triple hg hη hη' i
    exact bulge_lt_bulge h.inner_lt h.near_lt s
  refine ⟨⟨fun i => contDiff_bulge _ _ _, fun i => contDiff_bulge _ _ _,
    fun i s => bulge_add_one _ _ _ s, fun i s => bulge_add_one _ _ _ s, fun i s => ?_, hlt,
    fun i s => ?_⟩, hfat⟩
  · have := (hfat i s).1
    have := hlt i s
    linarith
  · have := (hfat i s).2
    have := hlt i s
    linarith

/-- The three round annuli `v₁`, `v₁'` and `v₂` as star-shaped annuli. -/
theorem iUnion_starAnnulus_triple (hg : 0 < g) :
    (⋃ i, starAnnulus (tripleCentre g i) (fun _ => tripleInner g i) fun _ => tripleOuter g i) =
      holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5) := by
  have hρ := holeRadius_pos hg
  have e0 : (sideCentre g 1 : ℂ) = (holeCentre g 0 : ℂ) := by rw [sideCentre_one hg]
  have e1 : (sideCentre g (-1) : ℂ) = (holeCentre g 1 : ℂ) := by rw [sideCentre_neg_one hg]
  rw [iUnion_starAnnulus_const _ (fun i => by
    fin_cases i
    · show 0 ≤ 6 / 5 * holeRadius g
      positivity
    · show 0 ≤ 8 / 5 * holeRadius g
      positivity
    · show 0 ≤ 6 / 5 * holeRadius g
      positivity)]
  ext w
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · refine Or.inl (Or.inl ?_)
      show 6 / 5 * holeRadius g ≤ ‖w - (holeCentre g 0 : ℂ)‖ ∧
        ‖w - (holeCentre g 0 : ℂ)‖ ≤ 7 / 5 * holeRadius g
      rw [← e0]
      exact hi
    · refine Or.inl (Or.inr ?_)
      show 8 / 5 * holeRadius g ≤ ‖w - (holeCentre g 0 : ℂ)‖ ∧
        ‖w - (holeCentre g 0 : ℂ)‖ ≤ 9 / 5 * holeRadius g
      rw [← e0]
      exact hi
    · refine Or.inr ?_
      show 6 / 5 * holeRadius g ≤ ‖w - (holeCentre g 1 : ℂ)‖ ∧
        ‖w - (holeCentre g 1 : ℂ)‖ ≤ 7 / 5 * holeRadius g
      rw [← e1]
      exact hi
  · rintro ((h | h) | h)
    · refine ⟨0, ?_⟩
      show 6 / 5 * holeRadius g ≤ ‖w - (sideCentre g 1 : ℂ)‖ ∧
        ‖w - (sideCentre g 1 : ℂ)‖ ≤ 7 / 5 * holeRadius g
      rw [e0]
      exact h
    · refine ⟨1, ?_⟩
      show 8 / 5 * holeRadius g ≤ ‖w - (sideCentre g 1 : ℂ)‖ ∧
        ‖w - (sideCentre g 1 : ℂ)‖ ≤ 9 / 5 * holeRadius g
      rw [e0]
      exact h
    · refine ⟨2, ?_⟩
      show 6 / 5 * holeRadius g ≤ ‖w - (sideCentre g (-1) : ℂ)‖ ∧
        ‖w - (sideCentre g (-1) : ℂ)‖ ≤ 7 / 5 * holeRadius g
      rw [e1]
      exact h

/-- Running bands backwards and turning them over does not change any of the bands as a
set. -/
theorem band_mulSigns {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ε δ : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    Skein.band (fun i p => b i (ε i * p.1, δ i * p.2)) i = Skein.band b i := by
  have habs : ∀ t, |δ i * t| = |t| := fun t => by
    rcases hδ i with h | h <;> rw [h] <;> simp
  ext x
  constructor
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(ε i * s, δ i * t), ⟨mem_univ _, abs_le.1 (by rw [habs]; exact abs_le.2 ht)⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    refine ⟨(ε i * s, δ i * t), ⟨mem_univ _, abs_le.1 (by rw [habs]; exact abs_le.2 ht)⟩, ?_⟩
    have h1 : ε i * (ε i * s) = s := by
      rcases hε i with h | h <;> rw [h] <;> ring
    have h2 : δ i * (δ i * t) = t := by
      rcases hδ i with h | h <;> rw [h] <;> ring
    show b i (ε i * (ε i * s), δ i * (δ i * t)) = b i (s, t)
    rw [h1, h2]

/-- **The three annuli across the bridge.**  Let `g ≥ 2`, let `U` be an open subset of `ℝ³`
containing the closed handlebody and let `0 < η ≤ 1/(100g)`.  Every framed link `N` of `U` which
is the lift to the upper sheet of the three round annuli `v₁`, `v₁'` about the hole `0` and `v₂`
about the hole `1` is isotopic to a framed link `K`, swept out by three bands `β 0`, `β 1`,
`β 2`, which crosses the chart of the bridge arm in three straight strips of half-width `η`.  In
the chart coordinates `(Y, W, X)` the three bands run at constant speed, for the lengthwise
parameter `x` with `|x| ≤ 1/4`, through the points `(2x/(5g), 0, -3/(20g) + ηt)`,
`(2x/(5g), -1/(5g), ηt)` and `(2x/(5g), 0, 3/(20g) + ηt)`, and the part `|Y| ≤ 1/(10g)` of the
chart meets `K` exactly in the three strips `W = 0`, `|X + 3/(20g)| ≤ η`; `W = -1/(5g)`,
`|X| ≤ η`; `W = 0`, `|X - 3/(20g)| ≤ η`.  As a set each band is a planar annulus, lifted and
bent: the image of the star-shaped annulus about the centre of its hole between two curves with
a straight side, under the map which rescales the columns of the plane by the column factor of
the bridge, lifts the plane to the level of the band and bends the central box; and the core
line of each band runs, under the same map, along the middle curve of its annulus: the core
line of the ring band between the two curves. -/
theorem exists_bridge_triple_cores (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪
      holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5))) :
    ∃ (K : FramedLink (𝓡 3) U) (β : Fin 3 → ℝ × ℝ → U), IsBandFamily (𝓡 3) β ∧
      (K : Set U) = bandSet β ∧ N.IsotopicB K ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 0 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, 0, -(3 / (20 * g)) + η * t]) ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 1 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, -(1 / (5 * g)), η * t]) ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 2 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, 0, 3 / (20 * g) + η * t]) ∧
      (∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (10 * g) →
        (bridgeChartSymm g p ∈ Subtype.val '' (K : Set U) ↔
          (p 1 = 0 ∧ |p 2 + 3 / (20 * g)| ≤ η) ∨
          (p 1 = -(1 / (5 * g)) ∧ |p 2| ≤ η) ∨
          (p 1 = 0 ∧ |p 2 - 3 / (20 * g)| ≤ η))) ∧
      (∀ i, Subtype.val '' Skein.band β i =
        (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
          (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
          starAnnulus (tripleCentre g i)
            (bulge (tripleSide i) (tripleInner g i) (tripleNear g η i))
            (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i))) ∧
      ∀ (i : Fin 3) (x : ℝ), ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
        sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
          (ringBand (tripleCentre g i)
            (bulge (tripleSide i) (tripleInner g i) (tripleNear g η i))
            (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i)) (σ, 0),
            tripleLevel g i))) := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  -- the constants in terms of the radius of the holes
  have c1 : 2 / (5 * (g : ℝ)) = 6 / 5 * holeRadius g := by
    unfold holeRadius; field_simp; norm_num
  have c2 : 3 / (20 * (g : ℝ)) = 9 / 20 * holeRadius g := by unfold holeRadius; field_simp; norm_num
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  have c4 : 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hη'
  have hρ3 : holeRadius g ≤ 1 / 6 := by
    have h2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    unfold holeRadius
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the two families of regions
  have hM₁a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤ (fun _ : ℝ => 3 / 2 * holeRadius g) s :=
    fun _ => le_rfl
  have hB : ∀ s, 19 / 10 * holeRadius g ≤
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hM₁b : ∀ s : ℝ, (fun _ : ℝ => 3 / 2 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s => by
    have := hB s
    show 3 / 2 * holeRadius g < _
    linarith
  have hM₂a : ∀ s : ℝ, 3 / 2 * holeRadius g ≤
      bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s := fun s =>
    le_bulge abs_one (by positivity) (by linarith) s
  have hM₂b : ∀ s : ℝ, bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g) s <
      bulge 1 (19 / 10 * holeRadius g) (31 / 10 * holeRadius g) s := fun s =>
    bulge_lt_bulge (by linarith) (by linarith) s
  have hreg₁ := isStarRegion_triple hg (M := fun _ : ℝ => 3 / 2 * holeRadius g) contDiff_const
    (fun _ => rfl) hM₁a hM₁b
  have hreg₂ := isStarRegion_triple hg (contDiff_bulge 1 (3 / 2 * holeRadius g)
    (27 / 10 * holeRadius g)) (bulge_add_one _ _ _) hM₂a hM₂b
  have hΩ₁ := fun i s ρ' h1 h2 => (tripleRegion_mem hg hM₁a hM₁b i s ρ' h1 h2).1
  have hΩ₂ := fun i s ρ' h1 h2 => (tripleRegion_mem hg hM₂a hM₂b i s ρ' h1 h2).1
  have hcol₂ := fun i s ρ' h1 h2 => (tripleRegion_mem hg hM₂a hM₂b i s ρ' h1 h2).2
  have hUs : ∀ w : ℂ, w ∈ sheetRegion g → sheet g 1 w ∈ U := fun w hw =>
    sheetChart_mem_of_abs_le_one hU (p := (w, 1)) hw (by rw [abs_one])
  -- the radii
  have hr₀ := isStarRadii_triple_round hg0 (M := fun _ : ℝ => 3 / 2 * holeRadius g)
    (fun _ => by show 7 / 5 * holeRadius g < 3 / 2 * holeRadius g; linarith)
    (fun _ => by show 3 / 2 * holeRadius g < 8 / 5 * holeRadius g; linarith)
  have hr₁ := isStarRadii_triple_mid hg0 hη hη' (M := fun _ : ℝ => 3 / 2 * holeRadius g)
    (fun _ => by show 7 / 5 * holeRadius g < 3 / 2 * holeRadius g; linarith)
    (fun s => by
      have := le_bulge (e := 1) abs_one (by positivity : (0 : ℝ) ≤ 8 / 5 * holeRadius g)
        (by linarith : 8 / 5 * holeRadius g ≤ 3 * holeRadius g - η) s
      show 3 / 2 * holeRadius g < _
      linarith)
  have hr₁' := isStarRadii_triple_mid hg0 hη hη'
    (M := bulge 1 (3 / 2 * holeRadius g) (27 / 10 * holeRadius g))
    (fun s => by have := hM₂a s; linarith)
    (fun s => bulge_lt_bulge (by linarith) (by linarith) s)
  obtain ⟨hr₂, hfat⟩ := isStarRadii_triple_straight hg0 hη hη'
  -- the chain of links
  rw [← iUnion_starAnnulus_triple hg0] at hN
  obtain ⟨N₁, hN₁⟩ := exists_framedLink_opens_sheet_star hreg₁ hr₁ hΩ₁ (U := U)
    fun i s ρ' h1 h2 => hUs _ (hΩ₁ i s ρ' h1 h2)
  have iso₁ : N.BandIsotopic N₁ := bandIsotopic_sheet_star hreg₁ hr₀ hr₁ hΩ₁
    (fun i s ρ' h1 h2 => hUs _ (hΩ₁ i s ρ' h1 h2)) hN hN₁
  obtain ⟨N₂, hN₂⟩ := exists_framedLink_opens_sheet_star hreg₂ hr₂ hΩ₂ (U := U)
    fun i s ρ' h1 h2 => hUs _ (hΩ₂ i s ρ' h1 h2)
  have iso₂ : N₁.BandIsotopic N₂ := bandIsotopic_sheet_star hreg₂ hr₁' hr₂ hΩ₂
    (fun i s ρ' h1 h2 => hUs _ (hΩ₂ i s ρ' h1 h2)) hN₁ hN₂
  have hℓ : ∀ i, |tripleLevel g i| ≤ 1 := fun i => by
    fin_cases i
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
    · show |1 - 6 / 5 * holeRadius g| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · show |(1 : ℝ)| ≤ 1
      rw [abs_one]
  obtain ⟨K, β, hβ, hK, iso₃, hwin, hdict, hform⟩ := exists_bent_straight_link hg hε hε'
    (κ := 1 / 2) (by norm_num) le_rfl (isColFactor_bridgeFactor hg0) hreg₂ hr₂ hfat hΩ₂ hcol₂ hℓ
    univ (fun i _ => isStraightSide_triple hg0 hη hη' i) (fun i _ => tripleCentre_eq g i)
    (fun i _ => rfl) (fun i _ => rfl) (fun i hi => absurd (mem_univ i) hi) hU hN₂
  -- the bands are run through at constant speed, the third one backwards and turned over
  obtain ⟨φ, hφs, hφpos, hφper, hφwin, -⟩ := SmoothReparam.exists_periodic_eq_on_Icc
    (a := -(1 / 4)) (b := 1 / 4) (c := -(1 / 2)) (d := 1 / 2) contDiff_bridgeParam
    (fun x _ => deriv_bridgeParam_pos x) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [(abs_lt.1 (abs_bridgeParam_lt (-(1 / 4)))).1])
    (by linarith [(abs_lt.1 (abs_bridgeParam_lt (1 / 4))).2])
  have hsg : ∀ i : Fin 3, tripleSide i = 1 ∨ tripleSide i = -1 := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hβ' : IsBandFamily (𝓡 3) fun (i : Fin 3) (p : ℝ × ℝ) =>
      β i (tripleSide i * (φ p.1 + (tripleSide i - 1) / 4), tripleSide i * p.2) :=
    (hβ.mulSigns hsg hsg).comp_lengthwise (ρ := fun i x => φ x + (tripleSide i - 1) / 4)
      (fun i => hφs.add contDiff_const) (fun i x => by rw [hφper]; ring)
      (fun i x => by rw [deriv_add_const]; exact hφpos x)
  have hset : bandSet (fun (i : Fin 3) (p : ℝ × ℝ) =>
      β i (tripleSide i * (φ p.1 + (tripleSide i - 1) / 4), tripleSide i * p.2)) = bandSet β :=
    (bandSet_comp_lengthwise (fun (i : Fin 3) (p : ℝ × ℝ) =>
      β i (tripleSide i * p.1, tripleSide i * p.2)) (ρ := fun i x => φ x + (tripleSide i - 1) / 4)
      (fun i => (hφs.add contDiff_const).continuous) (fun i x => by rw [hφper]; ring)).trans
      (bandSet_mulSigns β hsg hsg)
  have hx4 : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := fun hx => abs_le.1 hx
  have htan : ∀ {x : ℝ}, |x| ≤ 1 / 4 → |Real.tan (2 * Real.pi * bridgeParam x)| ≤ 3 / 20 := by
    intro x hx
    rw [tan_bridgeParam, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    linarith
  refine ⟨K, _, hβ', hK.trans hset.symm, Relation.EqvGen.trans _ _ _ iso₁.isotopic
    (Relation.EqvGen.trans _ _ _ iso₂.isotopic iso₃.isotopic), fun x t hx ht => ?_,
    fun x t hx ht => ?_, fun x t hx ht => ?_, fun p hp hY => ?_, fun i => ?_, fun i x =>
      ⟨tripleSide i * (φ x + (tripleSide i - 1) / 4), ?_⟩⟩
  · have e1 : (tripleSide 0 * (φ x + (tripleSide 0 - 1) / 4), tripleSide 0 * t) =
        (bridgeParam x, t) := by
      rw [hφwin x (hx4 hx)]
      show ((1 : ℝ) * (bridgeParam x + (1 - 1) / 4), (1 : ℝ) * t) = _
      rw [sub_self, zero_div, add_zero, one_mul, one_mul]
    rw [e1, hwin 0 (mem_univ _) (bridgeParam x) t (by
      show 4 / 5 ≤ 1 * Real.cos (2 * Real.pi * bridgeParam x)
      rw [one_mul]
      exact cos_bridgeParam hx) (htan hx) ht, tan_bridgeParam, c1, c2]
    congr 1
    ext j
    fin_cases j
    · show 2 * holeRadius g * 1 * (3 / 5 * x) = 6 / 5 * holeRadius g * x
      ring
    · show 1 / 2 * ((1 : ℝ) - 1) = 0
      ring
    · show 1 * ((51 / 20 * holeRadius g - η + (51 / 20 * holeRadius g + η)) / 2 +
        t * ((51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η)) / 2) -
          3 * holeRadius g) = -(9 / 20 * holeRadius g) + η * t
      ring
  · have e1 : (tripleSide 1 * (φ x + (tripleSide 1 - 1) / 4), tripleSide 1 * t) =
        (bridgeParam x, t) := by
      rw [hφwin x (hx4 hx)]
      show ((1 : ℝ) * (bridgeParam x + (1 - 1) / 4), (1 : ℝ) * t) = _
      rw [sub_self, zero_div, add_zero, one_mul, one_mul]
    rw [e1, hwin 1 (mem_univ _) (bridgeParam x) t (by
      show 4 / 5 ≤ 1 * Real.cos (2 * Real.pi * bridgeParam x)
      rw [one_mul]
      exact cos_bridgeParam hx) (htan hx) ht, tan_bridgeParam, c1, c4]
    congr 1
    ext j
    fin_cases j
    · show 2 * holeRadius g * 1 * (3 / 5 * x) = 6 / 5 * holeRadius g * x
      ring
    · show 1 / 2 * (1 - 6 / 5 * holeRadius g - 1) = -(3 / 5 * holeRadius g)
      ring
    · show 1 * ((3 * holeRadius g - η + (3 * holeRadius g + η)) / 2 +
        t * ((3 * holeRadius g + η - (3 * holeRadius g - η)) / 2) - 3 * holeRadius g) = η * t
      ring
  · have e1 : (tripleSide 2 * (φ x + (tripleSide 2 - 1) / 4), tripleSide 2 * t) =
        (1 / 2 + -bridgeParam x, -t) := by
      rw [hφwin x (hx4 hx)]
      show ((-1 : ℝ) * (bridgeParam x + (-1 - 1) / 4), (-1 : ℝ) * t) = _
      refine Prod.ext ?_ ?_
      · show (-1 : ℝ) * (bridgeParam x + (-1 - 1) / 4) = 1 / 2 + -bridgeParam x
        ring
      · show (-1 : ℝ) * t = -t
        ring
    have hang : 2 * Real.pi * (1 / 2 + -bridgeParam x) =
        -(2 * Real.pi * bridgeParam x) + Real.pi := by ring
    have hcos : Real.cos (2 * Real.pi * (1 / 2 + -bridgeParam x)) =
        -Real.cos (2 * Real.pi * bridgeParam x) := by
      rw [hang, Real.cos_add_pi, Real.cos_neg]
    have htan' : Real.tan (2 * Real.pi * (1 / 2 + -bridgeParam x)) =
        -Real.tan (2 * Real.pi * bridgeParam x) := by
      rw [hang, Real.tan_periodic, Real.tan_neg]
    rw [e1, hwin 2 (mem_univ _) (1 / 2 + -bridgeParam x) (-t) (by
      show 4 / 5 ≤ -1 * Real.cos (2 * Real.pi * (1 / 2 + -bridgeParam x))
      rw [hcos]
      linarith [cos_bridgeParam hx]) (by rw [htan', abs_neg]; exact htan hx)
      (by rw [abs_neg]; exact ht), htan', tan_bridgeParam, c1, c2]
    congr 1
    ext j
    fin_cases j
    · show 2 * holeRadius g * -1 * -(3 / 5 * x) = 6 / 5 * holeRadius g * x
      ring
    · show 1 / 2 * ((1 : ℝ) - 1) = 0
      ring
    · show -1 * ((51 / 20 * holeRadius g - η + (51 / 20 * holeRadius g + η)) / 2 +
        -t * ((51 / 20 * holeRadius g + η - (51 / 20 * holeRadius g - η)) / 2) -
          3 * holeRadius g) = 9 / 20 * holeRadius g + η * t
      ring
  · rw [hdict p hp hY, c2, c4]
    constructor
    · rintro ⟨i, -, h1, h2, h3⟩
      fin_cases i
      · refine Or.inl ⟨?_, ?_⟩
        · rw [h1]
          show 1 / 2 * ((1 : ℝ) - 1) = 0
          ring
        · have h2' : 51 / 20 * holeRadius g - η ≤ 1 * p 2 + 3 * holeRadius g := h2
          have h3' : 1 * p 2 + 3 * holeRadius g ≤ 51 / 20 * holeRadius g + η := h3
          rw [abs_le]
          constructor <;> linarith
      · refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [h1]
          show 1 / 2 * (1 - 6 / 5 * holeRadius g - 1) = -(3 / 5 * holeRadius g)
          ring
        · have h2' : 3 * holeRadius g - η ≤ 1 * p 2 + 3 * holeRadius g := h2
          have h3' : 1 * p 2 + 3 * holeRadius g ≤ 3 * holeRadius g + η := h3
          rw [abs_le]
          constructor <;> linarith
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [h1]
          show 1 / 2 * ((1 : ℝ) - 1) = 0
          ring
        · have h2' : 51 / 20 * holeRadius g - η ≤ -1 * p 2 + 3 * holeRadius g := h2
          have h3' : -1 * p 2 + 3 * holeRadius g ≤ 51 / 20 * holeRadius g + η := h3
          rw [abs_le]
          constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨h3, h4⟩ := abs_le.1 h2
        refine ⟨0, mem_univ _, ?_, ?_, ?_⟩
        · rw [h1]
          show (0 : ℝ) = 1 / 2 * ((1 : ℝ) - 1)
          ring
        · show 51 / 20 * holeRadius g - η ≤ 1 * p 2 + 3 * holeRadius g
          linarith
        · show 1 * p 2 + 3 * holeRadius g ≤ 51 / 20 * holeRadius g + η
          linarith
      · obtain ⟨h3, h4⟩ := abs_le.1 h2
        refine ⟨1, mem_univ _, ?_, ?_, ?_⟩
        · rw [h1]
          show -(3 / 5 * holeRadius g) = 1 / 2 * (1 - 6 / 5 * holeRadius g - 1)
          ring
        · show 3 * holeRadius g - η ≤ 1 * p 2 + 3 * holeRadius g
          linarith
        · show 1 * p 2 + 3 * holeRadius g ≤ 3 * holeRadius g + η
          linarith
      · obtain ⟨h3, h4⟩ := abs_le.1 h2
        refine ⟨2, mem_univ _, ?_, ?_, ?_⟩
        · rw [h1]
          show (0 : ℝ) = 1 / 2 * ((1 : ℝ) - 1)
          ring
        · show 51 / 20 * holeRadius g - η ≤ -1 * p 2 + 3 * holeRadius g
          linarith
        · show -1 * p 2 + 3 * holeRadius g ≤ 51 / 20 * holeRadius g + η
          linarith
  · have hb1 : Skein.band (fun (i : Fin 3) (p : ℝ × ℝ) =>
        β i (tripleSide i * (φ p.1 + (tripleSide i - 1) / 4), tripleSide i * p.2)) i =
        Skein.band β i :=
      (band_comp_lengthwise (fun (i : Fin 3) (p : ℝ × ℝ) =>
        β i (tripleSide i * p.1, tripleSide i * p.2)) (ρ := fun i x => φ x + (tripleSide i - 1) / 4)
        (fun i => (hφs.add contDiff_const).continuous) (fun i x => by rw [hφper]; ring) i).trans
        (band_mulSigns β hsg hsg i)
    have hb2 := band_ringBand (c := tripleCentre g) hr₂.lt i
    rw [hb1, ← hb2]
    unfold Skein.band
    rw [image_image, image_image]
    exact image_congr fun p _ => hform i p
  · show (β i (tripleSide i * (φ x + (tripleSide i - 1) / 4), tripleSide i * 0) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [mul_zero]
    exact hform i _

/-- **The three annuli across the bridge.**  Let `g ≥ 2`, let `U` be an open subset of `ℝ³`
containing the closed handlebody and let `0 < η ≤ 1/(100g)`.  Every framed link `N` of `U` which
is the lift to the upper sheet of the three round annuli `v₁`, `v₁'` about the hole `0` and `v₂`
about the hole `1` is isotopic to a framed link `K`, swept out by three bands `β 0`, `β 1`,
`β 2`, which crosses the chart of the bridge arm in three straight strips of half-width `η`:
the statement of `Surface.StandardModel.exists_bridge_triple_cores` without the core lines of the
bands. -/
theorem exists_bridge_triple (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / (100 * g))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N : FramedLink (𝓡 3) U}
    (hN : Subtype.val '' (N : Set U) = sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪
      holeAnnulus g 0 (8 / 5) (9 / 5) ∪ holeAnnulus g 1 (6 / 5) (7 / 5))) :
    ∃ (K : FramedLink (𝓡 3) U) (β : Fin 3 → ℝ × ℝ → U), IsBandFamily (𝓡 3) β ∧
      (K : Set U) = bandSet β ∧ N.IsotopicB K ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 0 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, 0, -(3 / (20 * g)) + η * t]) ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 1 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, -(1 / (5 * g)), η * t]) ∧
      (∀ x t : ℝ, |x| ≤ 1 / 4 → |t| ≤ 1 → (β 2 (x, t) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[2 / (5 * g) * x, 0, 3 / (20 * g) + η * t]) ∧
      (∀ p ∈ twistBall (1 / (9 * g)) (4 + ε), |p 0| ≤ 1 / (10 * g) →
        (bridgeChartSymm g p ∈ Subtype.val '' (K : Set U) ↔
          (p 1 = 0 ∧ |p 2 + 3 / (20 * g)| ≤ η) ∨
          (p 1 = -(1 / (5 * g)) ∧ |p 2| ≤ η) ∨
          (p 1 = 0 ∧ |p 2 - 3 / (20 * g)| ≤ η))) ∧
      ∀ i, Subtype.val '' Skein.band β i =
        (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
          (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
          starAnnulus (tripleCentre g i)
            (bulge (tripleSide i) (tripleInner g i) (tripleNear g η i))
            (bulge (tripleSide i) (tripleOuter g i) (tripleFar g η i)) := by
  obtain ⟨K, β, hβ, hK, iso, win0, win1, win2, hdict, hplane, -⟩ :=
    exists_bridge_triple_cores hg hε hε' hη hη' hU hN
  exact ⟨K, β, hβ, hK, iso, win0, win1, win2, hdict, hplane⟩

end Surface.StandardModel
