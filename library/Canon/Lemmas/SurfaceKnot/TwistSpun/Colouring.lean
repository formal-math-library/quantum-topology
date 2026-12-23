/-
The colourings of a model of the twist-spun trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.SideValue

/-!
# The colours of a colouring of a model

A colouring of a model by the dihedral quandle of order three is fixed by two numbers: at the
parameters `(φ, t)` it is `c + d * sideShift ε (φ, t)`.

## Main definitions

* `SurfaceKnot.TwistSpun.IsModel.colourPair`: the two numbers.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.colour_sheetPoint`: the colours.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace Quandles

namespace SurfaceKnot.TwistSpun

/-- An element of the dihedral quandle as a number. -/
def toNumber (x : Quandle.Dihedral 3) : ZMod 3 := x

/-- A number as an element of the dihedral quandle. -/
def ofNumber (x : ZMod 3) : Quandle.Dihedral 3 := x

theorem toNumber_ofNumber (x : ZMod 3) : toNumber (ofNumber x) = x := rfl

theorem toNumber_injective : Function.Injective toNumber := fun _ _ h => h

theorem toNumber_act (x y : Quandle.Dihedral 3) :
    toNumber (x ◃ y) = -toNumber x - toNumber y := by
  have h : ∀ a b : ZMod 3, 2 * a - b = -a - b := by decide
  exact h x y

/-! ### Curves in the plane with one velocity -/

/-- Two curves that leave a point with one velocity are joined by segments off the lower decker
set if every such curve leaves it at once. -/
theorem IsConstNear.eventually_eq_of_deriv {X : Type*} {F : ℝ × ℝ → X} (hF : IsConstNear F)
    {p : ℝ × ℝ} {γ δ : ℝ → ℝ × ℝ} {x : ℝ × ℝ} (hγ : HasDerivAt γ x 0) (hδ : HasDerivAt δ x 0)
    (hγ0 : γ 0 = p) (hδ0 : δ 0 = p)
    (hout : ∀ η : ℝ → ℝ × ℝ, η 0 = p → HasDerivAt η x 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), η s ∉ lowerSet) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), F (γ s) = F (δ s) := by
  classical
  set bad : ℝ → Prop := fun s => ∃ l ∈ Icc (0 : ℝ) 1, δ s + l • (γ s - δ s) ∈ lowerSet
  set l : ℝ → ℝ := fun s => if h : bad s then h.choose else 0
  have hl : ∀ s, l s ∈ Icc (0 : ℝ) 1 := fun s => by
    simp only [l]
    split_ifs with h
    · exact h.choose_spec.1
    · exact ⟨le_rfl, zero_le_one⟩
  have hd : HasDerivAt (fun s => δ s + l s • (γ s - δ s)) x 0 := by
    have h0 : HasDerivAt (fun s => l s • (γ s - δ s)) 0 0 := by
      have hsub : HasDerivAt (fun s => γ s - δ s) 0 0 := (hγ.sub hδ).congr_deriv (sub_self x)
      rw [hasDerivAt_iff_isLittleO] at hsub ⊢
      simp only [hγ0, hδ0, sub_self, smul_zero, sub_zero] at hsub ⊢
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)).trans_isLittleO hsub
      rw [norm_smul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith [(hl s).1], (hl s).2⟩)
    exact (hδ.add h0).congr_deriv (add_zero x)
  filter_upwards [hout _ (by simp [hγ0, hδ0]) hd] with s hs
  have hgood : ¬ bad s := fun h => hs (by simp only [l, dif_pos h]; exact h.choose_spec.2)
  simp only [bad, not_exists, not_and] at hgood
  refine hF.eq_of_isPreconnected (S := (fun r : ℝ => δ s + r • (γ s - δ s)) '' Icc (0 : ℝ) 1)
    (isPreconnected_Icc.image _ (by fun_prop)) ?_ ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩
  rintro _ ⟨r, hr, rfl⟩
  exact hgood r hr

theorem polarAngle_injective {s t : ℝ} (h : polarAngle s = polarAngle t) : s = t := by
  simp only [polarAngle] at h
  nlinarith [pi_pos]

theorem polarAngle_mem_Icc {t : ℝ} (ht : |t| ≤ 64 / 3) : polarAngle t ∈ Icc 0 π := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp only [polarAngle]
  constructor <;> nlinarith [pi_pos]

/-- The parameter `t` is known from the point of the sphere. -/
theorem eq_of_sheetPoint_eq {p q : ℝ × ℝ} (hp : |p.2| ≤ 64 / 3) (hq : |q.2| ≤ 64 / 3)
    (h : sheetPoint p = sheetPoint q) : p.2 = q.2 := by
  have h0 := congrArg (fun u : S2 => (u : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [sheetPoint, spherePoint] at h0
  exact polarAngle_injective (injOn_cos (polarAngle_mem_Icc hp) (polarAngle_mem_Icc hq) h0)

/-- The parameters cover the sphere. -/
theorem exists_sheetPoint (a : S2) : ∃ q : ℝ × ℝ, |q.2| ≤ 64 / 3 ∧ sheetPoint q = a := by
  obtain ⟨u, hu⟩ := a
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one] at hu
  simp [Fin.sum_univ_three] at hu
  set v := arccos (-u 0)
  have hu0 : -1 ≤ -u 0 ∧ -u 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  have hc : cos v = -u 0 := cos_arccos hu0.1 hu0.2
  have hv0 := arccos_nonneg (-u 0)
  have hv1 := arccos_le_pi (-u 0)
  have hs : sin v = √(u 1 ^ 2 + u 2 ^ 2) := by
    rw [sin_arccos]
    congr 1
    linarith [neg_sq (u 0)]
  obtain ⟨θ, h1, h2⟩ : ∃ θ, sin v * cos θ = u 1 ∧ sin v * sin θ = u 2 := by
    refine ⟨Complex.arg ⟨u 1, u 2⟩, ?_, ?_⟩ <;> rw [hs]
    · rw [show √(u 1 ^ 2 + u 2 ^ 2) = ‖(⟨u 1, u 2⟩ : ℂ)‖ by
        rw [Complex.norm_def, Complex.normSq_mk]; ring_nf]
      simp [Complex.norm_mul_cos_arg (⟨u 1, u 2⟩ : ℂ)]
    · rw [show √(u 1 ^ 2 + u 2 ^ 2) = ‖(⟨u 1, u 2⟩ : ℂ)‖ by
        rw [Complex.norm_def, Complex.normSq_mk]; ring_nf]
      simp [Complex.norm_mul_sin_arg (⟨u 1, u 2⟩ : ℂ)]
  refine ⟨(2 * θ, (6 * v / π - 3) * 64 / 9), ?_, Subtype.ext ?_⟩
  · have e1 : 6 * v / π ≤ 6 := (div_le_iff₀ pi_pos).2 (by linarith)
    have e2 : 0 ≤ 6 * v / π := by positivity
    rw [abs_le]
    constructor <;> simp only <;> linarith
  · have e : polarAngle ((6 * v / π - 3) * 64 / 9) = v := by
      simp only [polarAngle]; field_simp; ring
    ext i
    fin_cases i <;> simp [sheetPoint, spherePoint, e, hc, h1, h2]

theorem isBelow_add_period {φ t w : ℝ} (k : ℤ) :
    IsBelow (φ + k * (4 * π)) t w ↔ IsBelow φ t w := by
  simp only [IsBelow, (turned_add_period φ _ k).1, (turned_add_period φ _ k).2]

theorem sideShift_add_period (ε φ t : ℝ) (k : ℤ) :
    sideShift ε (φ + k * (4 * π), t) = sideShift ε (φ, t) := by
  have hn : turnsPlus (φ + k * (4 * π), t) = turnsPlus (φ, t) + 2 * k ∧
      turnsMinus (φ + k * (4 * π), t) = turnsMinus (φ, t) + 2 * k := by
    simp only [turnsPlus, turnsMinus]
    constructor <;> rw [← Int.floor_add_intCast] <;> congr 1 <;> push_cast <;> field_simp <;> ring
  simp only [sideShift, sideCount, isBelow_add_period, hn.1, hn.2,
    show ∀ n a : ℤ, n + 2 * k - a = n - a + 2 * k from fun n a => by ring, shiftOfTurns_add]
  congr! 4 <;> simp only [isBelow_add_period]

namespace IsModel

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

theorem mem_overPoints_iff (h : IsModel L ε) {φ t : ℝ} (ht : |t| < 7) {b} :
    b ∈ L.overPoints (sheetPoint (φ, t)) ↔ ∃ w, IsBelow φ t w ∧ b = sheetPoint (φ, w) := by
  constructor
  · rintro ⟨hs, hh⟩
    obtain ⟨w, hw, rfl, eX, eY⟩ := h.exists_of_shadow_eq ht hs
    rw [h.height_sheetPoint (q := (φ, t)) ht.le, h.height_sheetPoint (q := (φ, w)) hw.le] at hh
    exact ⟨w, ⟨eX.symm, eY.symm, by linarith⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hne : t ≠ w := fun e => lt_irrefl _ (e ▸ hw.2.2)
    have hw2 := (chord_of_turnedY_eq hne hw.1 hw.2.1).2.1
    refine ⟨?_, ?_⟩
    · rw [h.shadow_sheetPoint (q := (φ, t)) ht.le, h.shadow_sheetPoint (q := (φ, w)) (by simp; linarith),
        sheetShadow_eq_iff]
      exact ⟨⟨0, by simp⟩, hw.1.symm, hw.2.1.symm⟩
    · rw [h.height_sheetPoint (q := (φ, t)) ht.le, h.height_sheetPoint (q := (φ, w)) (by simp; linarith)]
      linarith [hw.2.2]

theorem mem_underPoints_iff (h : IsModel L ε) {φ t : ℝ} (ht : |t| ≤ 64 / 3) :
    sheetPoint (φ, t) ∈ L.underPoints ↔ ∃ w, IsBelow φ t w := by
  rcases lt_or_ge |t| 7 with h7 | h7
  · simp only [underPoints, Set.mem_ofPred_eq, Set.Nonempty, h.mem_overPoints_iff h7]
    exact ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨_, w, hw, rfl⟩⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨b, hb, hh⟩
      have := (h.outer (sheetPoint (φ, t)) fun q hq e => by
        have := eq_of_sheetPoint_eq (by linarith : |q.2| ≤ 64 / 3) (q := (φ, t)) ht e
        simp only at this
        rw [this] at hq
        linarith).2 b hb
      rw [this] at hh
      exact lt_irrefl _ hh
    · rintro ⟨w, hw⟩
      have := (isBelow_iff.1 hw).1
      linarith [abs_le.2 this]

theorem notMem_underPoints (h : IsModel L ε) {q : ℝ × ℝ} (hq : q ∉ lowerSet)
    (ht : |q.2| ≤ 64 / 3) : sheetPoint q ∉ L.underPoints := fun hu =>
  hq (mem_lowerSet_iff.2 (Or.inl ((h.mem_underPoints_iff (φ := q.1) ht).1 hu)))

/-- The parameter cut off at the poles. -/
def clampPoint (q : ℝ × ℝ) : ℝ × ℝ := (q.1, max (-(64 / 3)) (min (64 / 3) q.2))

theorem abs_clampPoint (q : ℝ × ℝ) : |(clampPoint q).2| ≤ 64 / 3 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clampPoint_of_le {q : ℝ × ℝ} (h : |q.2| ≤ 64 / 3) : clampPoint q = q := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [clampPoint, h1, h2]

theorem notMem_lowerSet_clampPoint {q : ℝ × ℝ} (hq : q ∉ lowerSet) : clampPoint q ∉ lowerSet := by
  by_cases h : |q.2| ≤ 64 / 3
  · rwa [clampPoint_of_le h]
  · intro hc
    have := abs_le.2 hc.1
    rcases lt_abs.1 (not_le.1 h) with h' | h' <;>
      simp [clampPoint, h'.le, (show -(64 / 3 : ℝ) ≤ 64 / 3 by norm_num)] at this ⊢
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 64 / 3)] at this
      norm_num at this
    · rw [min_eq_right (by linarith), max_eq_left (by linarith),
        abs_of_neg (by norm_num : -(64 / 3 : ℝ) < 0)] at this
      norm_num at this

/-- The colour at the parameters. -/
def colourAt (C : L.Colouring (Quandle.Dihedral 3)) (q : ℝ × ℝ) : ZMod 3 :=
  toNumber (C.colour (sheetPoint (clampPoint q)))

theorem isConstNear_colourAt (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3)) :
    IsConstNear (colourAt C) := fun q hq => by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isClosed_lowerSet.isOpen_compl.mem_nhds hq)
  have hcont : Continuous fun p => sheetPoint (clampPoint p) :=
    contMDiff_sheetPoint.continuous.comp (by unfold clampPoint; fun_prop)
  set S := (fun p => sheetPoint (clampPoint p)) '' Metric.ball q r
  have hS : IsPreconnected S :=
    ((convex_ball q r).isPreconnected).image _ hcont.continuousOn
  have hsub : S ⊆ L.underPointsᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    exact h.notMem_underPoints (notMem_lowerSet_clampPoint (hball hp)) (abs_clampPoint p)
  filter_upwards [Metric.ball_mem_nhds q hr] with p hp
  have hq' : sheetPoint (clampPoint q) ∈ S := ⟨q, Metric.mem_ball_self hr, rfl⟩
  exact congrArg toNumber
    (C.colour_sheet _ (hsub hq') _ (hS.subset_connectedComponentIn hq' hsub ⟨p, hp, rfl⟩))

/-- The inner product of a normal above with a moved tangent vector is a positive multiple of
`ε * crossRate`. -/
theorem exists_inner_eq (h : IsModel L ε) {φ t w : ℝ} (ht : |t| < 7) (hw : IsBelow φ t w) :
    ∃ c > 0, ∀ x, ⟪L.normal (sheetPoint (φ, w)),
      L.shadowDeriv (sheetPoint (φ, t)) (chartDeriv sheetPoint (φ, t) x)⟫ =
        c * (ε * crossRate φ t w x) := by
  have hne : t ≠ w := fun e => lt_irrefl _ (e ▸ hw.2.2)
  have hw2 := (chord_of_turnedY_eq hne hw.1 hw.2.1).2.1
  obtain ⟨c, hc, e⟩ := h.exists_normal (q := (φ, w)) (by simp; linarith)
  refine ⟨c * (spinRadius (φ, t) / 131072), mul_pos hc (div_pos (spinRadius_pos _) (by norm_num)),
    fun x => ?_⟩
  rw [e, h.shadowDeriv_sheetPoint (q := (φ, t)) ht, inner_smul_left, inner_sheetNormal hw.2.1]
  simp only [crossRate, conj_trivial]
  ring

theorem eventually_colour_negative (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3))
    {φ t : ℝ} (hb : ∃ w, IsBelow φ t w) {x : ℝ × ℝ}
    (hneg : ∀ w, IsBelow φ t w → ε * crossRate φ t w x < 0) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (φ, t) ∧ HasDerivAt γ x 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), colourAt C (γ s) = toNumber (C.colour (sheetPoint (φ, t))) := by
  obtain ⟨w₀, hw₀⟩ := hb
  have ht : |t| ≤ 2 := abs_le.2 (isBelow_iff.1 hw₀).1
  obtain ⟨γ, hγ0, hγ, hnear⟩ := exists_curve_nearby (contMDiff_sheetPoint (φ, t))
    (injective_chartDeriv_sheetPoint (q := (φ, t)) (by simp; linarith)) x
  refine ⟨γ, hγ0, hγ, ?_⟩
  have hv : ∀ b ∈ L.overPoints (sheetPoint (φ, t)), ⟪L.normal b,
      L.shadowDeriv (sheetPoint (φ, t)) (chartDeriv sheetPoint (φ, t) x)⟫ < 0 := by
    intro b hb
    obtain ⟨w, hw, rfl⟩ := (h.mem_overPoints_iff (by linarith)).1 hb
    obtain ⟨c, hc, e⟩ := h.exists_inner_eq (by linarith) hw
    rw [e]
    exact mul_neg_of_pos_of_neg hc (hneg w hw)
  have hu : sheetPoint (φ, t) ∈ L.underPoints :=
    (h.mem_underPoints_iff (by linarith)).2 ⟨w₀, hw₀⟩
  filter_upwards [C.colour_negative _ hu _ hv, nhdsWithin_le_nhds hnear,
    ((continuous_snd.tendsto _).comp (tendsto_of_hasDerivAt hγ0 hγ)).eventually
      ((continuous_abs.tendsto t).eventually (eventually_le_nhds (show |t| < 3 by linarith)))]
    with s hs hs' hs''
  rw [colourAt, clampPoint_of_le (by simp at hs''; linarith), ← hs', hs]

theorem eventually_colour_positive (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3))
    {φ t w : ℝ} (hw : IsBelow φ t w) (huniq : ∀ z, IsBelow φ t z → z = w) {x : ℝ × ℝ}
    (hpos : 0 < ε * crossRate φ t w x) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (φ, t) ∧ HasDerivAt γ x 0 ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), colourAt C (γ s) =
        -toNumber (C.colour (sheetPoint (φ, w))) - toNumber (C.colour (sheetPoint (φ, t))) := by
  have ht : |t| ≤ 2 := abs_le.2 (isBelow_iff.1 hw).1
  obtain ⟨γ, hγ0, hγ, hnear⟩ := exists_curve_nearby (contMDiff_sheetPoint (φ, t))
    (injective_chartDeriv_sheetPoint (q := (φ, t)) (by simp; linarith)) x
  refine ⟨γ, hγ0, hγ, ?_⟩
  have hover : L.overPoints (sheetPoint (φ, t)) = {sheetPoint (φ, w)} := by
    ext b
    rw [h.mem_overPoints_iff (by linarith), Set.mem_singleton_iff]
    exact ⟨fun ⟨z, hz, e⟩ => by rw [e, huniq z hz], fun e => ⟨w, hw, e⟩⟩
  obtain ⟨c, hc, e⟩ := h.exists_inner_eq (by linarith) hw
  filter_upwards [C.colour_positive _ _ hover _ (by rw [e]; exact mul_pos hc hpos),
    nhdsWithin_le_nhds hnear,
    ((continuous_snd.tendsto _).comp (tendsto_of_hasDerivAt hγ0 hγ)).eventually
      ((continuous_abs.tendsto t).eventually (eventually_le_nhds (show |t| < 3 by linarith)))]
    with s hs hs' hs''
  rw [colourAt, clampPoint_of_le (by simp at hs''; linarith), ← hs', hs, toNumber_act]

theorem vertical_cases (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3)) {φ t w : ℝ}
    (hw : IsBelow φ t w) (huniq : ∀ z, IsBelow φ t z → z = w)
    (hX : deriv trefoilX w ≠ 0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), colourAt C (φ + σ * s, t) =
      if ε * crossRate φ t w (σ, 0) < 0 then toNumber (C.colour (sheetPoint (φ, t)))
      else -toNumber (C.colour (sheetPoint (φ, w))) - toNumber (C.colour (sheetPoint (φ, t))) := by
  have hrate : ε * crossRate φ t w (σ, 0) ≠ 0 := by
    simp only [crossRate, zero_mul, add_zero]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero hX ?_))
    · rcases h.sign with r | r <;> rw [r] <;> norm_num
    · rcases hσ with r | r <;> rw [r] <;> norm_num
    · linarith [hw.2.2]
  have hline : HasDerivAt (fun s : ℝ => ((φ + σ * s, t) : ℝ × ℝ)) (σ, 0) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_add φ).congr_deriv (mul_one σ)).prodMk
      (hasDerivAt_const _ _)
  have hline0 : ((φ + σ * 0, t) : ℝ × ℝ) = (φ, t) := by simp
  have hout : ∀ η : ℝ → ℝ × ℝ, η 0 = (φ, t) → HasDerivAt η (σ, 0) 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), η s ∉ lowerSet := by
    intro η η0 hη
    rcases lt_or_gt_of_ne hrate with hn | hp
    · exact (eventually_sideShift h.sign ⟨w, hw⟩ (fun z hz => by rw [huniq z hz]; exact hn)
        η0 hη).mono fun s hs => hs.1
    · refine (eventually_sideShift (ε := -ε) ?_ ⟨w, hw⟩ (fun z hz => by
        rw [huniq z hz]; linarith) η0 hη).mono fun s hs => hs.1
      rcases h.sign with r | r <;> simp [r]
  rcases lt_or_gt_of_ne hrate with hn | hp
  · obtain ⟨γ, hγ0, hγ, hcol⟩ := h.eventually_colour_negative C ⟨w, hw⟩
      (x := (σ, 0)) fun z hz => by rw [huniq z hz]; exact hn
    filter_upwards [hcol, (h.isConstNear_colourAt C).eventually_eq_of_deriv hline hγ hline0 hγ0 hout]
      with s hs hs'
    rw [if_pos hn, hs', hs]
  · obtain ⟨γ, hγ0, hγ, hcol⟩ := h.eventually_colour_positive C hw huniq hp
    filter_upwards [hcol, (h.isConstNear_colourAt C).eventually_eq_of_deriv hline hγ hline0 hγ0 hout]
      with s hs hs'
    rw [if_neg hp.not_gt, hs', hs]

theorem obeysRule_colourAt (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3)) :
    ObeysRule (colourAt C) := by
  intro φ t w hw hc
  have hI : t ∈ Ioo (-2 : ℝ) 2 := by
    have ht := (isBelow_iff.1 hw).1
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩ <;> rintro rfl <;>
      norm_num [cubic] at hc
  have huniq : ∀ z, IsBelow φ t z → z = w := fun z hz => by
    by_contra hne
    obtain ⟨-, -, -, -, -, -, h1, -⟩ := triple_condition (φ := φ)
      (fun e => lt_irrefl _ (e ▸ hw.2.2)) (fun e => lt_irrefl _ (e ▸ hz.2.2)) (Ne.symm hne)
      hw.1 hz.1 hw.2.1 hz.2.1
    linarith
  have hX := deriv_trefoilX_over_ne_zero hI hw
  filter_upwards [h.vertical_cases C hw huniq hX (-1) (Or.inr rfl),
    h.vertical_cases C hw huniq hX 1 (Or.inl rfl)] with s hs hs'
  rw [show φ - s = φ + -1 * s by ring, hs, show φ + s = φ + 1 * s by ring, hs', colourAt,
    clampPoint_of_le (q := (φ, w)) (by
      simp; linarith [(chord_of_turnedY_eq (fun e => lt_irrefl _ (e ▸ hw.2.2)) hw.1 hw.2.1).2.1])]
  have hz : ε * crossRate φ t w (-1, 0) = -(ε * crossRate φ t w (1, 0)) := by
    simp only [crossRate]; ring
  have hne : ε * crossRate φ t w (1, 0) ≠ 0 := by
    simp only [crossRate, zero_mul, add_zero, one_mul]
    exact mul_ne_zero (by rcases h.sign with r | r <;> rw [r] <;> norm_num)
      (mul_ne_zero hX (by linarith [hw.2.2]))
  rw [hz]
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [if_neg (by linarith), if_pos hn]; ring
  · rw [if_pos (by linarith), if_neg hp.not_gt]; ring

/-- The two numbers of a colouring. -/
def colourPair (C : L.Colouring (Quandle.Dihedral 3)) : ZMod 3 × ZMod 3 :=
  (colourAt C (0, -3), colourAt C (2 * π, -√3) - colourAt C (0, -3))

theorem colourAt_eq (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3)) {q : ℝ × ℝ}
    (hq : q ∉ lowerSet) :
    colourAt C q = (colourPair C).1 + (colourPair C).2 * colourShift q :=
  eq_add_mul_colourShift (h.isConstNear_colourAt C) (h.obeysRule_colourAt C) hq

/-- Near a branch point the standard colouring is constant. -/
theorem eventually_colourShift_branch {φ t : ℝ} (hl : (φ, t) ∈ lowerSet)
    (hb : ∀ w, ¬ IsBelow φ t w) :
    (t = 1 ∨ t = -1) ∧ ∀ᶠ q in 𝓝 ((φ, t) : ℝ × ℝ), colourShift q = colourShift (φ, t) := by
  rcases mem_lowerSet_iff.1 hl with ⟨w, hw⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd hw (hb w)
  · exact ⟨Or.inl rfl, eventually_colourShift_one fun k e =>
      hb _ (isBelow_of_minus (by norm_num) (by norm_num) e)⟩
  · exact ⟨Or.inr rfl, eventually_colourShift_neg_one fun k e =>
      hb _ (isBelow_of_plus (by norm_num) (by norm_num) e)⟩

/-- **The colours of a colouring.** -/
theorem colour_sheetPoint (h : IsModel L ε) (C : L.Colouring (Quandle.Dihedral 3)) {q : ℝ × ℝ}
    (hq : |q.2| ≤ 64 / 3) : toNumber (C.colour (sheetPoint q)) =
      (colourPair C).1 + (colourPair C).2 * sideShift ε q := by
  obtain ⟨φ, t⟩ := q
  simp only at hq
  by_cases hb : ∃ w, IsBelow φ t w
  · obtain ⟨x, hx⟩ := exists_negative_direction h.sign hb
    obtain ⟨γ, hγ0, hγ, hcol⟩ := h.eventually_colour_negative C hb hx
    obtain ⟨s, hs, hl, hk⟩ := (hcol.and (eventually_sideShift h.sign hb hx hγ0 hγ)).exists
    rw [← hs, h.colourAt_eq C hl, hk]
  push Not at hb
  rw [sideShift_eq_colourShift (q := (φ, t)) hb]
  by_cases hl : (φ, t) ∈ lowerSet
  swap
  · rw [← h.colourAt_eq C hl, colourAt, clampPoint_of_le (q := (φ, t)) hq]
  obtain ⟨ht, hκ⟩ := eventually_colourShift_branch hl hb
  have hline : Tendsto (fun r : ℝ => ((φ + r, t) : ℝ × ℝ)) (𝓝 0) (𝓝 (φ, t)) := by
    simpa using ((continuous_const.add continuous_id).prodMk continuous_const).tendsto
      (f := fun r : ℝ => ((φ + r, t) : ℝ × ℝ)) 0
  have hnot : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → (φ + r, t) ∉ lowerSet := by
    rcases mem_lowerSet_iff.1 hl with ⟨w, hw⟩ | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · exact absurd hw (hb w)
    · have hoff : sin (φ - chordAngle (thirdRight 1)) ≠ 0 := fun h' =>
        not_both (t := 1) (by norm_num) (by norm_num [cubic]) hs h'
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 pi_pos) pi_pos,
        ((continuous_sin.comp ((continuous_const.add continuous_id).sub
          (continuous_const (y := chordAngle (thirdRight 1))))).continuousAt.eventually_ne
            (show (fun r : ℝ => sin (φ + r - chordAngle (thirdRight 1))) 0 ≠ 0 by simpa using hoff))]
        with r hr hr' hr0
      rintro ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · simp only [show φ + r - chordAngle (thirdLeft 1) = r + (φ - chordAngle (thirdLeft 1)) by ring,
          sin_add, hs, mul_zero, add_zero] at h1
        rcases mul_eq_zero.1 h1 with h1 | h1
        · exact hr0 ((sin_eq_zero_iff_of_lt_of_lt hr.1 hr.2).1 h1)
        · have := sin_sq_add_cos_sq (φ - chordAngle (thirdLeft 1))
          rw [hs, h1] at this
          norm_num at this
      · exact hr' h1
    · have hoff : sin (φ - chordAngle (thirdLeft (-1))) ≠ 0 := fun h' =>
        not_both (t := -1) (by norm_num) (by norm_num [cubic]) h' hs
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 pi_pos) pi_pos,
        ((continuous_sin.comp ((continuous_const.add continuous_id).sub
          (continuous_const (y := chordAngle (thirdLeft (-1)))))).continuousAt.eventually_ne
            (show (fun r : ℝ => sin (φ + r - chordAngle (thirdLeft (-1)))) 0 ≠ 0 by simpa using hoff))]
        with r hr hr' hr0
      rintro ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · exact hr' h1
      · simp only [show φ + r - chordAngle (thirdRight (-1)) =
          r + (φ - chordAngle (thirdRight (-1))) by ring, sin_add, hs, mul_zero, add_zero] at h1
        rcases mul_eq_zero.1 h1 with h1 | h1
        · exact hr0 ((sin_eq_zero_iff_of_lt_of_lt hr.1 hr.2).1 h1)
        · have := sin_sq_add_cos_sq (φ - chordAngle (thirdRight (-1)))
          rw [hs, h1] at this
          norm_num at this
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (hnot.and (hline.eventually hκ))
  set r := r₀ / 2
  have hr : 0 < r ∧ r < r₀ := ⟨by positivity, by simp only [r]; linarith⟩
  set S := (fun s : ℝ => sheetPoint (φ + s, t)) '' Icc 0 r
  have hsub : S ⊆ L.underPointsᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hu
    rcases eq_or_ne s 0 with rfl | hs0
    · obtain ⟨w, hw⟩ := (h.mem_underPoints_iff hq).1 (by simpa using hu)
      exact hb w hw
    · exact h.notMem_underPoints ((hball (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).1 hs0) hq hu
  have hS : IsPreconnected S := isPreconnected_Icc.image _
    (contMDiff_sheetPoint.continuous.comp (by fun_prop)).continuousOn
  have h0 : sheetPoint (φ, t) ∈ S := ⟨0, ⟨le_rfl, hr.1.le⟩, by simp⟩
  have heq := C.colour_sheet _ (hsub h0) _ (hS.subset_connectedComponentIn h0 hsub
    ⟨r, ⟨hr.1.le, le_rfl⟩, rfl⟩)
  obtain ⟨h1, h2⟩ := hball (y := r) (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2)
  rw [← heq, ← h2, ← h.colourAt_eq C (h1 hr.1.ne'), colourAt,
    clampPoint_of_le (q := (φ + r, t)) hq]

end IsModel

end SurfaceKnot.TwistSpun
