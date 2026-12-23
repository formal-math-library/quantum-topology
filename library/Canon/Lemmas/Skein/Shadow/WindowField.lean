/-
The field of the thin bands at a straight crossing: constant on the two windows.
-/
import Canon.Lemmas.Skein.Shadow.StraightAt
import Canon.Lemmas.Skein.Shadow.FieldBand

/-!
# The window field at a straight crossing

Let `b` be a diagram upstairs which is straight at a crossing (`Skein.Shadow.IsStraightAt`): near
the two points of the crossing the shadows of the cores are straight lines with the velocities
`u` and `v`.  This file constructs the horizontal fields along which the bands of the diagram
are replaced by thin straight bands (`Skein.Shadow.fieldBand`): smooth fields with period `1`
which leave the shadows of the cores to the same side as the bands of the diagram and which, on
a window about each of the two points of the crossing, are constant, plus or minus the velocity
of the other core.  Away from the windows the field is the shadow of the derivative of the band
across its core; the two are joined by periodic plateau functions.

## Main definitions and results

* `Skein.Shadow.plateauWave`: the smooth plateau with period `1` which is `1` within `r` of the
  integers and `0` at distance at least `2 r` from them.
* `Skein.Shadow.mul_pos_of_continuous_of_ne_zero`: a continuous real function without zeros has
  a constant sign.
* `Skein.Shadow.shadow_coreVel_of_straight`: where the shadow of a core is a straight line, the
  shadow of its velocity is the velocity of the line.
* `Skein.Shadow.IsStraightAt.window_disjoint`: at a straight self-crossing the two windows of
  parameters are disjoint modulo the integers.
* `Skein.Shadow.IsStraightAt.exists_windowField`: the field.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

/-! ### The periodic plateau -/

/-- The periodic plateau of radius `r`: a smooth function with period `1` which is `1` within
`r` of the integers and `0` at distance at least `2 r` from them. -/
def plateauWave (r x : ℝ) : ℝ :=
  Real.smoothTransition (2 - ((x - round x) / r) ^ 2)

/-- The plateau is nonnegative. -/
theorem plateauWave_nonneg (r x : ℝ) : 0 ≤ plateauWave r x :=
  Real.smoothTransition.nonneg _

/-- The plateau is at most `1`. -/
theorem plateauWave_le_one (r x : ℝ) : plateauWave r x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The plateau has period `1`. -/
theorem plateauWave_add_int (r x : ℝ) (k : ℤ) : plateauWave r (x + k) = plateauWave r x := by
  unfold plateauWave
  rw [round_add_intCast]
  push_cast
  ring_nf

/-- The plateau is `1` within `r` of an integer. -/
theorem plateauWave_eq_one {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) {x : ℝ} {k : ℤ}
    (h : |x - k| ≤ r) : plateauWave r x = 1 := by
  have hk : round x = k := round_eq_of_abs_sub_lt (lt_of_le_of_lt h hr')
  unfold plateauWave
  rw [hk]
  apply Real.smoothTransition.one_of_one_le
  have h1 : ((x - k) / r) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), ← sq_abs (x - k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

/-- The plateau vanishes at distance at least `2 r` from the integers. -/
theorem plateauWave_eq_zero {r : ℝ} (hr : 0 < r) {x : ℝ} (h : 2 * r ≤ |x - round x|) :
    plateauWave r x = 0 := by
  unfold plateauWave
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 4 ≤ ((x - round x) / r) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), ← sq_abs (x - round x)]
    nlinarith [abs_nonneg (x - round x)]
  linarith

/-- Where the plateau does not vanish the distance to the integers is less than `2 r`. -/
theorem abs_sub_round_lt_of_plateauWave_ne_zero {r : ℝ} (hr : 0 < r) {x : ℝ}
    (h : plateauWave r x ≠ 0) : |x - round x| < 2 * r := by
  by_contra hcon
  exact h (plateauWave_eq_zero hr (not_lt.1 hcon))

/-- The plateau of radius less than `1/4` is smooth. -/
theorem contDiff_plateauWave {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    ContDiff ℝ ∞ (plateauWave r) := by
  have key := contDiff_glue_round (n := ∞) (c := fun x : ℝ => x) continuous_id
    (f := fun (k : ℤ) (x : ℝ) => Real.smoothTransition (2 - ((x - k) / r) ^ 2))
    (fun k => Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const r).pow 2))) ?_
  · exact key
  · intro k y hy
    have hy' : y = k + 1 / 2 := hy
    have hev : ∀ᶠ z : ℝ in 𝓝 y, |z - ((k : ℝ) + 1 / 2)| < 1 / 2 - 2 * r := by
      have hcont : ContinuousAt (fun z : ℝ => |z - (k + 1 / 2)|) y :=
        (continuousAt_id.sub continuousAt_const).abs
      have h0 : |y - (k + 1 / 2)| < 1 / 2 - 2 * r := by
        rw [hy']
        simp only [sub_self, abs_zero]
        linarith
      exact hcont.eventually_lt continuousAt_const h0
    filter_upwards [hev] with z hz
    have hz' := abs_lt.1 hz
    show Real.smoothTransition (2 - ((z - k) / r) ^ 2) =
      Real.smoothTransition (2 - ((z - ((k + 1 : ℤ) : ℝ)) / r) ^ 2)
    have hsq : ∀ a : ℝ, 2 * r ≤ |a| → 2 - (a / r) ^ 2 ≤ 0 := by
      intro a ha
      have h1 : 4 ≤ (a / r) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity), ← sq_abs a]
        nlinarith [abs_nonneg a]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos (hsq _ ?_),
      Real.smoothTransition.zero_of_nonpos (hsq _ ?_)]
    · push_cast
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith

/-! ### Signs, integer shifts and straight windows -/

/-- A continuous real function without zeros has a constant sign. -/
theorem mul_pos_of_continuous_of_ne_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0)
    (t t' : ℝ) : 0 < g t * g t' := by
  by_contra hcon
  have hmem : (0 : ℝ) ∈ uIcc (g t) (g t') := by
    rw [mem_uIcc]
    rcases lt_or_gt_of_ne (h0 t) with h | h
    · rcases lt_or_gt_of_ne (h0 t') with h' | h'
      · exact absurd (mul_pos_of_neg_of_neg h h') hcon
      · exact Or.inl ⟨h.le, h'.le⟩
    · rcases lt_or_gt_of_ne (h0 t') with h' | h'
      · exact Or.inr ⟨h'.le, h.le⟩
      · exact absurd (mul_pos h h') hcon
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg.continuousOn hmem
  exact h0 x hx

section Cores

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A band modulo the lattice moves by an element of the lattice when its lengthwise parameter
moves by an integer. -/
theorem IsBandFamilyMod.add_int_sub_mem (hb : IsBandFamilyMod gridLattice b) (i : Fin n)
    (s t : ℝ) (k : ℤ) : b i (s + k, t) - b i (s, t) ∈ gridLattice := by
  have hπ := RibbonGrid.isLatticeCover_torusCover
  rw [← hπ.2.2.2]
  exact apply_add_int_of_periodic (f := fun p => RibbonGrid.torusCover (b i p))
    (fun s t => (hπ.2.2.2 _ _).2 (hb.2.1 i s t)) k s t

/-- The velocity of the core of a band modulo the lattice is unchanged when the parameter moves
by an integer. -/
theorem coreVel_add_int (hb : IsBandFamilyMod gridLattice b) (i : Fin n) (s : ℝ) (k : ℤ) :
    coreVel b i (s + k) = coreVel b i s := by
  have h : Function.Periodic (coreVel b i) 1 :=
    RibbonGrid.isLatticeCover_torusCover.coreVel_add_one hb.isBandGermMod i
  simpa using h.int_mul k s

/-- The derivative across the core of a band modulo the lattice is unchanged when the parameter
moves by an integer. -/
theorem coreField_add_int (hb : IsBandFamilyMod gridLattice b) (i : Fin n) (s : ℝ) (k : ℤ) :
    coreField b i (s + k) = coreField b i s := by
  have h : Function.Periodic (coreField b i) 1 :=
    RibbonGrid.isLatticeCover_torusCover.coreField_add_one hb.isBandGermMod i
  simpa using h.int_mul k s

/-- Where the shadow of a core is a straight line the shadow of its velocity is the velocity of
the line. -/
theorem shadow_coreVel_of_straight {i : Fin n} (hsm : ContDiff ℝ ∞ (b i)) {s₀ ρ : ℝ}
    {x₀ u : ℝ × ℝ} (h : ∀ τ, |τ| ≤ ρ → shadow (b i (s₀ + τ, 0)) = x₀ + τ • u) {τ : ℝ}
    (hτ : |τ| < ρ) : shadow (coreVel b i (s₀ + τ)) = u := by
  have h1 : HasDerivAt (fun r : ℝ => b i (r, 0)) (coreVel b i (s₀ + τ)) (s₀ + τ) :=
    hasDerivAt_core hsm (s₀ + τ)
  have h2 : HasDerivAt (fun r : ℝ => b i (s₀ + r, 0)) (coreVel b i (s₀ + τ)) τ :=
    h1.comp_const_add s₀ τ
  have h3 : HasDerivAt (fun r : ℝ => shadow (b i (s₀ + r, 0)))
      (shadow (coreVel b i (s₀ + τ))) τ := shadow.hasFDerivAt.comp_hasDerivAt τ h2
  have h4 : HasDerivAt (fun r : ℝ => x₀ + r • u) u τ := by
    simpa using ((hasDerivAt_id τ).smul_const u).const_add x₀
  have hev : (fun r : ℝ => x₀ + r • u) =ᶠ[𝓝 τ] fun r : ℝ => shadow (b i (s₀ + r, 0)) := by
    have hopen : IsOpen {r : ℝ | |r| < ρ} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hτ] with r hr
    exact (h r (le_of_lt hr)).symm
  exact (h3.congr_of_eventuallyEq hev).unique h4

/-- At a straight self-crossing the two windows of the parameters of the core are disjoint
modulo the integers. -/
theorem IsStraightAt.window_disjoint (hb : IsBandFamilyMod gridLattice b) {i₁ i₂ : Fin n}
    {s₁ s₂ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ × ℝ} {ρ : ℝ}
    (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ) (hi : i₁ = i₂) {s : ℝ} {k k' : ℤ}
    (h₁ : |s - s₁ - k| ≤ ρ) (h₂ : |s - s₂ - k'| ≤ ρ) : False := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = s - s₁ - k := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ, τ' = s - s₂ - k' := ⟨_, rfl⟩
  rw [← hτ] at h₁
  rw [← hτ'] at h₂
  obtain ⟨m₁, m₂, hsec⟩ := hst.second
  have e1 := hst.first τ h₁
  have e2 := hsec τ' h₂
  have hmem : b i₁ (s₁ + τ, 0) - b i₂ (s₂ + τ', 0) ∈ gridLattice := by
    rw [hi]
    have e : s₁ + τ = s₂ + τ' + ((k' - k : ℤ) : ℝ) := by
      rw [hτ, hτ']
      push_cast
      ring
    rw [e]
    exact IsBandFamilyMod.add_int_sub_mem hb _ _ _ _
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := (sub_mem_gridLattice_iff.1 hmem).1
  rw [shadow_apply, shadow_apply, Prod.ext_iff] at e1 e2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have hinj := hst.injOn !₂[τ, 0, 0] !₂[0, τ', 0] (by simpa using h₁) (by simp [hst.pos.le])
    (by simp [hst.pos.le]) (by simpa using h₂)
    ⟨⟨a + m₁, by
      rw [skewChart_apply, skewChart_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linarith [e1.1, e2.1, ha]⟩, ⟨c + m₂, by
      rw [skewChart_apply, skewChart_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linarith [e1.2, e2.2, hc]⟩⟩
  have h0 : τ = 0 := by simpa using hinj.1
  have h0' : τ' = 0 := by simpa using hinj.2.symm
  rw [h0, h0', add_zero, add_zero] at hmem
  exact hst.height (sub_mem_gridLattice_iff.1 hmem).2

end Cores

/-- If `x z` and `y z` are positive, so is `x y`. -/
theorem mul_pos_of_mul_pos_of_mul_pos {x y z : ℝ} (h1 : 0 < x * z) (h2 : 0 < y * z) :
    0 < x * y := by
  have hz : z ≠ 0 := fun h => by
    rw [h, mul_zero] at h1
    exact lt_irrefl _ h1
  have h3 : 0 < x * y * (z * z) := by nlinarith [mul_pos h1 h2]
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hz)).1 h3

/-- **The field of the thin bands.**  For a diagram which is straight at a crossing there are
smooth periodic fields of vectors of the plane along the cores, leaving the shadows of the cores
to the same side as the bands of the diagram, bounded in the coordinates of the basis `u`, `v`,
and constant near the two points of the crossing: plus or minus the velocity of the other
core. -/
theorem IsStraightAt.exists_windowField {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) {i₁ i₂ : Fin n}
    {s₁ s₂ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ × ℝ} {ρ : ℝ}
    (hst : IsStraightAt b i₁ i₂ s₁ s₂ q₀ u v ρ) :
    ∃ (W : Fin n → ℝ → ℝ × ℝ) (e₁ e₂ ρ' K : ℝ), 0 < ρ' ∧ ρ' ≤ ρ ∧ |e₁| = 1 ∧ |e₂| = 1 ∧
      (∀ i, ContDiff ℝ ∞ (W i)) ∧ (∀ i s, W i (s + 1) = W i s) ∧
      (∀ i s, 0 < det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (W i s) *
        det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (shadow (fderiv ℝ (b i) (s, 0) (0, 1)))) ∧
      (∀ τ, |τ| ≤ ρ' → W i₁ (s₁ + τ) = e₁ • v) ∧ (∀ τ, |τ| ≤ ρ' → W i₂ (s₂ + τ) = e₂ • u) ∧
      ∀ i s, ∃ a c : ℝ, |a| ≤ K ∧ |c| ≤ K ∧ W i s = a • u + c • v := by
  classical
  have hB := hb.isBandFamilyMod
  have hρ := hst.pos
  have hd := hst.det_ne
  -- the determinant of the band along its cores has a constant sign
  obtain ⟨D, hD⟩ : ∃ D : Fin n → ℝ → ℝ,
      D = fun i s => det (shadow (coreVel b i s)) (shadow (coreField b i s)) := ⟨_, rfl⟩
  have hDne : ∀ i s, D i s ≠ 0 := fun i s => by
    rw [hD]
    exact hb.flat i s
  have hDc : ∀ i, Continuous (D i) := by
    intro i
    have h1 : Continuous fun s => shadow (coreVel b i s) :=
      shadow.continuous.comp (contDiff_coreVel (hB.1 i)).continuous
    have h2 : Continuous fun s => shadow (coreField b i s) :=
      shadow.continuous.comp (contDiff_coreField (hB.1 i)).continuous
    rw [hD]
    simp only [det]
    exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
      ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
  have hDsign : ∀ i s s', 0 < D i s * D i s' := fun i s s' =>
    mul_pos_of_continuous_of_ne_zero (hDc i) (hDne i) s s'
  -- the radius of the windows
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (ρ / 2) (1 / 8) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (by positivity) (by norm_num)
  have hr2 : 2 * r ≤ ρ := by
    have := min_le_left (ρ / 2) (1 / 8 : ℝ)
    rw [hr]
    linarith
  have hr8 : r ≤ 1 / 8 := by
    rw [hr]
    exact min_le_right _ _
  -- the signs
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = if 0 < det u v * D i₁ s₁ then 1 else -1 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ℝ, e₂ = if 0 < det u v * D i₂ s₂ then -1 else 1 := ⟨_, rfl⟩
  have he₁abs : |e₁| = 1 := by
    rw [he₁]
    split_ifs <;> simp
  have he₂abs : |e₂| = 1 := by
    rw [he₂]
    split_ifs <;> simp
  have he₁pos : 0 < e₁ * det u v * D i₁ s₁ := by
    rw [he₁]
    split_ifs with h
    · simpa [mul_assoc] using h
    · have : det u v * D i₁ s₁ < 0 :=
        lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hd (hDne i₁ s₁))
      linarith
  have he₂pos : 0 < -(e₂ * det u v) * D i₂ s₂ := by
    rw [he₂]
    split_ifs with h
    · linarith
    · have : det u v * D i₂ s₂ < 0 :=
        lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero hd (hDne i₂ s₂))
      linarith
  -- the plateaus of the two windows
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : Fin n → ℝ → ℝ,
      c₁ = fun i s => if i = i₁ then plateauWave r (s - s₁) else 0 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : Fin n → ℝ → ℝ,
      c₂ = fun i s => if i = i₂ then plateauWave r (s - s₂) else 0 := ⟨_, rfl⟩
  have hplat : ∀ s₀ : ℝ, ContDiff ℝ ∞ fun s : ℝ => plateauWave r (s - s₀) := fun s₀ =>
    (contDiff_plateauWave hr0 (by linarith)).comp (contDiff_id.sub contDiff_const)
  have hplatper : ∀ s₀ s : ℝ, plateauWave r (s + 1 - s₀) = plateauWave r (s - s₀) := by
    intro s₀ s
    have := plateauWave_add_int r (s - s₀) 1
    rw [← this]
    congr 1
    push_cast
    ring
  have hc₁sm : ∀ i, ContDiff ℝ ∞ (c₁ i) := by
    intro i
    rw [hc₁]
    by_cases hi : i = i₁
    · simpa [hi] using hplat s₁
    · simpa [hi] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  have hc₂sm : ∀ i, ContDiff ℝ ∞ (c₂ i) := by
    intro i
    rw [hc₂]
    by_cases hi : i = i₂
    · simpa [hi] using hplat s₂
    · simpa [hi] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  have hc₁per : ∀ i s, c₁ i (s + 1) = c₁ i s := by
    intro i s
    rw [hc₁]
    simp only [hplatper]
  have hc₂per : ∀ i s, c₂ i (s + 1) = c₂ i s := by
    intro i s
    rw [hc₂]
    simp only [hplatper]
  have hc₁0 : ∀ i s, 0 ≤ c₁ i s := by
    intro i s
    rw [hc₁]
    by_cases hi : i = i₁
    · simpa [hi] using plateauWave_nonneg r (s - s₁)
    · simp [hi]
  have hc₁1 : ∀ i s, c₁ i s ≤ 1 := by
    intro i s
    rw [hc₁]
    by_cases hi : i = i₁
    · simpa [hi] using plateauWave_le_one r (s - s₁)
    · simp [hi]
  have hc₂0 : ∀ i s, 0 ≤ c₂ i s := by
    intro i s
    rw [hc₂]
    by_cases hi : i = i₂
    · simpa [hi] using plateauWave_nonneg r (s - s₂)
    · simp [hi]
  have hc₂1 : ∀ i s, c₂ i s ≤ 1 := by
    intro i s
    rw [hc₂]
    by_cases hi : i = i₂
    · simpa [hi] using plateauWave_le_one r (s - s₂)
    · simp [hi]
  have hsupp₁ : ∀ i s, c₁ i s ≠ 0 → i = i₁ ∧ |s - s₁ - round (s - s₁)| < 2 * r := by
    intro i s h
    rw [hc₁] at h
    by_cases hi : i = i₁
    · refine ⟨hi, abs_sub_round_lt_of_plateauWave_ne_zero hr0 ?_⟩
      simpa [hi] using h
    · exact absurd (by simp [hi]) h
  have hsupp₂ : ∀ i s, c₂ i s ≠ 0 → i = i₂ ∧ |s - s₂ - round (s - s₂)| < 2 * r := by
    intro i s h
    rw [hc₂] at h
    by_cases hi : i = i₂
    · refine ⟨hi, abs_sub_round_lt_of_plateauWave_ne_zero hr0 ?_⟩
      simpa [hi] using h
    · exact absurd (by simp [hi]) h
  have hnot : ∀ i s, c₁ i s ≠ 0 → c₂ i s = 0 := by
    intro i s h1
    by_contra h2
    obtain ⟨hi1, hw1⟩ := hsupp₁ i s h1
    obtain ⟨hi2, hw2⟩ := hsupp₂ i s h2
    exact hst.window_disjoint hB (hi1.symm.trans hi2) (hw1.le.trans hr2) (hw2.le.trans hr2)
  have hone₁ : ∀ τ, |τ| ≤ r → c₁ i₁ (s₁ + τ) = 1 := by
    intro τ hτ
    rw [hc₁]
    simp only [if_true, add_sub_cancel_left]
    exact plateauWave_eq_one hr0 (by linarith) (k := 0) (by simpa using hτ)
  have hone₂ : ∀ τ, |τ| ≤ r → c₂ i₂ (s₂ + τ) = 1 := by
    intro τ hτ
    rw [hc₂]
    simp only [if_true, add_sub_cancel_left]
    exact plateauWave_eq_one hr0 (by linarith) (k := 0) (by simpa using hτ)
  -- the velocities of the shadows on the windows
  obtain ⟨m₁, m₂, hsec⟩ := hst.second
  have hvel₁ : ∀ s, |s - s₁ - round (s - s₁)| < 2 * r → shadow (coreVel b i₁ s) = u := by
    intro s hs
    have e : s = s₁ + (s - s₁ - round (s - s₁)) + round (s - s₁) := by ring
    rw [e, coreVel_add_int hB]
    exact shadow_coreVel_of_straight (hB.1 i₁) hst.first (lt_of_lt_of_le hs hr2)
  have hvel₂ : ∀ s, |s - s₂ - round (s - s₂)| < 2 * r → shadow (coreVel b i₂ s) = v := by
    intro s hs
    have e : s = s₂ + (s - s₂ - round (s - s₂)) + round (s - s₂) := by ring
    rw [e, coreVel_add_int hB]
    refine shadow_coreVel_of_straight (x₀ := shadow q₀ + ((m₁ : ℝ), (m₂ : ℝ))) (hB.1 i₂)
      (fun τ hτ => ?_) (lt_of_lt_of_le hs hr2)
    rw [hsec τ hτ]
    abel
  -- the field
  obtain ⟨W, hW⟩ : ∃ W : Fin n → ℝ → ℝ × ℝ, W = fun i s =>
      (1 - c₁ i s - c₂ i s) • shadow (coreField b i s) + c₁ i s • (e₁ • v) +
        c₂ i s • (e₂ • u) := ⟨_, rfl⟩
  have hdetW : ∀ i s, det (shadow (coreVel b i s)) (W i s) =
      (1 - c₁ i s - c₂ i s) * D i s + c₁ i s * (e₁ * det (shadow (coreVel b i s)) v) +
        c₂ i s * (e₂ * det (shadow (coreVel b i s)) u) := by
    intro i s
    rw [hW, hD]
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hWsm : ∀ i, ContDiff ℝ ∞ (W i) := by
    intro i
    have hN : ContDiff ℝ ∞ fun s => shadow (coreField b i s) :=
      shadow.contDiff.comp (contDiff_coreField (hB.1 i))
    rw [hW]
    exact ((((contDiff_const.sub (hc₁sm i)).sub (hc₂sm i)).smul hN).add
      ((hc₁sm i).smul contDiff_const)).add ((hc₂sm i).smul contDiff_const)
  have hWper : ∀ i s, W i (s + 1) = W i s := by
    intro i s
    rw [hW]
    simp only [hc₁per, hc₂per]
    rw [RibbonGrid.isLatticeCover_torusCover.coreField_add_one hB.isBandGermMod]
  have hside₁ : ∀ s, c₁ i₁ s ≠ 0 →
      0 < det (shadow (coreVel b i₁ s)) (W i₁ s) * D i₁ s := by
    intro s h1
    obtain ⟨-, hw1⟩ := hsupp₁ i₁ s h1
    rw [hdetW, hnot i₁ s h1, hvel₁ s hw1]
    have hpos : 0 < e₁ * det u v * D i₁ s :=
      mul_pos_of_mul_pos_of_mul_pos he₁pos (hDsign i₁ s s₁)
    have t1 := mul_nonneg (sub_nonneg.2 (hc₁1 i₁ s)) (mul_self_nonneg (D i₁ s))
    have t2 := mul_pos (lt_of_le_of_ne (hc₁0 i₁ s) (Ne.symm h1)) hpos
    have key : ((1 - c₁ i₁ s - 0) * D i₁ s + c₁ i₁ s * (e₁ * det u v) + 0 * (e₂ * det u u)) *
        D i₁ s = (1 - c₁ i₁ s) * (D i₁ s * D i₁ s) + c₁ i₁ s * (e₁ * det u v * D i₁ s) := by
      ring
    rw [key]
    exact add_pos_of_nonneg_of_pos t1 t2
  have hside₂ : ∀ s, c₂ i₂ s ≠ 0 → c₁ i₂ s = 0 →
      0 < det (shadow (coreVel b i₂ s)) (W i₂ s) * D i₂ s := by
    intro s h2 h1
    obtain ⟨-, hw2⟩ := hsupp₂ i₂ s h2
    rw [hdetW, h1, hvel₂ s hw2]
    have hdvu : det v u = -det u v := by
      simp only [det]
      ring
    have hpos : 0 < -(e₂ * det u v) * D i₂ s :=
      mul_pos_of_mul_pos_of_mul_pos he₂pos (hDsign i₂ s s₂)
    have t1 := mul_nonneg (sub_nonneg.2 (hc₂1 i₂ s)) (mul_self_nonneg (D i₂ s))
    have t2 := mul_pos (lt_of_le_of_ne (hc₂0 i₂ s) (Ne.symm h2)) hpos
    have key : ((1 - 0 - c₂ i₂ s) * D i₂ s + 0 * (e₁ * det v v) + c₂ i₂ s * (e₂ * det v u)) *
        D i₂ s = (1 - c₂ i₂ s) * (D i₂ s * D i₂ s) +
          c₂ i₂ s * (-(e₂ * det u v) * D i₂ s) := by
      rw [hdvu]
      ring
    rw [key]
    exact add_pos_of_nonneg_of_pos t1 t2
  have hside : ∀ i s, 0 < det (shadow (coreVel b i s)) (W i s) * D i s := by
    intro i s
    by_cases h1 : c₁ i s = 0
    · by_cases h2 : c₂ i s = 0
      · rw [hdetW, h1, h2]
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_self_pos.2 (hDne i s)
      · have hi2 := (hsupp₂ i s h2).1
        rw [hi2] at h1 h2 ⊢
        exact hside₂ s h2 h1
    · have hi1 := (hsupp₁ i s h1).1
      rw [hi1] at h1 ⊢
      exact hside₁ s h1
  -- the coordinates of the field in the basis `u`, `v` are bounded
  have hWint : ∀ i s (k : ℤ), W i (s + k) = W i s := by
    intro i s k
    have h : Function.Periodic (W i) 1 := hWper i
    simpa using h.int_mul k s
  have hcoord : ∀ x : ℝ × ℝ, x = (det x v / det u v) • u + (det u x / det u v) • v := by
    intro x
    have hd' : u.1 * v.2 - u.2 * v.1 ≠ 0 := hd
    ext
    · simp only [det, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']
      ring
    · simp only [det, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']
      ring
  have hbound : ∀ i, ∃ K : ℝ, ∀ s,
      |det (W i s) v / det u v| ≤ K ∧ |det u (W i s) / det u v| ≤ K := by
    intro i
    have hWc : Continuous (W i) := (hWsm i).continuous
    have hf : Continuous fun s : ℝ =>
        ((det (W i s) v / det u v, det u (W i s) / det u v) : ℝ × ℝ) := by
      simp only [det]
      exact ((((continuous_fst.comp hWc).mul continuous_const).sub
        ((continuous_snd.comp hWc).mul continuous_const)).div_const _).prodMk
        (((continuous_const.mul (continuous_snd.comp hWc)).sub
          (continuous_const.mul (continuous_fst.comp hWc))).div_const _)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨C, fun s => ?_⟩
    have hs : W i s = W i (Int.fract s) := by
      have := hWint i (Int.fract s) ⌊s⌋
      rwa [Int.fract_add_floor] at this
    have hmem : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have h1 := hC _ hmem
    rw [hs]
    exact ⟨(norm_fst_le _).trans h1, (norm_snd_le _).trans h1⟩
  choose K hK using hbound
  have hK0 : ∀ i, 0 ≤ K i := fun i => (abs_nonneg _).trans (hK i 0).1
  refine ⟨W, e₁, e₂, r, ∑ i, K i, hr0, by linarith, he₁abs, he₂abs, hWsm, hWper, ?_, ?_, ?_, ?_⟩
  · intro i s
    have := hside i s
    rwa [hD] at this
  · intro τ hτ
    have h1 := hone₁ τ hτ
    have h2 : c₂ i₁ (s₁ + τ) = 0 := hnot _ _ (by rw [h1]; exact one_ne_zero)
    rw [hW]
    simp only [h1, h2]
    simp
  · intro τ hτ
    have h2 := hone₂ τ hτ
    have h1 : c₁ i₂ (s₂ + τ) = 0 := by
      by_contra h
      have := hnot _ _ h
      rw [h2] at this
      exact one_ne_zero this
    rw [hW]
    simp only [h1, h2]
    simp
  · intro i s
    have hle : K i ≤ ∑ j, K j :=
      Finset.single_le_sum (fun j _ => hK0 j) (Finset.mem_univ i)
    exact ⟨_, _, (hK i s).1.trans hle, (hK i s).2.trans hle, hcoord (W i s)⟩

end Shadow

end Skein
