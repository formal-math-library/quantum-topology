/-
The knots over the bent curves of a passing part.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Meeting

/-!
# The knots over the bent curves

The bent curves have nonvanishing velocity.  Two of their branches are tangent only where the two
passing parts rest and the bend has slope zero, and three meet only at a row crossing both parts,
always with displacement zero.  So at all but finitely many displacements the curve is in general
position.  Levels that separate the parts at the meetings lift the curves to knots.

* `LowDimensionalTopology.GridPicture.bentCurve`: the curve.
* `LowDimensionalTopology.GridPicture.passEvents`: the displacements with a tangency or a triple point.
* `LowDimensionalTopology.GridPicture.isGeneric_bentCurve`: general position at the other displacements.
* `LowDimensionalTopology.GridPicture.IsHeightApart`, `exists_bentLink`: the knots.
-/

open Real Set Grid.RoundStair

open scoped Real ContDiff Manifold

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- The bent closed curve. -/
def bentCurve (n : ℕ) (c : ℝ) (a b : ℤ → ℝ) (q₀ : ℤ) (g : ℝ → ℝ) (T s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[bentX n c a b q₀ g T (s / (π / n)), stair b (shift c (s / (π / n) + 1))]

/-- The two parameters rest on the vertical parts of the classes of `i` and `j`. -/
def IsTouch (n : ℕ) (c : ℝ) (b : ℤ → ℝ) (i j : ℤ) (τ σ : ℝ) : Prop :=
  ∃ q p, (n : ℤ) ∣ q - i ∧ (n : ℤ) ∣ p - j ∧ τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1) ∧
    σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1) ∧ 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q| ∧
    3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)| ∧
    3 / 4 ≤ |stair b (shift c (σ + 1)) - b p| ∧ 3 / 4 ≤ |stair b (shift c (σ + 1)) - b (p + 1)|

/-- The rows of horizontal segments crossing both passing parts. -/
def passRows (a b : ℤ → ℝ) (q₀ q₁ : ℤ) : Set ℝ :=
  {y | ∃ p, y = b (p + 1) ∧ Crosses a b q₀ p ∧ Crosses a b q₁ p}

/-- The critical heights of the bend between the ends of both parts. -/
def passCrit (b : ℤ → ℝ) (g : ℝ → ℝ) (q₀ q₁ : ℤ) : Set ℝ :=
  {y | deriv g y = 0 ∧ Strictly y (b q₀) (b (q₀ + 1)) ∧ Strictly y (b q₁) (b (q₁ + 1))}

/-- The displacements at which the bent curve is not in general position. -/
def passEvents (a b : ℤ → ℝ) (g : ℝ → ℝ) (q₀ q₁ : ℤ) : Set ℝ :=
  (fun y => -g y) '' (passRows a b q₀ q₁ ∪ passCrit b g q₀ q₁)

variable {n : ℕ} {K c T τ σ : ℝ} {a b : ℤ → ℝ} {g : ℝ → ℝ} {q₀ q₁ q p i j : ℤ}

/-- The derivative of the bent curve, from those of its two coordinates. -/
theorem hasDerivAt_bentCurve {X Y s : ℝ}
    (hX : HasDerivAt (bentX n c a b q₀ g T) X (s / (π / n)))
    (hY : HasDerivAt (fun t => stair b (shift c (t + 1))) Y (s / (π / n))) :
    HasDerivAt (bentCurve n c a b q₀ g T) !₂[X * (π / n)⁻¹, Y * (π / n)⁻¹] s := by
  have e : HasDerivAt (fun t : ℝ => t / (π / n)) (π / n)⁻¹ s := by
    simpa using (hasDerivAt_id s).div_const (π / n)
  have hv : HasDerivAt
      (fun t => ![bentX n c a b q₀ g T (t / (π / n)), stair b (shift c (t / (π / n) + 1))])
      ![X * (π / n)⁻¹, Y * (π / n)⁻¹] s := hasDerivAt_pi.2 fun l => by
    fin_cases l
    exacts [hX.comp s e, hY.comp (h₂ := fun u => stair b (shift c (u + 1))) s e]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hv

/-- The velocity does not vanish. -/
theorem IsPassing.exists_velocity (h : IsPassing n K a b q₀ q₁) (hgs : ContDiff ℝ ∞ g)
    (hgb : ∀ τ, |g (stair b τ)| ≤ 1 / 2)
    (hT : |T| ≤ 3 / 2) (hc : IsSmall K c) (hc' : 0 < c) (τ : ℝ) :
    ∃ X Y, HasDerivAt (bentX n c a b q₀ g T) X τ ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) Y τ ∧ (X ≠ 0 ∨ Y ≠ 0) := by
  set y := stair b (shift c (τ + 1))
  have hd : |T + g y| ≤ 2 := abs_disp_le hT hgb τ
  have hD := (((contDiff_stair (pass n a q₀ (T + g y))).differentiable (by simp)) _).hasDerivAt.comp
    τ (hasDerivAt_shift c τ)
  have hY := ((((contDiff_stair b).differentiable (by simp)) _).hasDerivAt.comp (τ + 1)
    (hasDerivAt_shift c (τ + 1))).comp_add_const τ 1
  have hX := hasDerivAt_bentX (hgs.differentiable (by simp)) hD hY
  refine ⟨_, _, hX, hY, or_iff_not_imp_right.2 fun hY0 => ?_⟩
  rw [not_not] at hY0
  rw [hY0, mul_zero, zero_mul, add_zero]
  obtain ⟨q, hq | hq⟩ := exists_part τ
  · obtain ⟨E, hE, hE'⟩ := exists_hasDerivAt_moving hc hc' (a := b) (q := q)
      (sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd q).1))) (τ := τ + 1)
      ⟨by linarith [hq.1], by linarith [hq.2]⟩
    simp [(hE.comp_add_const τ 1).unique hY, hY0] at hE'
  · obtain ⟨D, hD', hD''⟩ := exists_hasDerivAt_moving hc hc'
      (sub_ne_zero.1 (abs_pos.1 (four_pos.trans_le (h.step_pass hd q).1))) hq
    intro h0
    rw [hD.unique hD'] at h0
    simp [h0] at hD''

/-- A height at which both parts rest lies between the ends of both. -/
theorem IsTouch.strictly (h : IsPassing n K a b q₀ q₁) (hc : IsSmall K c)
    (hm : IsTouch n c b q₀ q₁ τ σ)
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    Strictly (stair b (shift c (τ + 1))) (b q₀) (b (q₀ + 1)) ∧
      Strictly (stair b (shift c (τ + 1))) (b q₁) (b (q₁ + 1)) := by
  obtain ⟨q, p, hq, hp, hτ, hσ, f₁, f₂, f₃, f₄⟩ := hm
  have hb := fun r => (h.step_snd r).2
  have e : ∀ {u v : ℤ}, (n : ℤ) ∣ u - v → b u = b v ∧ b (u + 1) = b (v + 1) := fun e =>
    ⟨IsPassing.congr_of_dvd h.periodic_snd e,
      IsPassing.congr_of_dvd h.periodic_snd (by simpa using e)⟩
  have s₁ := strictly_of_far hb hc hτ f₁ f₂ (e := stair b (shift c (τ + 1))) (by simp)
  have s₂ := strictly_of_far hb hc hσ f₃ f₄ (e := stair b (shift c (τ + 1))) (by simp [hy])
  rw [(e hq).1, (e hq).2] at s₁
  rw [(e hp).1, (e hp).2] at s₂
  exact ⟨s₁, s₂⟩

/-- **Tangencies.**  Two different parameters with one image have independent velocities, unless
both rest on the passing parts at a critical height of the bend, with no displacement. -/
theorem IsPassing.det_or_touch (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hT : |T| ≤ 3 / 2) (hc : IsSmall K c) (hc' : 0 < c) {s t X₁ Y₁ X₂ Y₂ : ℝ}
    (hx : bentX n c a b q₀ g T s = bentX n c a b q₀ g T t)
    (hy : stair b (shift c (s + 1)) = stair b (shift c (t + 1)))
    (hne : ¬ ∃ k : ℤ, s - t = 2 * ((n * k : ℤ) : ℝ))
    (hX₁ : HasDerivAt (bentX n c a b q₀ g T) X₁ s)
    (hY₁ : HasDerivAt (fun u => stair b (shift c (u + 1))) Y₁ s)
    (hX₂ : HasDerivAt (bentX n c a b q₀ g T) X₂ t)
    (hY₂ : HasDerivAt (fun u => stair b (shift c (u + 1))) Y₂ t) :
    X₁ * Y₂ - Y₁ * X₂ ≠ 0 ∨ deriv g (stair b (shift c (s + 1))) = 0 ∧
      T + g (stair b (shift c (s + 1))) = 0 ∧
        (IsTouch n c b q₀ q₁ s t ∨ IsTouch n c b q₀ q₁ t s) := by
  set y := stair b (shift c (s + 1)) with hy₀
  have hd : |T + g y| ≤ 2 := abs_disp_le hT hB.bound s
  have hg := hB.smooth.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hxd : stair (pass n a q₀ (T + g y)) (shift c s) =
      stair (pass n a q₀ (T + g y)) (shift c t) := by
    rwa [bentX_eq, bentX_eq, ← hy] at hx
  obtain ⟨τ, σ, ho, hm⟩ := (h.bentX_meet hT hB.bound hc hc' hx hy).resolve_left hne
  -- it is enough to treat the parameters in the order of the meeting
  suffices key : ∀ {X Y X' Y' : ℝ}, HasDerivAt (bentX n c a b q₀ g T) X τ →
      HasDerivAt (fun u => stair b (shift c (u + 1))) Y τ →
      HasDerivAt (bentX n c a b q₀ g T) X' σ →
      HasDerivAt (fun u => stair b (shift c (u + 1))) Y' σ →
      X * Y' - Y * X' ≠ 0 ∨ deriv g y = 0 ∧ T + g y = 0 ∧
        (IsTouch n c b q₀ q₁ τ σ ∨ IsTouch n c b q₀ q₁ σ τ) by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key hX₁ hY₁ hX₂ hY₂
    · refine (key hX₂ hY₂ hX₁ hY₁).imp (fun e e' => e (by linarith)) fun e => ?_
      exact ⟨e.1, e.2.1, e.2.2.symm⟩
  intro X Y X' Y' gX gY gX' gY'
  have eyτ : stair b (shift c (τ + 1)) = y ∧ stair b (shift c (σ + 1)) = y := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, hy.symm⟩
    · exact ⟨hy.symm, rfl⟩
  have hxτ : stair (pass n a q₀ (T + g y)) (shift c τ) =
      stair (pass n a q₀ (T + g y)) (shift c σ) := by
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxd
    · exact hxd.symm
  rcases hm with hplain | hpair
  · left
    obtain ⟨q, p, -, hτ, hσ, -, -, dA, dB, -, -⟩ := hplain
    obtain ⟨E, hE, hE'⟩ := exists_hasDerivAt_moving hc hc' (a := b) (q := q)
      (sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd q).1))) (τ := τ + 1)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving hc hc'
      (sub_ne_zero.1 (abs_pos.1 (four_pos.trans_le (h.step_pass hd p).1))) (τ := σ)
      ⟨hσ.1.le, hσ.2.le⟩
    rw [← eyτ.2] at hD hD'
    have e₁ := gX'.unique (hasDerivAt_bentX hg hD dB)
    rw [mul_zero, zero_mul, add_zero] at e₁
    rw [gY'.unique dB, gY.unique (hE.comp_add_const τ 1), e₁]
    simp only [mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (fun e => by simp [e] at hE') (fun e => by simp [e] at hD')
  obtain ⟨i, j, hij, hm⟩ : ∃ i j, (i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) ∧
      IsPairMeet n c b i j τ σ :=
    hpair.elim (fun e => ⟨q₀, q₁, .inr ⟨rfl, rfl⟩, e⟩) fun e => ⟨q₁, q₀, .inl ⟨rfl, rfl⟩, e⟩
  obtain ⟨E, D, E', hE0, hE, dA, hD, hE', himp⟩ :=
    hm.slope h hB hc hc' hd hij hxτ (eyτ.1.trans eyτ.2.symm)
  rw [eyτ.1] at himp
  have eX : X = 0 + deriv g y * E * stair (classBump n q₀) (shift c τ) := by
    have dA' := dA
    rw [← eyτ.1] at dA'
    rw [gX.unique (hasDerivAt_bentX hg dA' hE), eyτ.1]
  have eX' : X' = D + deriv g y * E' * stair (classBump n q₀) (shift c σ) := by
    rw [← eyτ.2] at hD
    rw [gX'.unique (hasDerivAt_bentX hg hD hE'), eyτ.2]
  rw [eX, eX', gY.unique hE, gY'.unique hE']
  by_cases h0 : D + deriv g y * E' *
      (stair (classBump n q₀) (shift c σ) - stair (classBump n q₀) (shift c τ)) = 0
  swap
  · left
    rw [show (0 + deriv g y * E * stair (classBump n q₀) (shift c τ)) * E' -
        E * (D + deriv g y * E' * stair (classBump n q₀) (shift c σ)) =
      -(E * (D + deriv g y * E' *
        (stair (classBump n q₀) (shift c σ) - stair (classBump n q₀) (shift c τ)))) by ring,
      neg_ne_zero]
    exact mul_ne_zero hE0 h0
  right
  obtain ⟨hg0, p, hp, hσ, f₃, f₄⟩ := himp h0
  obtain ⟨q, -, hq, -, hτ, -, f₁, f₂, -⟩ := hm
  have hb := fun r => (h.step_snd r).2
  refine ⟨hg0, ?_, ?_⟩
  · rw [(eq_of_moving_near hb hc hτ f₁ f₂).1, (eq_of_moving_near hb hc hσ f₃ f₄).1] at hxτ
    have hF : ∀ r, pass n a q₀ (T + g y) (r + n) = pass n a q₀ (T + g y) r := fun r => by
      simp only [pass, h.periodic_fst, classBump_add]
    rw [IsPassing.congr_of_dvd hF hq, IsPassing.congr_of_dvd hF hp] at hxτ
    have hs : classBump n q₀ q₀ = 1 := classBump_of_dvd (by simp)
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [pass, hs, classBump_of_not_dvd h.not_dvd, h.eq_fst] at hxτ <;> linarith
  · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨p, q, hp, hq, hσ, hτ, f₃, f₄, f₁, f₂⟩
    · exact Or.inl ⟨q, p, hq, hp, hτ, hσ, f₁, f₂, f₃, f₄⟩

/-- The bent curve has period `2π`. -/
theorem periodic_bentCurve (h : IsPassing n K a b q₀ q₁) (hn : 0 < n) (c : ℝ) (g : ℝ → ℝ)
    (T : ℝ) : Function.Periodic (bentCurve n c a b q₀ g T) (2 * π) := by
  intro s
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : (s + 2 * π) / (π / n) = s / (π / n) + 2 * (((n : ℤ) * 1 : ℤ) : ℝ) := by
    push_cast
    field_simp
  have hy := (h.stair_shift_eq 0 c (s / (π / n)) 1).2
  simp only [bentCurve, bentX_eq, e, hy, (h.stair_shift_eq _ c (s / (π / n)) 1).1]

/-- Two parameters with one image, in the time of the staircases. -/
theorem bentCurve_eq {s t : ℝ} (he : bentCurve n c a b q₀ g T s = bentCurve n c a b q₀ g T t) :
    bentX n c a b q₀ g T (s / (π / n)) = bentX n c a b q₀ g T (t / (π / n)) ∧
      stair b (shift c (s / (π / n) + 1)) = stair b (shift c (t / (π / n) + 1)) :=
  ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he,
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he⟩

/-- The bent curve is smooth, also in a moving displacement and a scaling of the bend. -/
theorem contDiff_bentCurve (hg : ContDiff ℝ ∞ g) {f l : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      bentCurve n c a b q₀ (fun y => l x.1 * g y) (f x.1) x.2 := by
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 / (π / n) := contDiff_snd.div_const _
  have hs : ∀ (F : ℤ → ℝ) {S : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ S →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => stair F (shift c (S x)) :=
    fun F _ hS => (contDiff_stair F).comp (contDiff_shift.comp (contDiff_const.prodMk hS))
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (hs a ht).add (((hf.comp contDiff_fst).add ((hl.comp contDiff_fst).mul
      (hg.comp (hs b (ht.add contDiff_const))))).mul (hs _ ht))
  · exact hs b (ht.add contDiff_const)

/-- The velocity of the bent curve. -/
theorem deriv_bentCurve_ne_zero (h : IsPassing n K a b q₀ q₁) (hgs : ContDiff ℝ ∞ g)
    (hgb : ∀ τ, |g (stair b τ)| ≤ 1 / 2)
    (hT : |T| ≤ 3 / 2) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) (s : ℝ) :
    deriv (bentCurve n c a b q₀ g T) s ≠ 0 := by
  obtain ⟨X, Y, hX, hY, hne⟩ := h.exists_velocity hgs hgb hT hc hc' (s / (π / n))
  rw [(hasDerivAt_bentCurve hX hY).deriv]
  intro h0
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
  have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
  simp [hn.ne', pi_pos.ne'] at h₁ h₂
  exact hne.elim (· h₁) (· h₂)

/-- The same parameter in the time of the staircases. -/
theorem not_exists_div (hn : 0 < n) {s t : ℝ} (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    ¬ ∃ k : ℤ, s / (π / n) - t / (π / n) = 2 * ((n * k : ℤ) : ℝ) := fun ⟨_, hk⟩ =>
  hne (exists_eq_add_of_div hn hk)

/-- Two branches of the bent curve are transversal, or touch on the passing parts. -/
theorem det_bentCurve_or_touch (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hT : |T| ≤ 3 / 2) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) {s t : ℝ}
    (he : bentCurve n c a b q₀ g T s = bentCurve n c a b q₀ g T t)
    (hne : ¬ ∃ k : ℤ, s - t = k * (2 * π)) :
    Diagram.planeDet (deriv (bentCurve n c a b q₀ g T) s) (deriv (bentCurve n c a b q₀ g T) t)
        ≠ 0 ∨
      deriv g (stair b (shift c (s / (π / n) + 1))) = 0 ∧
        T + g (stair b (shift c (s / (π / n) + 1))) = 0 ∧
          (IsTouch n c b q₀ q₁ (s / (π / n)) (t / (π / n)) ∨
            IsTouch n c b q₀ q₁ (t / (π / n)) (s / (π / n))) := by
  obtain ⟨hx, hy⟩ := bentCurve_eq he
  obtain ⟨X, Y, hX, hY, -⟩ := h.exists_velocity hB.smooth hB.bound hT hc hc' (s / (π / n))
  obtain ⟨X', Y', hX', hY', -⟩ := h.exists_velocity hB.smooth hB.bound hT hc hc' (t / (π / n))
  refine (h.det_or_touch hB hT hc hc' hx hy (not_exists_div hn hne) hX hY hX' hY').imp_left
    fun hdet => ?_
  rw [(hasDerivAt_bentCurve hX hY).deriv, (hasDerivAt_bentCurve hX' hY').deriv, Diagram.planeDet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show X * (π / n)⁻¹ * (Y' * (π / n)⁻¹) - Y * (π / n)⁻¹ * (X' * (π / n)⁻¹) =
    (X * Y' - Y * X') * ((π / n)⁻¹ * (π / n)⁻¹) by ring]
  have hk : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
  exact mul_ne_zero hdet (mul_ne_zero hk hk)

/-- **General position** at the displacements without events. -/
theorem isGeneric_bentCurve (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hT : |T| ≤ 3 / 2) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c)
    (hev : T ∉ passEvents a b g q₀ q₁) :
    Reidemeister.IsGeneric (2 * π) fun _ : Fin 1 => bentCurve n c a b q₀ g T where
  period_pos := by positivity
  contDiff _ := by
    have := (contDiff_bentCurve (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) hB.smooth
      (contDiff_const (c := T)) (contDiff_const (c := 1))).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => ((0 : ℝ), s))
    simp only [Function.comp_def, one_mul] at this
    exact this.of_le (by exact_mod_cast le_top)
  periodic _ := periodic_bentCurve h hn c g T
  deriv_ne_zero _ := deriv_bentCurve_ne_zero h hB.smooth hB.bound hT hn hc hc'
  transversal i j s t hst := by
    refine (det_bentCurve_or_touch h hB hT hn hc hc' hst.1
      (fun hk => hst.2 ⟨Subsingleton.elim i j, hk⟩)).resolve_right ?_
    rintro ⟨hg, hd, ht⟩
    refine hev ⟨_, Or.inr ⟨hg, ?_⟩, by linarith⟩
    have hy := (bentCurve_eq hst.1).2
    rcases ht with ht | ht
    · exact ht.strictly h hc hy
    · rw [hy]
      exact ht.strictly h hc hy.symm
  no_triple i j k s t u h₁ h₂ := by
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    obtain ⟨x₁, y₁⟩ := bentCurve_eq h₁
    obtain ⟨x₂, y₂⟩ := bentCurve_eq h₂
    obtain ⟨-, -, -, -, -, -, -, hd, -, p, hp, hX⟩ := h.triple_cases hT hB.bound hc hc' x₁ x₂ y₁ y₂
      (not_exists_div hn fun hk => n₁ ⟨Subsingleton.elim i j, hk⟩)
      (not_exists_div hn fun hk => n₂ ⟨Subsingleton.elim j k, hk⟩)
      (not_exists_div hn fun hk => n₃ ⟨Subsingleton.elim i k, hk⟩)
    exact hev ⟨_, Or.inl ⟨p, hp, hX⟩, by linarith⟩

/-- The levels of the `2n` parts differ at the crossings of all displaced data; those of the
passing parts differ, and if an end of one part lies between the ends of the other, the level of
the other is beyond the levels of all parts near that end. -/
structure IsHeightApart (n : ℕ) (a b lev : ℤ → ℝ) (q₀ q₁ : ℤ) : Prop where
  periodic : ∀ m, lev (m + 2 * n) = lev m
  plain : ∀ d, |d| ≤ 2 → ∀ q p, Crosses (pass n a q₀ d) b q p →
    lev (2 * q) ≠ lev (2 * p + 1)
  middle : lev (2 * q₀) ≠ lev (2 * q₁)
  ends : ∀ i j, (i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) →
    (Strictly (b j) (b i) (b (i + 1)) ∨ Strictly (b (j + 1)) (b i) (b (i + 1))) →
    (∀ k ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * j + k) < lev (2 * i)) ∨
      ∀ k ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * i) < lev (2 * j + k)

/-- A staircase near a part lies between bounds of the values there. -/
theorem stair_mem_Icc {f : ℤ → ℝ} {l u x : ℝ} (q : ℤ) (h₀ : f q ∈ Icc l u)
    (h₁ : f (q + 1) ∈ Icc l u) (hx₁ : 2 * (q : ℝ) ≤ x) (hx₂ : x ≤ 2 * q + 3) :
    stair f x ∈ Icc l u := by
  rw [stair_eq f hx₁ hx₂]
  constructor <;> nlinarith [h₀.1, h₀.2, h₁.1, h₁.2,
    smoothTransition.nonneg (x - 2 * q - 1), smoothTransition.le_one (x - 2 * q - 1)]

/-- The height next to a part lies between the levels of the parts nearby. -/
theorem level_mem_Icc (hc : IsSmall K c) {lev : ℤ → ℝ} {l u : ℝ}
    (hσ : σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2))
    (hlev : ∀ k ∈ Finset.Icc (-3 : ℤ) 3, lev (2 * p + k) ∈ Icc l u) :
    level lev c σ ∈ Icc l u := by
  have v : ∀ m k : ℤ, m = 2 * p + k → k ∈ Finset.Icc (-3 : ℤ) 3 → lev m ∈ Icc l u :=
    fun m k e hk => e ▸ hlev k hk
  have g₁ := abs_le.1 (abs_shift_sub_le hc.1 σ)
  have g₂ := abs_le.1 (abs_shift_sub_le hc.1 (σ + 1))
  have hc8 := hc.2.1
  have A : stair (fun q => lev (2 * q)) (shift c σ) ∈ Icc l u := by
    rcases le_or_gt (2 * (p : ℝ)) (shift c σ) with g | g
    · exact stair_mem_Icc p (v _ 0 (by ring) (by simp)) (v _ 2 (by ring) (by simp)) g
        (by linarith [hσ.2])
    · exact stair_mem_Icc (p - 1) (v _ (-2) (by ring) (by simp)) (v _ 0 (by ring) (by simp))
        (by push_cast; linarith [hσ.1]) (by push_cast; linarith)
  have B : stair (fun q => lev (2 * q - 1)) (shift c (σ + 1)) ∈ Icc l u := by
    rcases le_or_gt (2 * (p : ℝ) + 2) (shift c (σ + 1)) with g | g
    · exact stair_mem_Icc (p + 1) (v _ 1 (by ring) (by simp)) (v _ 3 (by ring) (by simp))
        (by push_cast; linarith) (by push_cast; linarith [hσ.2])
    rcases le_or_gt (2 * (p : ℝ)) (shift c (σ + 1)) with g' | g'
    · exact stair_mem_Icc p (v _ (-1) (by ring) (by simp)) (v _ 1 (by ring) (by simp)) g'
        (by linarith)
    · exact stair_mem_Icc (p - 1) (v _ (-3) (by ring) (by simp)) (v _ (-1) (by ring) (by simp))
        (by push_cast; linarith [hσ.1]) (by push_cast; linarith)
  have w₀ : 0 ≤ weight c σ := smoothTransition.nonneg _
  have w₁ : weight c σ ≤ 1 := smoothTransition.le_one _
  exact ⟨by rw [level]; nlinarith [A.1, B.1], by rw [level]; nlinarith [A.2, B.2]⟩

/-- **The knots over the bent curves.** -/
theorem exists_bentLink (h : IsPassing n K a b q₀ q₁) (hgs : ContDiff ℝ ∞ g)
    (hgb : ∀ τ, |g (stair b τ)| ≤ 1 / 2)
    {lev : ℤ → ℝ} (hl : IsHeightApart n a b lev q₀ q₁) (hT : |T| ≤ 3 / 2) (hn : 0 < n)
    (hc : IsSmall K c) (hc' : 0 < c) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ s, L 0 s = !₂[bentCurve n c a b q₀ g T s 0, bentCurve n c a b q₀ g T s 1,
        level lev c (s / (π / n))] := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[bentCurve n c a b q₀ g T s 0,
    bentCurve n c a b q₀ g T s 1, level lev c (s / (π / n))] with hγ
  have hproj : (fun s => Diagram.vertProj (γ s)) = bentCurve n c a b q₀ g T := by
    funext s
    ext k
    fin_cases k <;> rfl
  have hcd : ContDiff ℝ ∞ (bentCurve n c a b q₀ g T) := by
    have := (contDiff_bentCurve (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) hgs
      (contDiff_const (c := T)) (contDiff_const (c := 1))).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => ((0 : ℝ), s))
    simpa only [Function.comp_def, id, one_mul] using this
  have hsm : ContDiff ℝ ∞ γ := by
    have ht : ContDiff ℝ ∞ fun s : ℝ => s / (π / n) := contDiff_id.div_const _
    have hsh : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun s => shift c (f s) :=
      fun hf => contDiff_shift.comp (contDiff_const.prodMk hf)
    have hw : ContDiff ℝ ∞ fun s : ℝ => weight c (s / (π / n)) :=
      smoothTransition.contDiff.comp
        (contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul ht)).div_const _))
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_euclidean.1 hcd 0
    · exact contDiff_euclidean.1 hcd 1
    · exact (hw.mul ((contDiff_stair _).comp (hsh ht))).add
        ((contDiff_const.sub hw).mul ((contDiff_stair _).comp (hsh (ht.add contDiff_const))))
  have hper : Function.Periodic γ (2 * π) := by
    intro s
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hγ, periodic_bentCurve h hn c g T s]
    rw [show (s + 2 * π) / (π / n) = s / (π / n) + 2 * n by field_simp, periodic_level hl.periodic]
  have hder : ∀ s, deriv γ s ≠ 0 := by
    intro s h0
    refine deriv_bentCurve_ne_zero h hgs hgb hT hn hc hc' s ?_
    rw [← hproj, Diagram.deriv_vertProj_comp (hsm.differentiable (by simp) s), h0]
    ext k
    fin_cases k <;> rfl
  have levc : ∀ u v : ℤ, (n : ℤ) ∣ u - v → ∀ k, lev (2 * u + k) = lev (2 * v + k) := by
    rintro u v ⟨m, hm⟩ k
    have key : ∀ (x : ℤ) (m : ℤ), lev (x + 2 * n * m) = lev x := by
      intro x m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show x + 2 * (n : ℤ) * ((m : ℤ) + 1) = x + 2 * n * m + 2 * n by ring, hl.periodic, ih]
      | pred m ih =>
        rw [← ih, show x + 2 * (n : ℤ) * -(m : ℤ) = x + 2 * n * (-(m : ℤ) - 1) + 2 * n by ring,
          hl.periodic]
    rw [show u = v + n * m by omega, show 2 * (v + (n : ℤ) * m) + k = 2 * v + k + 2 * n * m by ring,
      key]
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t hst
    by_contra hne
    have hp : bentCurve n c a b q₀ g T s = bentCurve n c a b q₀ g T t := by
      rw [← hproj]; simp only [hst]
    have hz : level lev c (s / (π / n)) = level lev c (t / (π / n)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
    obtain ⟨hx, hy⟩ := bentCurve_eq hp
    obtain ⟨τ, σ, ho, hm⟩ :=
      (h.bentX_meet hT hgb hc hc' hx hy).resolve_left (not_exists_div hn hne)
    have hz' : level lev c τ = level lev c σ ∧
        stair b (shift c (τ + 1)) = stair b (shift c (σ + 1)) := by
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hz, hy⟩
      · exact ⟨hz.symm, hy.symm⟩
    rcases hm with ⟨q, p, hX, -, -, -, -, -, -, hτ, hσ⟩ | hm
    · rw [level_vertical hc hc' hτ, level_horizontal hc hc' hσ] at hz'
      exact hl.plain _ (abs_disp_le hT hgb _) q p hX hz'.1
    obtain ⟨i, j, hij, hm⟩ : ∃ i j, (i = q₁ ∧ j = q₀ ∨ i = q₀ ∧ j = q₁) ∧
        IsPairMeet n c b i j τ σ :=
      hm.elim (fun e => ⟨q₀, q₁, .inr ⟨rfl, rfl⟩, e⟩) fun e => ⟨q₁, q₀, .inl ⟨rfl, rfl⟩, e⟩
    obtain ⟨q, p, hq, hp', hτ, hσ, hor⟩ := hm.end_or_middle (fun r => (h.step_snd r).2) hc hz'.2
    have eτ : level lev c τ = lev (2 * i) := by
      rw [level_vertical hc hc' hτ]
      simpa using levc q i hq 0
    rcases hor with hor | hσ'
    · have hor' : Strictly (b j) (b i) (b (i + 1)) ∨ Strictly (b (j + 1)) (b i) (b (i + 1)) := by
        have e : ∀ {u v : ℤ}, (n : ℤ) ∣ u - v → b u = b v ∧ b (u + 1) = b (v + 1) := fun e =>
          ⟨IsPassing.congr_of_dvd h.periodic_snd e,
            IsPassing.congr_of_dvd h.periodic_snd (by simpa using e)⟩
        rwa [(e hq).1, (e hq).2, (e hp').1, (e hp').2] at hor
      have hk : ∀ k, lev (2 * p + k) = lev (2 * j + k) := levc p j hp'
      rcases hl.ends i j hij hor' with hlt | hgt
      · obtain ⟨k, hk', hmax⟩ := Finset.exists_max_image (Finset.Icc (-3 : ℤ) 3)
          (fun k => lev (2 * p + k)) ⟨0, by simp⟩
        obtain ⟨k', hk'', hmin⟩ := Finset.exists_min_image (Finset.Icc (-3 : ℤ) 3)
          (fun k => lev (2 * p + k)) ⟨0, by simp⟩
        have := (level_mem_Icc hc hσ fun m hm => ⟨hmin m hm, hmax m hm⟩).2
        linarith [hlt k hk', hk k, hz'.1]
      · obtain ⟨k, hk', hmax⟩ := Finset.exists_max_image (Finset.Icc (-3 : ℤ) 3)
          (fun k => lev (2 * p + k)) ⟨0, by simp⟩
        obtain ⟨k', hk'', hmin⟩ := Finset.exists_min_image (Finset.Icc (-3 : ℤ) 3)
          (fun k => lev (2 * p + k)) ⟨0, by simp⟩
        have := (level_mem_Icc hc hσ fun m hm => ⟨hmin m hm, hmax m hm⟩).1
        linarith [hgt k' hk'', hk k', hz'.1]
    · have eσ : level lev c σ = lev (2 * j) := by
        rw [level_vertical hc hc' hσ']
        simpa using levc p j hp' 0
      rw [eτ, eσ] at hz'
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl.middle hz'.1.symm
      · exact hl.middle hz'.1
  exact ⟨Knot.Link.ofContDiff (fun _ => γ) (fun _ => hsm) (fun _ => hper) (fun _ => hder)
    (fun i j s t hst => ⟨Subsingleton.elim i j, hinj s t hst⟩),
    fun _ => Knot.Link.ofContDiff_apply ..⟩

/-- The projection of a knot over the bent curve is the curve. -/
theorem vertProj_eq_bentCurve {lev : ℤ → ℝ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ s, L 0 s = !₂[bentCurve n c a b q₀ g T s 0, bentCurve n c a b q₀ g T s 1,
      level lev c (s / (π / n))]) (i : Fin 1) (s : ℝ) :
    Diagram.vertProj (L i s) = bentCurve n c a b q₀ g T s := by
  rw [Subsingleton.elim i 0, hL]
  ext k
  fin_cases k <;> rfl

end LowDimensionalTopology.GridPicture
