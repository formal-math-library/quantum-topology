/-
The tangency and the triple points met by a passing part are nondegenerate events.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Knot
import Canon.Lemmas.Diagram.EventTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The events of a passing part

With the displacement `3/2 · sin u` at the time `u`, every exceptional displacement of the bent
curve gives a nondegenerate tangency or a nondegenerate triple point.

* `LowDimensionalTopology.GridPicture.passDisp`: the displacement as a function of time.
* `LowDimensionalTopology.GridPicture.finite_passEvents`: there are finitely many exceptional displacements.
* `LowDimensionalTopology.GridPicture.isEventTimeAt_bentCurve`: each of them is an event time.
-/

open Real Set Grid.RoundStair Filter Topology

open scoped Real ContDiff

noncomputable section

namespace LowDimensionalTopology.GridPicture

/-- The displacement of the passing part at the time `u`. -/
def passDisp (u : ℝ) : ℝ :=
  3 / 2 * Real.sin u

variable {n : ℕ} {K c T τ σ : ℝ} {a b : ℤ → ℝ} {g : ℝ → ℝ} {q₀ q₁ q p i j : ℤ}

/-- The displacement stays within `3/2`. -/
theorem abs_passDisp_le (u : ℝ) : |passDisp u| ≤ 3 / 2 := by
  rw [passDisp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one u)

/-- The bent first coordinate is affine in the displacement. -/
theorem bentX_add (n : ℕ) (c : ℝ) (a b : ℤ → ℝ) (q₀ : ℤ) (g : ℝ → ℝ) (T T' τ : ℝ) :
    bentX n c a b q₀ g (T + T') τ =
      bentX n c a b q₀ g T τ + T' * stair (classBump n q₀) (shift c τ) := by
  simp only [bentX]
  ring

/-- The derivative of the moving bent curve along a line of times and parameters. -/
theorem hasDerivAt_bentCurve_line {X Y e s du ds : ℝ}
    (hX : HasDerivAt (bentX n c a b q₀ g (passDisp e)) X (s / (π / n)))
    (hY : HasDerivAt (fun t => stair b (shift c (t + 1))) Y (s / (π / n))) :
    HasDerivAt (fun r : ℝ => bentCurve n c a b q₀ g (passDisp (e + r * du)) (s + r * ds))
      !₂[X * ((π / n)⁻¹ * ds) +
          3 / 2 * (Real.cos e * du) * stair (classBump n q₀) (shift c (s / (π / n))),
        Y * ((π / n)⁻¹ * ds)] 0 := by
  have hτ : HasDerivAt (fun r : ℝ => (s + r * ds) / (π / n)) ((π / n)⁻¹ * ds) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s).div_const (π / n)
    simpa [div_eq_inv_mul] using this
  have e₀ : (s + 0 * ds) / (π / n) = s / (π / n) := by simp
  have hu : HasDerivAt (fun r : ℝ => passDisp (e + r * du) - passDisp e)
      (3 / 2 * (Real.cos e * du)) 0 := by
    have h₁ : HasDerivAt (fun r : ℝ => e + r * du) du 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add e
    have h₂ := ((Real.hasDerivAt_sin (e + 0 * du)).comp (0 : ℝ) h₁).const_mul (3 / 2 : ℝ)
    simpa [passDisp, Function.comp_def] using h₂.sub_const (passDisp e)
  have hw : DifferentiableAt ℝ (fun t => stair (classBump n q₀) (shift c t)) (s / (π / n)) :=
    (((contDiff_stair _).differentiable (by simp)) _).comp _ (hasDerivAt_shift c _).differentiableAt
  have hx : HasDerivAt
      (fun r : ℝ => bentX n c a b q₀ g (passDisp (e + r * du)) ((s + r * ds) / (π / n)))
      (X * ((π / n)⁻¹ * ds) +
        3 / 2 * (Real.cos e * du) * stair (classBump n q₀) (shift c (s / (π / n)))) 0 := by
    have h₁ := hX.comp_of_eq (x := (0 : ℝ)) hτ e₀.symm
    have h₂ := hu.mul (hw.hasDerivAt.comp_of_eq (x := (0 : ℝ)) hτ e₀.symm)
    refine ((h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
      rw [← bentX_add, add_sub_cancel]
    · simp [passDisp]
  have hv : HasDerivAt (fun r : ℝ => ![bentX n c a b q₀ g (passDisp (e + r * du))
        ((s + r * ds) / (π / n)), stair b (shift c ((s + r * ds) / (π / n) + 1))])
      ![X * ((π / n)⁻¹ * ds) +
          3 / 2 * (Real.cos e * du) * stair (classBump n q₀) (shift c (s / (π / n))),
        Y * ((π / n)⁻¹ * ds)] 0 := hasDerivAt_pi.2 fun l => by
    fin_cases l
    exacts [hx, hY.comp_of_eq (x := (0 : ℝ)) hτ e₀.symm]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hv

/-- A differentiable map with no derivative zero along a line has injective derivative. -/
theorem injective_fderiv_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hline : ∀ v, HasDerivAt (fun r : ℝ => f (x + r • v)) 0 0 → v = 0) :
    Function.Injective (fderiv ℝ f x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => hline v ?_
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [hv] at h
  exact h

/-- The difference of a vanishing pair of derivatives, coordinatewise. -/
theorem coords_of_sub_eq_zero {x y x' y' : ℝ}
    (h : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[x', y'] = 0) : x = x' ∧ y = y' := by
  have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [sub_eq_zero] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- A height between the ends of a vertical part, one away from both, is reached far from them. -/
theorem exists_far_vertical (hb : ∀ r, |b (r + 1) - b r| ≤ K) (hc : IsSmall K c) {y : ℝ}
    (hy : Strictly y (b q) (b (q + 1))) (h₁ : 1 ≤ |y - b q|) (h₂ : 1 ≤ |y - b (q + 1)|) :
    ∃ τ, τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧ stair b (shift c (τ + 1)) = y ∧
      3 / 4 < |stair b (shift c (τ + 1)) - b q| ∧
      3 / 4 < |stair b (shift c (τ + 1)) - b (q + 1)| := by
  obtain ⟨τ', hτ', e⟩ := exists_eq_moving hb hc hy h₁ h₂
  have f₁ : 3 / 4 < |stair b (shift c (τ' - 1 + 1)) - b q| := by rw [sub_add_cancel, e]; linarith
  have f₂ : 3 / 4 < |stair b (shift c (τ' - 1 + 1)) - b (q + 1)| := by
    rw [sub_add_cancel, e]; linarith
  exact ⟨τ' - 1, mem_Ioo_of_far hb hc ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩ f₁.le f₂.le,
    by rw [sub_add_cancel, e], f₁, f₂⟩

/-- A row crossing both passing parts is one away from the ends it does not meet. -/
theorem IsPassing.row_far (h : IsPassing n K a b q₀ q₁) (hX : Crosses a b q₀ p) :
    1 ≤ |b (p + 1) - b q₀| ∧ 1 ≤ |b (p + 1) - b (q₀ + 1)| ∧ 3 ≤ |a q₀ - a p| ∨
      (n : ℤ) ∣ p - q₁ := by
  have key : ∀ v, b (p + 1) ≠ b v → 1 ≤ |b (p + 1) - b v| := by
    intro v hne
    by_contra hlt
    exact hne (IsPassing.congr_of_dvd h.periodic_snd (h.sep_snd _ _ (by linarith)))
  have ne₁ : b (p + 1) ≠ b q₀ ∧ b (p + 1) ≠ b (q₀ + 1) := by
    rcases hX.2 with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;> intro e <;> linarith
  by_cases hp : (n : ℤ) ∣ p - q₁
  · exact Or.inr hp
  refine Or.inl ⟨key _ ne₁.1, key _ ne₁.2, ?_⟩
  by_contra hlt
  rcases h.sep_fst q₀ p (not_le.1 hlt) with e | e | ⟨-, e⟩ | ⟨e, -⟩
  · exact (ne_of_crosses hX).1 (IsPassing.congr_of_dvd h.periodic_fst e)
  · have := le_max_left (b p) (b (p + 1))
    have := le_max_right (b p) (b (p + 1))
    have := min_le_right (b p) (b (p + 1))
    have := le_max_left (b q₀) (b (q₀ + 1))
    have := le_max_right (b q₀) (b (q₀ + 1))
    have := min_le_left (b q₀) (b (q₀ + 1))
    have := min_le_right (b q₀) (b (q₀ + 1))
    rcases e with e | e <;> rcases hX.2 with ⟨l, r⟩ | ⟨l, r⟩ <;> linarith
  · exact hp e
  · exact h.not_dvd (dvd_sub_comm.1 e)

/-- A row crossing both passing parts: the three parameters. -/
theorem IsPassing.exists_triple (h : IsPassing n K a b q₀ q₁) (hc : IsSmall K c) (hc' : 0 < c)
    (h₀ : Crosses a b q₀ p) (h₁ : Crosses a b q₁ p) :
    ∃ V W H, V ∈ Ioo (2 * (q₀ : ℝ)) (2 * q₀ + 1) ∧ W ∈ Ioo (2 * (q₁ : ℝ)) (2 * q₁ + 1) ∧
      H ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2) ∧
      stair b (shift c (V + 1)) = b (p + 1) ∧ stair b (shift c (W + 1)) = b (p + 1) ∧
      stair b (shift c (H + 1)) = b (p + 1) ∧
      stair a (shift c V) = a q₀ ∧ stair a (shift c W) = a q₀ ∧ stair a (shift c H) = a q₀ ∧
      stair (classBump n q₀) (shift c V) = 1 ∧ stair (classBump n q₀) (shift c W) = 0 ∧
      stair (classBump n q₀) (shift c H) = 0 ∧
      (∀ F : ℤ → ℝ, HasDerivAt (fun t => stair F (shift c t)) 0 V ∧
        HasDerivAt (fun t => stair F (shift c t)) 0 W) ∧
      HasDerivAt (fun t => stair b (shift c (t + 1))) 0 H ∧
      ∃ E₀ E₁ D, E₀ ≠ 0 ∧ E₁ ≠ 0 ∧ D ≠ 0 ∧ HasDerivAt (fun t => stair b (shift c (t + 1))) E₀ V ∧
        HasDerivAt (fun t => stair b (shift c (t + 1))) E₁ W ∧
        HasDerivAt (fun t => stair a (shift c t)) D H := by
  have hb := fun r => (h.step_snd r).2
  have ha : ∀ r, |a (r + 1) - a r| ≤ K := fun r => by linarith [(h.step_fst r).2]
  obtain ⟨n₀, n₀'⟩ := ne_of_crosses h₀
  have nq : ¬ (n : ℤ) ∣ p - q₁ := fun e => n₀ (by
    rw [IsPassing.congr_of_dvd h.periodic_fst e, h.eq_fst])
  have nq' : ¬ (n : ℤ) ∣ p - q₀ := fun e =>
    n₀ (IsPassing.congr_of_dvd h.periodic_fst e).symm
  have nq'' : ¬ (n : ℤ) ∣ p + 1 - q₀ := fun e =>
    n₀' (IsPassing.congr_of_dvd h.periodic_fst e).symm
  obtain ⟨u₁, u₂, u₃⟩ := (h.row_far h₀).resolve_right nq
  obtain ⟨w₁, w₂, -⟩ := (h.swap.row_far h₁).resolve_right nq'
  obtain ⟨V, hV, yV, f₁, f₂⟩ := exists_far_vertical hb hc h₀.2 u₁ u₂
  obtain ⟨W, hW, yW, f₃, f₄⟩ := exists_far_vertical hb hc h₁.2 w₁ w₂
  have u₄ : 1 ≤ |a q₀ - a (p + 1)| := by
    have h6 := (h.step_fst p).1
    rcases h₀.1 with ⟨l, r⟩ | ⟨l, r⟩
    · have := abs_sub_le (a (p + 1)) (a q₀) (a p)
      by_contra hlt
      obtain ⟨g₁, g₂⟩ := abs_lt.1 (not_le.1 hlt)
      rcases h.sep_fst q₀ (p + 1) ((not_le.1 hlt).trans (by norm_num)) with e | e | ⟨-, e⟩ | ⟨e, -⟩
      · exact n₀' (IsPassing.congr_of_dvd h.periodic_fst e)
      · have := le_max_left (b (p + 1)) (b (p + 1 + 1))
        have := min_le_left (b (p + 1)) (b (p + 1 + 1))
        have := le_max_left (b q₀) (b (q₀ + 1))
        have := le_max_right (b q₀) (b (q₀ + 1))
        have := min_le_left (b q₀) (b (q₀ + 1))
        have := min_le_right (b q₀) (b (q₀ + 1))
        rcases e with e | e <;> rcases h₀.2 with ⟨l', r'⟩ | ⟨l', r'⟩ <;> linarith
      · exact n₀' (by rw [IsPassing.congr_of_dvd h.periodic_fst e, h.eq_fst])
      · exact h.not_dvd (dvd_sub_comm.1 e)
    · by_contra hlt
      rcases h.sep_fst q₀ (p + 1) ((not_le.1 hlt).trans (by norm_num)) with e | e | ⟨-, e⟩ | ⟨e, -⟩
      · exact n₀' (IsPassing.congr_of_dvd h.periodic_fst e)
      · have := le_max_left (b (p + 1)) (b (p + 1 + 1))
        have := min_le_left (b (p + 1)) (b (p + 1 + 1))
        have := le_max_left (b q₀) (b (q₀ + 1))
        have := le_max_right (b q₀) (b (q₀ + 1))
        have := min_le_left (b q₀) (b (q₀ + 1))
        have := min_le_right (b q₀) (b (q₀ + 1))
        rcases e with e | e <;> rcases h₀.2 with ⟨l', r'⟩ | ⟨l', r'⟩ <;> linarith
      · exact n₀' (by rw [IsPassing.congr_of_dvd h.periodic_fst e, h.eq_fst])
      · exact h.not_dvd (dvd_sub_comm.1 e)
  obtain ⟨H, hH, xH⟩ := exists_eq_moving ha hc h₀.1 (by linarith) u₄
  have hH' : H + 1 ∈ Icc (2 * ((p + 1 : ℤ) : ℝ)) (2 * ((p + 1 : ℤ) : ℝ) + 1) :=
    ⟨by push_cast; linarith [hH.1], by push_cast; linarith [hH.2]⟩
  obtain ⟨yH, dH, iH⟩ := eq_of_moving_near (a := b) (b := fun r => a (r - 1)) (τ := H + 1)
    (q := p + 1) (fun r => by simpa [sub_add_eq_add_sub] using ha (r - 1)) hc hH'
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, xH]
      simp only [add_sub_cancel_right]
      linarith)
    (by
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, stair_shift_pred, xH]
      simp only [add_sub_cancel_right]
      linarith)
  have hV' : V ∈ Icc (2 * (q₀ : ℝ)) (2 * q₀ + 1) := ⟨hV.1.le, hV.2.le⟩
  have hW' : W ∈ Icc (2 * (q₁ : ℝ)) (2 * q₁ + 1) := ⟨hW.1.le, hW.2.le⟩
  have hne : ∀ r, b (r + 1) ≠ b r := fun r =>
    sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd r).1))
  obtain ⟨E₀, hE₀, hE₀'⟩ := exists_hasDerivAt_moving hc hc' (hne q₀) (τ := V + 1)
    ⟨by linarith [hV.1], by linarith [hV.2]⟩
  obtain ⟨E₁, hE₁, hE₁'⟩ := exists_hasDerivAt_moving hc hc' (hne q₁) (τ := W + 1)
    ⟨by linarith [hW.1], by linarith [hW.2]⟩
  obtain ⟨D, hD, hD'⟩ := exists_hasDerivAt_moving hc hc' (a := a) (q := p)
    (sub_ne_zero.1 (abs_pos.1 (lt_of_lt_of_le (by norm_num) (h.step_fst p).1))) (τ := H) hH
  obtain ⟨eH, -, -⟩ := eq_moving (a := classBump n q₀) hc hH
  rw [classBump_of_not_dvd nq', classBump_of_not_dvd nq''] at eH
  obtain ⟨i₁, i₂⟩ := iH
  push_cast at i₁ i₂
  refine ⟨V, W, H, hV, hW, ⟨by linarith, by linarith⟩, yV, yW, yH,
    (eq_of_moving_near hb hc hV' f₁.le f₂.le).1,
    ((eq_of_moving_near hb hc hW' f₃.le f₄.le).1).trans h.eq_fst, xH,
    ((eq_of_moving_near hb hc hV' f₁.le f₂.le).1).trans (classBump_of_dvd (by simp)),
    ((eq_of_moving_near hb hc hW' f₃.le f₄.le).1).trans (classBump_of_not_dvd h.not_dvd),
    by simpa using eH, fun F => ⟨(eq_of_moving_near hb hc hV' f₁.le f₂.le).2.1,
      (eq_of_moving_near hb hc hW' f₃.le f₄.le).2.1⟩, dH.comp_add_const H 1, E₀, E₁, D,
    fun e => by simp [e] at hE₀', fun e => by simp [e] at hE₁', fun e => by simp [e] at hD',
    hE₀.comp_add_const V 1, hE₁.comp_add_const W 1, hD⟩

/-- Inner parameters of two different parts are two parameters of the circle. -/
theorem not_sameParam_of_parts (hn : 0 < n) {x z : ℝ}
    (h : (∃ q p : ℤ, ¬ (n : ℤ) ∣ q - p ∧ x ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧
        z ∈ Ioo (2 * (p : ℝ)) (2 * p + 1)) ∨
      ∃ q p : ℤ, x ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) ∧ z ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2)) :
    ¬ Diagram.SameParam (0 : Fin 1) 0 (x * (π / n)) (z * (π / n)) := by
  rintro ⟨-, k, hk⟩
  have hκ : π / n ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : x - z = 2 * (((n : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    field_simp at hk
    nlinarith [pi_pos]
  rcases h with ⟨q, p, hqp, hx, hz⟩ | ⟨q, p, hx, hz⟩
  · have hx' : x ∈ Icc (2 * ((p + n * k : ℤ) : ℝ)) (2 * ((p + n * k : ℤ) : ℝ) + 1) := by
      push_cast at e ⊢
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact hqp ⟨k, by have := (eq_of_mem_vertical hx).1 _ hx'; omega⟩
  · refine (eq_of_mem_vertical hx).2 (p + n * k) ?_
    push_cast at e ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The moving curve is smooth in time and parameter. -/
theorem contDiff_bentCurve_disp (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => bentCurve n c a b q₀ g (passDisp x.1) x.2 := by
  have h := contDiff_bentCurve (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) hg
    (f := passDisp) (contDiff_const.mul Real.contDiff_sin) (contDiff_const (c := (1 : ℝ)))
  simpa only [one_mul] using h

/-- The exceptional displacements are finitely many. -/
theorem finite_passEvents (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g) (hn : 0 < n) :
    (passEvents a b g q₀ q₁).Finite ∧ (passEvents a b g q₀ q₁).ncard ≤ n + 1 := by
  have hsub : passRows a b q₀ q₁ ⊆ (fun r : Fin n => b ((r : ℤ) + 1)) '' univ := by
    rintro _ ⟨p, rfl, -⟩
    have h₀ := Int.emod_nonneg p (by omega : (n : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < n)
    refine ⟨⟨(p % n).toNat, by omega⟩, trivial, ?_⟩
    show b (((p % (n : ℤ)).toNat : ℤ) + 1) = _
    rw [Int.toNat_of_nonneg h₀]
    exact (IsPassing.congr_of_dvd h.periodic_snd (by
      rw [show p + 1 - (p % (n : ℤ) + 1) = p - p % n by ring]
      exact Int.dvd_self_sub_emod)).symm
  have hfin : (passRows a b q₀ q₁).Finite := (Set.toFinite _).subset hsub
  have hcrit : (passCrit b g q₀ q₁).Subsingleton := fun y hy z hz =>
    hB.crit_unique y z hy.1 hz.1
  refine ⟨(hfin.union hcrit.finite).image _, ?_⟩
  refine (ncard_image_le (hfin.union hcrit.finite)).trans ((ncard_union_le _ _).trans ?_)
  refine Nat.add_le_add ((ncard_le_ncard hsub (Set.toFinite _)).trans
    ((ncard_image_le (Set.toFinite _)).trans (by simp))) ?_
  exact (ncard_le_one hcrit.finite).2 fun y hy z hz => hcrit hy hz

/-- The exceptional displacements are small. -/
theorem abs_le_of_mem_passEvents (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hc : IsSmall K c) (hT : T ∈ passEvents a b g q₀ q₁) : |T| ≤ 1 / 2 := by
  obtain ⟨y, hy, rfl⟩ := hT
  rw [abs_neg]
  rcases hy with ⟨p, rfl, -⟩ | ⟨hy, hs, -⟩
  · have := hB.bound (2 * ((p + 1 : ℤ) : ℝ))
    rwa [stair_of_mem_Icc b le_rfl (by linarith)] at this
  · obtain ⟨τ, -, e, -⟩ := exists_far_vertical (fun r => (h.step_snd r).2) hc hs
      (hB.crit_far y q₀ hy (.inl rfl)) (hB.crit_far y (q₀ + 1) hy (.inr (.inl rfl)))
    rw [← e]
    exact hB.bound _

/-- At a row crossing both parts the system of the triple point has injective derivative. -/
theorem injective_fderiv_triple (hg : ContDiff ℝ ∞ g) (hκ : π / n ≠ 0) {e y V W H E₀ E₁ D : ℝ}
    (he : Real.cos e ≠ 0) (hd0 : passDisp e + g y = 0)
    (yH : stair b (shift c (H + 1)) = y)
    (dV : ∀ F : ℤ → ℝ, HasDerivAt (fun t => stair F (shift c t)) 0 V ∧
      HasDerivAt (fun t => stair F (shift c t)) 0 W)
    (dH : HasDerivAt (fun t => stair b (shift c (t + 1))) 0 H)
    (wV : stair (classBump n q₀) (shift c V) = 1) (wW : stair (classBump n q₀) (shift c W) = 0)
    (wH : stair (classBump n q₀) (shift c H) = 0) (hE₀ : E₀ ≠ 0) (hE₁ : E₁ ≠ 0) (hD : D ≠ 0)
    (gV : HasDerivAt (fun t => stair b (shift c (t + 1))) E₀ V)
    (gW : HasDerivAt (fun t => stair b (shift c (t + 1))) E₁ W)
    (gH : HasDerivAt (fun t => stair a (shift c t)) D H) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (bentCurve n c a b q₀ g (passDisp x.1) x.2.1 - bentCurve n c a b q₀ g (passDisp x.1) x.2.2.1,
        bentCurve n c a b q₀ g (passDisp x.1) x.2.2.1 -
          bentCurve n c a b q₀ g (passDisp x.1) x.2.2.2))
      (e, V * (π / n), W * (π / n), H * (π / n))) := by
  have hgd := hg.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set T := passDisp e with hT₀
  set κ := π / n with hκ₀
  refine injective_fderiv_of_line ?_ fun v hv => ?_
  · have hF := (contDiff_bentCurve_disp (n := n) (c := c) (a := a) (b := b) (q₀ := q₀)
      hg).differentiable (by simp)
    have h₁ : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
        bentCurve n c a b q₀ g (passDisp x.1) x.2.1 :=
      hF.comp (f := fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
    have h₂ : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
        bentCurve n c a b q₀ g (passDisp x.1) x.2.2.1 :=
      hF.comp (f := fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1)) (by fun_prop)
    have h₃ : Differentiable ℝ fun x : ℝ × ℝ × ℝ × ℝ =>
        bentCurve n c a b q₀ g (passDisp x.1) x.2.2.2 :=
      hF.comp (f := fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2)) (by fun_prop)
    exact ((h₁.sub h₂).prodMk (h₂.sub h₃)) _
  obtain ⟨du, dv, dw, dh⟩ := v
  have vel : ∀ {x X Y d : ℝ}, HasDerivAt (fun t => stair (pass n a q₀
        (T + g (stair b (shift c (x + 1))))) (shift c t)) X x →
      HasDerivAt (fun t => stair b (shift c (t + 1))) Y x →
      HasDerivAt (fun r : ℝ => bentCurve n c a b q₀ g (passDisp (e + r * du)) (x * κ + r * d))
        !₂[(X + deriv g (stair b (shift c (x + 1))) * Y * stair (classBump n q₀) (shift c x)) *
            (κ⁻¹ * d) + 3 / 2 * (Real.cos e * du) * stair (classBump n q₀) (shift c x),
          Y * (κ⁻¹ * d)] 0 := by
    intro x X Y d hX hY
    have e' : x * κ / κ = x := mul_div_cancel_right₀ _ hκ
    have hX' := hasDerivAt_bentX hgd hX hY
    have := hasDerivAt_bentCurve_line (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) (g := g)
      (e := e) (s := x * κ) (du := du) (ds := d) (by rw [← hκ₀, e']; exact hX')
      (by rw [← hκ₀, e']; exact hY)
    rwa [← hκ₀, e'] at this
  have hpass : ∀ x, stair b (shift c (x + 1)) = y →
      pass n a q₀ (T + g (stair b (shift c (x + 1)))) = a := fun x hx => by
    funext r
    rw [hx, pass, hd0, zero_mul, add_zero]
  have v₀ := vel (d := dv) (dV _).1 gV
  have v₁ := vel (d := dw) (dV _).2 gW
  have v₂ := vel (d := dh) (X := D) (x := H) (by rw [hpass H yH]; exact gH) dH
  have hv' := (v₀.sub v₁).prodMk (v₁.sub v₂)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hv
  have key := hv.unique (hv'.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl))
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at key
  obtain ⟨k₁, k₂⟩ := key
  obtain ⟨x₁, y₁⟩ := coords_of_sub_eq_zero k₁.symm
  obtain ⟨x₂, y₂⟩ := coords_of_sub_eq_zero k₂.symm
  rw [wV, wW] at x₁
  rw [wW, wH] at x₂
  have hk : κ⁻¹ ≠ 0 := inv_ne_zero hκ
  simp only [zero_add, add_zero, mul_zero, zero_mul, mul_one] at x₁ y₁ x₂ y₂
  have hdw : dw = 0 := by simpa [hE₁, hk] using y₂
  have hdh : dh = 0 := by simpa [hD, hk] using x₂.symm
  have hdv : dv = 0 := by
    rw [hdw, mul_zero, mul_zero] at y₁
    simpa [hE₀, hk] using y₁
  rw [hdv, mul_zero, mul_zero, zero_add] at x₁
  have hdu : du = 0 := by simpa [he] using x₁
  rw [hdu, hdv, hdw, hdh]
  rfl

/-- A parameter that makes a pattern with two vertical ones and one with a vertical and a
horizontal one is the horizontal one. -/
theorem eq_of_two_patterns {V W H S : ℝ} (hV : V ∈ Ioo (2 * (q₀ : ℝ)) (2 * q₀ + 1))
    (hW : W ∈ Ioo (2 * (q₁ : ℝ)) (2 * q₁ + 1)) (hH : H ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2))
    (h₁ : ∃ A B C, (({A, B, C} : Set ℝ) = {V, W, S}) ∧
      (∃ q : ℤ, A ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧ (∃ q : ℤ, B ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧
      ∃ r : ℤ, C ∈ Ioo (2 * (r : ℝ) + 1) (2 * r + 2))
    (h₂ : ∃ A B C, (({A, B, C} : Set ℝ) = {V, H, S}) ∧
      (∃ q : ℤ, A ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧ (∃ q : ℤ, B ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧
      ∃ r : ℤ, C ∈ Ioo (2 * (r : ℝ) + 1) (2 * r + 2)) :
    S = H := by
  obtain ⟨A, B, C, hset, -, -, r, hC⟩ := h₁
  obtain ⟨A', B', C', hset', ⟨qA, hA⟩, ⟨qB, hB⟩, -⟩ := h₂
  have excl : ∀ {x : ℝ} {q r : ℤ}, x ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) →
      x ∈ Ioo (2 * (r : ℝ) + 1) (2 * r + 2) → False := fun hv hh =>
    (eq_of_mem_vertical hv).2 _ ⟨hh.1.le, hh.2.le⟩
  have hS : S ∈ Ioo (2 * (r : ℝ) + 1) (2 * r + 2) := by
    have hmem : C ∈ ({V, W, S} : Set ℝ) := hset ▸ (by simp)
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    exacts [(excl hV hC).elim, (excl hW hC).elim, hC]
  have hH' : H ∈ ({A', B', C'} : Set ℝ) := hset' ▸ (by simp)
  have hS' : S ∈ ({A', B', C'} : Set ℝ) := hset' ▸ (by simp)
  simp only [mem_insert_iff, mem_singleton_iff] at hH' hS'
  rcases hS' with e | e | e
  · exact (excl (e ▸ hA) hS).elim
  · exact (excl (e ▸ hB) hS).elim
  rcases hH' with e' | e' | e'
  · exact (excl (e' ▸ hA) hH).elim
  · exact (excl (e' ▸ hB) hH).elim
  exact e.trans e'.symm

/-- **A row crossing both parts gives a triple time.** -/
theorem isTripleTime_of_row (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g) (hn : 0 < n)
    (hc : IsSmall K c) (hc' : 0 < c) {e y : ℝ} (he : Real.cos e ≠ 0)
    (hy : y ∈ passRows a b q₀ q₁) (hT : passDisp e = -g y) :
    ∃ r s t, Diagram.IsTripleTime
      (fun u (_ : Fin 1) s => bentCurve n c a b q₀ g (passDisp u) s) e 0 0 0 r s t := by
  obtain ⟨p, rfl, h₀, h₁⟩ := hy
  obtain ⟨V, W, H, hV, hW, hH, yV, yW, yH, xV, xW, xH, wV, wW, wH, dV, dH, E₀, E₁, D, hE₀, hE₁,
    hD, gV, gW, gH⟩ := h.exists_triple hc hc' h₀ h₁
  set κ := π / n with hκ₀
  have hκ : κ ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  set T := passDisp e with hT₀
  have hT' : |T| ≤ 3 / 2 := abs_passDisp_le e
  have hd0 : T + g (b (p + 1)) = 0 := by rw [hT]; ring
  have hgd := hB.smooth.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have bx : ∀ {x : ℝ}, stair b (shift c (x + 1)) = b (p + 1) →
      stair a (shift c x) = a q₀ → bentX n c a b q₀ g T x = a q₀ := fun hy hx => by
    rw [bentX, hy, hd0, zero_mul, add_zero, hx]
  have hpt : ∀ {x : ℝ}, stair b (shift c (x + 1)) = b (p + 1) → stair a (shift c x) = a q₀ →
      bentCurve n c a b q₀ g T (x * κ) = !₂[a q₀, b (p + 1)] := fun hy hx => by
    rw [bentCurve, mul_div_cancel_right₀ _ hκ, bx hy hx, hy]
  have pV := hpt yV xV
  have pW := hpt yW xW
  have pH := hpt yH xH
  refine ⟨V * κ, W * κ, H * κ, ?_⟩
  have nVW := not_sameParam_of_parts hn
    (Or.inl ⟨q₀, q₁, fun e' => h.not_dvd (dvd_sub_comm.1 e'), hV, hW⟩)
  have nVH := not_sameParam_of_parts hn (Or.inr ⟨q₀, p, hV, hH⟩)
  have nWH := not_sameParam_of_parts hn (Or.inr ⟨q₁, p, hW, hH⟩)
  -- at this time every triple point is at this row
  have htriple : ∀ {s t u : ℝ}, bentCurve n c a b q₀ g T s = bentCurve n c a b q₀ g T t →
      bentCurve n c a b q₀ g T t = bentCurve n c a b q₀ g T u →
      ¬ Diagram.SameParam (0 : Fin 1) 0 s t → ¬ Diagram.SameParam (0 : Fin 1) 0 t u →
      ¬ Diagram.SameParam (0 : Fin 1) 0 s u →
      bentCurve n c a b q₀ g T s = !₂[a q₀, b (p + 1)] ∧ ∃ A B C, (({A, B, C} : Set ℝ) =
        {s / κ, t / κ, u / κ}) ∧ (∃ q : ℤ, A ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧
        (∃ q : ℤ, B ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧
        ∃ r : ℤ, C ∈ Ioo (2 * (r : ℝ) + 1) (2 * r + 2) := by
    intro s t u hst htu n₁ n₂ n₃
    obtain ⟨x₁, y₁⟩ := bentCurve_eq hst
    obtain ⟨x₂, y₂⟩ := bentCurve_eq htu
    obtain ⟨A, B, C, hset, hA, hB', hC, hd, hx, r, hr, -, -⟩ := h.triple_cases hT' hB.bound hc hc'
      x₁ x₂ y₁ y₂ (not_exists_div hn fun hk => n₁ ⟨rfl, hk⟩)
      (not_exists_div hn fun hk => n₂ ⟨rfl, hk⟩) (not_exists_div hn fun hk => n₃ ⟨rfl, hk⟩)
    refine ⟨?_, A, B, C, hset, hA, hB', hC⟩
    have hyy : stair b (shift c (s / κ + 1)) = b (p + 1) :=
      hB.injOn (Or.inl ⟨r + 1, hr.symm⟩) (Or.inl ⟨p + 1, rfl⟩) (by linarith)
    rw [bentCurve, hx, hyy]
  refine
    { not_sameParam₁₂ := nVW
      not_sameParam₁₃ := nVH
      not_sameParam₂₃ := nWH
      eq₁₂ := pV.trans pW.symm
      eq₂₃ := pW.trans pH.symm
      injective_fderiv := ?_
      deriv_ne_zero := fun _ s => deriv_bentCurve_ne_zero h hB.smooth hB.bound hT' hn hc hc' s
      transversal := ?_
      sameParam_of_eq := ?_
      eq_of_triple := ?_ }
  · exact injective_fderiv_triple hB.smooth hκ he hd0 yH dV dH wV wW wH hE₀ hE₁ hD gV gW gH
  · intro l m s t hst hne
    refine (det_bentCurve_or_touch h hB hT' hn hc hc' hst
      (fun hk => hne ⟨Subsingleton.elim l m, hk⟩)).resolve_right ?_
    rintro ⟨hg, hd, -⟩
    have hyy := hB.injOn (x₁ := stair b (shift c (s / (π / n) + 1))) (Or.inr hg)
      (Or.inl ⟨p + 1, rfl⟩) (by linarith)
    rw [hyy] at hg
    exact hB.crit_level (p + 1) hg
  · intro l s hs
    rw [Subsingleton.elim l 0]
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    obtain ⟨-, t₁⟩ := htriple (pV.trans pW.symm) (pW.trans (pV.symm.trans hs.symm)) nVW n₂ n₁
    obtain ⟨-, t₂⟩ := htriple (pV.trans pH.symm) (pH.trans (pV.symm.trans hs.symm)) nVH n₃ n₁
    rw [mul_div_cancel_right₀ _ hκ, mul_div_cancel_right₀ _ hκ] at t₁ t₂
    refine n₃ ⟨rfl, 0, ?_⟩
    rw [← eq_of_two_patterns hV hW hH t₁ t₂, div_mul_cancel₀ _ hκ]
    simp
  · intro l m o s t u hst htu n₁ n₂ n₃
    rw [pV]
    refine (htriple hst htu (fun hk => n₁ ?_) (fun hk => n₂ ?_) (fun hk => n₃ ?_)).1
    · exact ⟨Subsingleton.elim l m, hk.2⟩
    · exact ⟨Subsingleton.elim m o, hk.2⟩
    · exact ⟨Subsingleton.elim l o, hk.2⟩


/-- Two parameters of vertical parts of one class at one height are one parameter of the circle. -/
theorem IsPassing.sameTurn_of_vertical (h : IsPassing n K a b q₀ q₁) (hc : IsSmall K c)
    (hq : (n : ℤ) ∣ q - i) (hp : (n : ℤ) ∣ p - i) (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1))
    (hσ : σ ∈ Icc (2 * (p : ℝ)) (2 * p + 1))
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    ∃ k : ℤ, τ - σ = 2 * ((n * k : ℤ) : ℝ) := by
  obtain ⟨k, hk⟩ := dvd_sub hq hp
  refine ⟨k, ?_⟩
  have hq' : (q : ℝ) = p + (n * k : ℤ) := by exact_mod_cast (by omega : q = p + n * k)
  have := injOn_moving hc (q := q) (a := b)
    (sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd q).1)))
    (x₁ := τ + 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    (x₂ := σ + 2 * ((n * k : ℤ) : ℝ) + 1) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    (hy.trans (h.stair_shift_eq 0 c σ k).2.symm)
  linarith

/-- Near two parameters resting on the passing parts the system of the tangency is given by the
slope of the bend and the vertical velocities. -/
theorem planeDet_near_touch (h : IsPassing n K a b q₀ q₁) (hg : Differentiable ℝ g) (hn : 0 < n)
    (hc : IsSmall K c) {u s t : ℝ}
    (hs : s / (π / n) ∈ Icc (2 * (q₀ : ℝ)) (2 * q₀ + 1))
    (ht : t / (π / n) ∈ Icc (2 * (q₁ : ℝ)) (2 * q₁ + 1))
    (f₁ : 3 / 4 ≤ |stair b (shift c (s / (π / n) + 1)) - b q₀|)
    (f₂ : 3 / 4 ≤ |stair b (shift c (s / (π / n) + 1)) - b (q₀ + 1)|)
    (f₃ : 3 / 4 ≤ |stair b (shift c (t / (π / n) + 1)) - b q₁|)
    (f₄ : 3 / 4 ≤ |stair b (shift c (t / (π / n) + 1)) - b (q₁ + 1)|) :
    Diagram.planeDet (deriv (bentCurve n c a b q₀ g u) s) (deriv (bentCurve n c a b q₀ g u) t) =
      deriv g (stair b (shift c (s / (π / n) + 1))) *
        (deriv (fun x => stair b (shift c (x + 1))) (s / (π / n)) *
          deriv (fun x => stair b (shift c (x + 1))) (t / (π / n)) *
            ((π / n)⁻¹ * (π / n)⁻¹)) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hb := fun r => (h.step_snd r).2
  have hY : ∀ x, HasDerivAt (fun x => stair b (shift c (x + 1)))
      (deriv (fun x => stair b (shift c (x + 1))) x) x := fun x =>
    ((((contDiff_stair b).differentiable (by simp)) _).hasDerivAt.comp (x + 1)
      (hasDerivAt_shift c (x + 1))).comp_add_const x 1 |>.differentiableAt.hasDerivAt
  have hX : ∀ {x : ℝ} {r : ℤ}, x ∈ Icc (2 * (r : ℝ)) (2 * r + 1) →
      3 / 4 ≤ |stair b (shift c (x + 1)) - b r| →
      3 / 4 ≤ |stair b (shift c (x + 1)) - b (r + 1)| →
      HasDerivAt (bentX n c a b q₀ g u) (deriv g (stair b (shift c (x + 1))) *
        deriv (fun x => stair b (shift c (x + 1))) x * classBump n q₀ r) x := by
    intro x r hx g₁ g₂
    have := hasDerivAt_bentX (q₀ := q₀) (T := u) hg
      (eq_of_moving_near (a := pass n a q₀ _) hb hc hx g₁ g₂).2.1 (hY x)
    rwa [(eq_of_moving_near (a := classBump n q₀) hb hc hx g₁ g₂).1, zero_add] at this
  rw [(hasDerivAt_bentCurve (hX hs f₁ f₂) (hY _)).deriv,
    (hasDerivAt_bentCurve (hX ht f₃ f₄) (hY _)).deriv, Diagram.planeDet]
  simp only [classBump_of_dvd (show (n : ℤ) ∣ q₀ - q₀ by simp), classBump_of_not_dvd h.not_dvd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- At a critical height inside both parts the system of the tangency has injective derivative. -/
theorem injective_fderiv_touch (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) {e y V W : ℝ} (he : Real.cos e ≠ 0)
    (hy : deriv g y = 0)
    (hV : V ∈ Ioo (2 * (q₀ : ℝ)) (2 * q₀ + 1)) (hW : W ∈ Ioo (2 * (q₁ : ℝ)) (2 * q₁ + 1))
    (yV : stair b (shift c (V + 1)) = y) (yW : stair b (shift c (W + 1)) = y)
    (f₁ : 3 / 4 < |stair b (shift c (V + 1)) - b q₀|)
    (f₂ : 3 / 4 < |stair b (shift c (V + 1)) - b (q₀ + 1)|)
    (f₃ : 3 / 4 < |stair b (shift c (W + 1)) - b q₁|)
    (f₄ : 3 / 4 < |stair b (shift c (W + 1)) - b (q₁ + 1)|) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (bentCurve n c a b q₀ g (passDisp x.1) x.2.1 - bentCurve n c a b q₀ g (passDisp x.1) x.2.2,
        Diagram.planeDet (deriv (bentCurve n c a b q₀ g (passDisp x.1)) x.2.1)
          (deriv (bentCurve n c a b q₀ g (passDisp x.1)) x.2.2)))
      (e, V * (π / n), W * (π / n))) := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set κ := π / n with hκ₀
  have hκ : κ ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hk : κ⁻¹ ≠ 0 := inv_ne_zero hκ
  set Y : ℝ → ℝ := fun x => stair b (shift c (x + 1)) with hY₀
  have hYs : ContDiff ℝ ∞ Y := (contDiff_stair b).comp
    (contDiff_shift.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const)))
  have hYd : Differentiable ℝ (deriv Y) :=
    (contDiff_infty_iff_deriv.1 hYs).2.differentiable (by simp)
  have hgd := hB.smooth.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgd' : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.1 hB.smooth).2.differentiable (by simp)
  set M : ℝ × ℝ × ℝ → ℝ := fun x =>
    deriv g (Y (x.2.1 / κ)) * (deriv Y (x.2.1 / κ) * deriv Y (x.2.2 / κ) * (κ⁻¹ * κ⁻¹)) with hM
  -- near the point the second equation is given by the slope
  have hnear : (fun x : ℝ × ℝ × ℝ =>
      (bentCurve n c a b q₀ g (passDisp x.1) x.2.1 - bentCurve n c a b q₀ g (passDisp x.1) x.2.2,
        Diagram.planeDet (deriv (bentCurve n c a b q₀ g (passDisp x.1)) x.2.1)
          (deriv (bentCurve n c a b q₀ g (passDisp x.1)) x.2.2))) =ᶠ[𝓝 (e, V * κ, W * κ)]
      fun x => (bentCurve n c a b q₀ g (passDisp x.1) x.2.1 -
        bentCurve n c a b q₀ g (passDisp x.1) x.2.2, M x) := by
    have cs : Continuous fun x : ℝ × ℝ × ℝ => x.2.1 / κ := by fun_prop
    have ct : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 / κ := by fun_prop
    have eV : ((e, V * κ, W * κ) : ℝ × ℝ × ℝ).2.1 / κ = V := mul_div_cancel_right₀ _ hκ
    have eW : ((e, V * κ, W * κ) : ℝ × ℝ × ℝ).2.2 / κ = W := mul_div_cancel_right₀ _ hκ
    have far : ∀ {φ : ℝ × ℝ × ℝ → ℝ} {x₀ : ℝ} {r : ℤ}, Continuous φ → φ (e, V * κ, W * κ) = x₀ →
        3 / 4 < |Y x₀ - b r| → ∀ᶠ x in 𝓝 (e, V * κ, W * κ), 3 / 4 ≤ |Y (φ x) - b r| := by
      intro φ x₀ r hφ hx hlt
      have hcont : Continuous fun x => |Y (φ x) - b r| :=
        ((hYs.continuous.comp hφ).sub continuous_const).abs
      filter_upwards [(hcont.tendsto _).eventually (lt_mem_nhds (by rw [hx]; exact hlt))] with x
        hx' using hx'.le
    filter_upwards [(cs.tendsto _).eventually (by rw [eV]; exact Icc_mem_nhds hV.1 hV.2),
      (ct.tendsto _).eventually (by rw [eW]; exact Icc_mem_nhds hW.1 hW.2), far cs eV f₁,
      far cs eV f₂, far ct eW f₃, far ct eW f₄] with x g₀ g₀' g₁ g₂ g₃ g₄
    rw [planeDet_near_touch h hgd hn hc g₀ g₀' g₁ g₂ g₃ g₄]
  rw [hnear.fderiv_eq]
  refine injective_fderiv_of_line ?_ fun v hv => ?_
  · have hF := (contDiff_bentCurve_disp (n := n) (c := c) (a := a) (b := b) (q₀ := q₀)
      hB.smooth).differentiable (by simp)
    have h₁ : Differentiable ℝ fun x : ℝ × ℝ × ℝ =>
        bentCurve n c a b q₀ g (passDisp x.1) x.2.1 :=
      hF.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (by fun_prop)
    have h₂ : Differentiable ℝ fun x : ℝ × ℝ × ℝ =>
        bentCurve n c a b q₀ g (passDisp x.1) x.2.2 :=
      hF.comp (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (by fun_prop)
    have d₁ : Differentiable ℝ fun x : ℝ × ℝ × ℝ => x.2.1 / κ := by fun_prop
    have d₂ : Differentiable ℝ fun x : ℝ × ℝ × ℝ => x.2.2 / κ := by fun_prop
    have h₃ : Differentiable ℝ M :=
      (hgd'.comp ((hYs.differentiable (by simp)).comp d₁)).mul
        (((hYd.comp d₁).mul (hYd.comp d₂)).mul (differentiable_const _))
    exact ((h₁.sub h₂).prodMk h₃) _
  obtain ⟨du, dv, dw⟩ := v
  have hb := fun r => (h.step_snd r).2
  have hYd' : ∀ x, HasDerivAt Y (deriv Y x) x := fun x =>
    ((hYs.differentiable (by simp)) x).hasDerivAt
  have hE : ∀ {x : ℝ} {r : ℤ}, x ∈ Ioo (2 * (r : ℝ)) (2 * r + 1) → deriv Y x ≠ 0 := by
    intro x r hx
    obtain ⟨E, hE, hE'⟩ := exists_hasDerivAt_moving hc hc'
      (sub_ne_zero.1 (abs_pos.1 (two_pos.trans_le (h.step_snd r).1))) (τ := x + 1)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(hE.comp_add_const x 1).deriv]
    exact fun e' => by simp [e'] at hE'
  have vel : ∀ {x d : ℝ} {r : ℤ}, x ∈ Ioo (2 * (r : ℝ)) (2 * r + 1) → Y x = y →
      3 / 4 < |Y x - b r| → 3 / 4 < |Y x - b (r + 1)| →
      HasDerivAt (fun r : ℝ => bentCurve n c a b q₀ g (passDisp (e + r * du)) (x * κ + r * d))
        !₂[3 / 2 * (Real.cos e * du) * classBump n q₀ r, deriv Y x * (κ⁻¹ * d)] 0 := by
    intro x d r hx hyx g₁ g₂
    have hx' : x ∈ Icc (2 * (r : ℝ)) (2 * r + 1) := ⟨hx.1.le, hx.2.le⟩
    have hX := hasDerivAt_bentX (q₀ := q₀) (T := passDisp e) hgd
      (eq_of_moving_near (a := pass n a q₀ _) hb hc hx' g₁.le g₂.le).2.1 (hYd' x)
    rw [show stair b (shift c (x + 1)) = y from hyx, hy, zero_mul, zero_mul, add_zero] at hX
    have := hasDerivAt_bentCurve_line (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) (g := g)
      (e := e) (s := x * κ) (du := du) (ds := d)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact hX)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact hYd' x)
    rw [← hκ₀, mul_div_cancel_right₀ _ hκ, zero_mul, zero_add,
      (eq_of_moving_near (a := classBump n q₀) hb hc hx' g₁.le g₂.le).1] at this
    exact this
  have v₀ := vel (d := dv) hV yV f₁ f₂
  have v₁ := vel (d := dw) hW yW f₃ f₄
  have hτ : ∀ {x d : ℝ}, HasDerivAt (fun r : ℝ => (x * κ + r * d) / κ) (κ⁻¹ * d) 0 := by
    intro x d
    have := (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add (x * κ)).div_const κ
    simpa [div_eq_inv_mul] using this
  have e₀ : ∀ {x d : ℝ}, x = (x * κ + 0 * d) / κ := fun {x d} => by
    simp [mul_div_cancel_right₀ _ hκ]
  have m₀ : HasDerivAt (fun r : ℝ => deriv g (Y ((V * κ + r * dv) / κ)))
      (deriv (deriv g) y * (deriv Y V * (κ⁻¹ * dv))) 0 :=
    (hgd' y).hasDerivAt.comp_of_eq (x := (0 : ℝ)) ((hYd' V).comp_of_eq (x := (0 : ℝ)) hτ e₀)
      (by simp [mul_div_cancel_right₀ _ hκ, ← yV, hY₀])
  have m₁ : DifferentiableAt ℝ (fun r : ℝ => deriv Y ((V * κ + r * dv) / κ) *
      deriv Y ((W * κ + r * dw) / κ) * (κ⁻¹ * κ⁻¹)) 0 :=
    ((((hYd _).comp (0 : ℝ) hτ.differentiableAt).mul
      ((hYd _).comp (0 : ℝ) hτ.differentiableAt)).mul_const _ :)
  have hv' := (v₀.sub v₁).prodMk (m₀.mul m₁.hasDerivAt)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hv
  have key := hv.unique (hv'.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl))
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at key
  obtain ⟨k₁, k₂⟩ := key
  obtain ⟨x₁, y₁⟩ := coords_of_sub_eq_zero k₁.symm
  rw [classBump_of_dvd (show (n : ℤ) ∣ q₀ - q₀ by simp), classBump_of_not_dvd h.not_dvd] at x₁
  simp only [zero_mul, add_zero, mul_div_cancel_right₀ _ hκ,
    show Y V = y from yV, hy] at k₂
  have hdv : dv = 0 := by
    simpa [hB.crit_deriv y hy, hE hV, hE hW, hk] using k₂.symm
  have hdw : dw = 0 := by
    rw [hdv, mul_zero, mul_zero] at y₁
    simpa [hE hW, hk] using y₁.symm
  have hdu : du = 0 := by simpa [he] using x₁
  rw [hdu, hdv, hdw]
  rfl

/-- **A critical height inside both parts gives a tangency time.** -/
theorem isEventTimeAt_of_crit (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g) (hn : 0 < n)
    (hc : IsSmall K c) (hc' : 0 < c) {e y : ℝ} (he : Real.cos e ≠ 0)
    (hy : y ∈ passCrit b g q₀ q₁) (hT : passDisp e = -g y) :
    ∃ x, Diagram.IsEventTimeAt
      (fun u (_ : Fin 1) s => bentCurve n c a b q₀ g (passDisp u) s) e x := by
  obtain ⟨hy, s₀, s₁⟩ := hy
  have hb := fun r => (h.step_snd r).2
  obtain ⟨V, hV, yV, f₁, f₂⟩ := exists_far_vertical hb hc s₀
    (hB.crit_far y q₀ hy (.inl rfl)) (hB.crit_far y (q₀ + 1) hy (.inr (.inl rfl)))
  obtain ⟨W, hW, yW, f₃, f₄⟩ := exists_far_vertical hb hc s₁
    (hB.crit_far y q₁ hy (.inr (.inr (.inl rfl))))
    (hB.crit_far y (q₁ + 1) hy (.inr (.inr (.inr rfl))))
  set κ := π / n with hκ₀
  have hκ : κ ≠ 0 := div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne')
  have hT' : |passDisp e| ≤ 3 / 2 := abs_passDisp_le e
  have hd0 : passDisp e + g y = 0 := by rw [hT]; ring
  have hV' : V ∈ Icc (2 * (q₀ : ℝ)) (2 * q₀ + 1) := ⟨hV.1.le, hV.2.le⟩
  have hW' : W ∈ Icc (2 * (q₁ : ℝ)) (2 * q₁ + 1) := ⟨hW.1.le, hW.2.le⟩
  have pV : bentCurve n c a b q₀ g (passDisp e) (V * κ) = !₂[a q₀, y] := by
    rw [bentCurve, mul_div_cancel_right₀ _ hκ, bentX, yV, hd0, zero_mul, add_zero,
      (eq_of_moving_near (a := a) hb hc hV' f₁.le f₂.le).1]
  have pW : bentCurve n c a b q₀ g (passDisp e) (W * κ) = !₂[a q₀, y] := by
    rw [bentCurve, mul_div_cancel_right₀ _ hκ, bentX, yW, hd0, zero_mul, add_zero,
      (eq_of_moving_near (a := a) hb hc hW' f₃.le f₄.le).1, h.eq_fst]
  -- a touch at this time is this one
  have huniq : ∀ {s t : ℝ}, bentCurve n c a b q₀ g (passDisp e) s =
      bentCurve n c a b q₀ g (passDisp e) t → deriv g (stair b (shift c (s / κ + 1))) = 0 →
      IsTouch n c b q₀ q₁ (s / κ) (t / κ) →
      (∃ k : ℤ, V * κ - s = k * (2 * π)) ∧ ∃ k : ℤ, W * κ - t = k * (2 * π) := by
    intro s t hst hs ⟨q, p, hq, hp, hτ, hσ, _, _, _, _⟩
    have es : stair b (shift c (s / κ + 1)) = y := hB.crit_unique _ _ hs hy
    have et : stair b (shift c (t / κ + 1)) = y := (bentCurve_eq hst).2.symm.trans es
    obtain ⟨k, hk⟩ := h.sameTurn_of_vertical hc (i := q₀) (by simp) hq hV' hτ (yV.trans es.symm)
    obtain ⟨l, hl⟩ := h.sameTurn_of_vertical hc (i := q₁) (by simp) hp hW' hσ (yW.trans et.symm)
    exact ⟨exists_eq_add_of_div hn (j := k) (by rwa [← hκ₀, mul_div_cancel_right₀ _ hκ]),
      exists_eq_add_of_div hn (j := l) (by rwa [← hκ₀, mul_div_cancel_right₀ _ hκ])⟩
  refine ⟨_, Or.inr (Or.inl ⟨0, 0, V * κ, W * κ, ?_, rfl⟩)⟩
  refine
    { not_sameParam := not_sameParam_of_parts hn
        (Or.inl ⟨q₀, q₁, fun e' => h.not_dvd (dvd_sub_comm.1 e'), hV, hW⟩)
      eq := pV.trans pW.symm
      planeDet_eq_zero := ?_
      injective_fderiv := injective_fderiv_touch h hB hn hc hc' he hy hV hW yV yW f₁ f₂ f₃ f₄
      deriv_ne_zero := fun _ s => deriv_bentCurve_ne_zero h hB.smooth hB.bound hT' hn hc hc' s
      sameParam_of_planeDet_eq_zero := ?_
      no_triple := ?_ }
  · have := planeDet_near_touch h (hB.smooth.differentiable (by simp)) hn hc (u := passDisp e)
      (s := V * κ) (t := W * κ)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact hV')
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact hW')
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact f₁.le)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact f₂.le)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact f₃.le)
      (by rw [← hκ₀, mul_div_cancel_right₀ _ hκ]; exact f₄.le)
    rw [this, ← hκ₀, mul_div_cancel_right₀ _ hκ, yV, hy, zero_mul]
  · intro k l s t hst hne hdet
    rcases det_bentCurve_or_touch h hB hT' hn hc hc' hst
      (fun hk => hne ⟨Subsingleton.elim k l, hk⟩) with e' | ⟨hs, -, ht | ht⟩
    · exact absurd hdet e'
    · obtain ⟨a₁, a₂⟩ := huniq hst hs ht
      exact Or.inl ⟨⟨Subsingleton.elim _ _, a₁⟩, ⟨Subsingleton.elim _ _, a₂⟩⟩
    · rw [(bentCurve_eq hst).2] at hs
      obtain ⟨a₁, a₂⟩ := huniq hst.symm hs ht
      exact Or.inr ⟨⟨Subsingleton.elim _ _, a₂⟩, ⟨Subsingleton.elim _ _, a₁⟩⟩
  · intro k l m s t u hst htu
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    obtain ⟨x₁, y₁⟩ := bentCurve_eq hst
    obtain ⟨x₂, y₂⟩ := bentCurve_eq htu
    obtain ⟨-, -, -, -, -, -, -, hd, -, p, hp, -⟩ := h.triple_cases hT' hB.bound hc hc' x₁ x₂ y₁ y₂
      (not_exists_div hn fun hk => n₁ ⟨Subsingleton.elim k l, hk⟩)
      (not_exists_div hn fun hk => n₂ ⟨Subsingleton.elim l m, hk⟩)
      (not_exists_div hn fun hk => n₃ ⟨Subsingleton.elim k m, hk⟩)
    have hyy := hB.injOn (x₁ := stair b (shift c (s / (π / n) + 1))) (Or.inl ⟨p + 1, hp.symm⟩)
      (Or.inr hy) (by linarith)
    rw [hp] at hyy
    exact hB.crit_level (p + 1) (by rw [hyy]; exact hy)

/-- **Every exceptional displacement is an event time.** -/
theorem isEventTimeAt_bentCurve (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c) {e : ℝ} (he : Real.cos e ≠ 0)
    (hT : passDisp e ∈ passEvents a b g q₀ q₁) :
    ∃ x, Diagram.IsEventTimeAt
      (fun u (_ : Fin 1) s => bentCurve n c a b q₀ g (passDisp u) s) e x := by
  obtain ⟨y, hy | hy, e'⟩ := hT
  · obtain ⟨r, s, t, ht⟩ := isTripleTime_of_row h hB hn hc hc' he hy e'.symm
    exact ⟨_, Or.inr (Or.inr ⟨0, 0, 0, r, s, t, ht, rfl⟩)⟩
  · exact isEventTimeAt_of_crit h hB hn hc hc' he hy e'.symm

end LowDimensionalTopology.GridPicture
