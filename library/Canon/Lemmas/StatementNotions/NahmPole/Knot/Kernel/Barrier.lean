/-
A maximum principle on the half space for homogeneous functions singular along an axis.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A maximum principle off the knot

A non-negative function on the half space without the axis, invariant along the knot, homogeneous
of degree `2e` with `e (e + 1) ≤ 3/4`, small at the edge and bounded near the axis, whose square
root is subharmonic, vanishes: on the hemisphere it lies below every multiple of the square of the
barrier `R^e φ(y/R)`, `φ s = 1 + 5 s - s² + √(1 - log (1 - s)) / 20`, which is strictly
superharmonic, at least one, and infinite on the axis.

## Main results

* `KapustinWitten.KnotKernel.eq_zero_of_subharmonic`.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace KapustinWitten.KnotKernel

/-- The open half space without the axis of the knot. -/
def offAxis : Set Coord := {z | 0 < z 3 ∧ 0 < z 1 ^ 2 + z 2 ^ 2}

/-- The square of the distance to the knot. -/
def distSq (z : Coord) : ℝ := z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2

/-- The set off the axis is open. -/
theorem isOpen_offAxis : IsOpen offAxis :=
  (isOpen_lt continuous_const (continuous_apply 3)).inter
    (isOpen_lt continuous_const
      (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)))

/-- The height over the distance lies strictly between zero and one. -/
theorem height_mem {z : Coord} (hz : z ∈ offAxis) :
    0 < distSq z ∧ z 3 / √(distSq z) ∈ Ioo (0 : ℝ) 1 := by
  have h : z 3 ^ 2 < distSq z := by have := hz.2; simp only [distSq]; linarith
  have h0 := (sq_nonneg (z 3)).trans_lt h
  exact ⟨h0, div_pos hz.1 (sqrt_pos.2 h0),
    (div_lt_one (sqrt_pos.2 h0)).2 ((lt_sqrt hz.1.le).2 h)⟩

/-- The logarithmic part of the barrier. -/
def logPart (s : ℝ) : ℝ := √(1 - log (1 - s))

/-- The profile of the barrier. -/
def profile (s : ℝ) : ℝ := 1 + 5 * s - s ^ 2 + logPart s / 20

/-- Its derivative. -/
def profile₁ (s : ℝ) : ℝ := 5 - 2 * s + 1 / (2 * logPart s * (1 - s)) / 20

/-- Its second derivative. -/
def profile₂ (s : ℝ) : ℝ :=
  -2 + (logPart s - 1 / (2 * logPart s)) / (2 * logPart s ^ 2 * (1 - s) ^ 2) / 20

/-- The logarithmic part is at least one. -/
theorem one_le_logPart {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    1 ≤ logPart s ∧ logPart s ^ 2 = 1 - log (1 - s) := by
  have h : log (1 - s) ≤ 0 := log_nonpos (by linarith [hs.2]) (by linarith [hs.1])
  exact ⟨one_le_sqrt.2 (by linarith), sq_sqrt (by linarith)⟩

/-- The derivatives of the profile. -/
theorem hasDerivAt_profile {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt profile (profile₁ s) s ∧ HasDerivAt profile₁ (profile₂ s) s := by
  obtain ⟨h1, h2⟩ := one_le_logPart hs
  have h0 : logPart s ≠ 0 := by linarith
  have hs' : 1 - s ≠ 0 := by linarith [hs.2]
  have hne : 1 - log (1 - s) ≠ 0 := by rw [← h2]; positivity
  have hl : HasDerivAt logPart (1 / (2 * logPart s * (1 - s))) s := by
    refine ((((hasDerivAt_id s).const_sub 1).log hs').const_sub 1 |>.sqrt hne).congr_deriv ?_
    show -(-1 / (1 - s)) / (2 * logPart s) = _
    field_simp
  refine ⟨((((hasDerivAt_id s).const_mul 5).const_add 1).sub ((hasDerivAt_pow 2 s))
    |>.add (hl.div_const 20)).congr_deriv (by simp [profile₁]), ?_⟩
  have hd := (hl.const_mul 2).mul ((hasDerivAt_id s).const_sub 1)
  have hi := (hd.inv (by simp [h0, hs'])).div_const 20
  refine ((((hasDerivAt_id s).const_mul 2).const_sub 5).add hi).congr_deriv ?_
      |>.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [profile₁])
  simp only [id, profile₂, Pi.mul_apply]
  field_simp
  ring

/-- The profile is positive, at least one twentieth of its logarithmic part, and gives a strictly
superharmonic function for every degree `e` with `e (e + 1) ≤ 3/4`. -/
theorem profile_spec {s c : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hc : c ≤ 3 / 4) :
    1 ≤ profile s ∧ logPart s / 20 ≤ profile s ∧
      c * profile s - 2 * s * profile₁ s + (1 - s ^ 2) * profile₂ s < 0 := by
  obtain ⟨h1, h2⟩ := one_le_logPart hs
  have hs2 : s ^ 2 ≤ s := by nlinarith [hs.1, hs.2]
  have hp1 : 1 ≤ profile s := by unfold profile; linarith [hs.1]
  refine ⟨hp1, by unfold profile; linarith [hs.1], ?_⟩
  set u := logPart s with hu
  have h0 : u ≠ 0 := by linarith
  have hs' : 1 - s ≠ 0 := by linarith [hs.2]
  have hw : 0 < 1 - s := by linarith [hs.2]
  have e : c * profile s - 2 * s * profile₁ s + (1 - s ^ 2) * profile₂ s = c * profile s +
      (-2 - 10 * s + 6 * s ^ 2) + (1 / (2 * u) - (1 + s) / (4 * u ^ 3 * (1 - s))) / 20 := by
    rw [profile₁, profile₂, ← hu]
    field_simp
    ring
  rw [e]
  have hc' : c * profile s ≤ 3 / 4 * profile s := mul_le_mul_of_nonneg_right hc (by linarith)
  have hpu : profile s = 1 + 5 * s - s ^ 2 + u / 20 := rfl
  have h2u : 1 / (2 * u) ≤ 1 / 2 * u := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hneg : 0 ≤ (1 + s) / (4 * u ^ 3 * (1 - s)) := by have := hs.1; positivity
  rcases le_or_gt u 20 with hle | hgt
  · nlinarith [hs.1]
  · have he : 1 / (1 - s) = exp (u ^ 2 - 1) := by
      rw [h2, sub_sub_cancel_left, exp_neg, exp_log hw, one_div]
    have hx : (u ^ 2 - 1) ^ 3 / 6 ≤ exp (u ^ 2 - 1) := by
      simpa [Nat.factorial] using pow_div_factorial_le_exp (u ^ 2 - 1) (by nlinarith) 3
    have hbig : 30 * u ^ 4 ≤ (u ^ 2 - 1) ^ 3 := by
      have hh : u ^ 2 / 2 ≤ u ^ 2 - 1 := by nlinarith
      calc 30 * u ^ 4 ≤ (u ^ 2 / 2) ^ 3 := by
            have : 0 ≤ u ^ 4 * (u ^ 2 - 240) := mul_nonneg (by positivity) (by nlinarith)
            linarith
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hh 3
    have : 5 / 4 * u ≤ (1 + s) / (4 * u ^ 3 * (1 - s)) := by
      rw [show (1 + s) / (4 * u ^ 3 * (1 - s)) = (1 + s) * (1 / (1 - s)) / (4 * u ^ 3) by
        field_simp, he, le_div_iff₀ (by positivity)]
      nlinarith [hs.1, exp_pos (u ^ 2 - 1)]
    nlinarith [hs.1]

/-- The barrier `R^e φ (y/R)`. -/
def barrier (e : ℝ) (z : Coord) : ℝ := distSq z ^ (e / 2) * profile (z 3 / √(distSq z))

/-- Its derivatives along the axes. -/
def barrier₁ (e : ℝ) (a : Fin 3) (z : Coord) : ℝ :=
  distSq z ^ (e / 2 - 1) * z a.succ *
      (e * profile (z 3 / √(distSq z)) - z 3 / √(distSq z) * profile₁ (z 3 / √(distSq z))) +
    (if a = 2 then 1 else 0) * (distSq z ^ (e / 2) / √(distSq z) * profile₁ (z 3 / √(distSq z)))

/-- The derivatives of the coordinates along an axis. -/
theorem hasDerivAt_coord (z : Coord) (a : Fin 3) :
    HasDerivAt (fun t => distSq (Function.update z a.succ t)) (2 * z a.succ) (z a.succ) ∧
      HasDerivAt (fun t => Function.update z a.succ t a.succ) 1 (z a.succ) ∧
      HasDerivAt (fun t => Function.update z a.succ t 3) (if a = 2 then 1 else 0) (z a.succ) := by
  have h : ∀ i, HasDerivAt (fun t => Function.update z a.succ t i)
      (if a.succ = i then 1 else 0) (z a.succ) := fun i => by
    simpa [Pi.single_apply, eq_comm] using hasDerivAt_pi.1 (hasDerivAt_update z a.succ (z a.succ)) i
  refine ⟨((((h 1).pow 2).add ((h 2).pow 2)).add ((h 3).pow 2)).congr_deriv ?_,
    (h a.succ).congr_deriv (if_pos rfl),
    (h 3).congr_deriv (by fin_cases a <;> rfl)⟩
  fin_cases a <;> simp

/-- The barrier has these derivatives off the axis, and at distance one is strictly
superharmonic. -/
theorem hasDerivAt_barrier (e : ℝ) {z : Coord} (hz : z ∈ offAxis) :
    (∀ a : Fin 3, HasDerivAt (fun t => barrier e (Function.update z a.succ t)) (barrier₁ e a z)
      (z a.succ)) ∧
    (e * (e + 1) ≤ 3 / 4 → distSq z = 1 → ∃ S : Fin 3 → ℝ, ∑ a, S a < 0 ∧ ∀ a : Fin 3,
      HasDerivAt (fun t => barrier₁ e a (Function.update z a.succ t)) (S a) (z a.succ)) := by
  obtain ⟨hR, hs⟩ := height_mem hz
  obtain ⟨hp, hp'⟩ := hasDerivAt_profile hs
  set R := distSq z
  set s := z 3 / √R with hsdef
  let δ : Fin 3 → ℝ := fun a => if a = 2 then 1 else 0
  have hq : ∀ a : Fin 3, HasDerivAt (fun t => √(distSq (Function.update z a.succ t)))
      (z a.succ / √R) (z a.succ) := fun a =>
    ((hasDerivAt_coord z a).1.sqrt (by simpa using hR.ne')).congr_deriv (by
      simp only [Function.update_eq_self, R]
      field_simp)
  have hsd : ∀ a : Fin 3, HasDerivAt
      (fun t => Function.update z a.succ t 3 / √(distSq (Function.update z a.succ t)))
      ((δ a * √R - z 3 * (z a.succ / √R)) / √R ^ 2) (z a.succ) := fun a =>
    ((hasDerivAt_coord z a).2.2.div (hq a)
      (by simp only [Function.update_eq_self]; exact (sqrt_pos.2 hR).ne')).congr_deriv
        (by simp [δ, R])
  have hpow : ∀ (k : ℝ) (a : Fin 3), HasDerivAt (fun t => distSq (Function.update z a.succ t) ^ k)
      (2 * z a.succ * k * R ^ (k - 1)) (z a.succ) := fun k a =>
    ((hasDerivAt_coord z a).1.rpow_const (Or.inl (by simpa using hR.ne'))).congr_deriv (by simp [R])
  have hcp : ∀ a : Fin 3, HasDerivAt (fun t => profile (Function.update z a.succ t 3 /
      √(distSq (Function.update z a.succ t)))) (profile₁ s * ((δ a * √R - z 3 * (z a.succ / √R)) /
      √R ^ 2)) (z a.succ) := fun a =>
    HasDerivAt.comp_of_eq _ hp (hsd a) (by simp [s, R])
  have hcp' : ∀ a : Fin 3, HasDerivAt (fun t => profile₁ (Function.update z a.succ t 3 /
      √(distSq (Function.update z a.succ t)))) (profile₂ s * ((δ a * √R - z 3 * (z a.succ / √R)) /
      √R ^ 2)) (z a.succ) := fun a =>
    HasDerivAt.comp_of_eq _ hp' (hsd a) (by simp [s, R])
  have hsR : √R ≠ 0 := (sqrt_pos.2 hR).ne'
  have hRR : √R ^ 2 = R := sq_sqrt hR.le
  refine ⟨fun a => ((hpow (e / 2) a).mul (hcp a)).congr_deriv ?_, fun he h1 => ?_⟩
  · simp only [Function.update_eq_self, barrier₁, δ]
    rw [show z 3 / √(distSq z) = s from rfl, show distSq z = R from rfl, rpow_sub_one hR.ne',
      hsdef]
    rw [← hsdef]
    field_simp
    rw [hRR]
    have hz3 : z 3 = s * √R := by rw [hsdef]; field_simp
    rw [hz3]
    split_ifs <;> linear_combination (z a.succ * e * profile s * √R) * hRR
  · have hq1 : √R = 1 := by rw [show R = 1 from h1, sqrt_one]
    let A := e * profile s - s * profile₁ s
    let S : Fin 3 → ℝ := fun a => (e - 2) * z a.succ ^ 2 * A + A +
      z a.succ * ((e - 1) * profile₁ s - s * profile₂ s) * (δ a - s * z a.succ) +
      δ a * ((e - 1) * z a.succ * profile₁ s + profile₂ s * (δ a - s * z a.succ))
    refine ⟨S, ?_, fun a => ?_⟩
    · have h3 : s = z 3 := by rw [hsdef, hq1, div_one]
      have key : ∑ a, S a = e * (e + 1) * profile s - 2 * s * profile₁ s +
          (1 - s ^ 2) * profile₂ s := by
        simp only [Fin.sum_univ_three, S, A, δ,
          show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl,
          show (Fin.succ 2 : Fin 4) = 3 from rfl]
        simp only [show ((0 : Fin 3) = 2) = False by decide,
          show ((1 : Fin 3) = 2) = False by decide, if_false, if_true, ← h3]
        have hsum : z 1 ^ 2 + z 2 ^ 2 + s ^ 2 = 1 := h3.symm ▸ h1
        linear_combination ((e - 2) * (e * profile s - s * profile₁ s) -
          s * ((e - 1) * profile₁ s - s * profile₂ s)) * hsum
      rw [key]
      exact (profile_spec hs he).2.2
    · refine ((((hpow (e / 2 - 1) a).mul (hasDerivAt_coord z a).2.1).mul
        (((hcp a).const_mul e).sub ((hsd a).mul (hcp' a)))).add
        ((((hpow (e / 2) a).div (hq a) (by simp only [Function.update_eq_self]; exact hsR)).mul
          (hcp' a)).const_mul (δ a))).congr_deriv ?_
      simp only [Function.update_eq_self, Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
      rw [show z 3 / √(distSq z) = s from rfl, show distSq z = R from rfl, hq1,
        show R = 1 from h1, one_rpow, one_rpow, one_rpow, show z 3 = s by rw [hsdef, hq1, div_one]]
      simp only [S, A]
      ring

/-- The barrier is positive and homogeneous. -/
theorem barrier_spec (e : ℝ) {z : Coord} (hz : z ∈ offAxis) :
    0 < barrier e z ∧ ∀ c : ℝ, 0 < c → barrier e (c • z) = c ^ e * barrier e z := by
  obtain ⟨hR, hs⟩ := height_mem hz
  refine ⟨mul_pos (rpow_pos_of_pos hR _)
    (by linarith [(profile_spec hs (le_refl (3 / 4))).1]), fun c hc => ?_⟩
  have hd : distSq (c • z) = c ^ 2 * distSq z := by simp [distSq]; ring
  have hp : (c ^ 2 * distSq z) ^ (e / 2) = c ^ e * distSq z ^ (e / 2) := by
    rw [mul_rpow (by positivity) hR.le, ← rpow_natCast, ← rpow_mul hc.le,
      show ((2 : ℕ) : ℝ) * (e / 2) = e by push_cast; ring]
  rw [barrier, barrier, hd, hp, sqrt_mul (by positivity), sqrt_sq hc.le,
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne', mul_assoc]

/-- At a local maximum the second derivative is not positive. -/
theorem deriv_deriv_nonpos {g g₁ : ℝ → ℝ} {x c : ℝ} (hg : ∀ᶠ t in 𝓝 x, HasDerivAt g (g₁ t) t)
    (hg₁ : HasDerivAt g₁ c x) (hmax : IsLocalMax g x) : g₁ x = 0 ∧ c ≤ 0 := by
  have hx := hg.self_of_nhds
  have he : deriv g =ᶠ[𝓝 x] g₁ := hg.mono fun t ht => ht.deriv
  refine ⟨hmax.hasDerivAt_eq_zero hx, not_lt.1 fun hc => ?_⟩
  have hd : deriv (deriv g) x = c := he.deriv_eq.trans hg₁.deriv
  have hmin := isLocalMin_of_deriv_deriv_pos (hd.symm ▸ hc)
    (hx.deriv.trans (hmax.hasDerivAt_eq_zero hx)) hx.continuousAt
  have hconst : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [hmax, hmin] with t h1 h2 using le_antisymm h1 h2
  have h0 : deriv g =ᶠ[𝓝 x] fun _ => 0 := hconst.deriv.trans (by simp)
  have : deriv (deriv g) x = 0 := h0.deriv_eq.trans (deriv_const x 0)
  linarith

/-- The maximum principle: a function as in the title vanishes off the axis. -/
theorem eq_zero_of_subharmonic {f : Coord → ℝ} {e : ℝ} (he : e * (e + 1) ≤ 3 / 4)
    (hf0 : ∀ z ∈ offAxis, 0 ≤ f z) (hcont : ContinuousOn f offAxis)
    (hinv : ∀ z ∈ offAxis, ∀ t, f (Function.update z 0 t) = f z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z ∈ offAxis, f (c • z) = c ^ (2 * e) * f z)
    {D S : Fin 3 → Coord → ℝ}
    (hD : ∀ a : Fin 3, ∀ z ∈ offAxis,
      HasDerivAt (fun t => f (Function.update z a.succ t)) (D a z) (z a.succ))
    (hS : ∀ a : Fin 3, ∀ z ∈ offAxis,
      HasDerivAt (fun t => D a (Function.update z a.succ t)) (S a z) (z a.succ))
    (hsub : ∀ z ∈ offAxis, ∑ a, D a z ^ 2 ≤ 2 * f z * ∑ a, S a z)
    (hedge : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ offAxis, distSq z = 1 → z 3 < δ → f z ≤ ε)
    (haxis : ∃ δ > 0, ∃ B, ∀ z ∈ offAxis, distSq z = 1 → z 1 ^ 2 + z 2 ^ 2 < δ → f z ≤ B) :
    ∀ z ∈ offAxis, f z = 0 := by
  by_contra hne
  obtain ⟨z₁, hz₁, hne⟩ := not_forall₂.1 hne
  let q : Coord → ℝ := fun z => f z / barrier e z ^ 2
  let norm₁ : Coord → Coord := fun z => Function.update ((√(distSq z))⁻¹ • z) 0 0
  have hnorm : ∀ z ∈ offAxis, norm₁ z ∈ offAxis ∧ distSq (norm₁ z) = 1 ∧ norm₁ z 0 = 0 ∧
      q (norm₁ z) = q z := by
    intro z hz
    obtain ⟨hR, -⟩ := height_mem hz
    have hc : 0 < (√(distSq z))⁻¹ := inv_pos.2 (sqrt_pos.2 hR)
    have hb : (√(distSq z))⁻¹ • z ∈ offAxis := ⟨mul_pos hc hz.1, by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
      exact mul_pos (pow_pos hc 2) hz.2⟩
    have hmem : ∀ (w : Coord) t, w ∈ offAxis → Function.update w 0 t ∈ offAxis := fun w t hw => by
      simpa [offAxis] using hw
    refine ⟨hmem _ _ hb, ?_, Function.update_self .., ?_⟩
    · have e2 : (√(distSq z))⁻¹ ^ 2 * distSq z = 1 := by
        rw [inv_pow, sq_sqrt hR.le, inv_mul_cancel₀ hR.ne']
      simp [norm₁, distSq, mul_pow, ← mul_add] at e2 ⊢
      exact e2
    · have hb0 : barrier e (norm₁ z) = barrier e ((√(distSq z))⁻¹ • z) := by
        simp [barrier, norm₁, distSq]
      simp only [q, hb0, show f (norm₁ z) = _ from hinv _ hb 0, hhom _ hc _ hz,
        (barrier_spec e hz).2 _ hc]
      rw [show 2 * e = e * (2 : ℕ) by push_cast; ring, rpow_mul hc.le, rpow_natCast, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (rpow_pos_of_pos hc _).ne')
  have hq1 : 0 < q z₁ := div_pos ((hf0 _ hz₁).lt_of_ne' hne) (pow_pos (barrier_spec e hz₁).1 2)
  obtain ⟨δ₁, hδ₁, hedge⟩ := hedge (q z₁ / 2) (half_pos hq1)
  obtain ⟨δ₂, hδ₂, B, haxis⟩ := haxis
  set η := min δ₂ (exp (-(400 * max B 0 / q z₁)))
  let K : Set Coord := {z | z 0 = 0 ∧ distSq z = 1 ∧ δ₁ ≤ z 3 ∧ η ≤ z 1 ^ 2 + z 2 ^ 2}
  have hη : 0 < η := lt_min hδ₂ (exp_pos _)
  have hKo : K ⊆ offAxis := fun z hz => ⟨hδ₁.trans_le hz.2.2.1, hη.trans_le hz.2.2.2⟩
  have hlow : ∀ z ∈ offAxis, distSq z = 1 → z 0 = 0 → q z₁ ≤ q z → z ∈ K := by
    intro z hz h1 h0 hle
    obtain ⟨-, hs⟩ := height_mem hz
    obtain ⟨hp1, hp2, -⟩ := profile_spec hs (le_refl (3 / 4))
    have hb : barrier e z = profile (z 3) := by simp [barrier, h1]
    simp only [h1, sqrt_one, div_one] at hp1 hp2 hs
    rw [show q z = f z / barrier e z ^ 2 from rfl, hb,
      le_div_iff₀ (by positivity : (0 : ℝ) < profile (z 3) ^ 2)] at hle
    refine ⟨h0, h1, not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
    · nlinarith [hedge z hz h1 h, hq1, mul_le_mul_of_nonneg_left
        (one_le_pow₀ hp1 : (1 : ℝ) ≤ profile (z 3) ^ 2) hq1.le]
    · obtain ⟨hl1, hl2⟩ := one_le_logPart hs
      have hB := (haxis z hz h1 (h.trans_le (min_le_left _ _))).trans (le_max_left B 0)
      have hr : 1 - z 3 ≤ exp (-(400 * max B 0 / q z₁)) := by
        refine le_trans ?_ (h.le.trans (min_le_right _ _))
        simp only [distSq] at h1
        nlinarith [hs.1, hs.2]
      have hlog := log_le_log (by linarith [hs.2]) hr
      rw [log_exp] at hlog
      have h400 : 400 * max B 0 / q z₁ + 1 ≤ logPart (z 3) ^ 2 := by rw [hl2]; linarith
      rw [div_add_one hq1.ne', div_le_iff₀ hq1] at h400
      have := pow_le_pow_left₀ (by linarith) hp2 2
      nlinarith
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : Coord)) (r := 1)).subset fun z hz => ?_)
    · exact (isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_eq (show Continuous distSq by unfold distSq; fun_prop) continuous_const).inter
          ((isClosed_le continuous_const (continuous_apply 3)).inter
            (isClosed_le continuous_const (((continuous_apply 1).pow 2).add
                ((continuous_apply 2).pow 2)))))
    · obtain ⟨h0, h1, -, -⟩ := hz
      simp only [distSq] at h1
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [norm_eq_abs, abs_le_one_iff_mul_self_le_one]
      fin_cases i <;>
        simp <;> nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
  have hbc : ContinuousOn (barrier e) offAxis := by
    intro z hz
    obtain ⟨hR, hs⟩ := height_mem hz
    have hd : ContinuousAt distSq z := by unfold distSq; fun_prop
    exact ((hd.rpow_const (Or.inl hR.ne')).mul
      (ContinuousAt.comp (g := profile) (hasDerivAt_profile hs).1.continuousAt
        ((continuous_apply 3).continuousAt.div (hd.sqrt) (sqrt_pos.2 hR).ne'))).continuousWithinAt
  obtain ⟨hn, h1, h0, hq⟩ := hnorm z₁ hz₁
  obtain ⟨p, hpK, hmax⟩ := hKc.exists_isMaxOn ⟨_, hlow _ hn h1 h0 hq.ge⟩
    ((hcont.div (hbc.pow 2) fun z hz => pow_ne_zero 2 (barrier_spec e hz).1.ne').mono hKo)
  have hp := hKo hpK
  have hqp : q z₁ ≤ q p := hq ▸ hmax (hlow _ hn h1 h0 hq.ge)
  have hglob : ∀ z ∈ offAxis, f z ≤ q p * barrier e z ^ 2 := fun z hz => by
    rw [← div_le_iff₀ (pow_pos (barrier_spec e hz).1 2)]
    obtain ⟨hz', h1', h0', hq'⟩ := hnorm z hz
    refine hq'.ge.trans ?_
    rcases le_or_gt (q z₁) (q (norm₁ z)) with h | h
    · exact hmax (hlow _ hz' h1' h0' h)
    · exact h.le.trans hqp
  set b := barrier e p with hb
  have hb0 : 0 < b := (barrier_spec e hp).1
  have heq : f p = q p * b ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hb0.ne')).symm
  obtain ⟨T, hT, hT'⟩ := (hasDerivAt_barrier e hp).2 he hpK.2.1
  have key : ∀ a : Fin 3, D a p = q p * (2 * b * barrier₁ e a p) ∧
      S a p ≤ q p * (2 * (barrier₁ e a p ^ 2 + b * T a)) := by
    intro a
    have hev : ∀ᶠ t in 𝓝 (p a.succ), Function.update p a.succ t ∈ offAxis :=
      (continuous_const.update a.succ continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_offAxis.mem_nhds (by simpa using hp))
    have h := deriv_deriv_nonpos
      (g := fun t => f (Function.update p a.succ t) -
        q p * barrier e (Function.update p a.succ t) ^ 2)
      (g₁ := fun t => D a (Function.update p a.succ t) -
        q p * (2 * barrier e (Function.update p a.succ t) * barrier₁ e a
            (Function.update p a.succ t)))
      (c := S a p - q p * (2 * (barrier₁ e a p ^ 2 + b * T a))) (x := p a.succ) ?_ ?_ ?_
    · simp only [Function.update_eq_self] at h
      exact ⟨sub_eq_zero.1 h.1, sub_nonpos.1 h.2⟩
    · filter_upwards [hev] with t ht
      have hD' := hD a _ ht
      have hB' := (hasDerivAt_barrier e ht).1 a
      simp only [Function.update_idem, Function.update_self] at hD' hB'
      refine (hD'.sub ((hB'.pow 2).const_mul (q p))).congr_deriv ?_
      simp
    · refine ((hS a p hp).sub (((((hasDerivAt_barrier e hp).1 a).const_mul 2).mul
        (hT' a)).const_mul (q p))).congr_deriv ?_
      simp only [Function.update_eq_self, hb]
      ring
    · filter_upwards [hev] with t ht
      simp only [Function.update_eq_self, ← hb, heq, sub_self, sub_nonpos]
      exact hglob _ ht
  have hs := hsub p hp
  rw [heq, Fin.sum_univ_three, Fin.sum_univ_three, (key 0).1, (key 1).1, (key 2).1] at hs
  rw [Fin.sum_univ_three] at hT
  have hM := hq1.trans_le hqp
  have h2 : 2 * (q p * b ^ 2) * (S 0 p + S 1 p + S 2 p) ≤ 2 * (q p * b ^ 2) *
      (q p * (2 * (barrier₁ e 0 p ^ 2 + barrier₁ e 1 p ^ 2 + barrier₁ e 2 p ^ 2 +
        b * (T 0 + T 1 + T 2)))) :=
    mul_le_mul_of_nonneg_left (by linarith [(key 0).2, (key 1).2, (key 2).2]) (by positivity)
  have h3 : 0 < q p ^ 2 * b ^ 3 * (-(T 0 + T 1 + T 2)) :=
    mul_pos (mul_pos (pow_pos hM 2) (pow_pos hb0 3)) (by linarith)
  linarith

end KapustinWitten.KnotKernel

end
