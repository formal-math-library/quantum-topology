import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.TwistWindow
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Knot.Linking.Loop

/-!
# The linking of the circle round the twisted strands

In the chart of a window of twisting the unit circle bounds a disc through which the first `m`
strands pass upwards. Tilted to before the turns begin, it is crossed over by each of them once in
front and once behind, so it links a braid with one cycle `m` times.

## Main results

* `Canon.BraidWord.TwistWindow.loopLinking_chart_circle`
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

private abbrev V := EuclideanSpace ℝ (Fin 3)

namespace BraidWord.TwistWindow

open StrandSystem

variable {n m : ℕ} (w : BraidWord n) (W : TwistWindow m)

lemma chart_horizontalCircle (s : ℝ) :
    W.chart w (HopfPair.horizontalCircle s) =
      sweep (((w.length : ℝ) + W.time 0) / (w.length + 2))
        (((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * s), W.radius * sin (2 * π * s)) := by
  rw [W.chart_of_abs_le w (by simp [HopfPair.horizontalCircle])]
  simp [HopfPair.horizontalCircle]

/-- The time at which the tilted circle passes. -/
private def tiltTime (s : ℝ) : ℝ := 1 / 4 + sin (2 * π * s) / 8

private lemma tiltTime_mem (s : ℝ) : tiltTime s ∈ Icc (0 : ℝ) (1 / 2) := by
  constructor <;> simp only [tiltTime] <;>
    linarith [neg_one_le_sin (2 * π * s), sin_le_one (2 * π * s)]

/-- The circle of the cylinder at given times of the window. -/
private def loopAt (τ : ℝ → ℝ) (s : ℝ) : V :=
  sweep (((w.length : ℝ) + τ s) / (w.length + 2))
    (((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * s), W.radius * sin (2 * π * s))

private lemma loopAt_ne (k : ℤ) {τ : ℝ → ℝ} {s : ℝ} (hτ : τ s ∈ Ico (0 : ℝ) 2) (p : Fin n)
    (θ : ℝ) : loopAt w W τ s ≠ sweep θ ((W.closure w k).point p θ) := by
  intro e
  obtain ⟨hv, j, hj⟩ := sweep_eq_sweep e
  rw [closure, hj, w.turnedClosure_point_window _ _ _ p hτ] at hv
  apply W.sq_ne_radius_sq ((track w).perm (((1 * (track w).perm : Equiv.Perm (Fin n)) ^ j) p))
  rw [← turned_sub_sq_add_sq m (W.angle k (τ s)), ← hv]
  simp only [add_sub_cancel_left]
  linear_combination W.radius ^ 2 * sin_sq_add_cos_sq (2 * π * s)

private lemma periodic_loopAt {τ : ℝ → ℝ} (h : Periodic τ 1) : Periodic (loopAt w W τ) 1 := by
  intro s
  simp only [loopAt, h s, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

private lemma contDiff_loopAt {τ : ℝ → ℝ} (h : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (loopAt w W τ) :=
  contDiff_sweep (by fun_prop) (by fun_prop)

/-- Two loops in the plane at one point: one moves outwards, the other turns about the origin. -/
private lemma planeCross_pos {γ δ : ℝ → V} {s u A B : ℝ} {a θ φ : ℝ → ℝ} {a' θ' φ' : ℝ}
    (hγ : DifferentiableAt ℝ γ s) (hδ : DifferentiableAt ℝ δ u)
    (hγ0 : ∀ t, γ t 0 = exp (-a t) * cos (θ t) ∧ γ t 1 = exp (-a t) * sin (θ t))
    (hδ0 : ∀ᶠ t in nhds u, δ t 0 = exp (-B) * cos (φ t) ∧ δ t 1 = exp (-B) * sin (φ t))
    (ha : HasDerivAt a a' s) (hθ : HasDerivAt θ θ' s) (hφ : HasDerivAt φ φ' u)
    (hA : φ u = θ s + A) (hAc : cos A = 1 ∧ sin A = 0)
    (ha' : a' < 0) (hφ' : 0 < φ') :
    0 < Link.planeCross (deriv γ s 0, deriv γ s 1) (deriv δ u 0, deriv δ u 1) := by
  have hd : ∀ {f : ℝ → V} {x : ℝ}, DifferentiableAt ℝ f x → ∀ i,
      deriv f x i = deriv (fun t => f t i) x := fun hf i =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt).deriv).symm
  have hg0 : deriv (fun t => γ t 0) s = _ := ((ha.fun_neg.exp.mul hθ.cos).congr_of_eventuallyEq
    (.of_forall fun t => (hγ0 t).1)).deriv
  have hg1 : deriv (fun t => γ t 1) s = _ := ((ha.fun_neg.exp.mul hθ.sin).congr_of_eventuallyEq
    (.of_forall fun t => (hγ0 t).2)).deriv
  have hd0 : deriv (fun t => δ t 0) u = _ := ((hφ.cos.const_mul (exp (-B))).congr_of_eventuallyEq
    (hδ0.mono fun t h => h.1)).deriv
  have hd1 : deriv (fun t => δ t 1) u = _ := ((hφ.sin.const_mul (exp (-B))).congr_of_eventuallyEq
    (hδ0.mono fun t h => h.2)).deriv
  rw [hd hγ, hd hγ, hd hδ, hd hδ, hg0, hg1, hd0, hd1, hA, cos_add, sin_add, hAc.1, hAc.2]
  simp only [Link.planeCross, mul_one, mul_zero, sub_zero, add_zero]
  have : 0 < exp (-a s) * exp (-B) * φ' * (-a') := by
    have : 0 < -a' := by linarith
    positivity
  nlinarith [sin_sq_add_cos_sq (θ s)]

/-- The circle of the cylinder links a twisted braid with one cycle as often as strands pass
through its disc. -/
theorem loopLinking_chart_circle (k : ℤ) (c : (W.closure w k).Component) (hmn : m ≤ n)
    (hcyc : ∀ p q, (W.closure w k).perm.SameCycle p q) :
    loopLinking (fun s => W.chart w (HopfPair.horizontalCircle s))
      ((W.closure w k).sweptCurve c) = m := by
  set δ := (W.closure w k).sweptCurve c
  set γ := loopAt w W tiltTime with hγdef
  have hδs := (W.closure w k).contDiff_sweptCurve c
  have htilt : ContDiff ℝ ∞ tiltTime := by unfold tiltTime; fun_prop
  have htiltp : Periodic tiltTime 1 := fun s => by
    simp [tiltTime, mul_add, sin_add_two_pi]
  have hne : ∀ s t, γ s ≠ δ t := fun s t =>
    loopAt_ne w W k ⟨(tiltTime_mem s).1, (tiltTime_mem s).2.trans_lt (by norm_num)⟩ _ _
  have hh : W.time 0 ∈ Ico (0 : ℝ) 2 := W.time_mem (by simp)
  -- tilt the circle to before the turns
  have h1 : loopLinking (fun s => W.chart w (HopfPair.horizontalCircle s)) δ = loopLinking γ δ := by
    rw [show (fun s => W.chart w (HopfPair.horizontalCircle s)) =
      loopAt w W fun _ => W.time 0 from funext (chart_horizontalCircle w W)]
    have h := loopLinking_eq_of_homotopy
      (Γ := fun u => loopAt w W fun s => (1 - u) * W.time 0 + u * tiltTime s) (Δ := fun _ => δ)
      ?_ (hδs.continuous.comp continuous_snd)
      (fun u => periodic_loopAt w W fun s => by simp only [htiltp s])
      (fun _ => (W.closure w k).sweptCurve_periodic c) fun u hu s t => loopAt_ne w W k ?_ _ _
    · simpa [γ] using h
    · exact (contDiff_sweep (by fun_prop) (by fun_prop) : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        sweep (((w.length : ℝ) + ((1 - x.1) * W.time 0 + x.1 * tiltTime x.2)) / (w.length + 2))
          (((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * x.2),
            W.radius * sin (2 * π * x.2))).continuous
    · have ht := tiltTime_mem s
      simpa using (convex_Ico (0 : ℝ) 2) hh ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
        (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  rw [h1]
  have hloops : AreDisjointLoops γ δ :=
    ⟨(contDiff_loopAt w W htilt).of_le (by simp), hδs.of_le (by simp),
      periodic_loopAt w W htiltp, (W.closure w k).sweptCurve_periodic c, hne⟩
  rw [loopLinking_eq_linkingNumber hloops]
  set σ : Equiv.Perm (Fin n) := (track w).perm
  set K := (W.closure w k).turnCount c
  have hK : (0 : ℝ) < K := by exact_mod_cast (W.closure w k).turnCount_pos c
  have hperm : (W.closure w k).perm = 1 * σ := rfl
  -- one passage for each of the first strands
  have hj : ∀ q : Fin m, ∃ j < K, σ (((W.closure w k).perm ^ j) c.out) = Fin.castLE hmn q := by
    intro q
    obtain ⟨i, hi⟩ := (hcyc c.out (σ.symm (Fin.castLE hmn q))).exists_nat_pow_eq
    refine ⟨i % K, Nat.mod_lt _ ((W.closure w k).turnCount_pos c), ?_⟩
    rw [← Equiv.Perm.iterate_eq_pow]
    show σ ((W.closure w k).perm^[i % minimalPeriod (W.closure w k).perm c.out] c.out) = _
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi, Equiv.apply_symm_apply]
  choose j hjK hj using hj
  set d : Fin m → ℝ := fun q => ((q : ℝ) + 1 - ((m : ℝ) + 1) / 2) / W.radius
  set s : Fin m → ℝ := fun q => arccos (d q) / (2 * π)
  have hd : ∀ q, -1 < d q ∧ d q < 1 := fun q => by
    have h1 : (q : ℝ) + 1 ≤ m := by exact_mod_cast q.2
    rw [lt_div_iff₀ W.radius_pos, div_lt_one W.radius_pos]
    constructor <;> linarith [W.lt_radius, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have h2s : ∀ q, 2 * π * s q = arccos (d q) := fun q => by simp only [s]; field_simp
  have hcos : ∀ q, cos (2 * π * s q) = d q := fun q => by
    rw [h2s, cos_arccos (hd q).1.le (hd q).2.le]
  have hsin : ∀ q, 0 < sin (2 * π * s q) := fun q => by
    rw [h2s, sin_arccos]
    exact sqrt_pos.2 (by nlinarith [(hd q).1, (hd q).2])
  set u : Fin m → ℝ := fun q =>
    ((j q : ℝ) + ((w.length : ℝ) + tiltTime (s q)) / (w.length + 2)) / K
  have hfrac : ∀ x, ((w.length : ℝ) + tiltTime x) / (w.length + 2) ∈ Ico (0 : ℝ) 1 := fun x => by
    have := tiltTime_mem x
    exact ⟨div_nonneg (by linarith [this.1, (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
      (by positivity), (div_lt_one (by positivity)).2 (by linarith [this.2])⟩
  have hrest : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (1 / 2) → ∀ (i : ℤ) (p : Fin n),
      (W.closure w k).point p (((w.length : ℝ) + t) / (w.length + 2) + i) = base
          (σ (((W.closure w k).perm ^ i) p)) := by
    intro t ht i p
    rw [closure, w.turnedClosure_point_window _ _ _ p ⟨ht.1, ht.2.trans_lt (by norm_num)⟩,
      W.angle_eq_zero k ht.2, turned_zero]
    rfl
  have hKu : ∀ q, (K : ℝ) * u q = ((w.length : ℝ) + tiltTime (s q)) / (w.length + 2) + j q := by
    intro q; simp only [u]; field_simp; ring
  have hδu : ∀ q, δ (u q) =
      sweep (((w.length : ℝ) + tiltTime (s q)) / (w.length + 2)) (base (Fin.castLE hmn q)) := by
    intro q
    show sweep ((K : ℝ) * u q) ((W.closure w k).point c.out ((K : ℝ) * u q)) = _
    rw [hKu, show ((j q : ℕ) : ℝ) = (((j q : ℕ) : ℤ) : ℝ) by push_cast; rfl,
      hrest (tiltTime_mem _), sweep_add_int, zpow_natCast, hj]
  have hfst : ∀ q, ((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * s q) = (q : ℝ) + 1 := fun q => by
    rw [hcos]; simp only [d]; field_simp [W.radius_pos.ne']; ring
  have hshadow : ∀ {θ θ' : ℝ} {v v' : ℝ × ℝ}, sweep θ v 0 = sweep θ' v' 0 →
      sweep θ v 1 = sweep θ' v' 1 → v.1 = v'.1 ∧ ∃ i : ℤ, θ' = θ + i := fun {θ θ' v v'} e0 e1 => by
    obtain ⟨hv, hi⟩ := sweep_eq_sweep (θ := θ) (θ' := θ') (v := (v.1, 0)) (v' := (v'.1, 0)) (by
      ext i; fin_cases i
      · simpa [sweep] using e0
      · simpa [sweep] using e1
      · simp [sweep])
    exact ⟨(congrArg Prod.fst hv :), hi⟩
  have hsame : ∀ {a b : ℝ}, cos (2 * π * a) = cos (2 * π * b) →
      (∃ i : ℤ, ((w.length : ℝ) + tiltTime b) / (w.length + 2) =
        ((w.length : ℝ) + tiltTime a) / (w.length + 2) + i) → ∃ i : ℤ, a = b + i := by
    rintro a b hc ⟨i, hi⟩
    have hi0 : i = 0 := by
      have h1 : (i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hfrac a).1, (hfrac b).2]
      have h2 : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith [(hfrac b).1, (hfrac a).2]
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    rw [hi0, Int.cast_zero, add_zero, div_left_inj' (by positivity), add_right_inj] at hi
    simp only [tiltTime, add_right_inj] at hi
    have hs' : sin (2 * π * a) = sin (2 * π * b) := by linarith
    obtain ⟨l, hl⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Angle.cos_sin_inj hc hs' : ((2 * π * a : ℝ) : Angle) = ((2 * π * b : ℝ) : Angle))
    exact ⟨l, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hl)⟩
  have hpos : ∀ q, 0 < Link.planeCross (deriv γ (s q) 0, deriv γ (s q) 1)
      (deriv δ (u q) 0, deriv δ (u q) 1) := by
    intro q
    refine planeCross_pos (A := j q * (2 * π)) (B := (q : ℝ) + 1)
      (a := fun t => ((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * t))
      (θ := fun t => 2 * π * (((w.length : ℝ) + tiltTime t) / (w.length + 2)))
      (φ := fun t => 2 * π * ((K : ℝ) * t))
      ((contDiff_loopAt w W htilt).differentiable (by simp) _)
      (hδs.differentiable (by simp) _) (fun t => by simp [γ, loopAt, sweep]) ?_
      ((((hasDerivAt_id (s q)).const_mul (2 * π)).cos.const_mul W.radius).const_add _)
      (((htilt.differentiable (by simp) (s q)).hasDerivAt.const_add _).div_const _ |>.const_mul _)
      (((hasDerivAt_id (u q)).const_mul (K : ℝ)).const_mul _) ?_ ?_ ?_ ?_
    · -- near the passage the strand rests
      set l : ℝ := (List.length w : ℝ)
      have hop : ∀ᶠ t in nhds (u q),
          ((K : ℝ) * t - j q) * (l + 2) - l ∈ Ioo (0 : ℝ) (1 / 2) := by
        refine (Continuous.continuousAt (by fun_prop)).eventually_mem (Ioo_mem_nhds ?_ ?_) <;>
          rw [hKu, add_sub_cancel_right, div_mul_cancel₀ _ (by positivity), add_sub_cancel_left]
          <;> simp only [tiltTime] <;>
          nlinarith [sin_le_one (2 * π * s q), neg_one_le_sin (2 * π * s q)]
      filter_upwards [hop] with t ht
      have hKt : (K : ℝ) * t =
          (l + (((K : ℝ) * t - j q) * (l + 2) - l)) / (l + 2) + ((j q : ℤ) : ℝ) := by
        rw [add_sub_cancel, mul_div_cancel_right₀ _ (by positivity)]; push_cast; ring
      have he : (W.closure w k).point c.out ((K : ℝ) * t) = base (Fin.castLE hmn q) := by
        rw [hKt, hrest ⟨ht.1.le, ht.2.le⟩, zpow_natCast, hj]
      simp only [δ, StrandSystem.sweptCurve]
      rw [show (((W.closure w k).turnCount c : ℕ) : ℝ) = (K : ℝ) from rfl, he]
      simp [sweep, base]
    · simp only [hKu]; ring
    · exact ⟨cos_nat_mul_two_pi _, by
        rw [show (j q : ℝ) * (2 * π) = ((2 * j q : ℕ) : ℝ) * π by push_cast; ring]
        exact sin_nat_mul_pi _⟩
    · simp only [id, mul_one]
      nlinarith [hsin q, W.radius_pos, two_pi_pos,
          mul_pos (mul_pos W.radius_pos (hsin q)) two_pi_pos]
    · positivity
  rw [linkingNumber_eq_sum_underSign hloops s u ?_ ?_ ?_ ?_ ?_ ?_ fun q => (hpos q).ne']
  · rw [Finset.sum_congr rfl fun q _ => if_pos (hpos q)]
    simp
  · intro q
    refine ⟨div_nonneg (by linarith [(hfrac (s q)).1, (Nat.cast_nonneg (j q) : (0 : ℝ) ≤ j q)])
      hK.le, (div_lt_one hK).2 ?_⟩
    have : (j q : ℝ) + 1 ≤ K := by exact_mod_cast hjK q
    linarith [(hfrac (s q)).2]
  · intro q q' e
    have h' := hδu q
    rw [e, hδu q'] at h'
    exact Fin.castLE_injective hmn (base_injective (sweep_eq_sweep h').1).symm
  · intro q
    rw [hδu q]
    constructor <;> simp [γ, loopAt, sweep, base, hfst q]
  · intro q
    rw [hδu q]
    simpa [γ, loopAt, sweep, base] using mul_pos W.radius_pos (hsin q)
  · intro q a e0 e1
    rw [hδu q] at e0 e1
    obtain ⟨hv, hi⟩ := hshadow e0 e1
    simp only [base, Fin.val_castLE] at hv
    exact hsame (mul_left_cancel₀ W.radius_pos.ne' (by linarith [hfst q])) hi
  · intro a b e0 e1 hlt
    obtain ⟨hv, i, hi⟩ := hshadow (θ := ((w.length : ℝ) + tiltTime a) / (w.length + 2))
      (v := (((m : ℝ) + 1) / 2 + W.radius * cos (2 * π * a), W.radius * sin (2 * π * a)))
      (θ' := (K : ℝ) * b) (v' := (W.closure w k).point c.out ((K : ℝ) * b)) e0 e1
    rw [hi, hrest (tiltTime_mem a)] at hv
    have hb2 : δ b 2 = 0 := by
      show sweep ((K : ℝ) * b) ((W.closure w k).point c.out ((K : ℝ) * b)) 2 = 0
      rw [hi, hrest (tiltTime_mem a)]
      simp [sweep, base]
    rw [hb2] at hlt
    simp only [γ, loopAt, sweep, Matrix.cons_val] at hlt
    set q₀ := σ (((W.closure w k).perm ^ i) c.out)
    simp only [base] at hv
    have hsa : 0 < sin (2 * π * a) := (mul_pos_iff_of_pos_left W.radius_pos).1 (by simpa using hlt)
    have hq : (q₀ : ℕ) < m := by
      have hc1 : cos (2 * π * a) ≤ 1 := cos_le_one _
      have : (q₀ : ℝ) < m := by nlinarith [W.radius_lt, W.radius_pos]
      exact_mod_cast this
    set q : Fin m := ⟨q₀, hq⟩
    have hc : cos (2 * π * a) = cos (2 * π * s q) := mul_left_cancel₀ W.radius_pos.ne' (by
      have := hfst q; simp only [q] at this ⊢; linarith)
    have hs' : sin (2 * π * a) = sin (2 * π * s q) := by
      refine (pow_left_inj₀ hsa.le (hsin q).le two_ne_zero).1 ?_
      rw [sin_sq, sin_sq, hc]
    have he : δ b = δ (u q) := by
      rw [hδu q]
      show sweep ((K : ℝ) * b) ((W.closure w k).point c.out ((K : ℝ) * b)) = _
      rw [hi, hrest (tiltTime_mem a), sweep_add_int]
      simp only [tiltTime, hs']
      rfl
    obtain ⟨-, l, hl⟩ := (W.closure w k).sweptCurve_eq he.symm
    exact ⟨q, l, hl⟩

end BraidWord.TwistWindow

end Canon
