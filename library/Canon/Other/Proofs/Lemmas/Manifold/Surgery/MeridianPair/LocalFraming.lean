import Canon.Other.Proofs.Lemmas.Analysis.PeriodicStraightening
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlideChart

/-!
# Framings with a given value at one point

Every component of a link has framings of each framing number that are equal to a given vector,
not tangent to the component, near a given parameter.

## Main results

* `Canon.Link.exists_hasPushOffLinking_eq_near`
-/

noncomputable section

open Set Filter Function Real Matrix
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

lemma crossLeft_eq_zero_iff {u v : E} (hu : u ≠ 0) : crossLeft u v = 0 ↔ ∃ r : ℝ, v = r • u := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hind : LinearIndependent ℝ ![u.ofLp, v.ofLp] :=
      (LinearIndependent.pair_iff' fun h0 => hu (by ext j; exact congrFun h0 j)).2 fun c hc =>
        hne c (by ext j; exact (congrFun hc j).symm)
    exact crossProduct_ne_zero_iff_linearIndependent.2 hind (by simpa [crossLeft] using h)
  · rintro ⟨r, rfl⟩
    simp [crossLeft]

namespace Link

variable (M : Link) (k : Fin M.numComponents) {n : ℤ}

/-- A framing moved to a given vector near a point, if the segment to it is nowhere tangent. -/
private lemma exists_step {w : ℝ → E} (hw : IsFraming (M.curve k) w)
    (hwn : HasPushOffLinking (M.curve k) w n) {t₀ : ℝ} {A : E}
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, (1 - r) • w t₀ + r • A ≠ c • deriv (M.curve k) t₀) :
    ∃ w', IsFraming (M.curve k) w' ∧ HasPushOffLinking (M.curve k) w' n ∧
      ∃ δ > 0, ∀ t, |t - t₀| ≤ δ → w' t = A := by
  set γ := M.curve k
  have hdγ : Continuous (deriv γ) := (M.smooth k).continuous_deriv (by simp)
  have hper : Periodic (deriv γ) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext (M.periodic k))
  have hcross : Continuous fun q : ℝ × ℝ =>
      crossLeft (deriv γ q.1) ((1 - q.2) • w q.1 + q.2 • A) := by
    have h1 : ∀ i, Continuous fun q : ℝ × ℝ => deriv γ q.1 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hdγ.comp continuous_fst)
    have h2 : ∀ i, Continuous fun q : ℝ × ℝ => ((1 - q.2) • w q.1 + q.2 • A) i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (((continuous_const.sub continuous_snd).smul (hw.smooth.continuous.comp continuous_fst)).add
          (continuous_snd.smul continuous_const))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [cross_apply] <;>
      exact ((h1 _).mul (by simpa using h2 _)).sub ((h1 _).mul (by simpa using h2 _))
  obtain ⟨η, hη, hgood⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t r => crossLeft (deriv γ t) ((1 - r) • w t + r • A) ≠ 0) (x₀ := t₀) fun r hr =>
        hcross.continuousAt.eventually_ne fun e => by
          obtain ⟨c, hc⟩ := (crossLeft_eq_zero_iff (M.deriv_ne_zero k t₀)).1 e
          exact hseg r hr c hc)
  set η' := min (η / 2) (1 / 4)
  have hη' : 0 < η' := lt_min (half_pos hη) (by norm_num)
  set C := cos (2 * π * η')
  have hC : C < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show 2 * π * η' ≤ π by nlinarith [pi_pos, min_le_right (η / 2) (1 / 4)])
      (show (0 : ℝ) < 2 * π * η' by positivity)
    rwa [cos_zero] at h
  set χ : ℝ → ℝ := fun t => periodicBump C ((1 - C) / 2) (t - t₀)
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_periodicBump _ _).comp (contDiff_id.sub contDiff_const)
  have hχp : Periodic χ 1 := fun t => by
    simp only [χ, show t + 1 - t₀ = t - t₀ + 1 by ring, periodicBump_add_one]
  have hχm : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  -- where the bump is not zero, the segment is nowhere tangent
  have hsup : ∀ t, χ t ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1,
      crossLeft (deriv γ t) ((1 - r) • w t + r • A) ≠ 0 := fun t ht r hr => by
    obtain ⟨s, hs, m, rfl⟩ : ∃ s : ℝ, |s - t₀| ≤ 1 / 2 ∧ ∃ m : ℤ, t = s + m := by
      refine ⟨t - round (t - t₀), ?_, round (t - t₀), by ring⟩
      rw [show t - round (t - t₀) - t₀ = t - t₀ - round (t - t₀) by ring]
      exact abs_sub_round _
    have hcos : C < cos (2 * π * |s - t₀|) := by
      by_contra hle
      refine ht ?_
      show periodicBump _ _ (s + m - t₀) = 0
      refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
      rw [show 2 * π * (s + m - t₀) = 2 * π * (s - t₀) + m * (2 * π) by ring,
        cos_add_int_mul_two_pi,
        ← cos_abs, abs_mul, abs_of_pos two_pi_pos]
      linarith
    have hlt : |s - t₀| < η' := by
      by_contra hle
      refine (hcos.trans_le (cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)).false
      · nlinarith [pi_pos]
      · nlinarith [pi_pos]
    have hg := hgood (y := s)
      (lt_of_lt_of_le hlt ((min_le_left _ _).trans (half_le_self hη.le))) r hr
    rwa [show deriv γ (s + m) = deriv γ s by simpa using hper.int_mul m s,
      show w (s + m) = w s by simpa using hw.periodic.int_mul m s]
  set W : ℝ → ℝ → E := fun u t => w t + (smoothTransition u * χ t) • (A - w t)
  have hWs : ContDiff ℝ ∞ (uncurry W) := (hw.smooth.comp contDiff_snd).add
    (((smoothTransition.contDiff.comp contDiff_fst).mul (hχs.comp contDiff_snd)).smul
      (contDiff_const.sub (hw.smooth.comp contDiff_snd)))
  have hWf : ∀ u, IsFraming γ (W u) := fun u => by
    refine ⟨hWs.comp (contDiff_const.prodMk contDiff_id),
      fun t => by simp only [W, hw.periodic t, hχp t], fun t c e => ?_⟩
    by_cases h : χ t = 0
    · simp only [W, h, mul_zero, zero_smul, add_zero] at e
      exact hw.ne_smul_deriv t c e
    · refine hsup t h (smoothTransition u * χ t)
        ⟨mul_nonneg (smoothTransition.nonneg u) (hχm t).1,
          mul_le_one₀ (smoothTransition.le_one u) (hχm t).1 (hχm t).2⟩ ?_
      refine (crossLeft_eq_zero_iff (M.deriv_ne_zero k t)).2 ⟨c, ?_⟩
      rw [← e]
      module
  have hn1 := HasPushOffLinking.of_family (Γ := fun _ => γ) ((M.smooth k).comp contDiff_snd) hWs
    (fun _ => M.periodic k) (fun _ s t h => (M.eq_imp k k s t h).2) (fun _ => M.deriv_ne_zero k)
    hWf (k := n) (by
      rw [show W 0 = w from funext fun t => by simp [W]]
      exact hwn)
  have hnear : ∀ᶠ t in 𝓝 t₀, (1 + C) / 2 ≤ cos (2 * π * (t - t₀)) :=
    ((by fun_prop : Continuous fun t => cos (2 * π * (t - t₀))).tendsto' t₀ 1 (by simp)).eventually
      (Ici_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨W 1, hWf 1, hn1, δ / 2, half_pos hδ, fun t ht => ?_⟩
  have h1 : χ t = 1 := smoothTransition.one_of_one_le <| by
    have := hδ' (y := t) (lt_of_le_of_lt ht (half_lt_self hδ))
    rw [one_le_div (by linarith)]
    linarith
  simp [W, h1]

/-- A component has framings of every framing number equal to a given vector near a point, if
the vector is not tangent there. -/
theorem exists_hasPushOffLinking_eq_near (n : ℤ) (t₀ : ℝ) {A : E}
    (hA : ∀ c : ℝ, A ≠ c • deriv (M.curve k) t₀) :
    ∃ w, IsFraming (M.curve k) w ∧ HasPushOffLinking (M.curve k) w n ∧
      ∃ δ > 0, ∀ t, |t - t₀| ≤ δ → w t = A := by
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply M fun _ => n
  have hvn : HasPushOffLinking (M.curve k) (v k) n := by
    have h := SpatialFramedLink.hasPushOffLinking_framingNumber ⟨M, v, hv⟩ k
    rwa [hn k] at h
  set d := deriv (M.curve k) t₀
  have hd : d ≠ 0 := M.deriv_ne_zero k t₀
  by_cases hseg : ∀ r ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, (1 - r) • v k t₀ + r • A ≠ c • d
  · exact exists_step M k (hv k) hvn hseg
  -- otherwise go through a vector across both
  push Not at hseg
  obtain ⟨r, hr, c, hc⟩ := hseg
  set B := crossLeft d (v k t₀)
  have hB : ∀ a b : ℝ, a • v k t₀ + b • B = (0 : E) → a = 0 ∧ b = 0 := fun a b h => by
    have hB0 : B ≠ 0 := fun e => by
      obtain ⟨q, hq⟩ := (crossLeft_eq_zero_iff hd).1 e
      exact (hv k).ne_smul_deriv t₀ q hq
    have h1 := congrArg (fun x => (inner ℝ x B : ℝ)) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1
    rw [real_inner_comm B, inner_crossLeft_right, mul_zero, zero_add, mul_eq_zero] at h1
    obtain rfl : b = 0 := h1.resolve_right fun e => hB0 (inner_self_eq_zero.1 e)
    simp only [zero_smul, add_zero, smul_eq_zero] at h
    exact ⟨h.resolve_right fun e => (hv k).ne_smul_deriv t₀ 0 (by simp [e]), rfl⟩
  have hperp : ∀ x : E, crossLeft d x = 0 → inner ℝ x B = (0 : ℝ) := fun x hx => by
    obtain ⟨q, rfl⟩ := (crossLeft_eq_zero_iff hd).1 hx
    rw [real_inner_smul_left, real_inner_comm, inner_crossLeft_left, mul_zero]
  have hBB : inner ℝ B B ≠ (0 : ℝ) := fun e => by
    simpa using hB 0 1 (by simp [inner_self_eq_zero.1 e])
  have hvB : inner ℝ (v k t₀) B = (0 : ℝ) := by rw [real_inner_comm, inner_crossLeft_right]
  have hcross0 : ∀ {x : E} {q : ℝ}, x = q • d → crossLeft d x = 0 := fun h =>
    (crossLeft_eq_zero_iff hd).2 ⟨_, h⟩
  obtain ⟨w, hw, hwn, δ, hδ, hwA⟩ := exists_step M k (hv k) hvn (A := B) fun r _ q e => by
    have h1 := hperp _ (hcross0 e)
    simp only [inner_add_left, real_inner_smul_left, hvB, mul_zero, zero_add, mul_eq_zero] at h1
    obtain rfl : r = 0 := h1.resolve_right hBB
    exact (hv k).ne_smul_deriv t₀ q (by simpa using e)
  obtain ⟨-, hA'⟩ : r ≠ 0 ∧ inner ℝ A B = (0 : ℝ) := by
    have hr0 : r ≠ 0 := fun e => (hv k).ne_smul_deriv t₀ c (by simpa [e] using hc)
    have h1 := hperp _ (hcross0 hc)
    simp only [inner_add_left, real_inner_smul_left, hvB, mul_zero, zero_add, mul_eq_zero] at h1
    exact ⟨hr0, h1.resolve_left hr0⟩
  refine exists_step M k hw hwn fun s _ q e => ?_
  rw [hwA t₀ (by simpa using hδ.le)] at e
  have h1 := hperp _ (hcross0 e)
  simp only [inner_add_left, real_inner_smul_left, hA', mul_zero, add_zero, mul_eq_zero] at h1
  obtain h1 := h1.resolve_right hBB
  exact hA q (by simpa [show s = 1 by linarith] using e)

end Link

end Canon
