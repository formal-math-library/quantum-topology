/-
Secant lifts of closed curves with curls.
-/
import Canon.Lemmas.Teichmuller.CutLoop
import Canon.Lemmas.Teichmuller.SecantCut
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Curls of closed curves

A closed curve of a hyperbolic surface lifts to a curve of the upper half-plane that an isometry
advances by one period.  When a simple loop of the lift is cut off at a crossing, the rest is again
such a curve, with a corner, and the frame lift of its secants has the opposite sign.

## Main definitions

* `Teichmuller.IsSecantLift c M`: the frame lift of the secants of small steps over a period.
* `Teichmuller.IsCrossingLoop T c`: curves advanced by `T` that cross themselves in double points.
* `Teichmuller.loopCuts`: the cuts of a curve of the upper half-plane.

## Main results

* `Teichmuller.IsCrossingLoop.cut`: cutting keeps this class of curves.
* `Teichmuller.IsCrossingLoop.isSecantLift_neg`: cutting a simple loop changes the sign.
* `Teichmuller.IsCrossingLoop.eq_and_two_le_of_longest`: the sign of a curve from which at most `n`
  curls can be cut off one after another is `(-1) ^ n`.
-/

open UpperHalfPlane Set Filter
open scoped MatrixGroups Topology SetRel

noncomputable section

namespace Teichmuller

/-- The matrix `M` is the frame lift of the secants of small steps of the curve over one period. -/
def IsSecantLift (c : ℝ → ℍ) (M : SL(2, ℝ)) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsFrameLiftOn c (fun t => secantDir (c t) (c (t + ε))) 0 1 M

variable {s t : ℝ}

/-- A closed curve of the upper half-plane modulo the isometry `T`: the curve advances by `T` in
one period, does not come back in small steps, and crosses itself in double points. -/
structure IsCrossingLoop (T : SL(2, ℝ)) (c : ℝ → ℍ) : Prop where
  continuous : Continuous c
  map_add_one : ∀ t, c (t + 1) = T • c t
  exists_step : ∃ ε > 0, ∀ t, ∀ δ ∈ Ioc 0 ε, c (t + δ) ≠ c t
  crossing : ∀ s t, s < t → t < s + 1 → c s = c t → ∃ r g, IsCrossingSquare c s t r g
  double : ∀ s t u, s < t → t < u → u < s + 1 → c s = c t → c s ≠ c u

variable {T : SL(2, ℝ)} {c : ℝ → ℍ}

/-- The curve advances by the powers of the isometry. -/
theorem IsCrossingLoop.map_add_int (h : IsCrossingLoop T c) (n : ℤ) (t : ℝ) :
    c (t + n) = T ^ n • c t := by
  have key : ∀ (m : ℕ) (t : ℝ), c (t + m) = T ^ m • c t := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun t => by rw [Nat.cast_succ, ← add_assoc, h.map_add_one, ih, pow_succ',
        mul_smul]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using key m t
  · rw [zpow_neg, zpow_natCast, eq_inv_smul_iff, ← key]
    simp

/-- A coincidence returns in every period. -/
theorem IsCrossingLoop.map_add_int_eq_iff (h : IsCrossingLoop T c) (n : ℤ) {a b : ℝ} :
    c (n + a) = c (n + b) ↔ c a = c b := by
  rw [add_comm, add_comm (n : ℝ), h.map_add_int, h.map_add_int, smul_left_cancel_iff]

/-- A crossing of a curve that runs at another constant speed near the two times. -/
theorem IsCrossingSquare.scale {X : Type*} [TopologicalSpace X] {c d : ℝ → X} {a b r u v r' l : ℝ}
    {g : ℝ × ℝ → X} (h : IsCrossingSquare c a b r g) (hl : 0 < l) (hr' : 0 < r') (hr : l * r' ≤ r)
    (hu : ∀ x ∈ Icc (-r') r', d (u + x) = c (a + l * x))
    (hv : ∀ x ∈ Icc (-r') r', d (v + x) = c (b + l * x)) :
    IsCrossingSquare d u v r' fun p => g (l * p.1, l * p.2) := by
  have hI : ∀ x ∈ Icc (-r') r', l * x ∈ Icc (-r) r := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hm : ∀ p ∈ Icc (-r') r' ×ˢ Icc (-r') r',
      (l * p.1, l * p.2) ∈ Icc (-r) r ×ˢ Icc (-r) r := fun p hp => ⟨hI _ hp.1, hI _ hp.2⟩
  refine ⟨hr', h.continuousOn.comp (by fun_prop) hm, fun p hp q hq e => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · have := h.injOn (hm p hp) (hm q hq) e
    exact Prod.ext (mul_left_cancel₀ hl.ne' (congrArg Prod.fst this))
      (mul_left_cancel₀ hl.ne' (congrArg Prod.snd this))
  · simpa using (h.fst_axis _ (hI x hx)).trans (hu x hx).symm
  · simpa using (h.snd_axis _ (hI x hx)).trans (hv x hx).symm

/-- The points of the curve without its part, in one period. -/
theorem IsCrossingLoop.cutLoop_eq (h : IsCrossingLoop T c) (he : c s = c t) (n : ℤ) {u : ℝ}
    (hu : u ∈ Icc (n : ℝ) (n + 1)) :
    cutLoop c s t u = c (n + (t + (1 - (t - s)) * (u - n))) := by
  rcases hu.2.lt_or_eq with h1 | rfl
  · rw [cutLoop, cutTime_eq ⟨hu.1, h1⟩]
  · have h1 := (h.map_add_int_eq_iff (n + 1)).2 he
    rw [cutLoop, ← Int.cast_one, ← Int.cast_add, cutTime_eq ⟨le_rfl, by linarith⟩, sub_self,
      mul_zero, add_zero, ← h1]
    congr 1
    push_cast
    ring

/-- **Cutting keeps the class of curves.** -/
theorem IsCrossingLoop.cut (h : IsCrossingLoop T c) (hst : s < t) (hts : t < s + 1)
    (he : c s = c t) : IsCrossingLoop T (cutLoop c s t) := by
  set l := 1 - (t - s) with hl'
  have hl : 0 < l := by linarith
  have hval : ∀ (n : ℤ) {u : ℝ}, u ∈ Icc (n : ℝ) (n + 1) →
      cutLoop c s t u = c (n + (t + l * (u - n))) := fun n u hu => h.cutLoop_eq he n hu
  have hfl : ∀ u : ℝ, u ∈ Icc (⌊u⌋ : ℝ) (⌊u⌋ + 1) := fun u =>
    ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  refine ⟨?_, fun u => ?_, ?_, fun u v huv hvu e => ?_, fun u v w huv hvw hwu e e' => ?_⟩
  · refine (locallyFinite_Icc_of_tendsto (f := fun n : ℤ => (n : ℝ)) (g := fun n : ℤ => (n : ℝ) + 1)
      tendsto_intCast_atTop_atTop (tendsto_atBot_add_const_right _ _
        (tendsto_intCast_atBot_iff.2 tendsto_id))).continuous
      (eq_univ_of_forall fun u => mem_iUnion.2 ⟨⌊u⌋, hfl u⟩) (fun _ => isClosed_Icc) fun n => ?_
    exact (h.continuous.comp (by fun_prop)).continuousOn.congr fun u hu => hval n hu
  · rw [cutLoop, cutTime_add_one, h.map_add_one, cutLoop]
  · obtain ⟨r, g, hg⟩ := h.crossing s t hst hts he
    obtain ⟨ε, hε, hstep⟩ := h.exists_step
    have hm : 0 < min ε r := lt_min hε hg.pos
    refine ⟨min (min ε r / l) (1 / 2), lt_min (div_pos hm hl) (by norm_num), fun u δ hδ e => ?_⟩
    have h1 : l * δ ≤ min ε r := (le_div_iff₀' hl).1 (hδ.2.trans (min_le_left _ _))
    have h2 : δ ≤ 1 / 2 := hδ.2.trans (min_le_right _ _)
    have hlδ := mul_pos hl hδ.1
    have hu := hfl u
    rw [hval _ hu] at e
    by_cases hc : u + δ ≤ ⌊u⌋ + 1
    · rw [hval ⌊u⌋ ⟨by linarith [hu.1, hδ.1], hc⟩] at e
      refine hstep (⌊u⌋ + (t + l * (u - ⌊u⌋))) (l * δ) ⟨hlδ, h1.trans (min_le_left _ _)⟩ ?_
      rw [← e]
      congr 1
      ring
    · have hx : u < ⌊u⌋ + 1 := Int.lt_floor_add_one u
      rw [hval (⌊u⌋ + 1) ⟨by push_cast; linarith, by push_cast; linarith [hu.2]⟩,
        show (⌊u⌋ : ℝ) + (t + l * (u - ⌊u⌋)) =
          ((⌊u⌋ + 1 : ℤ) : ℝ) + (s + -(l * (⌊u⌋ + 1 - u))) by push_cast; rw [hl']; ring,
        h.map_add_int_eq_iff] at e
      push_cast at e
      have hr := h1.trans (min_le_right _ _)
      have hx0 : 0 < l * (⌊u⌋ + 1 - u) := mul_pos hl (by linarith)
      have hy0 : 0 < l * (u + δ - (⌊u⌋ + 1)) := mul_pos hl (by linarith)
      have hxy : l * (⌊u⌋ + 1 - u) + l * (u + δ - (⌊u⌋ + 1)) = l * δ := by ring
      have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [hg.pos], hg.pos.le⟩
      have hy : l * (u + δ - (⌊u⌋ + 1)) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
      have hx : -(l * (⌊u⌋ + 1 - u)) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
      linarith [congrArg Prod.fst (hg.injOn ⟨h0, hy⟩ ⟨hx, h0⟩
        ((hg.snd_axis _ hy).trans (e.trans (hg.fst_axis _ hx).symm)))]
  · have h1 := cutTime_lt_cutTime hst hts hvu
    rw [cutTime_add_one] at h1
    obtain ⟨r, g, hg⟩ := h.crossing _ _ (cutTime_lt_cutTime hst hts huv) h1 e
    have hn : ∀ n : ℤ, c (n + s) = c (n + t) := fun n => (h.map_add_int_eq_iff n).2 he
    -- the corner is not a double point any more
    have hcorner : ∀ n : ℤ, cutLoop c s t n = c (n + s) := fun n => by
      rw [hval n ⟨le_rfl, by linarith⟩, sub_self, mul_zero, add_zero, hn]
    have hu : (⌊u⌋ : ℝ) < u := (hfl u).1.lt_of_ne fun e0 => by
      obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℝ) = u := ⟨_, e0⟩
      rw [hcorner, hval n ⟨huv.le, hvu.le⟩] at e
      have h2 := mul_pos hl (sub_pos.2 huv)
      have h3 := mul_lt_mul_of_pos_left (show v - n < 1 by linarith) hl
      exact h.double (n + s) (n + t) _ (by linarith) (by linarith) (by linarith) (hn n) e
    have hv : (⌊v⌋ : ℝ) < v := (hfl v).1.lt_of_ne fun e0 => by
      obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℝ) = v := ⟨_, e0⟩
      rw [hcorner, hval (n - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩] at e
      push_cast at e
      have h2 := mul_pos hl (show 0 < u - (n - 1) by linarith)
      have h3 := mul_lt_mul_of_pos_left (show u - (n - 1) < 1 by linarith) hl
      exact h.double _ (n + s) (n + t) (by linarith) (by linarith) (by linarith) e (e.trans (hn n))
    have hu' := Int.lt_floor_add_one u
    have hv' := Int.lt_floor_add_one v
    set r' := min (min (min (u - ⌊u⌋) (⌊u⌋ + 1 - u)) (min (v - ⌊v⌋) (⌊v⌋ + 1 - v))) (r / l)
    have hr' : 0 < r' := lt_min (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))) (div_pos hg.pos hl)
    have k₁ : r' ≤ min (u - ⌊u⌋) (⌊u⌋ + 1 - u) := (min_le_left _ _).trans (min_le_left _ _)
    have k₂ : r' ≤ min (v - ⌊v⌋) (⌊v⌋ + 1 - v) := (min_le_left _ _).trans (min_le_right _ _)
    have key : ∀ w : ℝ, r' ≤ min (w - ⌊w⌋) (⌊w⌋ + 1 - w) → ∀ x ∈ Icc (-r') r',
        cutLoop c s t (w + x) = c (cutTime s t w + l * x) := fun w hw x hx => by
      obtain ⟨h2, h3⟩ := le_min_iff.1 hw
      rw [hval ⌊w⌋ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        cutTime_eq ⟨Int.floor_le w, Int.lt_floor_add_one w⟩]
      congr 1
      ring
    exact ⟨r', _, hg.scale hl hr' ((le_div_iff₀' hl).1 (min_le_right _ _)) (key u k₁) (key v k₂)⟩
  · have h1 := cutTime_lt_cutTime hst hts hwu
    rw [cutTime_add_one] at h1
    exact h.double _ _ _ (cutTime_lt_cutTime hst hts huv) (cutTime_lt_cutTime hst hts hvw) h1 e e'

/-- **Cutting a simple loop changes the sign.** -/
theorem IsCrossingLoop.isSecantLift_neg (h : IsCrossingLoop T c) (hst : s < t) (hts : t < s + 1)
    (he : c s = c t) (hinj : InjOn c (Ico s t)) {M : SL(2, ℝ)}
    (hM : IsSecantLift (cutLoop c s t) M) : IsSecantLift c (-M) := by
  have h' := h.cut hst hts he
  obtain ⟨r, g, hg⟩ := h.crossing s t hst hts he
  obtain ⟨ε₁, hε₁, hstep⟩ := h.exists_step
  obtain ⟨ε₂, hε₂, hstep'⟩ := h'.exists_step
  set l := 1 - (t - s) with hl'
  have hl : 0 < l := by linarith
  have hdiv : Tendsto (fun ε => ε / l) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const l).tendsto' 0 0 (zero_div l)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ε hε => div_pos hε hl⟩
  have hm : 0 < min (min (min r ((t - s) / 2)) ε₁) (min (l / 2) (l * ε₂)) :=
    lt_min (lt_min (lt_min hg.pos (by linarith)) hε₁) (lt_min (by linarith) (mul_pos hl hε₂))
  filter_upwards [hdiv.eventually hM, Ioc_mem_nhdsGT hm] with ε hMε hε
  obtain ⟨hε0, k⟩ := hε
  simp only [le_min_iff] at k
  obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, k₄, k₅⟩ := k
  have hne : ∀ u, c (u + ε) ≠ c u := fun u => hstep u ε ⟨hε0, k₃⟩
  have hne' : ∀ u, cutLoop c s t (u + ε / l) ≠ cutLoop c s t u := fun u =>
    hstep' u _ ⟨div_pos hε0 hl, (div_le_iff₀' hl).2 k₅⟩
  have hsec : ∀ {a b : ℝ}, a ≤ b →
      ∃ M, IsFrameLiftOn c (fun x => secantDir (c x) (c (x + ε))) a b M := fun hab =>
    exists_isFrameLiftOn hab h.continuous.continuousOn (continuousOn_secantDir
      h.continuous.continuousOn (h.continuous.comp (by fun_prop)).continuousOn)
      fun x _ => secantDir_ne_zero (hne x)
  obtain ⟨M₁, hM₁⟩ := hsec (show s - ε ≤ t by linarith)
  obtain ⟨R, hR⟩ := hsec (show t ≤ s - ε + 1 by linarith)
  have hgε := hg.mono hε0 k₁
  obtain ⟨P₁, P₂, P₃, P₄, -, -, hM₂, -⟩ := hgε.exists_corners
  set M₂ := P₄ * P₁⁻¹
  have e₁ : M₁ = -M₂ := hgε.isFrameLiftOn_neg h.continuous.continuousOn (by linarith) hinj hM₁ hM₂
  -- the curve without the loop
  have hεl : l * (ε / l) = ε := mul_div_cancel₀ _ hl.ne'
  have hε1 : ε / l ≤ 1 / 2 := (div_le_iff₀' hl).2 (by linarith)
  have hε2 : 0 < ε / l := div_pos hε0 hl
  have hval : ∀ (n : ℤ) {u : ℝ}, u ∈ Icc (n : ℝ) (n + 1) →
      cutLoop c s t u = c (n + (t + l * (u - n))) := fun n u hu => h.cutLoop_eq he n hu
  have hval0 : ∀ u ∈ Icc (0 : ℝ) 1, cutLoop c s t u = c (t + l * u) := fun u hu => by
    have := hval 0 (u := u) (by simpa using hu)
    simpa using this
  have h₁ : IsFrameLiftOn (cutLoop c s t)
      (fun u => secantDir (cutLoop c s t u) (cutLoop c s t (u + ε / l))) (-(ε / l)) 0 M₂ := by
    have := IsFrameLiftOn.comp_affine (p := s) (q := l) (a := -(ε / l)) (b := 0) hl.le
      (by rwa [mul_neg, hεl, mul_zero, add_zero, ← sub_eq_add_neg])
    have hx : ∀ u ∈ Icc (-(ε / l)) 0, cutLoop c s t u = c (s + l * u) := fun u hu => by
      rw [hval (-1) ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩]
      congr 1
      push_cast
      rw [hl']
      ring
    refine this.congr hx fun u hu => ⟨1, one_pos, ?_⟩
    rw [hx u hu, hval0 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, Complex.ofReal_one, one_mul,
      mul_add, hεl]
    congr 2
    ring
  have h₂ : IsFrameLiftOn (cutLoop c s t)
      (fun u => secantDir (cutLoop c s t u) (cutLoop c s t (u + ε / l))) 0 (-(ε / l) + 1) R := by
    have := IsFrameLiftOn.comp_affine (p := t) (q := l) (a := 0) (b := -(ε / l) + 1) hl.le
      (c := c) (u := fun x => secantDir (c x) (c (x + ε))) (M := R) (by
        rw [mul_zero, add_zero, mul_add, mul_neg, hεl, mul_one]
        convert hR using 1
        rw [hl']
        ring)
    refine this.congr (fun u hu => hval0 u ⟨hu.1, by linarith [hu.2]⟩) fun u hu => ⟨1, one_pos, ?_⟩
    rw [hval0 u ⟨hu.1, by linarith [hu.2]⟩, hval0 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      Complex.ofReal_one, one_mul, mul_add, hεl, add_assoc]
  have e₂ : M = R * M₂ := hMε.unique zero_le_one (secantDir_ne_zero (hne' 0))
    ((isFrameLiftOn_secantDir_add_one_iff h'.continuous h'.map_add_one hne' _ _).1
      (h₁.trans h₂ (by linarith) (by linarith)))
  have h₃ := (isFrameLiftOn_secantDir_add_one_iff h.continuous h.map_add_one hne (s - ε) _).1
    (hM₁.trans hR (by linarith) (by linarith))
  rwa [e₁, mul_neg, ← e₂] at h₃

/-- Every curve of this class has a secant lift. -/
theorem IsCrossingLoop.exists_isSecantLift (h : IsCrossingLoop T c) : ∃ M, IsSecantLift c M := by
  obtain ⟨ε, hε, hstep⟩ := h.exists_step
  obtain ⟨M, hM⟩ := exists_isFrameLiftOn (u := fun t => secantDir (c t) (c (t + ε))) zero_le_one
    h.continuous.continuousOn (continuousOn_secantDir h.continuous.continuousOn
      (h.continuous.comp (by fun_prop)).continuousOn)
    fun t _ => secantDir_ne_zero (hstep t ε ⟨hε, le_rfl⟩)
  refine ⟨M, mem_of_superset (Ioc_mem_nhdsGT hε) fun δ hδ => ?_⟩
  exact (isFrameLiftOn_secantDir_iff hδ.1.le hδ.2 h.continuous.continuousOn h.map_add_one
    (fun t _ x hx => hstep t x ⟨hδ.1.trans_le hx.1, hx.2⟩) M).2 hM

/-- The secant lift is unique. -/
theorem IsCrossingLoop.isSecantLift_unique (h : IsCrossingLoop T c) {M M' : SL(2, ℝ)}
    (hM : IsSecantLift c M) (hM' : IsSecantLift c M') : M = M' := by
  obtain ⟨ε, hε, hstep⟩ := h.exists_step
  obtain ⟨δ, h1, h2, h3⟩ := (hM.and (hM'.and (Ioc_mem_nhdsGT hε))).exists
  exact h1.unique zero_le_one (secantDir_ne_zero (hstep 0 δ h3)) h2

/-- The cuts of a curve of the upper half-plane: a part between two times with the same point is
left out. -/
def loopCuts : SetRel (ℝ → ℍ) (ℝ → ℍ) :=
  {p | ∃ s t, s < t ∧ t < s + 1 ∧ p.1 s = p.1 t ∧ p.2 = cutLoop p.1 s t}

theorem mem_loopCuts {c d : ℝ → ℍ} :
    c ~[loopCuts] d ↔ ∃ s t, s < t ∧ t < s + 1 ∧ c s = c t ∧ d = cutLoop c s t := Iff.rfl

/-- **The sign of a curve with curls.**  If `n` parts of the curve can be cut off one after another,
and not more, then its secant lift has the sign `(-1) ^ n`: it is `(-1) ^ (n + 1)` for a closed
curve, and `(-1) ^ n` times a matrix of trace at least `2` for a curve advanced by an isometry
without fixed point. -/
theorem IsCrossingLoop.eq_and_two_le_of_longest (p : RelSeries loopCuts)
    (h : IsCrossingLoop T p.head)
    (hmax : ∀ q : RelSeries loopCuts, q.head = p.head → q.length ≤ p.length) {M : SL(2, ℝ)}
    (hM : IsSecantLift p.head M) :
    ((∀ z : ℍ, T • z = z) → M = (-1) ^ (p.length + 1)) ∧
      ((∀ z : ℍ, T • z ≠ z) → 2 ≤ (-1) ^ p.length * (M 0 0 + M 1 1)) := by
  refine RelSeries.longest_induction (K := IsCrossingLoop T) (Q := fun n c => ∀ M : SL(2, ℝ),
    IsSecantLift c M → ((∀ z : ℍ, T • z = z) → M = (-1) ^ (n + 1)) ∧
      ((∀ z : ℍ, T • z ≠ z) → 2 ≤ (-1) ^ n * (M 0 0 + M 1 1))) ?_ ?_ ?_ p h hmax M hM
  · intro c d hc hcd
    obtain ⟨s, t, hst, hts, he, rfl⟩ := mem_loopCuts.1 hcd
    exact hc.cut hst hts he
  · intro c hc hno M hM
    have hinj : ∀ s t, s < t → t < s + 1 → c s ≠ c t := fun s t hst hts he =>
      hno _ ⟨s, t, hst, hts, he, rfl⟩
    obtain ⟨ε, hε, hε0, hε1⟩ := (hM.and (Ioc_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
    refine ⟨fun hT => ?_, fun hT => ?_⟩
    · rw [zero_add, pow_one]
      refine isFrameLiftOn_secantDir_eq_neg_one hc.continuous
        (fun t => (hc.map_add_one t).trans (hT _)) (fun s hs t ht e => ?_) hε0 hε1 hε
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hinj s t h1 (by linarith [hs.1, ht.2]) e
      · exact hinj t s h1 (by linarith [ht.1, hs.2]) e.symm
    · rw [pow_zero, one_mul]
      refine isFrameLiftOn_secantDir_two_le_trace hc.continuous hT hc.map_add_one hε0
        (by linarith) (fun t δ h1 h2 => ?_) hε
      rcases h2.lt_or_eq with h2 | rfl
      · exact (hinj t _ (by linarith) (by linarith)).symm
      · exact fun e => hT _ ((hc.map_add_one t).symm.trans e)
  · intro n c d hc hcd hstep hQ M hM
    obtain ⟨s, t, hst, hts, he, rfl⟩ := mem_loopCuts.1 hcd
    have hinj : InjOn c (Ico s t) := fun a ha b hb e => by
      by_contra hne
      wlog hab : a < b generalizing a b
      · exact this b hb a ha e.symm (Ne.symm hne) ((not_lt.1 hab).lt_of_ne (Ne.symm hne))
      have hsa : s < a := ha.1.lt_of_ne fun h => by
        rw [← h] at e hab
        exact hc.double s b t hab hb.2 hts e he
      obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := cutLoop_cutLoop c hsa hb.2 hts
      exact hstep _ ⟨a, b, hab, by linarith [hb.2], e, rfl⟩
        ⟨u, v, h1, h2, h3.trans (he.trans h4.symm), h5.symm⟩
    obtain ⟨M', hM'⟩ := (hc.cut hst hts he).exists_isSecantLift
    rw [hc.isSecantLift_unique hM (hc.isSecantLift_neg hst hts he hinj hM')]
    obtain ⟨h1, h2⟩ := hQ M' hM'
    refine ⟨fun hT => ?_, fun hT => (h2 hT).trans_eq ?_⟩
    · rw [h1 hT, pow_succ _ (n + 1), mul_neg_one]
    · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      ring

end Teichmuller
