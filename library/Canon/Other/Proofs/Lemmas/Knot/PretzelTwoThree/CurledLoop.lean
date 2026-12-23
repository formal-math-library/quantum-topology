import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Windings

/-!
# Loops with a curl at the moving side

Where a loop passes the moving side closely it may be given a curl round it: a detour that turns
and dips while it sinks to later times, so that it is embedded in the straight coordinates whatever
the rest of the loop does. Moves of the loop that stay near the side carry the curl along, and give
isotopies beside every link above.

## Main definitions

* `Canon.PretzelTwoThree.levelCurve`
* `Canon.PretzelTwoThree.curlCurve`
* `Canon.PretzelTwoThree.IsCurlBase`

## Main results

* `Canon.PretzelTwoThree.exists_isStraightBand_curl`
* `Canon.PretzelTwoThree.isIsotopic_union_levelCurve_of_moves`
* `Canon.PretzelTwoThree.isIsotopic_union_curlCurve_of_moves`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-- A loop at one time. -/
def levelCurve (θ : ℝ) (b : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ := ((b t).1, (b t).2, θ)

/-- The turn of the detour: forth at the earlier and back at the later stretch. -/
def curlTurn (t : ℝ) : ℝ := stair (26 / 100) (29 / 100) t - stair (315 / 1000) (335 / 1000) t

/-- The dip of the detour. -/
def curlDip (t : ℝ) : ℝ :=
  16 / 100 * (stair (29 / 100) (31 / 100) t - stair (34 / 100) (36 / 100) t)

/-- The sinking of the detour to later times. -/
def curlBump (t : ℝ) : ℝ := stair (25 / 100) (365 / 1000) t - stair (365 / 1000) (37 / 100) t

/-- The loop with a detour of the turn `α`, the dip `σ` and the sinking `κ`. -/
def curlCurve (θ α σ κ : ℝ) (b : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((b t).1 - α * curlTurn t, (b t).2 - σ * curlDip t, θ + κ * curlBump t)

/-- A loop that passes the moving side on the right with the slope `ε`, up to a translation, and
makes `k` turns back at the later stretch of the detour. -/
def IsCurlBase (k : ℤ) (ε : ℝ) (b : ℝ → ℝ × ℝ) : Prop :=
  IsLevelLoop b ∧ ∃ i j : ℤ, ∀ t ∈ Icc (1 / 4 : ℝ) (37 / 100),
    b t = (5 / 6 + ε * (t - 1 / 4) - k * stair (315 / 1000) (335 / 1000) t + i, t + j)

/-- The parameters for which the detour misses the moving side. -/
def IsCurlShape (k : ℤ) (α σ : ℝ) : Prop :=
  k = 0 ∧ α = 1 / 6 ∧ σ = 1 ∨ k = 1 ∧ α ∈ Icc (1 / 6 : ℝ) 1 ∧ σ ∈ Icc (0 : ℝ) 1

variable {n k : ℤ} {ε θ α σ κ t : ℝ} {b : ℝ → ℝ × ℝ}

lemma contDiff_curlTurn : ContDiff ℝ ∞ curlTurn :=
  (contDiff_stair (by norm_num) (by norm_num) (by norm_num)).sub
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num))

lemma contDiff_curlDip : ContDiff ℝ ∞ curlDip :=
  contDiff_const.mul ((contDiff_stair (by norm_num) (by norm_num) (by norm_num)).sub
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num)))

lemma contDiff_curlBump : ContDiff ℝ ∞ curlBump :=
  (contDiff_stair (by norm_num) (by norm_num) (by norm_num)).sub
    (contDiff_stair (by norm_num) (by norm_num) (by norm_num))

lemma curlTurn_add_int (t : ℝ) (m : ℤ) : curlTurn (t + m) = curlTurn t := by
  simp only [curlTurn, stair_add_int, add_sub_add_right_eq_sub]

lemma curlDip_add_int (t : ℝ) (m : ℤ) : curlDip (t + m) = curlDip t := by
  simp only [curlDip, stair_add_int, add_sub_add_right_eq_sub]

lemma curlBump_add_int (t : ℝ) (m : ℤ) : curlBump (t + m) = curlBump t := by
  simp only [curlBump, stair_add_int, add_sub_add_right_eq_sub]

/-- The three profiles through the steps, on one period. -/
lemma curl_eq_step (h : t ∈ Icc (-6 / 10 : ℝ) (12 / 10)) :
    curlTurn t = step (26 / 100) (29 / 100) t - step (315 / 1000) (335 / 1000) t ∧
    curlDip t = 16 / 100 * (step (29 / 100) (31 / 100) t - step (34 / 100) (36 / 100) t) ∧
    curlBump t = step (25 / 100) (365 / 1000) t - step (365 / 1000) (37 / 100) t := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [curlTurn, curlDip, curlBump]
    rw [stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith [h.1], by linarith [h.2]⟩,
      stair_of_mem (by norm_num) (by norm_num) (by norm_num)
        ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- Outside the stretch of the detour its three profiles vanish. -/
lemma curl_of_notMem (h : t ∈ Icc (-6 / 10 : ℝ) (12 / 10))
    (h' : t ∉ Ioo (1 / 4 : ℝ) (37 / 100)) :
    curlTurn t = 0 ∧ curlDip t = 0 ∧ curlBump t = 0 := by
  obtain ⟨e₁, e₂, e₃⟩ := curl_eq_step h
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h'
  rcases h' with h1 | h1
  · rw [e₁, e₂, e₃]
    simp [step_of_le (a := (26 / 100 : ℝ)) (b := 29 / 100) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := (315 / 1000 : ℝ)) (b := 335 / 1000) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := (29 / 100 : ℝ)) (b := 31 / 100) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := (34 / 100 : ℝ)) (b := 36 / 100) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := (25 / 100 : ℝ)) (b := 365 / 1000) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := (365 / 1000 : ℝ)) (b := 37 / 100) (by norm_num) (by linarith : t ≤ _)]
  · rw [e₁, e₂, e₃]
    simp [step_of_ge (a := (26 / 100 : ℝ)) (b := 29 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := (315 / 1000 : ℝ)) (b := 335 / 1000) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := (29 / 100 : ℝ)) (b := 31 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := (34 / 100 : ℝ)) (b := 36 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := (25 / 100 : ℝ)) (b := 365 / 1000) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := (365 / 1000 : ℝ)) (b := 37 / 100) (by norm_num) (by linarith : _ ≤ t)]

lemma curlBump_mem (h : t ∈ Icc (-6 / 10 : ℝ) (12 / 10)) : curlBump t ∈ Icc (0 : ℝ) 1 := by
  rw [(curl_eq_step h).2.2]
  have h0 := step_le_one (25 / 100) (365 / 1000) t
  have h0' := step_nonneg (365 / 1000) (37 / 100) t
  refine ⟨sub_nonneg.2 ?_, by linarith⟩
  rcases le_total t (365 / 1000) with h1 | h1
  · rw [step_of_le (by norm_num) h1]; exact step_nonneg _ _ _
  · rw [step_of_ge (a := 25 / 100) (by norm_num) h1]; exact step_le_one _ _ _

lemma curlBump_mem_Icc (t : ℝ) : curlBump t ∈ Icc (0 : ℝ) 1 := by
  rw [← Int.fract_add_floor t, curlBump_add_int]
  exact curlBump_mem ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩

lemma curlBump_pos (h : t ∈ Ioo (1 / 4 : ℝ) (37 / 100)) : 0 < curlBump t := by
  rw [(curl_eq_step ⟨by linarith [h.1], by linarith [h.2]⟩).2.2]
  rcases le_total t (365 / 1000) with h1 | h1
  · rw [step_of_le (a := 365 / 1000) (by norm_num) h1, sub_zero]
    exact step_pos (by norm_num) (by linarith [h.1])
  · rw [step_of_ge (a := 25 / 100) (by norm_num) h1, sub_pos]
    exact step_lt_one (by norm_num) h.2

lemma curlDip_mem (h : t ∈ Icc (-6 / 10 : ℝ) (12 / 10)) :
    curlDip t ∈ Icc (0 : ℝ) (16 / 100) := by
  rw [(curl_eq_step h).2.1]
  have h1 : step (34 / 100) (36 / 100) t ≤ step (29 / 100) (31 / 100) t := by
    rcases le_total t (34 / 100) with h1 | h1
    · rw [step_of_le (by norm_num) h1]; exact step_nonneg _ _ _
    · rw [step_of_ge (a := (29 / 100 : ℝ)) (b := 31 / 100) (by norm_num) (by linarith)]
      exact step_le_one _ _ _
  exact ⟨by linarith, by
    linarith [step_le_one (29 / 100) (31 / 100) t, step_nonneg (34 / 100) (36 / 100) t]⟩

/-- On the stretch of the detour the height is monotone where it matters: where two instants sink
equally deep they differ in height. -/
lemma eq_of_curlBump_eq {s : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioo (1 / 4 : ℝ) (37 / 100))
    (ht : t ∈ Ioo (1 / 4 : ℝ) (37 / 100)) (h : curlBump s = curlBump t) {l : ℤ}
    (hl : s - σ * curlDip s = t - σ * curlDip t + l) : s = t := by
  have hin : ∀ {x : ℝ}, x ∈ Ioo (1 / 4 : ℝ) (37 / 100) → x ∈ Icc (-6 / 10 : ℝ) (12 / 10) :=
    fun hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hl0 : l = 0 := by
    have d1 := curlDip_mem (hin hs)
    have d2 := curlDip_mem (hin ht)
    have q : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) (16 / 100) → σ * x ∈ Icc (0 : ℝ) (16 / 100) :=
      fun hx => ⟨mul_nonneg hσ.1 hx.1, (mul_le_of_le_one_left hx.1 hσ.2).trans hx.2⟩
    have h1 : (l : ℝ) < 1 := by linarith [(q d1).1, (q d2).2, hs.2, ht.1]
    have h2 : (-1 : ℝ) < l := by linarith [(q d1).2, (q d2).1, hs.1, ht.2]
    have h3 : l < 1 := by exact_mod_cast h1
    have h4 : -1 < l := by exact_mod_cast h2
    omega
  rw [(curl_eq_step (hin hs)).2.2, (curl_eq_step (hin ht)).2.2] at h
  rw [hl0, Int.cast_zero, add_zero] at hl
  have key : ∀ x y : ℝ, x ∈ Ioo (1 / 4 : ℝ) (37 / 100) → y ∈ Ioo (1 / 4 : ℝ) (37 / 100) →
      x ≤ 365 / 1000 → 365 / 1000 < y → x - σ * curlDip x < y - σ * curlDip y := fun x y hx hy a c => by
    have e : curlDip y = 0 := by
      rw [(curl_eq_step (hin hy)).2.1, step_of_ge (by norm_num) (by linarith),
        step_of_ge (by norm_num) (by linarith)]
      ring
    rw [e, mul_zero, sub_zero]
    linarith [mul_nonneg hσ.1 (curlDip_mem (hin hx)).1]
  rcases le_or_gt s (365 / 1000) with a | a <;> rcases le_or_gt t (365 / 1000) with c | c
  · rw [step_of_le (a := 365 / 1000) (by norm_num) a,
      step_of_le (a := 365 / 1000) (by norm_num) c, sub_zero, sub_zero] at h
    exact (step_strictMonoOn (by norm_num)).injOn ⟨by linarith [hs.1], a⟩ ⟨by linarith [ht.1], c⟩ h
  · exact absurd hl (key s t hs ht a c).ne
  · exact absurd hl (key t s ht hs c a).ne'
  · rw [step_of_ge (a := 25 / 100) (by norm_num) a.le,
      step_of_ge (a := 25 / 100) (by norm_num) c.le, sub_right_inj] at h
    exact (step_strictMonoOn (by norm_num)).injOn ⟨a.le, hs.2.le⟩ ⟨c.le, ht.2.le⟩ h

lemma deriv_stair_eq_zero {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (h : t ∈ Ioo (q - 1) (p + 1)) (h' : t ≤ p ∨ q ≤ t) : deriv (stair p q) t = 0 := by
  have e : stair p q =ᶠ[𝓝 t] step p q :=
    Filter.eventually_of_mem (Ioo_mem_nhds h.1 h.2) fun x hx =>
      stair_of_mem hp.le hpq hq.le (Ioo_subset_Icc_self hx)
  have hd : HasDerivAt (step p q) _ t :=
    ((smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)) _).hasDerivAt.comp
      (h₂ := smoothTransition) t (((hasDerivAt_id t).sub_const p).div_const (q - p))
  rw [e.deriv_eq, hd.deriv, deriv_smoothTransition_eq_zero, zero_mul]
  rcases h' with h1 | h1
  · exact .inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact .inr (by rw [le_div_iff₀ (by linarith)]; linarith)

lemma IsCurlShape.mem (h : IsCurlShape k α σ) :
    σ ∈ Icc (0 : ℝ) 1 ∧ α ∈ Icc (1 / 6 : ℝ) 1 := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, h1, h2⟩
  exacts [⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩, ⟨h2, h1⟩]

lemma IsCurlBase.isLevelLoop (h : IsCurlBase k ε b) : IsLevelLoop b := h.1

lemma IsCurlBase.of_eqOn {b' : ℝ → ℝ × ℝ} (h : IsCurlBase k ε b) (h' : IsLevelLoop b')
    (e : EqOn b' b (Icc (1 / 4) (37 / 100))) : IsCurlBase k ε b' :=
  let ⟨_, i, j, hb⟩ := h
  ⟨h', i, j, fun t ht => (e ht).trans (hb t ht)⟩

/-- The point of the detour misses both sides. -/
lemma isSideFree_curl (hk : IsCurlShape k α σ) (hε : |ε| ≤ 1 / 10) (hb : IsCurlBase k ε b)
    (ht : t ∈ Ioo (1 / 4 : ℝ) (37 / 100)) :
    IsSideFree ((curlCurve θ α σ κ b t).1, (curlCurve θ α σ κ b t).2.1) := fun p q => by
  obtain ⟨-, i, j, hb⟩ := hb
  obtain ⟨hσ, hα⟩ := hk.mem
  have hin : t ∈ Icc (-6 / 10 : ℝ) (12 / 10) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨eT, eD, -⟩ := curl_eq_step hin
  have hd := curlDip_mem hin
  have hd1 : 0 ≤ σ * curlDip t := mul_nonneg hσ.1 hd.1
  have hd2 : σ * curlDip t ≤ 16 / 100 := (mul_le_of_le_one_left hd.1 hσ.2).trans hd.2
  have he : |ε * (t - 1 / 4)| ≤ 12 / 1000 := by
    rw [abs_mul, abs_of_pos (show 0 < t - 1 / 4 by linarith [ht.1])]
    exact (mul_le_mul hε (by linarith [ht.2] : t - 1 / 4 ≤ 12 / 100) (by linarith [ht.1])
      (by norm_num)).trans (by norm_num)
  obtain ⟨he1, he2⟩ := abs_le.1 he
  simp only [curlCurve, hb t (Ioo_subset_Icc_self ht), Prod.mk.injEq, ne_eq, not_and]
  rw [stair_of_mem (by norm_num) (by norm_num) (by norm_num)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, eT]
  refine ⟨fun hx hy => ?_, fun _ hy => ?_⟩
  · have h0 : t - 1 / 4 - σ * curlDip t = 0 := by
      have h1 : (q - j : ℤ) < (1 : ℤ) := by
        exact_mod_cast (show ((q - j : ℤ) : ℝ) < 1 by push_cast; linarith [ht.1, ht.2])
      have h2 : (-1 : ℤ) < q - j := by
        exact_mod_cast (show (-1 : ℝ) < ((q - j : ℤ) : ℝ) by push_cast; linarith [ht.1, ht.2])
      have : q = j := by omega
      rw [this] at hy
      linarith
    have key : ∀ X : ℝ, X = 1 / 12 + ε * (t - 1 / 4) + ((i - p : ℤ) : ℝ) - α *
        (step (26 / 100) (29 / 100) t - step (315 / 1000) (335 / 1000) t) -
        k * step (315 / 1000) (335 / 1000) t → X = 0 := fun X e => by
      rw [e]; push_cast; linarith
    have no_int : ∀ m : ℤ, ∀ x : ℝ, -1 < x → x < 0 → x + m ≠ 0 := fun m x h1 h2 e => by
      have a : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
      have c : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
    have no_int' : ∀ m : ℤ, ∀ x : ℝ, 0 < x → x < 1 → x + m ≠ 0 := fun m x h1 h2 e =>
      no_int (m + 1) (x - 1) (by linarith) (by linarith) (by push_cast; linarith)
    rcases le_or_gt t (26 / 100) with a₁ | a₁
    · have e := key _ rfl
      rw [step_of_le (by norm_num) a₁, step_of_le (by norm_num) (by linarith)] at e
      exact no_int' (i - p) (1 / 12 + ε * (t - 1 / 4)) (by linarith) (by linarith) (by linarith)
    rcases le_or_gt t (29 / 100) with a₂ | a₂
    · rw [eD, step_of_le (a := 29 / 100) (by norm_num) a₂,
        step_of_le (by norm_num) (by linarith)] at h0
      linarith
    have e := key _ rfl
    rw [step_of_ge (a := 26 / 100) (by norm_num) a₂.le] at e
    set S := step (315 / 1000) (335 / 1000) t with hS
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · rcases le_or_gt t (315 / 1000) with a₃ | a₃
      · rw [hS, step_of_le (by norm_num) a₃] at e
        exact no_int (i - p) (1 / 12 + ε * (t - 1 / 4) - 1 / 6) (by linarith) (by linarith)
          (by push_cast at e ⊢; linarith)
      rcases le_or_gt t (335 / 1000) with a₄ | a₄
      · rw [eD, step_of_ge (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith)]
          at h0
        linarith
      · rw [hS, step_of_ge (by norm_num) a₄.le] at e
        exact no_int' (i - p) (1 / 12 + ε * (t - 1 / 4)) (by linarith) (by linarith)
          (by push_cast at e ⊢; linarith)
    · have hS0 := step_nonneg (315 / 1000) (335 / 1000) t
      have hS1 := step_le_one (315 / 1000) (335 / 1000) t
      rw [← hS] at hS0 hS1
      exact no_int (i - p) (1 / 12 + ε * (t - 1 / 4) - (α * (1 - S) + S))
        (by nlinarith [mul_le_mul_of_nonneg_right hα.2 (sub_nonneg.2 hS1)])
        (by nlinarith [mul_le_mul_of_nonneg_right hα.1 (sub_nonneg.2 hS1)])
        (by push_cast at e ⊢; linarith)
  · have h1 : (q - j : ℤ) < 0 := by
      exact_mod_cast (show ((q - j : ℤ) : ℝ) < 0 by push_cast; linarith [ht.2])
    have h2 : (-1 : ℤ) < q - j := by
      exact_mod_cast (show (-1 : ℝ) < ((q - j : ℤ) : ℝ) by push_cast; linarith [ht.1])
    omega

lemma contDiff_curlCurve (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (curlCurve θ α σ κ b) :=
  (hb.fst.sub (contDiff_const.mul contDiff_curlTurn)).prodMk
    ((hb.snd.sub (contDiff_const.mul contDiff_curlDip)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_curlBump)))

lemma curlCurve_add_int {m i j : ℤ} (h : b (t + m) = b t + ((i : ℝ), (j : ℝ))) :
    curlCurve θ α σ κ b (t + m) = curlCurve θ α σ κ b t + ((i : ℝ), (j : ℝ), 0) := by
  simp [curlCurve, h, curlTurn_add_int, curlDip_add_int, curlBump_add_int, add_sub_right_comm]

lemma IsLevelLoop.periodic_int (h : IsLevelLoop b) (m : ℤ) :
    ∃ i j : ℤ, ∀ t, b (t + m) = b t + ((i : ℝ), (j : ℝ)) := by
  obtain ⟨i, j, e⟩ := h.periodic
  refine ⟨m * i, m * j, ?_⟩
  induction m using Int.induction_on with
  | zero => simp
  | succ N ih =>
    intro t
    push_cast at ih ⊢
    rw [← add_assoc, e, ih]
    simp [add_mul, add_assoc]
  | pred N ih =>
    intro t
    push_cast at ih ⊢
    have := e (t + (-(N : ℝ) - 1))
    rw [show t + (-(N : ℝ) - 1) + 1 = t + -(N : ℝ) by ring, ih] at this
    rw [eq_sub_of_add_eq this.symm]
    ext <;> simp <;> ring

/-- A loop with a detour is a knot in straight coordinates. -/
theorem isStraightKnot_curlCurve (hb : IsCurlBase k ε b) (hε0 : ε ≠ 0) (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20 - κ)) :
    IsStraightKnot (curlCurve θ α σ κ b) where
  smooth := contDiff_curlCurve hb.isLevelLoop.smooth
  time_mem t := by
    have h := curlBump_mem_Icc t
    show θ + κ * curlBump t ∈ _
    exact ⟨by linarith [hθ.1, mul_nonneg hκ.le h.1],
      by linarith [hθ.2, mul_le_of_le_one_right hκ.le h.2]⟩
  periodic t := by
    obtain ⟨i, j, e⟩ := hb.isLevelLoop.periodic_int 1
    exact ⟨i, j, by simpa using curlCurve_add_int (e t)⟩
  injective x y := fun ⟨p, q, e⟩ => by
    obtain ⟨i, j, ej⟩ := hb.isLevelLoop.periodic_int ⌊x⌋
    obtain ⟨i', j', ej'⟩ := hb.isLevelLoop.periodic_int ⌊y⌋
    have ex := curlCurve_add_int (θ := θ) (α := α) (σ := σ) (κ := κ) (ej (Int.fract x))
    have ey := curlCurve_add_int (θ := θ) (α := α) (σ := σ) (κ := κ) (ej' (Int.fract y))
    rw [Int.fract_add_floor] at ex ey
    rw [ex, ey] at e
    suffices ∃ m : ℤ, Int.fract y = Int.fract x + m by
      obtain ⟨m, hm⟩ := this
      exact ⟨m + ⌊y⌋ - ⌊x⌋, by
        rw [Int.fract, Int.fract] at hm
        push_cast
        linarith⟩
    have hin : ∀ z : ℝ, Int.fract z ∈ Icc (-6 / 10 : ℝ) (12 / 10) := fun z =>
      ⟨by linarith [Int.fract_nonneg z], by linarith [Int.fract_lt_one z]⟩
    simp only [curlCurve, Prod.mk_add_mk, add_zero, Prod.mk.injEq, add_right_inj,
      mul_right_inj' hκ.ne'] at e
    obtain ⟨e1, e2, e3⟩ := e
    by_cases hx : Int.fract x ∈ Ioo (1 / 4 : ℝ) (37 / 100) <;>
      by_cases hy : Int.fract y ∈ Ioo (1 / 4 : ℝ) (37 / 100)
    · obtain ⟨-, i₀, j₀, hb'⟩ := hb
      rw [hb' _ (Ioo_subset_Icc_self hx), hb' _ (Ioo_subset_Icc_self hy)] at e2
      refine ⟨0, ?_⟩
      rw [eq_of_curlBump_eq hσ hx hy e3 (l := q + j' - j) (by push_cast; linarith)]
      simp
    · exact absurd e3 (by rw [(curl_of_notMem (hin y) hy).2.2]; exact (curlBump_pos hx).ne')
    · exact absurd e3 (by rw [(curl_of_notMem (hin x) hx).2.2]; exact (curlBump_pos hy).ne)
    · obtain ⟨u₁, v₁, -⟩ := curl_of_notMem (hin x) hx
      obtain ⟨u₂, v₂, -⟩ := curl_of_notMem (hin y) hy
      rw [u₁, u₂] at e1
      rw [v₁, v₂] at e2
      exact hb.isLevelLoop.injective _ _ ⟨p + i' - i, q + j' - j, Prod.ext
        (by simp; linarith) (by simp; linarith)⟩
  moving t := by
    obtain ⟨i, j, ej⟩ := hb.isLevelLoop.periodic_int ⌊t⌋
    have hper : (fun x => curlCurve θ α σ κ b (x + (⌊t⌋ : ℤ))) =ᶠ[𝓝 (Int.fract t)]
        fun x => curlCurve θ α σ κ b x + ((i : ℝ), (j : ℝ), 0) := by
      exact .of_forall fun x => curlCurve_add_int (ej x)
    have hD := hper.deriv_eq
    rw [deriv_comp_add_const, Int.fract_add_floor, deriv_add_const] at hD
    rw [hD]
    set τ := Int.fract t
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hbd : HasDerivAt b (deriv b τ) τ :=
      ((hb.isLevelLoop.smooth.differentiable (by simp)) τ).hasDerivAt
    have hb1 : HasDerivAt (fun x => (b x).1) (deriv b τ).1 τ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hbd
    have hb2 : HasDerivAt (fun x => (b x).2) (deriv b τ).2 τ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hbd
    have d : HasDerivAt (curlCurve θ α σ κ b) ((deriv b τ).1 - α * deriv curlTurn τ,
        (deriv b τ).2 - σ * deriv curlDip τ, κ * deriv curlBump τ) τ := by
      have hT := ((contDiff_curlTurn.differentiable (by simp)) τ).hasDerivAt
      have hD := ((contDiff_curlDip.differentiable (by simp)) τ).hasDerivAt
      have hB := ((contDiff_curlBump.differentiable (by simp)) τ).hasDerivAt
      exact (HasDerivAt.sub hb1 (hT.const_mul α)).prodMk
        ((HasDerivAt.sub hb2 (hD.const_mul σ)).prodMk ((hB.const_mul κ).const_add θ))
    rw [d.deriv]
    have hs : ∀ p q : ℝ, 0 < p → p < q → q < 1 → Differentiable ℝ (stair p q) :=
      fun p q h1 h2 h3 => (contDiff_stair h1 h2 h3).differentiable (by simp)
    have dT : deriv curlTurn τ = deriv (stair (26 / 100) (29 / 100)) τ -
        deriv (stair (315 / 1000) (335 / 1000)) τ :=
      ((hs _ _ (by norm_num) (by norm_num) (by norm_num) τ).hasDerivAt.sub
        (hs _ _ (by norm_num) (by norm_num) (by norm_num) τ).hasDerivAt).deriv
    have dD : deriv curlDip τ = 16 / 100 * (deriv (stair (29 / 100) (31 / 100)) τ -
        deriv (stair (34 / 100) (36 / 100)) τ) :=
      (((hs _ _ (by norm_num) (by norm_num) (by norm_num) τ).hasDerivAt.sub
        (hs _ _ (by norm_num) (by norm_num) (by norm_num) τ).hasDerivAt).const_mul _).deriv
    by_cases hw : τ ∈ Ioo (28 / 100 : ℝ) (365 / 1000)
    · obtain ⟨-, i₀, j₀, hb'⟩ := hb
      have haff : HasDerivAt b (ε - k * deriv (stair (315 / 1000) (335 / 1000)) τ, 1) τ := by
        have h1 := ((((hasDerivAt_id τ).sub_const (1 / 4)).const_mul ε).const_add (5 / 6)).sub
          ((hs (315 / 1000) (335 / 1000) (by norm_num) (by norm_num) (by norm_num) τ
            ).hasDerivAt.const_mul (k : ℝ))
        have h2 := (h1.add_const (i₀ : ℝ)).prodMk ((hasDerivAt_id τ).add_const (j₀ : ℝ))
        simp only [mul_one] at h2
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show (28 / 100 : ℝ) < τ from hw.1) hw.2] with x hx
        exact hb' x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [haff.deriv]
      by_cases hdip : τ ∈ Ioo (29 / 100 : ℝ) (31 / 100)
      · refine .inl ?_
        show ε - _ - α * deriv curlTurn τ ≠ 0
        rw [dT, deriv_stair_eq_zero (p := 26 / 100) (by norm_num) (by norm_num) (by norm_num)
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (.inr hdip.1.le),
          deriv_stair_eq_zero (p := 315 / 1000) (by norm_num) (by norm_num) (by norm_num)
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (.inl (by linarith [hdip.2]))]
        simpa using hε0
      · refine .inr (ne_of_gt ?_)
        show 0 < 1 - σ * deriv curlDip τ
        rw [dD, deriv_stair_eq_zero (p := 29 / 100) (by norm_num) (by norm_num) (by norm_num)
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (by
              rw [mem_Ioo, not_and_or, not_lt, not_lt] at hdip; exact hdip)]
        have := (monotone_stair (a := 34 / 100) (b := 36 / 100) (by norm_num)).deriv_nonneg (x := τ)
        nlinarith [mul_nonneg hσ.1 this]
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hw
      have z : deriv curlDip τ = 0 := by
        rw [dD, deriv_stair_eq_zero (p := 29 / 100) (by norm_num) (by norm_num) (by norm_num)
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            (hw.imp (fun h => by linarith) fun h => by linarith),
          deriv_stair_eq_zero (p := 34 / 100) (by norm_num) (by norm_num) (by norm_num)
            ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            (hw.imp (fun h => by linarith) fun h => by linarith)]
        ring
      by_cases hturn : τ ∈ Ioo (26 / 100 : ℝ) (29 / 100)
      · obtain ⟨-, i₀, j₀, hb'⟩ := hb
        have h2 : HasDerivAt (fun x => (b x).2) 1 τ :=
          ((hasDerivAt_id τ).add_const (j₀ : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds hturn.1 hturn.2] with x hx
            rw [hb' x ⟨by linarith [hx.1], by linarith [hx.2]⟩, id])
        refine .inr ?_
        show (deriv b τ).2 - σ * deriv curlDip τ ≠ 0
        rw [z, mul_zero, sub_zero, hb2.unique h2]
        exact one_ne_zero
      · have z' : deriv curlTurn τ = 0 := by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hturn
          rw [dT, deriv_stair_eq_zero (p := 26 / 100) (by norm_num) (by norm_num) (by norm_num)
              ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hturn,
            deriv_stair_eq_zero (p := 315 / 1000) (by norm_num) (by norm_num) (by norm_num)
              ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
              (hw.imp (fun h => by linarith) fun h => by linarith), sub_zero]
        simp only [z, z', mul_zero, sub_zero]
        exact not_and_or.1 fun h => hb.isLevelLoop.moving τ (Prod.ext h.1 h.2)

/-- A loop with a detour of a shape stays off the sides. -/
theorem avoidsSides_curlCurve (hb : IsCurlBase k ε b) (hk : IsCurlShape k α σ)
    (hε : |ε| ≤ 1 / 10) : AvoidsSides (curlCurve θ α σ κ b) := fun t p q => by
  obtain ⟨i, j, e⟩ := hb.isLevelLoop.periodic_int ⌊t⌋
  have ex := curlCurve_add_int (θ := θ) (α := α) (σ := σ) (κ := κ) (e (Int.fract t))
  rw [Int.fract_add_floor] at ex
  have h : IsSideFree ((curlCurve θ α σ κ b t).1, (curlCurve θ α σ κ b t).2.1) := by
    rw [ex]
    have h0 : IsSideFree ((curlCurve θ α σ κ b (Int.fract t)).1,
        (curlCurve θ α σ κ b (Int.fract t)).2.1) := by
      by_cases hw : Int.fract t ∈ Ioo (1 / 4 : ℝ) (37 / 100)
      · exact isSideFree_curl hk hε hb hw
      · obtain ⟨u, v, -⟩ := curl_of_notMem (t := Int.fract t)
          ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩ hw
        simpa [curlCurve, u, v] using hb.isLevelLoop.free (Int.fract t)
    exact (isSideShear_translate i j).isSideFree h0
  exact h p q

/-- A loop at one time is a knot in straight coordinates off the sides. -/
theorem isStraightKnot_levelCurve (hb : IsLevelLoop b) (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    IsStraightKnot (levelCurve θ b) ∧ AvoidsSides (levelCurve θ b) := by
  refine ⟨⟨hb.smooth.fst.prodMk (hb.smooth.snd.prodMk contDiff_const), fun _ => hθ, fun t => ?_,
    fun s t ⟨p, q, e⟩ => ?_, fun t => ?_⟩, fun t => hb.free t⟩
  · obtain ⟨i, j, e⟩ := hb.periodic
    exact ⟨i, j, by simp [levelCurve, e t]⟩
  · simp only [levelCurve, Prod.mk_add_mk, Prod.mk.injEq] at e
    exact hb.injective s t ⟨p, q, Prod.ext e.1 e.2.1⟩
  · have hd := ((hb.smooth.differentiable (by simp)) t).hasDerivAt
    have : HasDerivAt (levelCurve θ b) ((deriv b t).1, (deriv b t).2, 0) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).prodMk
          (hasDerivAt_const t θ))
    rw [this.deriv]
    exact not_and_or.1 fun h => hb.moving t (Prod.ext h.1 h.2)

/-- A link above the times of a band is disjoint from it. -/
theorem IsStraightBand.disjoint {c : ℝ → ℝ × ℝ × ℝ}
    {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (h : IsStraightBand n ν c)
    (hL : ∀ t, ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (c t).2.2 ^ 2) :
    Disjoint L.image ν.image :=
  Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n (c t)) h fun t p hp e => by
    have h := hL t p hp
    rw [← e, straightPoint, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)] at h
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    rw [← mul_add, cos_sq_add_sin_sq, mul_one] at h
    exact lt_irrefl _ h

lemma sq_lt_knotRadius_sq {x θ' : ℝ} (hx : x < knotRadius θ ^ 2) (h0 : 0 ≤ θ) (h : θ ≤ θ')
    (h' : θ' ≤ 1 / 2) : x < knotRadius θ' ^ 2 :=
  hx.trans_le (pow_le_pow_left₀ (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le h0) (mul_le_of_le_one_right pi_pos.le (by linarith))))
    (knotRadius_le_of_le h0 h h') 2)

variable {J : Set ℝ} {b₀ b₁ : ℝ → ℝ × ℝ}
  {L ν₀ ν₁ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}

/-- Loops that are moved into each other give isotopic unions with every link above them. -/
theorem isIsotopic_union_levelCurve_of_moves (h : LevelMoves J b₀ b₁) (hb : IsLevelLoop b₀)
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2)
    (h₀ : IsStraightBand n ν₀ (levelCurve θ b₀)) (h₁ : IsStraightBand n ν₁ (levelCurve θ b₁))
    (hd₀ : Disjoint L.image ν₀.image) (hd₁ : Disjoint L.image ν₁.image) :
    (L.union ν₀ hd₀).IsIsotopic (L.union ν₁ hd₁) := by
  induction h generalizing ν₁ with
  | refl =>
    exact isIsotopic_union_straightFamily (fun x => levelCurve θ b₀ x.2)
      ((isStraightKnot_levelCurve hb hθ).1.smooth.comp contDiff_snd)
      (fun _ _ => (isStraightKnot_levelCurve hb hθ).1)
      (fun _ _ => (isStraightKnot_levelCurve hb hθ).2) (fun _ _ _ => hL) h₀ h₁ hd₀ hd₁
  | @tail c d _ e ih =>
    obtain ⟨k₀, a₀⟩ := isStraightKnot_levelCurve (b := c) e.isLevelLoop.1 hθ
    obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) k₀ a₀
    have hdμ := hμ.disjoint fun _ => hL
    obtain ⟨f, hf, hl, -, h0, h1⟩ := e
    refine Relation.EqvGen.trans _ _ _ (ih hμ hdμ) (isIsotopic_union_straightFamily
      (fun x => levelCurve θ (fun t => f (x.1, t)) x.2)
      (hf.fst.prodMk (hf.snd.prodMk contDiff_const))
      (fun s hs => (isStraightKnot_levelCurve (hl s hs) hθ).1)
      (fun s hs => (isStraightKnot_levelCurve (hl s hs) hθ).2) (fun _ _ _ => hL) ?_ ?_ hdμ hd₁)
    · simp only [levelCurve, h0]; exact hμ
    · simp only [levelCurve, h1]; exact h₁

/-- Every loop with a detour of a shape is a framed link of the complement. -/
theorem exists_isStraightBand_curl (hb : IsCurlBase k ε b) (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / 10)
    (hk : IsCurlShape k α σ) (hκ : 0 < κ) (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20 - κ)) :
    ∃ ν, IsStraightBand n ν (curlCurve θ α σ κ b) :=
  exists_isStraightBand (isStraightKnot_curlCurve hb hε0 hk.mem.1
    hκ hθ) (avoidsSides_curlCurve hb hk hε)

lemma sq_lt_knotRadius_curl {x : ℝ} (hx : x < knotRadius θ ^ 2) (hκ : 0 < κ)
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20 - κ)) (t : ℝ) :
    x < knotRadius (θ + κ * curlBump t) ^ 2 :=
  sq_lt_knotRadius_sq hx (by linarith [hθ.1])
    (by linarith [mul_nonneg hκ.le (curlBump_mem_Icc t).1])
    (by linarith [hθ.2, mul_le_of_le_one_right hκ.le (curlBump_mem_Icc t).2])

/-- Moves that stay on the stretch of the detour carry the detour along. -/
theorem isIsotopic_union_curlCurve_of_moves (h : LevelMoves (Icc (1 / 4) (37 / 100)) b₀ b₁)
    (hb : IsCurlBase k ε b₀) (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / 10) (hk : IsCurlShape k α σ)
    (hκ : 0 < κ) (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20 - κ))
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2)
    (h₀ : IsStraightBand n ν₀ (curlCurve θ α σ κ b₀))
    (h₁ : IsStraightBand n ν₁ (curlCurve θ α σ κ b₁))
    (hd₀ : Disjoint L.image ν₀.image) (hd₁ : Disjoint L.image ν₁.image) :
    (L.union ν₀ hd₀).IsIsotopic (L.union ν₁ hd₁) := by
  have hL' : ∀ t, ∀ p ∈ L.image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (θ + κ * curlBump t) ^ 2 :=
    fun t p hp => sq_lt_knotRadius_curl (hL p hp) hκ hθ t
  have hgood : ∀ {c : ℝ → ℝ × ℝ}, IsCurlBase k ε c →
      IsStraightKnot (curlCurve θ α σ κ c) ∧ AvoidsSides (curlCurve θ α σ κ c) := fun hc =>
    ⟨isStraightKnot_curlCurve hc hε0 hk.mem.1 hκ hθ,
      avoidsSides_curlCurve hc hk hε⟩
  induction h generalizing ν₁ with
  | refl =>
    exact isIsotopic_union_straightFamily (fun x => curlCurve θ α σ κ b₀ x.2)
      ((hgood hb).1.smooth.comp contDiff_snd) (fun _ _ => (hgood hb).1) (fun _ _ => (hgood hb).2)
      (fun _ _ => hL') h₀ h₁ hd₀ hd₁
  | @tail c d hcd e ih =>
    have hc : IsCurlBase k ε c := hb.of_eqOn e.isLevelLoop.1 (LevelMoves.eqOn hcd)
    obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) (hgood hc).1 (hgood hc).2
    have hdμ := hμ.disjoint hL'
    obtain ⟨f, hf, hl, hJ, h0, h1⟩ := e
    have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsCurlBase k ε fun t => f (s, t) := fun s hs =>
      hc.of_eqOn (hl s hs) fun t ht => (hJ s hs t ht).trans (h0 t)
    refine Relation.EqvGen.trans _ _ _ (ih hμ hdμ) (isIsotopic_union_straightFamily
      (fun x => curlCurve θ α σ κ (fun t => f (x.1, t)) x.2)
      ((hf.fst.sub (contDiff_const.mul (contDiff_curlTurn.comp contDiff_snd))).prodMk
        ((hf.snd.sub (contDiff_const.mul (contDiff_curlDip.comp contDiff_snd))).prodMk
          (contDiff_const.add (contDiff_const.mul (contDiff_curlBump.comp contDiff_snd)))))
      (fun s hs' => (hgood (hs s hs')).1) (fun s hs' => (hgood (hs s hs')).2) (fun _ _ => hL')
      ?_ ?_ hdμ hd₁)
    · simp only [curlCurve, h0]; exact hμ
    · simp only [curlCurve, h1]; exact h₁

end Canon.PretzelTwoThree

end
