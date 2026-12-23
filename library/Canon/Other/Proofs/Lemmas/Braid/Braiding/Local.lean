import Canon.Other.Proofs.Lemmas.Braid.Braiding.Secant
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Tuned

/-!
# The pushed curves are embedded near each parameter

No difference quotient of a tuned family over a distance up to `ρ` vanishes: the members of the
family are immersed and nearby parameters have distinct images.
-/

noncomputable section

open scoped Topology
open Set Function Filter

namespace Canon.Braiding

open Link (planeCross)

theorem dslope_congr {f g : ℝ → ℝ} {a b : ℝ} (ha : f =ᶠ[𝓝 a] g) (hb : f b = g b) :
    dslope f a b = dslope g a b := by
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same, dslope_same, ha.deriv_eq]
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field, hb, ha.eq_of_nhds]

theorem dslope_eq_of_affine {f : ℝ → ℝ} {a b m d : ℝ} (ha : f =ᶠ[𝓝 a] fun x => m * x + d)
    (hb : f b = m * b + d) : dslope f a b = m := by
  rw [dslope_congr ha hb]
  rcases eq_or_ne b a with rfl | hne
  · simp [dslope_same]
  · rw [dslope_of_ne _ hne, slope_def_field]
    have := sub_ne_zero.2 hne
    field_simp
    ring

theorem dslope_nonneg {f g : ℝ → ℝ} {a b : ℝ} (ha : f =ᶠ[𝓝 a] g) (hb : f b = g b)
    (hg : Monotone g) : 0 ≤ dslope f a b := by
  rw [dslope_congr ha hb]
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]
    exact hg.deriv_nonneg
  · rw [dslope_of_ne _ hne]
    exact (hg.monotoneOn univ).slope_nonneg (mem_univ a) (mem_univ b)

theorem dslope_nonpos {f g : ℝ → ℝ} {a b : ℝ} (ha : f =ᶠ[𝓝 a] g) (hb : f b = g b)
    (hg : Antitone g) : dslope f a b ≤ 0 := by
  rw [dslope_congr ha hb]
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]
    exact hg.deriv_nonpos
  · rw [dslope_of_ne _ hne]
    exact (hg.antitoneOn univ).slope_nonpos (mem_univ a) (mem_univ b)

namespace Cutting

variable {L : Link} {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K ρ c R s : ℝ}
  (h : C.Tuned ρ c R e ℓ K)
include h

/-- Where the component at right angles to the direction stands still, the profile is linear
with slope `w⁻¹`. -/
theorem Tuned.inv_le_abs_dslope_profile {k : ι} {a b : ℝ} {m : ℤ}
    (ha : a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hb : b - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) (hab : |a - b| ≤ ρ)
    (h0 : planeCross (C.dir k) (dslope (L.shadow (C.comp k)) a b) = 0) :
    1 / C.w ≤ |dslope (C.profile e ℓ k) a b| := by
  have hw := C.w_pos; have := h.e_le; have := h.e_pos; have := h.margins.ρ_le
  have := C.long k
  obtain ⟨x, hx, hxe⟩ :=
    exists_planeCross_dslope (differentiable_shadow L (C.comp k)) (C.dir k) a b
  rw [hxe] at h0
  have hx' : deriv (L.shadow (C.comp k)) (x - m) = deriv (L.shadow (C.comp k)) x := by
    rw [sub_eq_add_neg, show -((m : ℤ) : ℝ) = ((-m : ℤ) : ℝ) by push_cast; rfl,
      L.deriv_shadow_add_int]
  have hxm : x - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w) := by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by rcases min_choice a b with e | e <;> rw [e] at h1 <;> linarith [ha.1, hb.1],
      by rcases max_choice a b with e | e <;> rw [e] at h2 <;> linarith [ha.2, hb.2]⟩
  have hxab := abs_le.1 (abs_sub_left_of_mem_uIcc hx)
  have hd := abs_le.1 (abs_sub_comm b a ▸ le_refl |b - a|)
  have hab' := abs_le.1 hab
  by_cases hlo : L.turn (C.comp k) (C.lo k) = 0 ∧ |x - m - C.lo k| < C.w / 5
  · obtain ⟨hl, hn⟩ := hlo
    have hn' := abs_lt.1 hn
    have hxa : |x - a| ≤ ρ := (abs_sub_left_of_mem_uIcc hx).trans (by rwa [abs_sub_comm])
    have hxb : |x - b| ≤ ρ := (abs_sub_right_of_mem_uIcc hx).trans' (le_of_eq (abs_sub_comm _ _))
      |>.trans (by rwa [abs_sub_comm])
    have hxa' := abs_le.1 hxa; have hxb' := abs_le.1 hxb
    have hlin : ∀ y, |y - m - C.lo k| < C.w / 4 →
        C.rise e ℓ k (y - m) = 1 / C.w * y + (-(m + C.lo k) / C.w + 2 / 3) := fun y hy => by
      have hy' := abs_lt.1 hy
      simp only [rise, lenLo, shiftLo, hl, if_true]
      have h1 : e ≤ (y - m - C.lo k) / C.w + 2 / 3 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ hw]; nlinarith
      have h2 : (y - m - C.lo k) / C.w + 2 / 3 ≤ 1 - e := by
        rw [← le_sub_iff_add_le, div_le_iff₀ hw]; nlinarith
      rw [step_eq_self h.e_pos h1 h2]
      ring
    rw [dslope_eq_of_affine (m := 1 / C.w) (d := -(m + C.lo k) / C.w + 2 / 3) ?_ ?_,
      abs_of_pos (by positivity)]
    · filter_upwards [h.toAdmissible.eventuallyEq_rise (m := m) (t := a) (k := k)
        ⟨ha.1, by linarith⟩, Ioo_mem_nhds (show m + C.lo k - C.w / 4 < a by linarith)
          (show a < m + C.lo k + C.w / 4 by linarith)] with y hy hy'
      rw [hy, hlin y (abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)]
    · rw [(h.toAdmissible.eventuallyEq_rise (m := m) (t := b) (k := k)
        ⟨hb.1, by linarith⟩).eq_of_nhds, hlin b (abs_lt.2 ⟨by linarith, by linarith⟩)]
  by_cases hhi : L.turn (C.comp k) (C.hi k) = 0 ∧ |x - m - C.hi k| < C.w / 5
  · obtain ⟨hl, hn⟩ := hhi
    have hn' := abs_lt.1 hn
    have hxa : |x - a| ≤ ρ := (abs_sub_left_of_mem_uIcc hx).trans (by rwa [abs_sub_comm])
    have hxb : |x - b| ≤ ρ := (abs_sub_right_of_mem_uIcc hx).trans' (le_of_eq (abs_sub_comm _ _))
      |>.trans (by rwa [abs_sub_comm])
    have hxa' := abs_le.1 hxa; have hxb' := abs_le.1 hxb
    have hlin : ∀ y, |y - m - C.hi k| < C.w / 4 →
        C.fall e ℓ k (y - m) = -(1 / C.w) * y + ((m + C.hi k) / C.w + 2 / 3) := fun y hy => by
      have hy' := abs_lt.1 hy
      simp only [fall, lenHi, shiftHi, hl, if_true]
      have h1 : e ≤ (C.hi k - (y - m)) / C.w + 2 / 3 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ hw]; nlinarith
      have h2 : (C.hi k - (y - m)) / C.w + 2 / 3 ≤ 1 - e := by
        rw [← le_sub_iff_add_le, div_le_iff₀ hw]; nlinarith
      rw [step_eq_self h.e_pos h1 h2]
      ring
    rw [dslope_eq_of_affine (m := -(1 / C.w)) (d := (m + C.hi k) / C.w + 2 / 3) ?_ ?_,
      abs_neg, abs_of_pos (by positivity)]
    · filter_upwards [h.toAdmissible.eventuallyEq_fall (m := m) (t := a) (k := k)
        ⟨by linarith, ha.2⟩, Ioo_mem_nhds (show m + C.hi k - C.w / 4 < a by linarith)
          (show a < m + C.hi k + C.w / 4 by linarith)] with y hy hy'
      rw [hy, hlin y (abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)]
    · rw [(h.toAdmissible.eventuallyEq_fall (m := m) (t := b) (k := k)
        ⟨by linarith, hb.2⟩).eq_of_nhds, hlin b (abs_lt.2 ⟨by linarith, by linarith⟩)]
  exact absurd (hx' ▸ h0) (C.cross_ne k (x - m) hxm (fun hl => not_lt.1 fun hn => hlo ⟨hl, hn⟩)
    fun hl => not_lt.1 fun hn => hhi ⟨hl, hn⟩)

private theorem Tuned.no_secant_single (hs : s ∈ Icc (0 : ℝ) 1) {k : ι} {a b : ℝ} {m : ℤ}
    (ha : a - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
    (hb : b - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) (hab : |a - b| ≤ ρ)
    (e₁ : dslope (L.shadow (C.comp k)) a b + (s * dslope (C.profile e ℓ k) a b) •
        push (C.dir k) (L.shadow (C.comp k) a) +
      (s * C.profile e ℓ k b) • push (C.dir k) (dslope (L.shadow (C.comp k)) a b) = 0)
    (e₂ : dslope (fun t => L.curve (C.comp k) t 2) a b +
      C.height K k * (s * dslope (C.profile e ℓ k) a b) = 0) : False := by
  have hA := h.toAdmissible
  have hm := h.margins
  have hc := hm.c_pos; have hR := hm.one_le; have hw := C.w_pos; have hρ := hm.ρ_pos
  have hKbig := h.K_large
  have hsign : 0 ≤ s * C.profile e ℓ k b := mul_nonneg hs.1 (hA.profile_mem k b).1
  have h1 : 6 * R * C.w < K ∧ 18 * R ^ 2 / c < K := by
    simp only [minHeight] at hKbig
    have : 0 ≤ 18 * R ^ 3 / (c * ρ) + 12 * R ^ 2 * C.w / (c * ρ) +
        (24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) + 12 * R ^ 2) / c := by positivity
    have : 0 ≤ 18 * R ^ 2 / c := by positivity
    have : 0 ≤ 6 * R * C.w := by positivity
    exact ⟨by linarith, by linarith⟩
  refine single_secant (c₁ := 1 / C.w) (s := s) (C := R) (R := R) (M := C.height K k)
    (hm.le_norm_dslope _ a b hab) hc (hm.abs_dslope_le (C.comp k) a b) (hm.norm_shadow_le _ a) ?_
    (by positivity) (fun h0 => ?_) ((zero_lt_one.trans h.one_lt).trans_le (h.le_abs_height k))
    ⟨?_, ?_⟩ e₁ e₂
  · rw [abs_of_nonneg hsign]
    exact mul_le_of_le_one_right hs.1 (hA.profile_mem k b).2
  · rw [abs_mul, abs_of_nonneg hs.1, mul_comm]
    exact mul_le_mul_of_nonneg_left (h.inv_le_abs_dslope_profile ha hb hab h0) hs.1
  · rw [show 6 * R / (1 / C.w) = 6 * R * C.w by field_simp]
    exact h1.1.trans_le (h.le_abs_height k)
  · refine lt_of_le_of_lt ?_ (h1.2.trans_le (h.le_abs_height k))
    exact div_le_div_of_nonneg_right (by nlinarith) hc.le

/-- Near a join the push of either piece is along its direction, and not short. -/
private theorem Tuned.push_bounds {l : ι} {x : ℝ} {m : ℤ}
    (hx : x - m ∈ Icc (C.lo l - C.w) (C.hi l + C.w)) :
    planeCross (C.dir l) (push (C.dir l) (L.shadow (C.comp l) x)) = 0 ∧
      c ≤ |planeDot (push (C.dir l) (L.shadow (C.comp l) x)) (C.dir l)| ∧
      ‖push (C.dir l) (L.shadow (C.comp l) x)‖ ≤ 3 * R := by
  have hm := h.margins
  refine ⟨by rw [planeCross_comm, planeCross_push_self, neg_zero], ?_,
    (norm_push_le _ _).trans (by linarith [hm.norm_shadow_le (C.comp l) x])⟩
  have hd := hm.le_planeDot l _ hx
  rw [shadow_sub_int] at hd
  have hu : C.dir l ≠ 0 := fun h0 => by simp [h0, planeDot] at hd; linarith [hm.c_pos]
  rw [planeDot_push hu, abs_mul, abs_of_pos (hm.c_pos.trans_le hd)]
  norm_num
  linarith [hm.c_pos]

private theorem Tuned.no_secant_join (hs : s ∈ Icc (0 : ℝ) 1) {j k : ι} {a b : ℝ} {m : ℤ}
    (hji : C.comp j = C.comp k) (hjk : C.hi j = C.lo k) (ha : |a - m - C.lo k| ≤ C.w)
    (hb : |b - m - C.lo k| ≤ C.w) (hja : C.profile e ℓ j a ≠ 0 ∨ C.profile e ℓ j b ≠ 0)
    (hka : C.profile e ℓ k a ≠ 0 ∨ C.profile e ℓ k b ≠ 0) (hab : |a - b| ≤ ρ)
    (e₁ : dslope (L.shadow (C.comp k)) a b + s • (
      dslope (fun y => C.profile e ℓ j y • push (C.dir j) (L.shadow (C.comp k) y)) a b +
      dslope (fun y => C.profile e ℓ k y • push (C.dir k) (L.shadow (C.comp k) y)) a b) = 0)
    (e₂ : dslope (fun t => L.curve (C.comp k) t 2) a b + s * (dslope (C.profile e ℓ j) a b *
      C.height K j + dslope (C.profile e ℓ k) a b * C.height K k) = 0) : False := by
  have hA := h.toAdmissible
  have hm := h.margins
  have hc := hm.c_pos; have hR := hm.one_le; have hw := C.w_pos
  have := C.long j; have := C.long k
  have hne : j ≠ k := fun e => by subst e; linarith
  obtain ⟨hk0, hj0⟩ := C.turn_neg_of_join hji hjk
  have hza : a - m ∈ Icc (C.lo k - C.w) (C.lo k + C.w) := by
    constructor <;> linarith [abs_le.1 ha]
  have hzb : b - m ∈ Icc (C.lo k - C.w) (C.lo k + C.w) := by
    constructor <;> linarith [abs_le.1 hb]
  have hwm := dslope_shadow_add_int L (C.comp k) a b (-m)
  simp only [Int.cast_neg, ← sub_eq_add_neg] at hwm
  set w := dslope (L.shadow (C.comp k)) a b
  have hck : c ≤ |planeCross (C.dir k) w| := hwm ▸ hm.le_join_lo k hk0 _ hza _ hzb
  have hcj : c ≤ |planeCross (C.dir j) w| := by
    have := hm.le_join_hi j hj0 (a - m) (hjk ▸ hza) (b - m) (hjk ▸ hzb)
    rwa [hji, hwm] at this
  -- at one of the two parameters the coefficient is small
  have hsmall : ∀ {l l' : ι}, (∀ t, |t - m - C.lo k| ≤ C.w → C.profile e ℓ l' t ≠ 0 →
      C.profile e ℓ l t ≤ e) → (C.profile e ℓ l' a ≠ 0 ∨ C.profile e ℓ l' b ≠ 0) →
      ∃ t x : ℝ, x - m ∈ Icc (C.lo k - C.w) (C.lo k + C.w) ∧ C.profile e ℓ l t ≤ e ∧
        dslope (fun y => C.profile e ℓ l y • push (C.dir l) (L.shadow (C.comp k) y)) a b =
          dslope (C.profile e ℓ l) a b • push (C.dir l) (L.shadow (C.comp k) x) +
            C.profile e ℓ l t • push (C.dir l) w := by
    intro l l' hle hor
    have hp := dslope_smul_push (hA.differentiable_profile l a)
      (differentiable_shadow L (C.comp k) a) (C.dir l) b
    rcases hor with hor | hor
    exacts [⟨a, b, hzb, hle a ha hor, hp.2⟩, ⟨b, a, hza, hle b hb hor, hp.1⟩]
  obtain ⟨tj, xj, hxj, hej, hpj⟩ := hsmall (l := j) (l' := k)
    (fun t ht => hA.fall_le_of_rise_ne_zero hji hjk ht) hka
  obtain ⟨tk, xk, hxk, hek, hpk⟩ := hsmall (l := k) (l' := j)
    (fun t ht => hA.rise_le_of_fall_ne_zero hji hjk ht) hja
  rw [hpj, hpk] at e₁
  obtain ⟨hPj, hdj, hnj⟩ := h.push_bounds (l := j) (x := xj) (m := m)
    (⟨by linarith [hxj.1], by linarith [hxj.2]⟩ :
      xj - m ∈ Icc (C.lo j - C.w) (C.hi j + C.w))
  obtain ⟨hPk, hdk, hnk⟩ := h.push_bounds (l := k) (x := xk) (m := m)
    (⟨hxk.1, by linarith [hxk.2]⟩ : xk - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w))
  rw [hji] at hPj hdj hnj
  have hDj : dslope (C.profile e ℓ j) a b ≤ 0 := dslope_nonpos
    (hA.eventuallyEq_fall (m := m) (t := a) ⟨by linarith [hza.1], by linarith [hza.2]⟩)
    (hA.eventuallyEq_fall (m := m) (t := b) ⟨by linarith [hzb.1],
      by linarith [hzb.2]⟩).eq_of_nhds
    fun x y hxy => hA.antitone_fall j (by linarith)
  have hDk : 0 ≤ dslope (C.profile e ℓ k) a b := dslope_nonneg
    (hA.eventuallyEq_rise (m := m) (t := a) ⟨hza.1, by linarith [hza.2]⟩)
    (hA.eventuallyEq_rise (m := m) (t := b) ⟨hzb.1, by linarith [hzb.2]⟩).eq_of_nhds
    fun x y hxy => hA.monotone_rise k (by linarith)
  have he := hA.e_pos
  set r := (s * C.profile e ℓ j tj) • push (C.dir j) w +
    (s * C.profile e ℓ k tk) • push (C.dir k) w with hrdef
  have hr : ‖r‖ ≤ 6 * e * R := by
    have : ∀ l t, C.profile e ℓ l t ≤ e →
        ‖(s * C.profile e ℓ l t) • push (C.dir l) w‖ ≤ 3 * e * R := fun l t hle => by
      have h0 := (hA.profile_mem l t).1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 h0)]
      calc s * C.profile e ℓ l t * ‖push (C.dir l) w‖ ≤ 1 * e * (3 * R) := by
            gcongr
            exacts [hs.2, (norm_push_le _ _).trans (by linarith [hm.norm_dslope_le (C.comp k) a b])]
        _ = _ := by ring
    exact (norm_add_le _ _).trans (by linarith [this j tj hej, this k tk hek])
  have hcR : c ≤ R := (hm.le_norm_dslope (C.comp k) a b hab).trans
    (hm.norm_dslope_le _ _ _)
  obtain ⟨heR2, -⟩ := h.e_bounds hcR
  obtain ⟨-, -, -, -, hKbig⟩ := h.K_bounds
  have hX : 0 ≤ 24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) := by positivity
  have hX' : 0 < 12 * R ^ 2 := by positivity
  refine double_secant (u₁ := C.dir j) (u₂ := C.dir k) (w := w)
    (P := push (C.dir j) (L.shadow (C.comp k) xj)) (Q := push (C.dir k) (L.shadow (C.comp k) xk))
    (r := r) (M := C.height K j) (N := C.height K k) (x := -(s * dslope (C.profile e ℓ j) a b))
    (y := s * dslope (C.profile e ℓ k) a b) (C := R) (U := R) (R := 3 * R) (K := K) hc
    (hm.norm_dir_le j) (hm.norm_dir_le k) hcj hck hPj hPk hdj hdk hnj hnk
    (hm.norm_dslope_le _ a b) (hm.abs_dslope_le (C.comp k) a b) ?_ ?_
    (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 hDj)) (mul_nonneg hs.1 hDk) h.one_lt.le ?_
    ?_ ?_ ?_ ?_
  · calc 4 * R * ‖r‖ ≤ 4 * R * (6 * e * R) := by gcongr
      _ = 24 * e * R ^ 2 := by ring
      _ < c := heR2
  · calc ‖r‖ ≤ 6 * e * R := hr
      _ ≤ R := by nlinarith [hA.e_le]
  · rcases lt_trichotomy (C.rank j) (C.rank k) with hr | hr | hr
    · exact Or.inl ⟨h.le_abs_height j, h.mul_abs_height_le hr⟩
    · exact absurd (C.rank_injective hr) hne
    · exact Or.inr ⟨h.le_abs_height k, h.mul_abs_height_le hr⟩
  · rw [show 8 * R * (3 * R) * (R + 4 * R * (2 * R + R * (3 * R)) / c) =
      24 * R ^ 2 * (R + 4 * R * (2 * R + 3 * R ^ 2) / c) by ring]
    linarith
  · linarith
  · rw [← e₁, hrdef]; module
  · rw [← e₂]; ring

/-- No short secant of a member of the family vanishes. -/
theorem Tuned.no_secant (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin L.numComponents) {a b : ℝ}
    (hab : |a - b| ≤ ρ) :
    ¬(dslope (C.movedShadow e ℓ s i) a b = 0 ∧ dslope (C.movedHeight e ℓ K s i) a b = 0) := by
  rintro ⟨e₁, e₂⟩
  have hA := h.toAdmissible
  have hm := h.margins
  rw [hA.dslope_movedShadow] at e₁
  rw [hA.dslope_movedHeight] at e₂
  have hzero : ∀ k, C.profile e ℓ k a = 0 → C.profile e ℓ k b = 0 →
      dslope (fun x => C.profile e ℓ k x • push (C.dir k) (L.shadow i x)) a b = 0 ∧
        dslope (C.profile e ℓ k) a b * C.height K k = 0 := fun k ha hb => by
    rw [(dslope_smul_push (hA.differentiable_profile k a) (differentiable_shadow L i a) _ b).1,
      hA.dslope_profile_eq_zero ha hb, hb, zero_smul, zero_smul, add_zero, zero_mul]
    exact ⟨rfl, rfl⟩
  rcases hA.active_cases i (a := a) (b := b)
      (hab.trans (by linarith [hm.ρ_le, C.w_pos])) with
    hnone | ⟨k, rfl, ⟨m, ha, hb⟩, hone⟩ | ⟨j, k, hji, rfl, hjk, ⟨m, ha, hb⟩, hja, hka, hone⟩
  · have hout : ∀ k ∈ Finset.univ.filter (C.comp · = i), _ := fun k hk =>
      hzero k (hnone k (Finset.mem_filter.1 hk).2).1 (hnone k (Finset.mem_filter.1 hk).2).2
    rw [Finset.sum_eq_zero fun k hk => (hout k hk).1, smul_zero, add_zero] at e₁
    have := hm.le_norm_dslope i a b hab
    rw [e₁, norm_zero] at this
    linarith [hm.c_pos]
  · have hout : ∀ l ∈ Finset.univ.filter (C.comp · = C.comp k), l ≠ k → _ := fun l hl hlk =>
      hzero l (hone l (Finset.mem_filter.1 hl).2 hlk).1 (hone l (Finset.mem_filter.1 hl).2 hlk).2
    rw [Finset.sum_eq_single_of_mem k (by simp) fun l hl hlk => (hout l hl hlk).1,
      (dslope_smul_push (hA.differentiable_profile k a) (differentiable_shadow L _ a) _ b).1,
      smul_add, smul_smul, smul_smul, ← add_assoc] at e₁
    rw [Finset.sum_eq_single_of_mem k (by simp) fun l hl hlk => (hout l hl hlk).2] at e₂
    exact h.no_secant_single hs ha hb hab e₁ (by rw [← e₂]; ring)
  · have hne : j ≠ k := fun e => by subst e; linarith [C.long j, C.w_pos]
    have hout : ∀ l ∈ Finset.univ.filter (C.comp · = C.comp k), l ≠ j ∧ l ≠ k → _ := fun l hl hlk =>
      hzero l (hone l (Finset.mem_filter.1 hl).2 hlk.1 hlk.2).1
        (hone l (Finset.mem_filter.1 hl).2 hlk.1 hlk.2).2
    rw [Finset.sum_eq_add_of_mem j k (by simp [hji]) (by simp) hne fun l hl hlk =>
      (hout l hl hlk).1] at e₁
    rw [Finset.sum_eq_add_of_mem j k (by simp [hji]) (by simp) hne fun l hl hlk =>
      (hout l hl hlk).2] at e₂
    exact h.no_secant_join hs hji hjk ha hb hja hka hab e₁ e₂

end Cutting

end Canon.Braiding
