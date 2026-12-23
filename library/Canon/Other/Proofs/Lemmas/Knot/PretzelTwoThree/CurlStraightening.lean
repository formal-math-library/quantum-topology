import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlModel
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves

/-!
# Straightening the curl to one crossing

The curl over a pinned graph moves, by straight lines, to the curl with one crossing: first the
shadow at the heights of the detour, framed by a vector along the inner circle, then the heights
over the new shadow. The shadows turn differently, so the classes differ by a power of `-A³`.

## Main results

* `Canon.PretzelTwoThree.mk_union_curl_isFramingMultiple_crossing`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-! ### Repeated paths between two others -/

section Between

variable {K J : ℤ} {A B : ℝ → ℝ × ℝ × ℝ}

/-- Between two paths lie the combinations. -/
def between (A B : ℝ → ℝ × ℝ × ℝ) (r t : ℝ) : ℝ × ℝ × ℝ := (1 - r) • A t + r • B t

lemma between_zero (A B : ℝ → ℝ × ℝ × ℝ) : between A B 0 = A := funext fun t => by simp [between]

lemma between_one (A B : ℝ → ℝ × ℝ × ℝ) : between A B 1 = B := funext fun t => by simp [between]

lemma unitRepeat_between (r t : ℝ) :
    unitRepeat ((K : ℝ), (J : ℝ), (0 : ℝ)) (between A B r) t =
      (1 - r) • unitRepeat ((K : ℝ), (J : ℝ), (0 : ℝ)) A t +
        r • unitRepeat ((K : ℝ), (J : ℝ), (0 : ℝ)) B t := by
  simp only [unitRepeat, between]
  module

lemma eventually_between (hA : ∀ᶠ x in 𝓝 0, A (x + 1) = A x + ((K : ℝ), (J : ℝ), 0))
    (hB : ∀ᶠ x in 𝓝 0, B (x + 1) = B x + ((K : ℝ), (J : ℝ), 0)) (r : ℝ) :
    ∀ᶠ x in 𝓝 0, between A B r (x + 1) = between A B r x + ((K : ℝ), (J : ℝ), 0) := by
  filter_upwards [hA, hB] with x a b
  simp only [between, a, b]
  module

lemma contDiff_between_unitRepeat (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (fA : ∀ᶠ x in 𝓝 0, A (x + 1) = A x + ((K : ℝ), (J : ℝ), 0))
    (fB : ∀ᶠ x in 𝓝 0, B (x + 1) = B x + ((K : ℝ), (J : ℝ), 0)) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => unitRepeat ((K : ℝ), (J : ℝ), (0 : ℝ)) (between A B x.1) x.2 := by
  simp only [unitRepeat_between]
  exact ((contDiff_const.sub contDiff_fst).smul ((contDiff_unitRepeat hA fA).comp contDiff_snd)).add
    (contDiff_fst.smul ((contDiff_unitRepeat hB fB).comp contDiff_snd))

end Between

/-! ### The field along the inner circle -/

/-- The push of the unit vector along the inner circle. -/
def alongField (n : ℤ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (straightPoint n) x (1, 0, 0)

variable {n : ℤ}

lemma alongField_add_int (x : ℝ × ℝ × ℝ) (k l : ℤ) :
    alongField n (x + ((k : ℝ), (l : ℝ), 0)) = alongField n x := by
  rw [alongField, alongField, ← fderiv_comp_add_right ((k : ℝ), (l : ℝ), (0 : ℝ))]
  simp only [straightPoint_add_int]

lemma contDiff_alongField : ContDiff ℝ ∞ (alongField n) :=
  (contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const

/-- A curve whose velocity is never along the inner circle is a framed knot with that field. -/
theorem isSpaceKnot_alongField {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (htime : ∀ t, (c t).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (hper : ∀ t, ∃ k l : ℤ, c (t + 1) = c t + ((k : ℝ), (l : ℝ), 0))
    (hinj : ∀ s t, (∃ k l : ℤ, c s = c t + ((k : ℝ), (l : ℝ), 0)) → ∃ m : ℤ, t = s + m)
    (hmov : ∀ t, (deriv c t).2.1 ≠ 0 ∨ (deriv c t).2.2 ≠ 0) :
    Skein.IsSpaceKnot (fun t => straightPoint n (c t)) fun t => alongField n (c t) where
  smooth := contDiff_straightPoint.comp hc
  smooth_framing := contDiff_alongField.comp hc
  periodic t := by
    obtain ⟨k, l, e⟩ := hper t
    exact ⟨by rw [e, straightPoint_add_int], by rw [e, alongField_add_int]⟩
  injective s t e := by
    obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (htime s) (htime t) e
    exact hinj s t ⟨k, l, Prod.ext hk (Prod.ext hl (by simp [hθ]))⟩
  independent t := by
    have hd : deriv (fun t => straightPoint n (c t)) t =
        fderiv ℝ (straightPoint n) (c t) (deriv c t) :=
      ((contDiff_straightPoint.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable (by simp) t).hasDerivAt).deriv
    rw [hd, alongField, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have hv := fderiv_straightPoint_eq_zero (htime t) hab
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hv
    have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hv
    have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    simp at h1 h2 h3
    obtain rfl : a = 0 := by
      rcases hmov t with e | e
      exacts [h2.resolve_right e, h3.resolve_right e]
    exact ⟨rfl, by simpa using h1⟩

/-! ### The curl over the sloped base -/

variable {a : ℤ} {ε t : ℝ}

/-- The base of the curl with the slope `ε` at the stretch of the detour. -/
def slopedBase (n a : ℤ) (ε t : ℝ) : ℝ :=
  curlBase n a t +
    ε * (t - 1 / 4) * (step (20 / 100) (24 / 100) t - step (40 / 100) (44 / 100) t)

/-- The curl over the sloped base, on one period. -/
def slopedCurl (n a : ℤ) (ε t : ℝ) : ℝ × ℝ × ℝ :=
  (slopedBase n a ε t -
      1 / 6 * (step (26 / 100) (29 / 100) t - step (315 / 1000) (335 / 1000) t),
    t - 16 / 100 * (step (29 / 100) (31 / 100) t - step (34 / 100) (36 / 100) t),
    18 / 100 + 3 / 100 * (step (25 / 100) (365 / 1000) t - step (365 / 1000) (37 / 100) t))

/-- The new shadow at the heights of the detour, on one period. -/
def raisedCurl (n a : ℤ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((curlPlane n a t).1, (curlPlane n a t).2,
    18 / 100 + 3 / 100 * (step (25 / 100) (365 / 1000) t - step (365 / 1000) (37 / 100) t))

lemma contDiff_slopedBase : ContDiff ℝ ∞ (slopedBase n a ε) :=
  contDiff_curlBase.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
    ((contDiff_step _ _).sub (contDiff_step _ _)))

lemma contDiff_slopedCurl : ContDiff ℝ ∞ (slopedCurl n a ε) :=
  (contDiff_slopedBase.sub (contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _)))).prodMk
    ((contDiff_id.sub (contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _)))).prodMk
      (contDiff_const.add (contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _)))))

lemma contDiff_raisedCurl : ContDiff ℝ ∞ (raisedCurl n a) :=
  contDiff_curlPlane.fst.prodMk (contDiff_curlPlane.snd.prodMk
    (contDiff_const.add (contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _)))))

lemma slopedBase_of_off (h : t ≤ 20 / 100 ∨ 44 / 100 ≤ t) :
    slopedBase n a ε t = curlBase n a t := by
  rcases h with h | h
  · rw [slopedBase, step_of_le (a := 20 / 100) (by norm_num) h,
      step_of_le (a := 40 / 100) (by norm_num) (by linarith : t ≤ _)]
    ring
  · rw [slopedBase, step_of_ge (a := 20 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 40 / 100) (by norm_num) h]
    ring

lemma slopedBase_of_pin (h : t ∈ Icc (24 / 100 : ℝ) (40 / 100)) :
    slopedBase n a ε t = 5 / 6 + ε * (t - 1 / 4) + a := by
  rw [slopedBase, curlBase_of_le (by linarith [h.2]), step_of_ge (a := 20 / 100) (by norm_num) h.1,
    step_of_le (a := 40 / 100) (by norm_num) h.2]
  ring

lemma eventually_slopedBase :
    ∀ᶠ x in 𝓝 (0 : ℝ), slopedBase n a ε (x + 1) = slopedBase n a ε x + (n : ℝ) := by
  filter_upwards [Ioo_mem_nhds (show (-1 / 50 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 50 by norm_num)] with x hx
  rw [slopedBase_of_off (.inr (by linarith [hx.1])), slopedBase_of_off (.inl (by linarith [hx.2])),
    curlBase_of_le (t := x) (by linarith [hx.2]), curlBase,
    step_of_ge (a := 45 / 100) (by norm_num) (by linarith [hx.1] : _ ≤ x + 1),
    step_of_ge (a := 85 / 100) (by norm_num) (by linarith [hx.1] : _ ≤ x + 1)]
  ring

/-- The sloped base as a graph. -/
theorem isGraph_slopedBase (n a : ℤ) (ε : ℝ) :
    IsGraph n a (a + 1) (unitRepeat (n : ℝ) (slopedBase n a ε)) := by
  refine ⟨contDiff_unitRepeat contDiff_slopedBase eventually_slopedBase,
    fun t => unitRepeat_add_one _ _ t, ?_, ?_⟩
  · rw [unitRepeat, Int.fract_eq_self.2 (by norm_num), Int.floor_eq_zero_iff.2 (by norm_num),
      slopedBase_of_pin (by norm_num)]
    simp
    constructor <;> linarith
  · rw [unitRepeat, Int.fract_eq_self.2 (by norm_num), Int.floor_eq_zero_iff.2 (by norm_num),
      slopedBase_of_off (.inr (by norm_num)), curlBase,
      step_of_ge (a := 45 / 100) (by norm_num) (by norm_num),
      step_of_le (a := 85 / 100) (by norm_num) (by norm_num)]
    simp
    constructor <;> linarith

lemma isPinned_slopedBase : IsPinned a ε (unitRepeat (n : ℝ) (slopedBase n a ε)) := fun t ht => by
  rw [unitRepeat, Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    Int.floor_eq_zero_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    slopedBase_of_pin ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simp

/-- The curl over the sloped base is the repetition of one period. -/
theorem curlCurve_slopedBase (n a : ℤ) (ε : ℝ) :
    curlCurve (18 / 100) (1 / 6) 1 (3 / 100) (graphLoop (unitRepeat (n : ℝ) (slopedBase n a ε))) =
      unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (slopedCurl n a ε) := funext fun t => by
  set z := Int.fract t
  have hz : z ∈ Icc (-6 / 10 : ℝ) (12 / 10) :=
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  have e : graphLoop (unitRepeat (n : ℝ) (slopedBase n a ε)) (z + ⌊t⌋) =
      graphLoop (unitRepeat (n : ℝ) (slopedBase n a ε)) z +
        (((⌊t⌋ * n : ℤ) : ℝ), (⌊t⌋ : ℝ)) := by
    simp [graphLoop, (isGraph_slopedBase n a ε).add_int]
  have h := curlCurve_add_int (θ := 18 / 100) (α := 1 / 6) (σ := 1) (κ := 3 / 100) e
  rw [Int.fract_add_floor] at h
  obtain ⟨e1, e2, e3⟩ := curl_eq_step hz
  rw [h]
  simp only [curlCurve, graphLoop, e1, e2, e3]
  rw [show unitRepeat (n : ℝ) (slopedBase n a ε) z = slopedBase n a ε z by
    simp [unitRepeat, z, Int.floor_fract, Int.fract_fract]]
  simp [unitRepeat, slopedCurl, z]

lemma eventually_slopedCurl : ∀ᶠ x in 𝓝 (0 : ℝ),
    slopedCurl n a ε (x + 1) = slopedCurl n a ε x + ((n : ℝ), ((1 : ℤ) : ℝ), 0) := by
  filter_upwards [eventually_slopedBase (n := n) (a := a) (ε := ε),
    Ioo_mem_nhds (show (-1 / 50 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 50 by norm_num)]
    with x hb hx
  simp only [slopedCurl, hb]
  rw [step_of_ge (a := 26 / 100) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 315 / 1000) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 29 / 100) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 34 / 100) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 25 / 100) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 365 / 1000) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_le (a := 26 / 100) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 315 / 1000) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 29 / 100) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 34 / 100) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 25 / 100) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 365 / 1000) (t := x) (by norm_num) (by linarith [hx.2])]
  simp

lemma eventually_raisedCurl : ∀ᶠ x in 𝓝 (0 : ℝ),
    raisedCurl n a (x + 1) = raisedCurl n a x + ((n : ℝ), ((1 : ℤ) : ℝ), 0) := by
  filter_upwards [eventually_curlPlane_add_one (n := n) (a := a),
    Ioo_mem_nhds (show (-1 / 50 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 50 by norm_num)]
    with x hb hx
  simp only [raisedCurl, hb]
  rw [step_of_ge (a := 25 / 100) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_ge (a := 365 / 1000) (t := x + 1) (by norm_num) (by linarith [hx.1]),
    step_of_le (a := 25 / 100) (t := x) (by norm_num) (by linarith [hx.2]),
    step_of_le (a := 365 / 1000) (t := x) (by norm_num) (by linarith [hx.2])]
  simp

/-! ### The two stages -/

variable {r : ℝ}

lemma sloped_off (h : t ≤ 25 / 100 ∨ 37 / 100 ≤ t) :
    (slopedCurl n a ε t).2.1 = t ∧ (slopedCurl n a ε t).2.2 = 18 / 100 := by
  simp only [slopedCurl]
  rcases h with h | h
  · rw [step_of_le (a := 29 / 100) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := 34 / 100) (by norm_num) (by linarith : t ≤ _),
      step_of_le (a := 25 / 100) (by norm_num) h,
      step_of_le (a := 365 / 1000) (by norm_num) (by linarith : t ≤ _)]
    constructor <;> ring
  · rw [step_of_ge (a := 29 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 34 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 25 / 100) (by norm_num) (by linarith : _ ≤ t),
      step_of_ge (a := 365 / 1000) (by norm_num) h]
    constructor <;> ring

lemma slopedRise_mem (h : t ∈ Ico (0 : ℝ) 1) :
    (slopedCurl n a ε t).2.1 ∈ Ico (0 : ℝ) 1 ∧ (slopedCurl n a ε t).2.1 ≤ t := by
  have hd : 0 ≤ step (29 / 100) (31 / 100) t - step (34 / 100) (36 / 100) t := by
    rcases le_total t (34 / 100) with c | c
    · rw [step_of_le (a := 34 / 100) (by norm_num) c]
      linarith [step_nonneg (29 / 100) (31 / 100) t]
    · rw [step_of_ge (a := 29 / 100) (by norm_num) (by linarith : _ ≤ t)]
      linarith [step_le_one (34 / 100) (36 / 100) t]
  simp only [slopedCurl]
  refine ⟨⟨?_, by linarith [h.2]⟩, by linarith⟩
  rcases le_or_gt t (29 / 100) with c | c
  · rw [step_of_le (a := 29 / 100) (by norm_num) c,
      step_of_le (a := 34 / 100) (by norm_num) (by linarith : t ≤ _)]
    linarith [h.1]
  · linarith [step_le_one (29 / 100) (31 / 100) t, step_nonneg (34 / 100) (36 / 100) t]

lemma curlRise_le (h : t ≤ 365 / 1000) : curlRise t ≤ 365 / 1000 := by
  rcases le_or_gt t (262 / 1000) with c | c
  · rw [curlRise_of_le c]; exact h
  rcases le_or_gt t (290 / 1000) with d | d
  · linarith [(curlRise_turn_mem ⟨c.le, d⟩).2]
  rcases le_or_gt t (335 / 1000) with e | e
  · linarith [(curlRise_fall_mem ⟨d.le, e⟩).2]
  · linarith [(curlRise_climb_mem (t := t) (by linarith)).2]

/-- While the shadow moves no point is passed twice. -/
lemma between_shadow_injOn (hr : r ∈ Icc (0 : ℝ) 1) {p q : ℝ} (hp : p ∈ Ico (0 : ℝ) 1)
    (hq : q ∈ Ico (0 : ℝ) 1) {k l : ℤ}
    (h : between (slopedCurl n a ε) (raisedCurl n a) r p =
      between (slopedCurl n a ε) (raisedCurl n a) r q + ((k : ℝ), (l : ℝ), 0)) : p = q := by
  have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h
  have e3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h
  simp only [between, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_zero] at e2 e3
  set w : ℝ → ℝ := fun t => (1 - r) * (slopedCurl n a ε t).2.1 + r * (raisedCurl n a t).2.1 with hw
  have wmem : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → w t ∈ Ico (0 : ℝ) 1 := fun ht =>
    (convex_Ico (0 : ℝ) 1) (slopedRise_mem ht).1 (curlRise_mem ht) (sub_nonneg.2 hr.2) hr.1
      (by ring)
  have hl : l = 0 := by
    obtain ⟨p1, p2⟩ := wmem hp
    obtain ⟨q1, q2⟩ := wmem hq
    simp only [hw] at p1 p2 q1 q2
    have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
    have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
    omega
  rw [hl, Int.cast_zero, add_zero] at e2
  change w p = w q at e2
  set B : ℝ → ℝ := fun t => step (25 / 100) (365 / 1000) t - step (365 / 1000) (37 / 100) t
  have hB : ∀ t, (slopedCurl n a ε t).2.2 = 18 / 100 + 3 / 100 * B t ∧
      (raisedCurl n a t).2.2 = 18 / 100 + 3 / 100 * B t := fun t => ⟨rfl, rfl⟩
  simp only [(hB p).1, (hB p).2, (hB q).1, (hB q).2] at e3
  have e3' : B p = B q := by linarith
  have woff : ∀ t, t ≤ 25 / 100 ∨ 37 / 100 ≤ t → w t = t := fun t ht => by
    simp only [hw, (sloped_off (n := n) (a := a) (ε := ε) ht).1, raisedCurl, curlPlane]
    rcases ht with c | c
    · rw [curlRise_of_le (by linarith)]; ring
    · rw [curlRise_of_ge (by linarith)]; ring
  have boff : ∀ t, t ≤ 25 / 100 ∨ 37 / 100 ≤ t → B t = 0 := fun t ht => by
    have := (sloped_off (n := n) (a := a) (ε := ε) ht).2
    simp only [(hB t).1] at this
    linarith
  have bpos : ∀ t, t ∈ Ioo (25 / 100 : ℝ) (37 / 100) → 0 < B t := fun t ht => by
    have := curlBump_pos (t := t) ⟨by linarith [ht.1], ht.2⟩
    rwa [(curl_eq_step ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2] at this
  by_cases ip : p ∈ Ioo (25 / 100 : ℝ) (37 / 100) <;>
    by_cases iq : q ∈ Ioo (25 / 100 : ℝ) (37 / 100)
  · -- on one side of the top of the heights they agree, on two the shadows differ
    have key : ∀ {x y : ℝ}, x ∈ Ioo (25 / 100 : ℝ) (37 / 100) → y ∈ Ioo (25 / 100 : ℝ) (37 / 100) →
        x ≤ 365 / 1000 → 365 / 1000 < y → w x < w y := fun {x y} hx hy hxt hty => by
      have hy' : (slopedCurl n a ε y).2.1 = y := by
        simp only [slopedCurl]
        rw [step_of_ge (a := 29 / 100) (by norm_num) (by linarith : _ ≤ y),
          step_of_ge (a := 34 / 100) (by norm_num) (by linarith : _ ≤ y)]
        ring
      have hx1 := (slopedRise_mem (n := n) (a := a) (ε := ε) (t := x)
        ⟨by linarith [hx.1], by linarith⟩).2
      have hx2 := curlRise_le hxt
      simp only [hw, hy', raisedCurl, curlPlane, curlRise_of_ge (by linarith : 350 / 1000 ≤ y)]
      nlinarith [hr.1, hr.2]
    rcases le_or_gt p (365 / 1000) with c | c <;> rcases le_or_gt q (365 / 1000) with d | d
    · refine (step_strictMonoOn (by norm_num)).injOn ⟨ip.1.le, c⟩ ⟨iq.1.le, d⟩ ?_
      simp only [B, step_of_le (a := 365 / 1000) (b := 37 / 100) (by norm_num) c,
        step_of_le (a := 365 / 1000) (b := 37 / 100) (by norm_num) d] at e3'
      linarith
    · exact absurd e2 (key ip iq c d).ne
    · exact absurd e2 (key iq ip d c).ne'
    · refine (step_strictMonoOn (by norm_num)).injOn ⟨c.le, ip.2.le⟩ ⟨d.le, iq.2.le⟩ ?_
      simp only [B, step_of_ge (a := 25 / 100) (b := 365 / 1000) (by norm_num) c.le,
        step_of_ge (a := 25 / 100) (b := 365 / 1000) (by norm_num) d.le] at e3'
      linarith
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at iq
    linarith [bpos p ip, boff q iq]
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ip
    linarith [bpos q iq, boff p ip]
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ip iq
    rw [woff p ip, woff q iq] at e2
    exact e2

/-- While the shadow moves the velocity is never along the inner circle. -/
lemma between_shadow_moving (r t : ℝ) :
    (deriv (between (slopedCurl n a ε) (raisedCurl n a) r) t).2.1 ≠ 0 ∨
      (deriv (between (slopedCurl n a ε) (raisedCurl n a) r) t).2.2 ≠ 0 := by
  have dA := (contDiff_slopedCurl (n := n) (a := a) (ε := ε)).differentiable (by simp) t
  have dB := (contDiff_raisedCurl (n := n) (a := a)).differentiable (by simp) t
  have hd : deriv (between (slopedCurl n a ε) (raisedCurl n a) r) t =
      (1 - r) • deriv (slopedCurl n a ε) t + r • deriv (raisedCurl n a) t :=
    ((dA.hasDerivAt.const_smul (1 - r)).add (dB.hasDerivAt.const_smul r)).deriv
  set dS := deriv (step (25 / 100) (365 / 1000)) t - deriv (step (365 / 1000) (37 / 100)) t
  set dD := deriv (step (29 / 100) (31 / 100)) t - deriv (step (34 / 100) (36 / 100)) t
  have hA : HasDerivAt (slopedCurl n a ε)
      ((deriv (fun u => (slopedCurl n a ε u).1) t), 1 - 16 / 100 * dD, 3 / 100 * dS) t :=
    ((contDiff_slopedCurl (n := n) (a := a) (ε := ε)).fst.differentiable (by simp)
      t).hasDerivAt.prodMk
        (((hasDerivAt_id t).sub (((hasDerivAt_step _ _ t).sub
          (hasDerivAt_step _ _ t)).const_mul _)).prodMk
            ((((hasDerivAt_step _ _ t).sub (hasDerivAt_step _ _ t)).const_mul _).const_add _))
  have hB : HasDerivAt (raisedCurl n a)
      ((deriv (fun u => (curlPlane n a u).1) t), deriv curlRise t, 3 / 100 * dS) t :=
    ((contDiff_curlPlane (n := n) (a := a)).fst.differentiable (by simp) t).hasDerivAt.prodMk
      (((hasDerivAt_curlRise t).differentiableAt.hasDerivAt).prodMk
        ((((hasDerivAt_step _ _ t).sub (hasDerivAt_step _ _ t)).const_mul _).const_add _))
  rw [hd, hA.deriv, hB.deriv]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  by_cases i : t ∈ Ioo (25 / 100 : ℝ) (365 / 1000) ∪ Ioo (365 / 1000 : ℝ) (37 / 100)
  · refine .inr ?_
    have hne : dS ≠ 0 := by
      rcases i with i | i
      · simp only [dS, deriv_step_of_off (p := 365 / 1000) (q := 37 / 100) (by norm_num)
          (.inl i.2.le), sub_zero]
        exact (deriv_step_pos (by norm_num) i).ne'
      · simp only [dS, deriv_step_of_off (p := 25 / 100) (q := 365 / 1000) (by norm_num)
          (.inr i.1.le), zero_sub]
        exact neg_ne_zero.2 (deriv_step_pos (by norm_num) i).ne'
    intro h
    exact hne (by linarith)
  · refine .inl ?_
    have ht : t ≤ 25 / 100 ∨ 365 / 1000 ≤ t := by
      simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at i
      exact i.1
    have h1 : dD = 0 := by
      simp only [dD]
      rw [deriv_step_of_off (p := 29 / 100) (by norm_num)
          (ht.imp (fun h => by linarith) fun h => by linarith),
        deriv_step_of_off (p := 34 / 100) (by norm_num)
          (ht.imp (fun h => by linarith) fun h => by linarith), sub_zero]
    have h2 : deriv curlRise t = 1 := by
      rw [(hasDerivAt_curlRise t).deriv]
      rcases ht with c | c
      · rw [deriv_step_of_off (p := 262 / 1000) (by norm_num) (.inl (by linarith)),
          step_of_le (a := 262 / 1000) (by norm_num) (by linarith : t ≤ _),
          deriv_step_of_off (p := 290 / 1000) (by norm_num) (.inl (by linarith)),
          deriv_step_of_off (p := 335 / 1000) (by norm_num) (.inl (by linarith)),
          step_of_le (a := 335 / 1000) (by norm_num) (by linarith : t ≤ _)]
        ring
      · rw [deriv_step_of_off (p := 262 / 1000) (by norm_num) (.inr (by linarith)),
          step_of_ge (a := 262 / 1000) (by norm_num) (by linarith : _ ≤ t),
          deriv_step_of_off (p := 290 / 1000) (by norm_num) (.inr (by linarith)),
          deriv_step_of_off (p := 335 / 1000) (by norm_num) (.inr (by linarith)),
          step_of_ge (a := 335 / 1000) (by norm_num) (by linarith : _ ≤ t)]
        ring
    rw [h1, h2]
    intro h
    linarith

/-- While the shadow moves it passes neither side. -/
lemma isSideFree_between_shadow (hε : |ε| ≤ 1 / 10) (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    IsSideFree ((between (slopedCurl n a ε) (raisedCurl n a) r t).1,
      (between (slopedCurl n a ε) (raisedCurl n a) r t).2.1) := by
  obtain ⟨hr0, hr1⟩ := hr
  have hs : 0 ≤ 1 - r := sub_nonneg.2 hr1
  simp only [between, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    raisedCurl, curlPlane]
  set A := (slopedCurl n a ε t).1
  set W := (slopedCurl n a ε t).2.1
  set X := curlBase n a t + curlAside t
  obtain ⟨w1, w2⟩ := (slopedRise_mem (n := n) (a := a) (ε := ε) ht).1
  obtain ⟨v1, v2⟩ := curlRise_mem ht
  have low : 0 ≤ (1 - r) * W + r * curlRise t ∧ (1 - r) * W + r * curlRise t < 1 :=
    convex_Ico (0 : ℝ) 1 ⟨w1, w2⟩ ⟨v1, v2⟩ hs hr0 (by ring)
  intro k l
  simp only [ne_eq, Prod.mk.injEq, not_and]
  refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
  all_goals
    have hl : l = 0 := by
      have a1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith [low.1])
      have a2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith [low.2])
      omega
    rw [hl, Int.cast_zero, add_zero] at hy
  · have key : ∀ {u v : ℝ}, u ∈ Ioo (-(1 / 4) : ℝ) 0 ∨ u ∈ Ioo (0 : ℝ) (1 / 4) →
        (u < 0 ↔ v < 0) → v ∈ Ioo (-(1 / 4) : ℝ) 0 ∨ v ∈ Ioo (0 : ℝ) (1 / 4) →
        A = 3 / 4 + a + u → X = 3 / 4 + a + v → False := fun {u v} hu huv hv eA eX => by
      have hm : (1 - r) * u + r * v ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∧ (1 - r) * u + r * v ≠ 0 := by
        rcases hu with hu | hu
        · have hv' : v ∈ Ioo (-(1 / 4) : ℝ) 0 :=
            hv.resolve_right fun h => absurd (huv.1 hu.2) h.1.not_gt
          have := convex_Ioo (-(1 / 4) : ℝ) 0 hu hv' hs hr0 (by ring)
          exact ⟨⟨this.1, this.2.trans (by norm_num)⟩, this.2.ne⟩
        · have hv' : v ∈ Ioo (0 : ℝ) (1 / 4) :=
            hv.resolve_left fun h => absurd (huv.2 h.2) hu.1.not_gt
          have := convex_Ioo (0 : ℝ) (1 / 4) hu hv' hs hr0 (by ring)
          exact ⟨⟨lt_trans (by norm_num) this.1, this.2⟩, this.1.ne'⟩
      have hk : ((k - a : ℤ) : ℝ) = (1 - r) * u + r * v := by
        push_cast; rw [eA, eX] at hx; linarith
      rw [← hk] at hm
      have a1 : (-1 : ℤ) < k - a := by
        exact_mod_cast (show (-1 : ℝ) < ((k - a : ℤ) : ℝ) by linarith [hm.1.1])
      have a2 : k - a < 1 := by
        exact_mod_cast (show ((k - a : ℤ) : ℝ) < 1 by linarith [hm.1.2])
      exact hm.2 (by exact_mod_cast (show k - a = 0 by omega))
    have he : |ε * (t - 1 / 4)| ≤ 12 / 1000 ∨ t < 1 / 4 ∨ 37 / 100 < t := by
      rcases lt_or_ge t (1 / 4) with c | c
      · exact .inr (.inl c)
      rcases lt_or_ge (37 / 100) t with d | d
      · exact .inr (.inr d)
      refine .inl ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t - 1 / 4 by linarith)]
      exact (mul_le_mul hε (by linarith : t - 1 / 4 ≤ 12 / 100) (by linarith)
        (by norm_num)).trans (by norm_num)
    rcases lt_or_ge t (1 / 4) with c | c
    · rw [show W = t from (sloped_off (.inl (by linarith))).1, curlRise_of_le (by linarith)] at hy
      linarith
    rcases eq_or_lt_of_le c with c' | c'
    · subst c'
      refine key (u := 1 / 12) (v := 1 / 12) (.inr (by norm_num)) Iff.rfl (.inr (by norm_num))
        ?_ ?_
      · simp only [A, slopedCurl]
        rw [slopedBase_of_pin (by norm_num), step_of_le (by norm_num) (by norm_num),
          step_of_le (by norm_num) (by norm_num)]
        ring
      · simp only [X]
        rw [curlBase_of_le (by norm_num), curlAside_of_off (.inl (by norm_num))]
        ring
    rcases lt_or_ge (37 / 100) t with d | d
    · rw [show W = t from (sloped_off (.inr (by linarith))).1, curlRise_of_ge (by linarith)] at hy
      linarith
    obtain ⟨he1, he2⟩ := abs_le.1 (he.resolve_right (by
      rintro (h | h) <;> linarith))
    rcases le_or_gt t (29 / 100) with e | e
    · have hW : W = t := by
        simp only [W, slopedCurl]
        rw [step_of_le (a := 29 / 100) (by norm_num) e,
          step_of_le (a := 34 / 100) (by norm_num) (by linarith : t ≤ _)]
        ring
      have := quarter_lt_curlRise (t := t) ⟨c', by linarith⟩
      rw [hW] at hy
      rcases hr0.eq_or_lt with h0 | h0
      · subst h0; linarith
      · nlinarith [mul_lt_mul_of_pos_left this h0, mul_nonneg hs (sub_nonneg.2 c'.le)]
    rcases le_or_gt t (300 / 1000) with f | f
    · refine key (u := 1 / 12 + ε * (t - 1 / 4) - 1 / 6) (v := 1 / 12 + curlAside t)
        (.inl ⟨by linarith, by linarith⟩) ⟨fun _ => ?_, fun _ => by linarith⟩
        (.inl ⟨by linarith [(curlAside_mem t).1],
          by linarith [curlAside_lt_neg_twelfth (t := t) ⟨by linarith, by linarith⟩]⟩) ?_ ?_
      · linarith [curlAside_lt_neg_twelfth (t := t) ⟨by linarith, by linarith⟩]
      · simp only [A, slopedCurl]
        rw [slopedBase_of_pin ⟨by linarith, by linarith⟩,
          step_of_ge (a := 26 / 100) (by norm_num) (by linarith : _ ≤ t),
          step_of_le (a := 315 / 1000) (by norm_num) (by linarith : t ≤ _)]
        ring
      · simp only [X]
        rw [curlBase_of_le (by linarith)]
        ring
    rcases le_or_gt t (335 / 1000) with g | g
    · have hW : W < 1 / 4 := by
        simp only [W, slopedCurl]
        rw [step_of_le (a := 34 / 100) (by norm_num) (by linarith : t ≤ _), sub_zero]
        rcases le_or_gt t (31 / 100) with i | i
        · linarith [half_lt_step (p := 29 / 100) (q := 31 / 100) (by norm_num)
            (show (29 / 100 + 31 / 100) / 2 < t by linarith)]
        · rw [step_of_ge (a := 29 / 100) (by norm_num) i.le]
          linarith
      have := curlRise_lt_quarter (t := t) ⟨f, g⟩
      rcases hr0.eq_or_lt with h0 | h0
      · subst h0; linarith
      · nlinarith [mul_lt_mul_of_pos_left this h0, mul_le_mul_of_nonneg_left hW.le hs]
    · have hv : curlAside t ∈ Icc (0 : ℝ) (1 / 12) := by
        rcases le_or_gt t (350 / 1000) with i | i
        · obtain ⟨h1, h2⟩ := curlAside_late_mem (t := t) ⟨by linarith, i⟩
          exact ⟨by linarith, h2⟩
        · rw [curlAside_of_end (by linarith)]
          constructor <;> linarith [step_nonneg (350 / 1000) (365 / 1000) t,
            step_le_one (350 / 1000) (365 / 1000) t]
      refine key (u := 1 / 12 + ε * (t - 1 / 4)) (v := 1 / 12 + curlAside t)
        (.inr ⟨by linarith, by linarith⟩) ⟨fun h => ?_, fun h => ?_⟩
        (.inr ⟨by linarith [hv.1], by linarith [hv.2]⟩) ?_ ?_
      · linarith
      · linarith [hv.1]
      · simp only [A, slopedCurl]
        rw [slopedBase_of_pin ⟨by linarith, by linarith⟩,
          step_of_ge (a := 26 / 100) (by norm_num) (by linarith : _ ≤ t),
          step_of_ge (a := 315 / 1000) (by norm_num) g.le]
        ring
      · simp only [X]
        rw [curlBase_of_le (by linarith)]
        ring
  · have hbig : t ≤ 25 / 100 ∨ 37 / 100 ≤ t := by
      by_contra h
      push Not at h
      have h1 := (slopedRise_mem (n := n) (a := a) (ε := ε) ht).2
      have h3 : curlRise t ≤ 37 / 100 := by
        rcases le_or_gt t (365 / 1000) with c | c
        · linarith [curlRise_le c]
        · rw [curlRise_of_ge (by linarith)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hr0, mul_le_mul_of_nonneg_left h1 hs,
        mul_le_mul_of_nonneg_left h.2.le hs]
    rw [show W = t from (sloped_off hbig).1] at hy
    have h34 : t = 3 / 4 := by
      rcases hbig with c | c
      · rw [curlRise_of_le (by linarith)] at hy; linarith
      · rw [curlRise_of_ge (by linarith)] at hy; linarith
    subst h34
    simp only [A, X, slopedCurl] at hx
    rw [slopedBase_of_off (.inr (by norm_num)), curlAside_of_off (.inr (by norm_num)), curlBase,
      step_of_ge (a := 45 / 100) (by norm_num) (by norm_num),
      step_of_le (a := 85 / 100) (by norm_num) (by norm_num),
      step_of_ge (a := 26 / 100) (by norm_num) (by norm_num),
      step_of_ge (a := 315 / 1000) (by norm_num) (by norm_num)] at hx
    have hk : (12 * (k - a - 1) : ℤ) = 7 := by
      exact_mod_cast (show ((12 * (k - a - 1) : ℤ) : ℝ) = 7 by push_cast; linarith)
    omega

/-- While only the heights move no point is passed twice. -/
lemma between_height_injOn (hr : r ∈ Icc (0 : ℝ) 1) {p q : ℝ} (hp : p ∈ Ico (0 : ℝ) 1)
    (hq : q ∈ Ico (0 : ℝ) 1) {k l : ℤ}
    (h : between (raisedCurl n a) (curlLift n a) r p =
      between (raisedCurl n a) (curlLift n a) r q + ((k : ℝ), (l : ℝ), 0)) : p = q := by
  wlog hle : p ≤ q generalizing p q k l
  · exact (this hq hp (k := -k) (l := -l) (by rw [h]; ext <;> simp) (le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with e | e
  · exact e
  simp only [between, raisedCurl, curlLift, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero] at h
  obtain ⟨hx, hw, ht⟩ := h
  obtain ⟨rfl, rfl⟩ := curlPlane_eq_or (n := n) (a := a) (k := k) (l := l) hp hq e
    (Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith))
  rw [bend_eq_zero_off (by norm_num), sub_self, zero_div, zero_pow two_ne_zero,
    step_of_le (a := 25 / 100) (t := 17 / 100) (by norm_num) (by norm_num),
    step_of_le (a := 365 / 1000) (t := 17 / 100) (by norm_num) (by norm_num),
    step_of_le (a := 365 / 1000) (t := 325 / 1000) (by norm_num) (by norm_num)] at ht
  have b0 := Skein.bend_pos (s := 0) (by norm_num)
  have s0 := step_pos (a := 25 / 100) (b := 365 / 1000) (t := 325 / 1000) (by norm_num)
    (by norm_num)
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0; linarith
  · nlinarith [mul_pos h0 b0, mul_nonneg (sub_nonneg.2 hr.2) s0.le]

/-- A pinned curl and the curl with one crossing differ by a power of `-A³`, beside every link
above. -/
theorem mk_union_curl_isFramingMultiple_crossing {g : ℝ → ℝ} (hε0 : ε ≠ 0) (hε : |ε| ≤ 1 / 10)
    (hg : IsGraph n a (a + 1) g) (hp : IsPinned a ε g)
    {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2)
    (hν : IsStraightBand n ν (curlCurve (18 / 100) (1 / 6) 1 (3 / 100) (graphLoop g)))
    (hν' : IsStraightBand n ν' (curlCrossing n a))
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν' hd')) := by
  -- to the sloped base
  have hk : IsCurlShape 0 (1 / 6) 1 := .inl ⟨rfl, rfl, rfl⟩
  have hb : IsCurlBase 0 ε (graphLoop g) := ⟨hg.isLevelLoop, a, 0, fun t ht => by
    simp [graphLoop, hp t ht]⟩
  have hb' : IsCurlBase 0 ε (graphLoop (unitRepeat (n : ℝ) (slopedBase n a ε))) :=
    ⟨(isGraph_slopedBase n a ε).isLevelLoop, a, 0, fun t ht => by
      simp [graphLoop, isPinned_slopedBase t ht]⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_isStraightBand_curl (n := n) hb' hε0 hε hk
    (show (0 : ℝ) < 3 / 100 by norm_num) (θ := 18 / 100) ⟨by norm_num, by norm_num⟩
  have hcurlL : ∀ (u : ℝ), ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 <
      knotRadius (18 / 100 + 3 / 100 * curlBump u) ^ 2 := fun u p hp' =>
    sq_lt_knotRadius_curl (hL p hp') (by norm_num) ⟨by norm_num, by norm_num⟩ u
  have hd₀ : Disjoint L.image μ₀.image := hμ₀.disjoint hcurlL
  have i₀ := isIsotopic_union_curlCurve_of_moves (levelMove_graph hg (isGraph_slopedBase n a ε)
    fun t ht => by rw [hp t ht, isPinned_slopedBase t ht]).moves hb hε0 hε hk
    (by norm_num) ⟨by norm_num, by norm_num⟩ hL hν hμ₀ hd hd₀
  rw [curlCurve_slopedBase] at hμ₀
  -- the shadow
  set U : ℝ → ℝ → ℝ × ℝ × ℝ := fun r =>
    unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (between (slopedCurl n a ε) (raisedCurl n a) r)
  have fA := eventually_slopedCurl (n := n) (a := a) (ε := ε)
  have fB := eventually_raisedCurl (n := n) (a := a)
  have fC := eventually_curlLift_add_one (n := n) (a := a)
  have hbump : ∀ t, step (25 / 100 : ℝ) (365 / 1000) t - step (365 / 1000) (37 / 100) t ∈
      Icc (0 : ℝ) 1 := fun t => by
    have h1 := step_le_one (25 / 100 : ℝ) (365 / 1000) t
    have h2 := step_nonneg (365 / 1000 : ℝ) (37 / 100) t
    refine ⟨?_, by linarith⟩
    rcases le_total t (365 / 1000) with c | c
    · rw [step_of_le (a := 365 / 1000) (by norm_num) c]
      linarith [step_nonneg (25 / 100 : ℝ) (365 / 1000) t]
    · rw [step_of_ge (a := 25 / 100) (by norm_num) c]
      linarith [step_le_one (365 / 1000 : ℝ) (37 / 100) t]
  have htime : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, (U r t).2.2 ∈ Icc (18 / 100 : ℝ) (21 / 100) := by
    intro r _ t
    simp only [U, unitRepeat, between, slopedCurl, raisedCurl, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero]
    obtain ⟨h1, h2⟩ := hbump (Int.fract t)
    constructor <;> linarith
  have htime' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), (0 : ℝ))
      (between (raisedCurl n a) (curlLift n a) r) t).2.2 ∈ Icc (18 / 100 : ℝ) (21 / 100) := by
    intro r hr t
    simp only [unitRepeat, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, between]
    refine convex_Icc _ _ ?_ ?_ (sub_nonneg.2 hr.2) hr.1 (by ring)
    · obtain ⟨h1, h2⟩ := hbump (Int.fract t)
      simp only [raisedCurl]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := curlLift_time_mem (n := n) (a := a) (Int.fract t)
      exact ⟨by linarith, h2⟩
  have hLt : ∀ θ ∈ Icc (18 / 100 : ℝ) (21 / 100), ∀ p ∈ L.image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius θ ^ 2 := fun θ hθ p hp' =>
    sq_lt_knotRadius_sq (hL p hp') (by norm_num) hθ.1 (by linarith [hθ.2])
  have havoid : ∀ r ∈ Icc (0 : ℝ) 1, AvoidsSides (U r) := fun r hr =>
    avoidsSides_unitRepeat n 1 fun t ht k l => isSideFree_between_shadow hε hr ht k l
  have hspace : ∀ r ∈ Icc (0 : ℝ) 1, Skein.IsSpaceKnot (fun t => straightPoint n (U r t))
      fun t => alongField n (U r t) := fun r hr =>
    isSpaceKnot_alongField
      (contDiff_unitRepeat (((contDiff_slopedCurl).const_smul _).add
        ((contDiff_raisedCurl).const_smul _)) (eventually_between fA fB r))
      (fun t => ⟨by linarith [(htime r hr t).1], by linarith [(htime r hr t).2]⟩)
      (fun t => ⟨n, 1, unitRepeat_add_one _ _ t⟩)
      (exists_int_of_unitRepeat_eq fun p hp q hq k l => between_shadow_injOn hr hp hq)
      fun t => by
        rw [deriv_unitRepeat (eventually_between fA fB r)]
        exact between_shadow_moving r _
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hU0 : U 0 = unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (slopedCurl n a ε) :=
    by simp only [U, between_zero]
  have hU1 : U 1 = unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (raisedCurl n a) :=
    by simp only [U, between_one]
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand (hspace 0 h01) fun t =>
    straightPoint_notMem (havoid 0 h01)
      ⟨by linarith [(htime 0 h01 t).1], by linarith [(htime 0 h01 t).2]⟩
  obtain ⟨μ₂, hμ₂⟩ := (modelKnot n).exists_isSpaceBand (hspace 1 h11) fun t =>
    straightPoint_notMem (havoid 1 h11)
      ⟨by linarith [(htime 1 h11 t).1], by linarith [(htime 1 h11 t).2]⟩
  have hoff : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image,
      toSphereThree (straightPoint n (U r t)) ≠ p.1 := fun r hr t p hp' e => by
    have h := hLt _ (htime r hr t) p hp'
    rw [← e, straightPoint, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)] at h
    simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    rw [← mul_add, cos_sq_add_sin_sq, mul_one] at h
    exact lt_irrefl _ h
  have hd₁ : Disjoint L.image μ₁.image :=
    Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n (U 0 t)) hμ₁ (hoff 0 h01)
  have hd₂ : Disjoint L.image μ₂.image :=
    Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n (U 1 t)) hμ₂ (hoff 1 h11)
  have hsm := contDiff_between_unitRepeat contDiff_slopedCurl contDiff_raisedCurl fA fB
  have i₁ : (L.union μ₁ hd₁).IsIsotopic (L.union μ₂ hd₂) :=
    (modelKnot n).isIsotopic_union_of_family (fun x => straightPoint n (U x.1 x.2))
      (fun x => alongField n (U x.1 x.2)) (contDiff_straightPoint.comp hsm)
      (contDiff_alongField.comp hsm) hspace
      (fun r hr t => straightPoint_notMem (havoid r hr)
        ⟨by linarith [(htime r hr t).1], by linarith [(htime r hr t).2]⟩)
      hoff hμ₁ hμ₂ hd₁ hd₂
  -- the heights
  have hknot : ∀ r ∈ Icc (0 : ℝ) 1,
      IsStraightKnot (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), (0 : ℝ))
        (between (raisedCurl n a) (curlLift n a) r)) ∧
      AvoidsSides (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), (0 : ℝ))
        (between (raisedCurl n a) (curlLift n a) r)) := fun r hr => by
    refine ⟨isStraightKnot_unitRepeat
      ((contDiff_raisedCurl.const_smul _).add (contDiff_curlLift.const_smul _))
      (eventually_between fB fC r) (fun t ht => ?_)
      (fun p hp q hq k l => between_height_injOn hr hp hq) fun t _ => ?_,
      avoidsSides_unitRepeat n 1 fun t ht k l => ?_⟩
    · have h := htime' r hr t
      rw [unitRepeat, Int.fract_eq_self.2 ht, Int.floor_eq_zero_iff.2 ht] at h
      simp at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have e : HasDerivAt (between (raisedCurl n a) (curlLift n a) r)
          (deriv (fun u => (curlPlane n a u).1) t, deriv (fun u => (curlPlane n a u).2) t,
            deriv (fun u => (between (raisedCurl n a) (curlLift n a) r u).2.2) t) t := by
        have hc : ContDiff ℝ ∞ (between (raisedCurl n a) (curlLift n a) r) :=
          (contDiff_raisedCurl.const_smul _).add (contDiff_curlLift.const_smul _)
        refine HasDerivAt.congr_of_eventuallyEq
          (((contDiff_curlPlane.fst.differentiable (by simp) t).hasDerivAt).prodMk
            ((contDiff_curlPlane.snd.differentiable (by simp) t).hasDerivAt.prodMk
              (hc.snd.snd.differentiable (by simp) t).hasDerivAt))
          (.of_forall fun u => ?_)
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
          simp only [between, raisedCurl, curlLift, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul] <;> ring
      rw [e.deriv]
      exact deriv_curlPlane_ne t
    · have h := isSideFree_curlPlane (n := n) (a := a) ht k l
      simp only [curlPlane, ne_eq, Prod.mk.injEq] at h
      simp only [between, raisedCurl, curlLift, curlPlane, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ne_eq, Prod.mk.injEq]
      exact ⟨fun e => h.1 ⟨by linarith [e.1], by linarith [e.2]⟩,
        fun e => h.2 ⟨by linarith [e.1], by linarith [e.2]⟩⟩
  obtain ⟨μ₃, hμ₃⟩ := exists_isStraightBand (n := n) (hknot 0 h01).1 (hknot 0 h01).2
  have hd₃ : Disjoint L.image μ₃.image := hμ₃.disjoint fun t => hLt _ (htime' 0 h01 t)
  have i₂ := isIsotopic_union_straightFamily
    (fun x => unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), (0 : ℝ))
      (between (raisedCurl n a) (curlLift n a) x.1) x.2)
    (contDiff_between_unitRepeat contDiff_raisedCurl contDiff_curlLift fB fC)
    (fun r hr => (hknot r hr).1) (fun r hr => (hknot r hr).2) (fun r hr t => hLt _ (htime' r hr t))
    hμ₃ (by simpa only [between_one, curlCrossing] using hν') hd₃ hd'
  have hμ₁' : (modelKnot n).IsSpaceBand μ₁
      (fun t => straightPoint n (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (slopedCurl n a ε) t))
      fun t => alongField n (U 0 t) := by rw [← hU0]; exact hμ₁
  have hμ₂' : (modelKnot n).IsSpaceBand μ₂
      (fun t => straightPoint n (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (raisedCurl n a) t))
      fun t => alongField n (U 1 t) := by rw [← hU1]; exact hμ₂
  have hμ₃' : IsStraightBand n μ₃ (unitRepeat ((n : ℝ), ((1 : ℤ) : ℝ), 0) (raisedCurl n a)) := by
    simpa only [between_zero] using hμ₃
  exact (((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic i₀)).trans
    (Knot.IsSpaceBand.mk_union_isFramingMultiple hμ₀ hμ₁' hd₀ hd₁ A)).trans
    (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic i₁))).trans
    ((Knot.IsSpaceBand.mk_union_isFramingMultiple hμ₂' hμ₃' hd₂ hd₃ A).trans
      (Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic i₂)))

end Canon.PretzelTwoThree

end
