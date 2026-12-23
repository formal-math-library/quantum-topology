import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.StraightMeridian

/-!
# A loop that turns once round the moving side is a meridian

In straight coordinates the moving side is vertical. A loop at one time whose direction from it
turns one way and once shrinks radially to a circle round it, so beside every link away from the
neighbourhood it is, up to isotopy, a meridian of the model knot.

## Main definitions

* `Canon.PretzelTwoThree.IsRoundLoop`

## Main results

* `Canon.PretzelTwoThree.exists_isMeridianExtension_union_roundLoop`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A closed curve of small offsets that turns one way and once round zero: it is to the right at
`tR`, above until it is to the left at `tL`, and then below until it is to the right again. -/
structure IsRoundLoop (V : ℝ → ℝ × ℝ) (tR tL : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  add_one : ∀ t, V (t + 1) = V t
  small : ∀ t, |(V t).1| < 1 / 4 ∧ |(V t).2| < 1 / 4
  turning : ∀ t, 0 < (V t).1 * deriv (fun u => (V u).2) t - (V t).2 * deriv (fun u => (V u).1) t
  lt_left : tR < tL
  left_lt : tL < tR + 1
  right_pos : 0 < (V tR).1
  right_zero : (V tR).2 = 0
  left_neg : (V tL).1 < 0
  left_zero : (V tL).2 = 0
  upper : ∀ t ∈ Ioo tR tL, 0 < (V t).2
  lower : ∀ t ∈ Ioo tL (tR + 1), (V t).2 < 0

variable {V : ℝ → ℝ × ℝ} {tR tL : ℝ} (h : IsRoundLoop V tR tL)
include h

lemma IsRoundLoop.add_int (t : ℝ) (m : ℤ) : V (t + m) = V t := by
  have hp : Function.Periodic V 1 := h.add_one
  simpa using hp.int_mul m t

lemma IsRoundLoop.sq_pos (t : ℝ) : 0 < (V t).1 ^ 2 + (V t).2 ^ 2 := by
  have := h.turning t
  rcases eq_or_ne (V t).1 0 with a | a
  · rcases eq_or_ne (V t).2 0 with b | b
    · simp [a, b] at this
    · positivity
  · positivity

/-- On each half two offsets in one direction are one. -/
lemma IsRoundLoop.injOn_direction {p q : ℝ} (hne : ∀ t ∈ Ioo p q, (V t).2 ≠ 0) :
    InjOn (fun t => (V t).1 / (V t).2) (Ioo p q) := by
  have h1 := h.smooth.fst.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 := h.smooth.snd.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine (strictAntiOn_of_deriv_neg (convex_Ioo p q)
    ((h.smooth.fst.continuous.continuousOn).div h.smooth.snd.continuous.continuousOn hne)
    fun t ht => ?_).injOn
  rw [interior_Ioo] at ht
  rw [((h1 t).hasDerivAt.div (h2 t).hasDerivAt (hne t ht)).deriv]
  exact div_neg_of_neg_of_pos (by linarith [h.turning t]) (sq_pos_of_ne_zero (hne t ht))

/-- Two offsets in one direction differ by periods. -/
theorem IsRoundLoop.exists_int_of_sameRay {s t μ : ℝ} (hμ : 0 < μ) (e : V s = μ • V t) :
    ∃ m : ℤ, t = s + m := by
  set s' := s - ⌊s - tR⌋
  set t' := t - ⌊t - tR⌋
  have hs : s' ∈ Ico tR (tR + 1) :=
    ⟨by linarith [Int.floor_le (s - tR)], by linarith [Int.lt_floor_add_one (s - tR)]⟩
  have ht : t' ∈ Ico tR (tR + 1) :=
    ⟨by linarith [Int.floor_le (t - tR)], by linarith [Int.lt_floor_add_one (t - tR)]⟩
  have e' : V s' = μ • V t' := by
    have hs' : V s = V s' := by
      rw [← h.add_int s' ⌊s - tR⌋, sub_add_cancel]
    have ht' : V t = V t' := by
      rw [← h.add_int t' ⌊t - tR⌋, sub_add_cancel]
    rwa [← hs', ← ht']
  suffices s' = t' from ⟨⌊t - tR⌋ - ⌊s - tR⌋, by push_cast; linarith⟩
  clear_value s' t'
  have e1 : (V s').1 = μ * (V t').1 := congrArg Prod.fst e'
  have e2 : (V s').2 = μ * (V t').2 := congrArg Prod.snd e'
  have hcase : ∀ {z : ℝ}, z ∈ Ico tR (tR + 1) →
      z = tR ∨ z ∈ Ioo tR tL ∨ z = tL ∨ z ∈ Ioo tL (tR + 1) := fun {z} hz => by
    rcases hz.1.eq_or_lt with a | a
    · exact .inl a.symm
    rcases lt_trichotomy z tL with b | b | b
    exacts [.inr (.inl ⟨a, b⟩), .inr (.inr (.inl b)), .inr (.inr (.inr ⟨b, hz.2⟩))]
  have hinj : ∀ {p q : ℝ}, (∀ z ∈ Ioo p q, (V z).2 ≠ 0) → s' ∈ Ioo p q → t' ∈ Ioo p q →
      s' = t' := fun hne a b => h.injOn_direction hne a b (by
    show (V s').1 / (V s').2 = (V t').1 / (V t').2
    rw [e1, e2, mul_div_mul_left _ _ hμ.ne'])
  rcases hcase hs with a | a | a | a <;> rcases hcase ht with b | b | b | b
  · linarith
  · rw [a, h.right_zero] at e2; linarith [mul_pos hμ (h.upper _ b)]
  · rw [a] at e1; rw [b] at e1; linarith [h.right_pos, mul_neg_of_pos_of_neg hμ h.left_neg]
  · rw [a, h.right_zero] at e2; linarith [mul_neg_of_pos_of_neg hμ (h.lower _ b)]
  · rw [b, h.right_zero, mul_zero] at e2; linarith [h.upper _ a]
  · exact hinj (fun z hz => (h.upper z hz).ne') a b
  · rw [b, h.left_zero, mul_zero] at e2; linarith [h.upper _ a]
  · linarith [h.upper _ a, mul_neg_of_pos_of_neg hμ (h.lower _ b)]
  · rw [a] at e1; rw [b] at e1; linarith [h.left_neg, mul_pos hμ h.right_pos]
  · rw [a, h.left_zero] at e2; linarith [mul_pos hμ (h.upper _ b)]
  · linarith
  · rw [a, h.left_zero] at e2; linarith [mul_neg_of_pos_of_neg hμ (h.lower _ b)]
  · rw [b, h.right_zero, mul_zero] at e2; linarith [h.lower _ a]
  · linarith [h.lower _ a, mul_pos hμ (h.upper _ b)]
  · rw [b, h.left_zero, mul_zero] at e2; linarith [h.lower _ a]
  · exact hinj (fun z hz => (h.lower z hz).ne) a b

/-- Every direction occurs. -/
theorem IsRoundLoop.exists_eq_smul {d : ℝ × ℝ} (hd : d ≠ 0) :
    ∃ t, ∃ μ : ℝ, 0 < μ ∧ V t = μ • d := by
  set f : ℝ → ℝ := fun t => d.1 * (V t).2 - d.2 * (V t).1 with hf
  have hc : Continuous f :=
    (continuous_const.mul h.smooth.snd.continuous).sub
      (continuous_const.mul h.smooth.fst.continuous)
  have finish : ∀ t, f t = 0 → 0 < d.2 * (V t).2 → ∃ t, ∃ μ : ℝ, 0 < μ ∧ V t = μ • d := fun t e p => by
    have h2 : d.2 ≠ 0 := left_ne_zero_of_mul p.ne'
    refine ⟨t, (V t).2 / d.2, ?_, Prod.ext ?_ ?_⟩
    · rw [show (V t).2 / d.2 = d.2 * (V t).2 / d.2 ^ 2 by field_simp]
      exact div_pos p (sq_pos_of_ne_zero h2)
    · simp only [Prod.smul_fst, smul_eq_mul]
      simp only [hf] at e
      field_simp
      linarith
    · simp [div_mul_cancel₀ _ h2]
  have hR : f tR = -(d.2 * (V tR).1) := by simp [hf, h.right_zero]
  have hL : f tL = -(d.2 * (V tL).1) := by simp [hf, h.left_zero]
  have hR1 : f (tR + 1) = f tR := by simp only [hf, h.add_one]
  rcases lt_trichotomy d.2 0 with c | c | c
  · have a1 : f tL < 0 := by rw [hL]; linarith [mul_pos_of_neg_of_neg c h.left_neg]
    have a2 : 0 < f (tR + 1) := by
      rw [hR1, hR]; linarith [mul_neg_of_neg_of_pos c h.right_pos]
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo h.left_lt.le hc.continuousOn ⟨a1, a2⟩
    exact finish t e (mul_pos_of_neg_of_neg c (h.lower t ht))
  · have h1 : d.1 ≠ 0 := fun e => hd (Prod.ext e c)
    rcases h1.lt_or_gt with a | a
    · exact ⟨tL, (V tL).1 / d.1, div_pos_of_neg_of_neg h.left_neg a,
        Prod.ext (by simp [div_mul_cancel₀ _ h1]) (by simp [c, h.left_zero])⟩
    · exact ⟨tR, (V tR).1 / d.1, div_pos h.right_pos a,
        Prod.ext (by simp [div_mul_cancel₀ _ h1]) (by simp [c, h.right_zero])⟩
  · have a1 : f tR < 0 := by rw [hR]; linarith [mul_pos c h.right_pos]
    have a2 : 0 < f tL := by rw [hL]; linarith [mul_neg_of_pos_of_neg c h.left_neg]
    obtain ⟨t, ht, e⟩ := intermediate_value_Ioo h.lt_left.le hc.continuousOn ⟨a1, a2⟩
    exact finish t e (mul_pos c (h.upper t ht))

omit h in
/-- The factor by which an offset is scaled on the way to the circle. -/
def roundScale (V : ℝ → ℝ × ℝ) (r t : ℝ) : ℝ :=
  (1 - r) + r * (1 / 50) / √((V t).1 ^ 2 + (V t).2 ^ 2)

omit h in
/-- The loop on the way to the circle. -/
def shrinkingLoop (θ : ℝ) (V : ℝ → ℝ × ℝ) (r t : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 4 + roundScale V r t * (V t).1, 1 / 4 + roundScale V r t * (V t).2, θ)

lemma IsRoundLoop.contDiff_shrinkingLoop (θ : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => shrinkingLoop θ V x.1 x.2 := by
  have hV : ContDiff ℝ ∞ fun x : ℝ × ℝ => V x.2 := h.smooth.comp contDiff_snd
  have hN : ContDiff ℝ ∞ fun x : ℝ × ℝ => √((V x.2).1 ^ 2 + (V x.2).2 ^ 2) :=
    ((hV.fst.pow 2).add (hV.snd.pow 2)).sqrt fun x => (h.sq_pos x.2).ne'
  have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ => roundScale V x.1 x.2 :=
    (contDiff_const.sub contDiff_fst).add ((contDiff_fst.mul contDiff_const).div hN
      fun x => (sqrt_pos.2 (h.sq_pos x.2)).ne')
  exact (contDiff_const.add (hs.mul hV.fst)).prodMk
    ((contDiff_const.add (hs.mul hV.snd)).prodMk contDiff_const)

lemma IsRoundLoop.roundScale_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < roundScale V r t := by
  have hN := sqrt_pos.2 (h.sq_pos t)
  rw [roundScale]
  rcases hr.1.eq_or_lt with e | e
  · subst e; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hr.2) (div_pos (by linarith) hN)

lemma IsRoundLoop.abs_scaled_lt {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |roundScale V r t * (V t).1| < 1 / 4 ∧ |roundScale V r t * (V t).2| < 1 / 4 := by
  have hN := sqrt_pos.2 (h.sq_pos t)
  have key : ∀ u : ℝ, |u| < 1 / 4 → |u| ≤ √((V t).1 ^ 2 + (V t).2 ^ 2) →
      |roundScale V r t * u| < 1 / 4 := fun u h1 h2 => by
    rw [abs_mul, abs_of_pos (h.roundScale_pos hr t), roundScale, add_mul, div_mul_eq_mul_div]
    have h3 : r * (1 / 50) * |u| / √((V t).1 ^ 2 + (V t).2 ^ 2) ≤ r * (1 / 50) := by
      rw [div_le_iff₀ hN]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hr.1 (by norm_num))
    rcases hr.1.eq_or_lt with e | e
    · subst e; simpa using h1
    · have h4 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hr.2)
      linarith [mul_lt_mul_of_pos_left (show (1 / 50 : ℝ) < 1 / 4 by norm_num) e]
  obtain ⟨a, b⟩ := h.small t
  refine ⟨key _ a ?_, key _ b ?_⟩ <;>
    exact abs_le_sqrt (by nlinarith [sq_nonneg (V t).1, sq_nonneg (V t).2])

/-- On the way to the circle the loop is a knot in straight coordinates off the sides. -/
theorem IsRoundLoop.isStraightKnot_shrinkingLoop {θ r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hθ : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    IsStraightKnot (shrinkingLoop θ V r) ∧ AvoidsSides (shrinkingLoop θ V r) := by
  have hsm := (h.contDiff_shrinkingLoop θ).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (r, t))
  have small : ∀ {x y : ℝ} {k : ℤ}, |x| < 1 / 4 → |y| < 1 / 4 → x = y + k → k = 0 :=
    fun {x y k} hx hy e => by
      obtain ⟨x1, x2⟩ := abs_lt.1 hx
      obtain ⟨y1, y2⟩ := abs_lt.1 hy
      have a1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
      have a2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
  refine ⟨⟨hsm, fun _ => hθ, fun t => ⟨0, 0, ?_⟩, fun s t ⟨k, l, e⟩ => ?_, fun t => ?_⟩,
    fun t k l => ?_⟩
  · simp [shrinkingLoop, roundScale, h.add_one]
  · simp only [shrinkingLoop, Prod.mk_add_mk, Prod.mk.injEq] at e
    obtain ⟨e1, e2, -⟩ := e
    obtain ⟨s1, s2⟩ := h.abs_scaled_lt hr s
    obtain ⟨t1, t2⟩ := h.abs_scaled_lt hr t
    obtain rfl := small s1 t1 (k := k) (by linarith)
    obtain rfl := small s2 t2 (k := l) (by linarith)
    refine h.exists_int_of_sameRay (μ := roundScale V r t / roundScale V r s)
      (div_pos (h.roundScale_pos hr t) (h.roundScale_pos hr s)) ?_
    have := (h.roundScale_pos hr s).ne'
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> push_cast at e1 e2 <;> linarith
  · set g : ℝ → ℝ := fun u => roundScale V r u
    have hg : DifferentiableAt ℝ g t := by
      have hN := sqrt_pos.2 (h.sq_pos t)
      have h1 := (h.smooth.fst.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t)
      have h2 := (h.smooth.snd.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t)
      exact (differentiableAt_const _).add ((differentiableAt_const _).div
        (((h1.pow 2).add (h2.pow 2)).sqrt (h.sq_pos t).ne') hN.ne')
    have h1 := (h.smooth.fst.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt
    have h2 := (h.smooth.snd.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) t).hasDerivAt
    have hd : HasDerivAt (shrinkingLoop θ V r)
        (deriv g t * (V t).1 + g t * deriv (fun u => (V u).1) t,
          deriv g t * (V t).2 + g t * deriv (fun u => (V u).2) t, 0) t :=
      ((hg.hasDerivAt.mul h1).const_add _).prodMk
        (((hg.hasDerivAt.mul h2).const_add _).prodMk (hasDerivAt_const t θ))
    rw [hd.deriv]
    by_contra hc
    push Not at hc
    have hpos : 0 < g t * ((V t).1 * deriv (fun u => (V u).2) t -
        (V t).2 * deriv (fun u => (V u).1) t) := mul_pos (h.roundScale_pos hr t) (h.turning t)
    have : g t * ((V t).1 * deriv (fun u => (V u).2) t - (V t).2 * deriv (fun u => (V u).1) t) =
        0 := by linear_combination (V t).1 * hc.2 - (V t).2 * hc.1
    linarith
  · obtain ⟨t1, t2⟩ := h.abs_scaled_lt hr t
    obtain ⟨a1, a2⟩ := abs_lt.1 t1
    obtain ⟨b1, b2⟩ := abs_lt.1 t2
    simp only [shrinkingLoop, ne_eq, Prod.mk.injEq, not_and]
    refine ⟨fun e1 e2 => ?_, fun e1 _ => ?_⟩
    · obtain rfl := small t1 (show |(0 : ℝ)| < 1 / 4 by norm_num) (k := k) (by linarith)
      obtain rfl := small t2 (show |(0 : ℝ)| < 1 / 4 by norm_num) (k := l) (by linarith)
      push_cast at e1 e2
      have := h.roundScale_pos hr t
      have hpos := h.sq_pos t
      rw [show (V t).1 = 0 by nlinarith, show (V t).2 = 0 by nlinarith] at hpos
      simp at hpos
    · have a : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
      have b : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega

/-- Beside a link away from the neighbourhood, a loop that turns once round the moving side at one
time is isotopic to a meridian of the model knot. -/
theorem exists_isMeridianExtension_union_roundLoop {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ Icc (4 / 25 : ℝ) (11 / 25)) {L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, ∀ y : ℝ × ℝ × ℝ, |y.1 - 3 / 4| < 1 / 4 → |y.2.1 - 1 / 4| < 1 / 4 →
      |y.2.2 - θ| < 1 / 100 → toSphereThree (straightPoint n y) ≠ p.1)
    (hν : IsStraightBand n ν fun t => (3 / 4 + (V t).1, 1 / 4 + (V t).2, θ))
    (hd : Disjoint L.image ν.image) :
    ∃ U, (modelKnot n).IsMeridianExtension L U ∧ (L.union ν hd).IsIsotopic U := by
  have hθ' : θ ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hk := fun r (hr : r ∈ Icc (0 : ℝ) 1) => h.isStraightKnot_shrinkingLoop hr hθ'
  have hoff : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image,
      toSphereThree (straightPoint n (shrinkingLoop θ V r t)) ≠ p.1 := fun r hr t p hp => by
    obtain ⟨t1, t2⟩ := h.abs_scaled_lt hr t
    exact hL p hp _ (by simpa [shrinkingLoop] using t1) (by simpa [shrinkingLoop] using t2)
      (by simp [shrinkingLoop])
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) (hk 1 ⟨zero_le_one, le_rfl⟩).1
    (hk 1 ⟨zero_le_one, le_rfl⟩).2
  have hdμ : Disjoint L.image μ.image :=
    Knot.IsSpaceBand.disjoint (P := fun t => straightPoint n (shrinkingLoop θ V 1 t)) hμ
      (hoff 1 ⟨zero_le_one, le_rfl⟩)
  have hsm := h.contDiff_shrinkingLoop θ
  have iso : (L.union ν hd).IsIsotopic (L.union μ hdμ) :=
    (modelKnot n).isIsotopic_union_of_family
      (fun x => straightPoint n (shrinkingLoop θ V x.1 x.2))
      (fun x => straightField n (shrinkingLoop θ V x.1 x.2)) (contDiff_straightPoint.comp hsm)
      (((contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const).comp hsm)
      (fun r hr => (hk r hr).1.isSpaceKnot)
      (fun r hr t => straightPoint_notMem (hk r hr).2 ((hk r hr).1.time_mem t)) hoff
      (by simpa [shrinkingLoop, roundScale, IsStraightBand] using hν) hμ hd hdμ
  -- the chart
  set Φ : E → E := fun q => straightPoint n (spaceTriple q)
  set W : Set E := {q | |q 0 - 3 / 4| < 1 / 4 ∧ |q 1 - 1 / 4| < 1 / 4 ∧ |q 2 - θ| < 1 / 100}
  have hc : ∀ (i : Fin 3) (c : ℝ), Continuous fun q : E => |q i - c| := fun i c =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs
  have hWo : IsOpen W := (isOpen_lt (hc 0 _) continuous_const).inter
    ((isOpen_lt (hc 1 _) continuous_const).inter (isOpen_lt (hc 2 _) continuous_const))
  have htime : ∀ q ∈ W, (spaceTriple q).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20) := fun q hq => by
    obtain ⟨a, b⟩ := abs_lt.1 hq.2.2
    simp only [spaceTriple_apply]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hfd : ∀ q v, fderiv ℝ Φ q v = fderiv ℝ (straightPoint n) (spaceTriple q) (spaceTriple v) :=
    fun q v => by
      rw [show Φ = straightPoint n ∘ spaceTriple from rfl,
        fderiv_comp q (contDiff_straightPoint.differentiable (by simp) _)
          spaceTriple.differentiableAt, ContinuousLinearMap.fderiv]
      rfl
  set q₀ : E := !₂[3 / 4, 1 / 4, θ]
  have hpt : ∀ z : ℂ, spaceTriple (q₀ + Skein.horizontalVec z) = (3 / 4 + z.re, 1 / 4 + z.im, θ) :=
    fun z => by simp [q₀, Skein.horizontalVec]
  have hvert : spaceTriple Skein.vertical = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp [Skein.vertical]
  refine Exists.imp (fun U hU => ⟨hU.1, .trans _ _ _ iso hU.2⟩)
    ((modelKnot n).exists_isMeridianExtension_union_chartCircle (Φ := Φ) hWo
      (contDiff_straightPoint.comp spaceTriple.contDiff).contDiffOn ?_ ?_ (q₀ := q₀)
      (r := 1 / 50) (by norm_num) ?_ ?_ (fun p hp q hq => hL p hp _ hq.1 hq.2.1 hq.2.2) ?_ hdμ)
  · intro q hq q' hq' e
    obtain ⟨hz, k, l, hk', hl'⟩ := eq_of_straightPoint_eq (htime q hq) (htime q' hq') e
    simp only [spaceTriple_apply] at hz hk' hl'
    obtain ⟨a1, a2⟩ := abs_lt.1 hq.1
    obtain ⟨b1, b2⟩ := abs_lt.1 hq.2.1
    obtain ⟨c1, c2⟩ := abs_lt.1 hq'.1
    obtain ⟨d1, d2⟩ := abs_lt.1 hq'.2.1
    have hk0 : k = 0 := by
      have x1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
      have x2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
    have hl0 : l = 0 := by
      have x1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
      have x2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
      omega
    refine spaceTriple_injective ?_
    simp [hk', hl', hz, hk0, hl0]
  · intro q hq
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [hfd] at hv
    exact spaceTriple_injective ((fderiv_straightPoint_eq_zero (htime q hq) hv).trans
      (map_zero _).symm)
  · intro z hz
    have e := hpt z
    simp only [spaceTriple_apply, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    simp only [W, Set.mem_ofPred_eq, e0, e1, e2, add_sub_cancel_left, sub_self, abs_zero]
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith),
      (Complex.abs_im_le_norm z).trans_lt (by linarith), by norm_num⟩
  · intro q hq
    have hp : Skein.horizontalPart (q - q₀) = 0 ↔ q 0 = 3 / 4 ∧ q 1 = 1 / 4 := by
      simp [Skein.horizontalPart_apply, Complex.ext_iff, q₀, sub_eq_zero]
    rw [hp]
    constructor
    · intro hm
      by_contra hne
      refine straightPoint_notMem (n := n) (c := fun _ : ℝ => spaceTriple q) (fun _ k l => ?_)
        (t := 0) (htime q hq) hm
      obtain ⟨a1, a2⟩ := abs_lt.1 hq.1
      obtain ⟨b1, b2⟩ := abs_lt.1 hq.2.1
      simp only [spaceTriple_apply, ne_eq, Prod.mk.injEq, not_and]
      refine ⟨fun e1 e2 => hne ?_, fun e1 _ => ?_⟩
      · have hk0 : k = 0 := by
          have x1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
          have x2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
          omega
        have hl0 : l = 0 := by
          have x1 : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
          have x2 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
          omega
        simp [e1, e2, hk0, hl0]
      · have a : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
        have b : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
        omega
    · rintro ⟨e0, e1⟩
      have ht := htime q hq
      simp only [spaceTriple_apply] at ht
      rw [image_modelKnot]
      refine ⟨q 2, ?_⟩
      have hI : q 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [Φ, spaceTriple_apply, straightPoint, e0, e1, levelShear_moving ht, torusPoint,
        modelCurve, modelPoint, Int.fract_eq_self.2 hI, modelVector]
      rfl
  · rw [hμ.image_support]
    have hset : ∀ u, ∃ t, shrinkingLoop θ V 1 t =
        spaceTriple (q₀ + Skein.horizontalVec (((1 / 50 : ℝ) : ℂ) * Skein.unitLoop u)) := fun u => by
      set z := Skein.unitLoop u
      have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Skein.norm_unitLoop, one_pow, Complex.normSq_apply] at this
        linarith
      obtain ⟨t, μ', hμ', e⟩ := h.exists_eq_smul (d := (z.re, z.im)) fun e => by
        simp at e
        simp [e.1, e.2] at hz
      refine ⟨t, ?_⟩
      rw [hpt]
      have e1 : (V t).1 = μ' * z.re := congrArg Prod.fst e
      have e2 : (V t).2 = μ' * z.im := congrArg Prod.snd e
      have hs : roundScale V 1 t = 1 / 50 / μ' := by
        rw [roundScale, e1, e2, show (μ' * z.re) ^ 2 + (μ' * z.im) ^ 2 = μ' ^ 2 by
          linear_combination μ' ^ 2 * hz, sqrt_sq hμ'.le]
        ring
      simp only [shrinkingLoop, hs, e1, e2, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> field_simp
    have hget : ∀ t, ∃ u, shrinkingLoop θ V 1 t =
        spaceTriple (q₀ + Skein.horizontalVec (((1 / 50 : ℝ) : ℂ) * Skein.unitLoop u)) := fun t => by
      set N := √((V t).1 ^ 2 + (V t).2 ^ 2)
      have hN : 0 < N := sqrt_pos.2 (h.sq_pos t)
      obtain ⟨u, hu⟩ := Skein.exists_unitLoop_eq (w := ⟨(V t).1 / N, (V t).2 / N⟩) (by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only
        rw [show (V t).1 / N * ((V t).1 / N) + (V t).2 / N * ((V t).2 / N) =
          ((V t).1 ^ 2 + (V t).2 ^ 2) / N ^ 2 by ring, sq_sqrt (h.sq_pos t).le,
          div_self (h.sq_pos t).ne', sqrt_one])
      refine ⟨u, ?_⟩
      rw [hpt, hu]
      simp only [shrinkingLoop, roundScale, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [N] <;> ring
    ext v
    simp only [mem_range, hfd, hvert, Φ, straightField]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨u, hu⟩ := hget t
      exact ⟨u, by rw [hu]⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨t, ht⟩ := hset u
      exact ⟨t, by rw [ht]⟩

end Canon.PretzelTwoThree

end
