/-
Two reflections of the line whose product has finite order.
-/
import Canon.Lemmas.Montesinos.Turning.Bound
import Canon.Lemmas.Montesinos.Turning.Frame

/-!
# A step of a chain of reflections

Two reflections of the projective line with real fixed points whose product has finite order `α`
have equal or crossing chords of fixed points, and the turning between these is a multiple of
`1/α`.  It is the averaged orientation of the orbit of the second pair against both pairs less
that of the point at infinity.

## Main definitions

* `FibredBoundary.IsReflection`, `FibredBoundary.chordPair`, `FibredBoundary.orbitOrientation`,
  `FibredBoundary.stepValue`

## Main results

* `FibredBoundary.isStep_and_stepValue_eq_turn`
-/

noncomputable section

open CrossRatioCocycle (area)
open scoped LinearAlgebra.Projectivization
open Real Montesinos.Turning

namespace FibredBoundary

/-- `L` acts as a reversing involution fixing the two points of the pair. -/
structure IsReflection (L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : Line × Line) : Prop where
  reversing : areaFactor L < 0
  involutive : ∀ x : Line, L • L • x = x
  fst : L • P.1 = P.1
  snd : L • P.2 = P.2

/-- The pair of the endpoints of a chord. -/
def chordPair (c : ℝ × ℝ) : Line × Line :=
  (realPoint c.1, realPoint c.2)

/-- The rotation of two reflections. -/
def rotate (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (x : Line) : Line :=
  L • L' • x

/-- The averaged orientation of the orbit of the second pair against both pairs. -/
def orbitOrientation (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (α : ℕ) (a b : Line × Line) : ℝ :=
  (∑ i ∈ Finset.range α, (pairOrientation ((rotate L L')^[i] b.1) b a +
    pairOrientation ((rotate L L')^[i] b.2) b a)) / (2 * α)

/-- The value of a step seen from the point `p`. -/
def stepValue (L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (α : ℕ) (p : Line) (a b : Line × Line) : ℝ :=
  orbitOrientation L L' α a b - pairOrientation p b a

/-- The real points are distinct. -/
theorem realPoint_injective : Function.Injective realPoint := by
  intro s t h
  rw [realPoint, realPoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one] at hc
  rw [← hc.1, hc.2, one_mul]

/-- Every point is infinity or a real point. -/
theorem eq_infinity_or_realPoint (z : Line) : z = infinity ∨ ∃ t, z = realPoint t := by
  induction z using Projectivization.ind with
  | h v hv =>
    by_cases h : v.2 = 0
    · refine Or.inl ?_
      rw [infinity, Projectivization.mk_eq_mk_iff']
      exact ⟨v.1, Prod.ext (by simp) (by simp [h])⟩
    · refine Or.inr ⟨v.1 / v.2, ?_⟩
      rw [realPoint, Projectivization.mk_eq_mk_iff']
      exact ⟨v.2, Prod.ext (by simp; field_simp) (by simp)⟩

/-! ### The crossing case -/

/-- The transformation carrying the angles `0` and `π/2` to `x` and `y`. -/
def frameMap (x y c : ℝ) (h : c * (y - x) ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun v := (y * v.1 + c * x * v.2, v.1 + c * v.2)
  map_add' u v := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' r v := Prod.ext (by simp; ring) (by simp; ring)
  invFun v := ((c * v.1 - c * x * v.2) / (c * (y - x)), (y * v.2 - v.1) / (c * (y - x)))
  left_inv v := by
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    refine Prod.ext ?_ ?_ <;> (dsimp only; field_simp; ring)
  right_inv v := by
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    refine Prod.ext ?_ ?_ <;> (dsimp only; field_simp; ring)

/-- Increasing crossing chords: the turning is `k/α` and the value of the step seen from infinity
is the turning. -/
theorem stepValue_of_crosses {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {c c' : ℝ × ℝ}
    (hL : IsReflection L (chordPair c)) (hL' : IsReflection L' (chordPair c'))
    (hc : Crosses c c') {α : ℕ} (hα : 1 ≤ α) (hR : ∀ x, (rotate L L')^[α] x = x) :
    (∃ k : ℤ, 0 < k ∧ k < α ∧ turn c c' = k / α) ∧
      stepValue L L' α infinity (chordPair c) (chordPair c') = turn c c' := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  have hc' := hc
  obtain ⟨h1, h2, h3⟩ := hc'
  simp only at h1 h2 h3
  set r := ratio x y x' y' with hr
  have hr0 : 0 < r := div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))
  set φ := arctan √r with hφ
  have hφ0 : 0 < φ := arctan_pos.2 (sqrt_pos.2 hr0)
  have hφ1 : φ < π / 2 := arctan_lt_pi_div_two _
  have htan : tan φ = √r := tan_arctan _
  set s := √r with hs
  have hs0 : 0 < s := sqrt_pos.2 hr0
  set C := s * (y - x') / (x' - x) with hC
  have hC0 : 0 < C := div_pos (mul_pos hs0 (by linarith)) (by linarith)
  have hD : C * (y - x) ≠ 0 := (mul_pos hC0 (by linarith)).ne'
  set M := frameMap x y C hD with hM
  have hMpos : sgn (areaFactor M) = 1 := by
    have : areaFactor M = C * (y - x) := by simp [areaFactor, hM, frameMap, area]; ring
    rw [sgn, this, sign_pos (mul_pos hC0 (by linarith)), SignType.coe_one]
  have hMat : ∀ θ z, y * sin θ + C * x * cos θ = z * (sin θ + C * cos θ) →
      sin θ + C * cos θ ≠ 0 → M • angleLine θ = realPoint z := by
    intro θ z e n
    rw [angleLine, Projectivization.smul_mk, realPoint, Projectivization.mk_eq_mk_iff']
    exact ⟨sin θ + C * cos θ, Prod.ext
      (by simp [hM, frameMap, LinearEquiv.smul_def]; linarith)
      (by simp [hM, frameMap, LinearEquiv.smul_def])⟩
  have hcos : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hφ1⟩
  have hsin : sin φ = s * cos φ := by rw [← htan, tan_mul_cos hcos.ne']
  have ea : M • angleLine 0 = realPoint x := hMat 0 x (by simp; ring) (by simp [hC0.ne'])
  have ea' : M • angleLine (π / 2) = realPoint y :=
    hMat _ y (by simp) (by simp)
  have eb : M • angleLine φ = realPoint x' := by
    refine hMat φ x' ?_ (by rw [hsin]; exact (add_pos (mul_pos hs0 hcos) (mul_pos hC0 hcos)).ne')
    rw [hsin, hC]
    have : x' - x ≠ 0 := by linarith
    field_simp
    ring
  have hC' : C = (y' - y) / (s * (y' - x)) := by
    have : s * s = r := mul_self_sqrt hr0.le
    have n1 : x' - x ≠ 0 := by linarith
    have n2 : y' - x ≠ 0 := by linarith
    have n3 : y - x' ≠ 0 := by linarith
    rw [hC, div_eq_div_iff n1 (mul_ne_zero hs0.ne' n2)]
    calc s * (y - x') * (s * (y' - x)) = s * s * ((y - x') * (y' - x)) := by ring
      _ = (y' - y) * (x' - x) := by
        rw [this, hr, ratio, div_mul_cancel₀ _ (mul_ne_zero n3 n2)]; ring
  have eb' : M • angleLine (φ + π / 2) = realPoint y' := by
    have n2 : y' - x ≠ 0 := by linarith
    refine hMat _ y' ?_ ?_
    · rw [sin_add_pi_div_two, cos_add_pi_div_two, hsin, hC']
      field_simp
      ring
    · rw [sin_add_pi_div_two, cos_add_pi_div_two, hsin, hC']
      have : cos φ + (y' - y) / (s * (y' - x)) * -(s * cos φ) =
          cos φ * ((y - x) / (y' - x)) := by field_simp; ring
      rw [this]
      exact (mul_pos hcos (div_pos (by linarith) (by linarith))).ne'
  have hA : ∀ θ, L • M • angleLine θ = M • angleLine (-θ) := fun θ => by
    have := smul_frame_eq L M hL.reversing hL.involutive 0 (by rw [ea]; exact hL.fst)
      (by rw [zero_add, ea']; exact hL.snd) θ
    simpa using this
  have hB : ∀ θ, L' • M • angleLine θ = M • angleLine (2 * φ - θ) := fun θ =>
    smul_frame_eq L' M hL'.reversing hL'.involutive φ (by rw [eb]; exact hL'.fst)
      (by rw [eb']; exact hL'.snd) θ
  have horb : ∀ (i : ℕ) θ, (rotate L L')^[i] (M • angleLine θ) = M • angleLine (θ - 2 * φ * i) := by
    intro i θ
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, rotate, hB, hA]
      congr 2
      push_cast
      ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) * π = 2 * φ * α := by
    have h0 := horb α 0
    rw [hR, smul_left_cancel_iff, angleLine, angleLine, Projectivization.mk_eq_mk_iff'] at h0
    obtain ⟨w, hw⟩ := h0
    have h1 := congrArg Prod.fst hw
    simp only [sin_zero, zero_sub, sin_neg, Prod.smul_fst, smul_eq_mul, mul_neg,
      neg_eq_zero] at h1
    have hw0 : w ≠ 0 := by
      rintro rfl
      simpa using congrArg Prod.snd hw
    exact sin_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left hw0)
  have hαr : (0 : ℝ) < α := by exact_mod_cast hα
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k * π := by rw [hk]; positivity
    exact_mod_cast (pos_iff_pos_of_mul_pos this).2 pi_pos
  have hk1 : k < α := by
    have : (k : ℝ) * π < α * π := by rw [hk]; nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right this pi_pos.le
  have hturn : turn (x, y) (x', y') = k / α := by
    rw [turn_of_crosses hc, angle, ← hr, ← hs, ← hφ]
    field_simp
    linarith
  refine ⟨⟨k, hk0, hk1, hturn⟩, ?_⟩
  have hg : ∀ m : ℤ, grid α m = angleLine (m * (φ / k)) := fun m => by
    rw [grid]
    congr 2
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
    linarith
  have hgα : (α : ℝ) * (φ / k) = π / 2 := by
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
    linarith
  have gk : grid α k = angleLine φ := by
    rw [hg]; congr 1; field_simp
  have gkα : grid α (k + α) = angleLine (φ + π / 2) := by
    rw [hg]; congr 1; push_cast; rw [add_mul, hgα]; congr 1; field_simp
  have g0 : grid α 0 = angleLine 0 := by rw [hg]; simp
  have gα : grid α α = angleLine (π / 2) := by rw [hg]; congr 1
  have hterm : ∀ (c : ℤ) (i : ℕ),
      pairOrientation ((rotate L L')^[i] (M • grid α c)) (chordPair (x', y')) (chordPair (x, y)) =
        pairOrientation (grid α (c - 2 * k * i)) (grid α k, grid α (k + α))
          (grid α 0, grid α α) := by
    intro c i
    have e : grid α (c - 2 * k * i) = angleLine ((c : ℝ) * (φ / k) - 2 * φ * i) := by
      rw [hg]; congr 1; push_cast; field_simp
    simp only [chordPair]
    rw [← ea, ← ea', ← eb, ← eb', hg c, horb, e, gk, gkα, g0, gα]
    refine (pairOrientation_smul M _ (angleLine φ, angleLine (φ + π / 2))
      (angleLine 0, angleLine (π / 2))).trans ?_
    rw [hMpos, one_mul]
  have hinf : pairOrientation infinity (chordPair (x', y')) (chordPair (x, y)) = -(1 / 2) := by
    simp only [pairOrientation, chordPair, orientation_infinity, sgn]
    rw [sign_neg (by linarith : x - x' < 0), sign_pos (by linarith : 0 < y - x'),
      sign_neg (by linarith : x - y' < 0), sign_neg (by linarith : y - y' < 0)]
    norm_num
  have h1' := (Finset.sum_congr rfl fun i _ => hterm k i).trans
    (sum_pairOrientation_grid (α := α) ⟨hk0, hk1⟩ k (Or.inl rfl))
  have h2' := (Finset.sum_congr rfl fun i _ => hterm (k + α) i).trans
    (sum_pairOrientation_grid (α := α) ⟨hk0, hk1⟩ (k + α) (Or.inr rfl))
  simp only [gk, gkα, eb, eb'] at h1' h2'
  rw [stepValue, hinf, orbitOrientation, Finset.sum_add_distrib]
  simp only [chordPair] at h1' h2' ⊢
  rw [h1', h2', hturn]
  field_simp
  ring

/-- The mirror of the line. -/
def mirror : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
  (LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)

/-- The mirror negates the real points and fixes infinity. -/
theorem mirror_smul : (∀ t, mirror • realPoint t = realPoint (-t)) ∧
    mirror • infinity = infinity ∧ areaFactor mirror = -1 := by
  refine ⟨fun t => ?_, ?_, by simp [areaFactor, mirror, area]⟩
  · rw [realPoint, Projectivization.smul_mk, realPoint, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [mirror, LinearEquiv.smul_def]⟩
  · rw [infinity, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨-1, by simp [mirror, LinearEquiv.smul_def]⟩

/-- Conjugating the data of a step by the mirror. -/
theorem IsReflection.mirror {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {x y : ℝ}
    (h : IsReflection L (chordPair (x, y))) :
    IsReflection (FibredBoundary.mirror * L * FibredBoundary.mirror⁻¹) (chordPair (-y, -x)) := by
  obtain ⟨hr, -, hd⟩ := mirror_smul
  refine ⟨?_, fun z => ?_, ?_, ?_⟩
  · rw [areaFactor_mul, areaFactor_mul, mul_right_comm, ← areaFactor_mul, mul_inv_cancel,
      areaFactor_one, one_mul]
    exact h.reversing
  · simp only [mul_smul, inv_smul_smul, h.involutive, smul_inv_smul]
  all_goals
    simp only [chordPair, ← hr, mul_smul, inv_smul_smul]
  exacts [congrArg _ h.snd, congrArg _ h.fst]

/-- Decreasing crossing chords. -/
theorem stepValue_of_crosses_swap {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {c c' : ℝ × ℝ}
    (hL : IsReflection L (chordPair c)) (hL' : IsReflection L' (chordPair c'))
    (hc : Crosses c' c) {α : ℕ} (hα : 1 ≤ α) (hR : ∀ x, (rotate L L')^[α] x = x) :
    (∃ k : ℤ, 0 < k ∧ k < α ∧ turn c c' = -(k / α)) ∧
      stepValue L L' α infinity (chordPair c) (chordPair c') = turn c c' := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  obtain ⟨h1, h2, h3⟩ := hc
  simp only at h1 h2 h3
  obtain ⟨hr, hi, hd⟩ := mirror_smul
  have hc0 : Crosses (-y, -x) (-y', -x') := ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hconj : ∀ (i : ℕ) (z : Line),
      (rotate (mirror * L * mirror⁻¹) (mirror * L' * mirror⁻¹))^[i] (mirror • z) =
        mirror • (rotate L L')^[i] z := by
    intro i z
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [rotate, mul_smul, inv_smul_smul]
  obtain ⟨⟨k, hk0, hk1, hk⟩, hv⟩ := stepValue_of_crosses hL.mirror hL'.mirror hc0 hα
    fun z => by rw [← smul_inv_smul mirror z, hconj, hR]
  have hturn : turn (-y, -x) (-y', -x') = -turn (x, y) (x', y') := by
    rw [turn_of_crosses hc0, turn_swap (x', y') (x, y), turn_of_crosses ⟨h1, h2, h3⟩, neg_neg]
    simp only [angle, ratio]
    congr 3
    ring
  refine ⟨⟨k, hk0, hk1, by rw [← hk, hturn, neg_neg]⟩, ?_⟩
  have hpo : ∀ z, pairOrientation (mirror • z) (chordPair (-y', -x')) (chordPair (-y, -x)) =
      -pairOrientation z (chordPair (x', y')) (chordPair (x, y)) := by
    intro z
    simp only [chordPair, pairOrientation, ← hr, orientation_smul, hd, sgn, sign_neg
      (neg_one_lt_zero : (-1 : ℝ) < 0), SignType.coe_neg_one]
    ring
  rw [← neg_neg (turn _ _), ← hturn, ← hv]
  have e1 : (chordPair (-y', -x')).1 = mirror • realPoint y' := (hr y').symm
  have e2 : (chordPair (-y', -x')).2 = mirror • realPoint x' := (hr x').symm
  have hpi := hpo infinity
  rw [hi] at hpi
  simp only [stepValue, orbitOrientation, e1, e2, hconj, hpo, hpi]
  simp only [chordPair, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-! ### The other positions -/

/-- The side of a point with respect to a chord: `1` inside, `-1` outside, zero at the ends. -/
theorem orientation_chord (x y : ℝ) (hxy : x < y) (z : Line) :
    (orientation (realPoint x) z (realPoint y) = 1 ∧ ∃ t, z = realPoint t ∧ x < t ∧ t < y) ∨
      (orientation (realPoint x) z (realPoint y) = 0 ∧ (z = realPoint x ∨ z = realPoint y)) ∨
      (orientation (realPoint x) z (realPoint y) = -1 ∧
        (z = infinity ∨ ∃ t, z = realPoint t ∧ (t < x ∨ y < t))) := by
  rcases eq_infinity_or_realPoint z with rfl | ⟨t, rfl⟩
  · refine Or.inr (Or.inr ⟨?_, Or.inl rfl⟩)
    rw [orientation_swap01, orientation_infinity, sgn, sign_pos (by linarith), SignType.coe_one]
  rw [orientation_realPoint]
  rcases lt_trichotomy t x with h | h | h
  · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨t, rfl, Or.inl h⟩⟩)
    rw [sgn, sign_neg, SignType.coe_neg_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  · exact Or.inr (Or.inl ⟨by simp [h, sgn], Or.inl (by rw [h])⟩)
  rcases lt_trichotomy t y with h' | h' | h'
  · refine Or.inl ⟨?_, t, rfl, h, h'⟩
    rw [sgn, sign_pos, SignType.coe_one]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  · exact Or.inr (Or.inl ⟨by simp [h', sgn], Or.inr (by rw [h'])⟩)
  · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨t, rfl, Or.inr h'⟩⟩)
    rw [sgn, sign_neg, SignType.coe_neg_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)

/-- **Ping-pong**: when an open arc of the first chord lies in one of the second and an end of
the first in the same, the product of the reflections has infinite order. -/
theorem not_periodic_of_arcs {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P P' : Line × Line}
    (hL : IsReflection L P) (hL' : IsReflection L' P') {σ σ' : ℝ} (hσ : σ ≠ 0)
    (h₁ : ∀ z, orientation P.1 z P.2 = σ → orientation P'.1 z P'.2 = σ')
    (h₂ : ∀ z, orientation P'.1 z P'.2 = -σ' → orientation P.1 z P.2 = -σ)
    {e : Line} (he : orientation P.1 e P.2 = 0) (he' : orientation P'.1 e P'.2 = σ')
    {α : ℕ} (hα : 1 ≤ α) : (rotate L L')^[α] e ≠ e := by
  have flip : ∀ {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P : Line × Line}, IsReflection L P → ∀ z,
      orientation P.1 (L • z) P.2 = -orientation P.1 z P.2 := by
    intro L P hL z
    conv_lhs => rw [← hL.fst, ← hL.snd]
    rw [orientation_smul, sgn, sign_neg hL.reversing, SignType.coe_neg_one, neg_one_mul]
  have step : ∀ z, orientation P'.1 z P'.2 = σ' →
      orientation P.1 (rotate L L' z) P.2 = σ := by
    intro z hz
    rw [rotate, flip hL, h₂ _ (by rw [flip hL', hz]), neg_neg]
  have all : ∀ i, orientation P.1 ((rotate L L')^[i + 1] e) P.2 = σ := by
    intro i
    induction i with
    | zero => exact step e he'
    | succ i ih => rw [Function.iterate_succ_apply']; exact step _ (h₁ _ ih)
  obtain ⟨i, rfl⟩ : ∃ i, α = i + 1 := ⟨α - 1, by omega⟩
  intro h
  exact hσ ((all i).symm.trans (by rw [h, he]))

/-- The order of the two reflections does not matter for finite order. -/
theorem rotate_iterate_swap {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hL : ∀ x : Line, L • L • x = x)
    {α : ℕ} (hR : ∀ x, (rotate L L')^[α] x = x) (x : Line) : (rotate L' L)^[α] x = x := by
  have : ∀ (i : ℕ) (z : Line), (rotate L L')^[i] (L • z) = L • (rotate L' L)^[i] z := by
    intro i z
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have h := congrArg (L • ·) (this α x)
  rwa [hR, hL, hL, eq_comm] at h

/-- Chords with disjoint or nested intervals give infinite order. -/
theorem not_periodic_of_nested {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {c c' : ℝ × ℝ}
    (hL : IsReflection L (chordPair c)) (hL' : IsReflection L' (chordPair c'))
    (hc : c.1 < c.2) (hc' : c'.1 < c'.2) (hne : c ≠ c')
    (h : c.2 ≤ c'.1 ∨ c.1 ≤ c'.1 ∧ c'.2 ≤ c.2) {α : ℕ} (hα : 1 ≤ α) :
    ∃ x, (rotate L L')^[α] x ≠ x := by
  obtain ⟨x, y⟩ := c
  obtain ⟨x', y'⟩ := c'
  simp only at hc hc' h
  have inside : ∀ {a b t : ℝ}, a < t → t < b →
      orientation (realPoint a) (realPoint t) (realPoint b) = 1 := by
    intro a b t h1 h2
    rw [orientation_realPoint, sgn, sign_pos, SignType.coe_one]
    exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  have outside : ∀ {a b t : ℝ}, a < b → t < a ∨ b < t →
      orientation (realPoint a) (realPoint t) (realPoint b) = -1 := by
    intro a b t hab ht
    rw [orientation_realPoint, sgn, sign_neg, SignType.coe_neg_one]
    rcases ht with ht | ht
    · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
  have far : ∀ {a b : ℝ}, a < b → orientation (realPoint a) infinity (realPoint b) = -1 := by
    intro a b hab
    rw [orientation_swap01, orientation_infinity, sgn, sign_pos (by linarith), SignType.coe_one]
  rcases h with h | ⟨ha, hb⟩
  · refine ⟨realPoint x, not_periodic_of_arcs (σ := 1) (σ' := -1) hL hL' one_ne_zero ?_ ?_
      (orientation_self_left _ _) (outside hc' (Or.inl (by linarith))) hα⟩
    · intro z hz
      rcases orientation_chord x y hc z with ⟨-, t, rfl, h1, h2⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact outside hc' (Or.inl (by linarith))
      all_goals (change orientation (realPoint x) z (realPoint y) = 1 at hz; linarith)
    · intro z hz
      change orientation (realPoint x') z (realPoint y') = -(-1) at hz
      rcases orientation_chord x' y' hc' z with ⟨-, t, rfl, h1, h2⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact outside hc (Or.inr (by linarith))
      all_goals linarith
  · obtain ⟨e, he, he'⟩ : ∃ e, orientation (realPoint x) e (realPoint y) = 0 ∧
        orientation (realPoint x') e (realPoint y') = -1 := by
      rcases eq_or_lt_of_le ha with ha' | ha'
      · have : y' < y := lt_of_le_of_ne hb fun e => hne (Prod.ext ha' e.symm)
        exact ⟨_, orientation_self_right _ _, outside hc' (Or.inr this)⟩
      · exact ⟨_, orientation_self_left _ _, outside hc' (Or.inl ha')⟩
    refine ⟨e, not_periodic_of_arcs (σ := -1) (σ' := -1) hL hL' (by norm_num) ?_ ?_ he he' hα⟩
    · intro z hz
      change orientation (realPoint x) z (realPoint y) = -1 at hz
      rcases orientation_chord x y hc z with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, rfl | ⟨t, rfl, ht⟩⟩
      · linarith
      · linarith
      · exact far hc'
      · exact outside hc' (ht.imp (fun h => by linarith) fun h => by linarith)
    · intro z hz
      change orientation (realPoint x') z (realPoint y') = -(-1) at hz
      rcases orientation_chord x' y' hc' z with ⟨-, t, rfl, h1, h2⟩ | ⟨e', -⟩ | ⟨e', -⟩
      · show orientation (realPoint x) (realPoint t) (realPoint y) = -(-1)
        rw [neg_neg]
        exact inside (by linarith) (by linarith)
      all_goals linarith

/-- The reflection with given fixed points is unique. -/
theorem IsReflection.smul_eq {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {x y : ℝ}
    (hL : IsReflection L (chordPair (x, y))) (hL' : IsReflection L' (chordPair (x, y)))
    (hxy : x < y) (z : Line) : L • z = L' • z := by
  set M := frameMap x y 1 (by linarith : (1 : ℝ) * (y - x) ≠ 0)
  have hMat : M • angleLine 0 = realPoint x ∧ M • angleLine (π / 2) = realPoint y := by
    constructor <;>
      (rw [angleLine, Projectivization.smul_mk, realPoint, Projectivization.mk_eq_mk_iff']
       exact ⟨1, Prod.ext (by simp [M, frameMap, LinearEquiv.smul_def])
         (by simp [M, frameMap, LinearEquiv.smul_def])⟩)
  have key : ∀ {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ}, IsReflection L (chordPair (x, y)) → ∀ θ,
      L • M • angleLine θ = M • angleLine (2 * 0 - θ) := fun h θ =>
    smul_frame_eq _ M h.reversing h.involutive 0 (by rw [hMat.1]; exact h.fst)
      (by rw [zero_add, hMat.2]; exact h.snd) θ
  obtain ⟨θ, hθ⟩ : ∃ θ, angleLine θ = M⁻¹ • z := by
    rcases eq_infinity_or_realPoint (M⁻¹ • z) with e | ⟨t, e⟩
    · refine ⟨π / 2, e ▸ ?_⟩
      rw [angleLine, infinity, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by simp⟩
    · refine ⟨arctan t, e ▸ ?_⟩
      have hc := cos_arctan_pos t
      rw [angleLine, realPoint, Projectivization.mk_eq_mk_iff']
      exact ⟨cos (arctan t), Prod.ext (by simp [← tan_mul_cos hc.ne', mul_comm]) (by simp)⟩
  rw [← smul_inv_smul M z, ← hθ, key hL, key hL']

/-- **A step of finite order**: the chords are equal or cross with an angle that is a multiple of
`1/α`, and the value of the step seen from infinity is the turning. -/
theorem isStep_and_stepValue_eq_turn {L L' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {c c' : ℝ × ℝ}
    (hL : IsReflection L (chordPair c)) (hL' : IsReflection L' (chordPair c'))
    (hc : c.1 < c.2) (hc' : c'.1 < c'.2) {α : ℕ} (hα : 1 ≤ α)
    (hR : ∀ x, (rotate L L')^[α] x = x) :
    IsStep α c c' ∧ stepValue L L' α infinity (chordPair c) (chordPair c') = turn c c' := by
  have hαr : (0 : ℝ) < α := by exact_mod_cast hα
  have habs : ∀ k : ℤ, 0 < k → k < α →
      1 / (α : ℝ) ≤ |((k : ℝ) / α)| ∧ |((k : ℝ) / α)| ≤ 1 - 1 / α := by
    intro k h0 h1
    have h0' : (1 : ℝ) ≤ k := by exact_mod_cast h0
    have h1' : (k : ℝ) ≤ α - 1 := by exact_mod_cast Int.le_sub_one_of_lt h1
    rw [abs_of_pos (by positivity)]
    refine ⟨div_le_div_of_nonneg_right h0' hαr.le, ?_⟩
    rw [le_sub_iff_add_le, ← add_div, div_le_one hαr]
    linarith
  rcases eq_or_ne c c' with rfl | hne
  · refine ⟨Or.inl rfl, ?_⟩
    obtain ⟨x, y⟩ := c
    have hid : ∀ z, rotate L L' z = z := fun z => by
      rw [rotate, ← hL.smul_eq hL' hc, hL.involutive]
    have hzero : ∀ z : Line, pairOrientation z (chordPair (x, y)) (chordPair (x, y)) = 0 := by
      intro z
      simp only [pairOrientation, orientation_self_right,
        orientation_swap12 z (chordPair (x, y)).1 (chordPair (x, y)).2]
      ring
    simp [stepValue, orbitOrientation, hzero, turn_self]
  by_cases hA : Crosses c c'
  · obtain ⟨⟨k, h0, h1, hk⟩, hv⟩ := stepValue_of_crosses hL hL' hA hα hR
    exact ⟨Or.inr ⟨Or.inl hA, hk ▸ habs k h0 h1⟩, hv⟩
  by_cases hB : Crosses c' c
  · obtain ⟨⟨k, h0, h1, hk⟩, hv⟩ := stepValue_of_crosses_swap hL hL' hB hα hR
    exact ⟨Or.inr ⟨Or.inr hB, by rw [hk, abs_neg]; exact habs k h0 h1⟩, hv⟩
  exfalso
  simp only [Crosses, not_and, not_lt] at hA hB
  have hR' := rotate_iterate_swap hL.involutive hR
  have case1 : c.2 ≤ c'.1 ∨ c.1 ≤ c'.1 ∧ c'.2 ≤ c.2 →
      False := fun h => by
    obtain ⟨z, hz⟩ := not_periodic_of_nested hL hL' hc hc' hne h hα
    exact hz (hR z)
  have case2 : c'.2 ≤ c.1 ∨ c'.1 ≤ c.1 ∧ c.2 ≤ c'.2 → False := fun h => by
    obtain ⟨z, hz⟩ := not_periodic_of_nested hL' hL hc' hc hne.symm h hα
    exact hz (hR' z)
  rcases lt_trichotomy c.1 c'.1 with h | h | h
  · rcases lt_or_ge c'.1 c.2 with h' | h'
    · exact case1 (Or.inr ⟨h.le, hA h h'⟩)
    · exact case1 (Or.inl h')
  · rcases le_total c'.2 c.2 with h' | h'
    · exact case1 (Or.inr ⟨h.le, h'⟩)
    · exact case2 (Or.inr ⟨h.ge, h'⟩)
  · rcases lt_or_ge c.1 c'.2 with h' | h'
    · exact case2 (Or.inr ⟨h.le, hB h h'⟩)
    · exact case2 (Or.inl h')

end FibredBoundary

end
