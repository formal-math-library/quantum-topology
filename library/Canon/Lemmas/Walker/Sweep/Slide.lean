/-
The common characters of a handlebody and the bent sides slide along a one-parameter group.
-/
import Canon.Lemmas.Walker.CorrectionSum.Handle
import Canon.Lemmas.Walker.Sweep.Angle

/-!
# The characters along the sweep

A handlebody with the words `u` and the bent sides have common characters.  At time `0` they are the
characters with the slope `σ + τ` on the handle `j`.  They slide along the one-parameter group
`handleLine u s j`.

## Main result

* `ComparisonTheorems.Walker.Sweep.exists_slide_bend`: the characters slide with the bent sides.
-/

open Casson.IsCassonOrientation Real Set Filter Function Topology

noncomputable section

namespace ComparisonTheorems.Walker

variable {δ e t θ p q y T : ℝ}

/-! ### Lines of positive slope -/

namespace MovingArc

variable {X : Type*} [TopologicalSpace X] {a b : X → ℝ → ℝ} (h : MovingArc a b) {x : X} {η T' : ℝ}
include h

/-- The line of positive slope through a point of the antidiagonal meets the arc once. -/
theorem slide_unique (hp : 0 < p) (hq : 0 < q) (hθ : θ ∈ Icc (-(1 / 2)) (1 / 2))
    (hη : η ∈ Icc (-(1 / 2)) (1 / 2)) (h₁ : a x θ = y + p * T) (h₂ : b x θ = y - q * T)
    (h₁' : a x η = y + p * T') (h₂' : b x η = y - q * T') : T = T' := by
  have h3 : θ = η := (h.strictMonoOn hp hq x).injOn hθ hη (by
    simp only [h₁, h₂, h₁', h₂']
    ring)
  rw [h3, h₁'] at h₁
  exact mul_left_cancel₀ hp.ne' (by linarith)

/-- A character stays where it is, or its two values are never both `1` or `-1`. -/
theorem slide_eq_zero_or (hp : 0 < p) (hq : 0 < q) (hy : -(1 / 2) < y)
    (hθ : θ ∈ Icc (-(1 / 2)) (1 / 2)) (h₁ : a x θ = y + p * T) (h₂ : b x θ = y - q * T) :
    y = 0 ∨ y = 1 / 2 ∨ Circle.exp (2 * π * a x θ) ^ 2 ≠ 1 ∨
      Circle.exp (2 * π * b x θ) ^ 2 ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hy0, hy1, ha, hb⟩ := hcon
  have key : ∀ c ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Circle.exp (2 * π * c) ^ 2 = 1 →
      c = 0 ∨ c = 1 / 2 ∨ c = -(1 / 2) := by
    intro c hc h3
    rw [← Circle.exp_nsmul, Circle.exp_eq_one] at h3
    obtain ⟨n, hn⟩ := h3
    have h4 : 2 * c = n := by
      have := pi_pos
      rw [nsmul_eq_mul] at hn
      push_cast at hn
      exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    have h5 : (-2 : ℝ) < n := by linarith [hc.1]
    have h6 : (n : ℝ) < 2 := by linarith [hc.2]
    have h7 : -2 < n := by exact_mod_cast h5
    have h8 : n < 2 := by exact_mod_cast h6
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · right; right
      push_cast at h4
      linarith
    · left
      push_cast at h4
      linarith
    · right; left
      push_cast at h4
      linarith
  obtain ⟨ha', hb'⟩ := h.mem_Icc (t := x) hθ
  have hpq : 0 < p + q := by positivity
  have hsum : (p + q) * y = q * a x θ + p * b x θ := by
    rw [h₁, h₂]
    ring
  have h3 : ∀ c, a x θ = c → b x θ = c → y = c := fun c h3 h4 =>
    mul_left_cancel₀ hpq.ne' (by rw [hsum, h3, h4]; ring)
  have n1 : a x θ = -(1 / 2) → b x θ < 0 := fun h4 => by
    have := h.pos_snd x (-θ) (by rw [h.neg_fst, h4, neg_neg])
    rw [h.neg_snd] at this
    linarith
  have n2 : b x θ = -(1 / 2) → a x θ < 0 := fun h4 => by
    have := h.pos_fst x (-θ) (by rw [h.neg_snd, h4, neg_neg])
    rw [h.neg_fst] at this
    linarith
  have p1 := h.pos_snd x θ
  have p2 := h.pos_fst x θ
  rcases key _ ha' ha with e1 | e1 | e1 <;> rcases key _ hb' hb with e2 | e2 | e2
  · exact hy0 (h3 0 e1 e2)
  · linarith [p2 e2]
  · linarith [n2 e2]
  · linarith [p1 e1]
  · exact hy1 (h3 _ e1 e2)
  · linarith [p1 e1]
  · linarith [n1 e1]
  · linarith [n1 e1]
  · exact hy.ne' (h3 _ e1 e2)

end MovingArc

namespace Sweep

/-- At time `0` the angles are those at the start. -/
theorem bendAngle_time_zero (δ e θ : ℝ) : bendAngle δ e 0 θ = θ := by
  simp [bendAngle, bendTime, slideAngle]

/-! ### Sliding -/

section Slide

variable {g : ℕ} {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ} {j : Fin g} {σ τ : ℤ × ℤ}
  (hσ : 0 < slopeDet u (update s j σ)) (hτ : 0 < slopeDet u (update s j τ))
  (hp : slopeDet u (update s j σ) = p) (hq : slopeDet u (update s j τ) = q)
include hσ hτ hp hq

/-- **The characters slide with the bent sides.**  A character `χ` of slope `σ + τ` slides along the
one-parameter group with the time `T χ`, over the point with the turn `θ χ` of the bent side. -/
theorem exists_slide_bend (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1)
    {ε : FreeGroup (Fin (2 * g)) →* Circle} (hε : ε ∈ handleCharacters u s j) (hε2 : ε * ε = 1)
    (hεσ : slopeValue j σ ε = -1) :
    ∃ θ T : (FreeGroup (Fin (2 * g)) →* Circle) → C(ℝ, ℝ),
      (∀ χ ∈ slopeCharacters u (update s j (σ + τ)), ∀ t, θ χ t ∈ Icc (-(1 / 2)) (1 / 2) ∧
        bendAngle δ e t (2 * π * θ χ t) / (2 * π) = turn (slopeValue j σ χ) + p * T χ t ∧
        bendAngle δ (-e) t (2 * π * θ χ t) / (2 * π) = turn (slopeValue j σ χ) - q * T χ t) ∧
      (∀ t, BijOn (fun χ => χ * character (T χ t • handleLine u s j))
        (slopeCharacters u (update s j (σ + τ)))
        {χ | χ ∈ handleCharacters u s j ∧ ∃ θ ∈ Icc (-(1 / 2)) (1 / 2),
          slopeValue j σ χ = Circle.exp (2 * π * (bendAngle δ e t (2 * π * θ) / (2 * π))) ∧
          slopeValue j τ χ =
            Circle.exp (2 * π * -(bendAngle δ (-e) t (2 * π * θ) / (2 * π)))}) ∧
      ∀ χ ∈ slopeCharacters u (update s j (σ + τ)), T χ 0 = 0 ∧ (∀ t, T χ⁻¹ t = -T χ t) ∧
        ((∀ t γ, (χ * character (T χ t • handleLine u s j)) γ ^ 2 = 1) ∨
          ∀ t, ∃ γ, (χ * character (T χ t • handleLine u s j)) γ ^ 2 ≠ 1) := by
  classical
  have hS := slideData_handle hσ hτ (ε := ⟨ε, hε⟩) (Subtype.ext hε2) hεσ
  rw [hp, hq] at hS
  have harc := movingArc_bend hδ hδ' he
  obtain ⟨θ, T, h1, h2⟩ := harc.exists_slide hS
  have hset : slopeCharacters u (update s j (σ + τ)) = Subtype.val ''
      {χ : handleCharacters u s j | (slopeValue j σ).comp (Subgroup.subtype _) χ *
        (slopeValue j τ).comp (Subgroup.subtype _) χ = 1} := by
    rw [slopeCharacters_update, slopeValue_add]
    rfl
  refine ⟨fun χ => if h : χ ∈ handleCharacters u s j then θ ⟨χ, h⟩ else 0,
    fun χ => if h : χ ∈ handleCharacters u s j then T ⟨χ, h⟩ else 0, ?_, fun t => ?_, ?_⟩
  · rw [hset]
    rintro _ ⟨⟨χ, hχ⟩, -, rfl⟩ t
    simp only [hχ, dif_pos]
    exact h1 ⟨χ, hχ⟩ t
  · rw [hset]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨χ, hχ⟩, hχ', rfl⟩
      obtain ⟨η, hη, e1, e2⟩ := (h2 t).mapsTo hχ'
      simp only [hχ, dif_pos]
      rw [MonoidHom.comp_apply] at e1 e2
      refine ⟨mul_mem hχ (character_handleLine_mem _), η, hη, ?_, ?_⟩
      · exact e1
      · exact e2
    · rintro _ ⟨⟨χ, hχ⟩, hχ', rfl⟩ _ ⟨⟨ψ, hψ⟩, hψ', rfl⟩ h
      simp only [hχ, hψ, dif_pos] at h
      exact congrArg _ ((h2 t).injOn hχ' hψ' (Subtype.ext h))
    · rintro χ ⟨hχ, h⟩
      obtain ⟨⟨ψ, hψ⟩, hψ', h3⟩ := (h2 t).surjOn (a := ⟨χ, hχ⟩) h
      refine ⟨ψ, ⟨_, hψ', rfl⟩, ?_⟩
      simp only [hψ, dif_pos]
      exact congrArg Subtype.val h3
  · rw [hset]
    rintro _ ⟨⟨χ, hχ⟩, hχ1, rfl⟩
    have hχ' : χ⁻¹ ∈ handleCharacters u s j := inv_mem hχ
    simp only [hχ, hχ', dif_pos]
    have h0 := hS.left_pos
    have h0' := hS.right_pos
    have hends : ∀ e t y, y = 0 ∨ y = 1 / 2 → bendAngle δ e t (2 * π * y) / (2 * π) = y := by
      rintro e t y (rfl | rfl)
      · rw [mul_zero, bendAngle_zero, zero_div]
      · rw [show 2 * π * (1 / 2) = π by ring, bendAngle_pi]
        field_simp
    -- a character does not move if its value is `1` or `-1`
    have hfix : ∀ (ψ : handleCharacters u s j) t, turn (slopeValue j σ ψ) = 0 ∨
        turn (slopeValue j σ ψ) = 1 / 2 → T ψ t = 0 := by
      intro ψ t hψ
      obtain ⟨e1, e2, e3⟩ := h1 ψ t
      refine harc.slide_unique (x := t) (η := turn (slopeValue j σ ψ)) (T' := 0) h0 h0' e1 ?_ e2 e3
        ((hends e t _ hψ).trans (by simp)) ((hends (-e) t _ hψ).trans (by simp))
      rcases hψ with h | h <;> rw [h] <;> constructor <;> norm_num
    refine ⟨?_, fun t => ?_, ?_⟩
    · obtain ⟨-, e2, e3⟩ := h1 ⟨χ, hχ⟩ 0
      rw [bendAngle_time_zero] at e2 e3
      have e4 : (p + q) * T ⟨χ, hχ⟩ 0 = 0 := by linarith
      exact (mul_eq_zero.1 e4).resolve_left (by positivity)
    · by_cases h3 : slopeValue j σ χ = -1
      · have h4 : slopeValue j σ χ⁻¹ = -1 := by rw [map_inv, h3, inv_neg, inv_one]
        rw [hfix ⟨χ, hχ⟩ t (.inr (by rw [h3, turn_neg_one])),
          hfix ⟨χ⁻¹, hχ'⟩ t (.inr (by rw [h4, turn_neg_one])), neg_zero]
      · obtain ⟨e1, e2, e3⟩ := h1 ⟨χ, hχ⟩ t
        obtain ⟨e1', e2', e3'⟩ := h1 ⟨χ⁻¹, hχ'⟩ t
        have h4 : turn (slopeValue j σ χ⁻¹) = -turn (slopeValue j σ χ) := by
          rw [map_inv, turn_inv h3]
        have e4 := harc.neg_fst t (θ ⟨χ, hχ⟩ t)
        have e5 := harc.neg_snd t (θ ⟨χ, hχ⟩ t)
        simp only [e2, e3] at e4 e5
        refine harc.slide_unique (x := t) (η := -θ ⟨χ, hχ⟩ t) h0 h0' e1'
          ⟨by linarith [e1.2], by linarith [e1.1]⟩ e2' e3' (e4.trans ?_) (e5.trans ?_)
        · simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, h4]
          ring
        · simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, h4]
          ring
    · by_cases h3 : turn (slopeValue j σ χ) = 0 ∨ turn (slopeValue j σ χ) = 1 / 2
      · have h4 : ∀ t, χ * character (T ⟨χ, hχ⟩ t • handleLine u s j) = χ := fun t => by
          rw [hfix ⟨χ, hχ⟩ t h3]
          exact (congrArg (χ * ·) (congrArg Subtype.val hS.zero)).trans (mul_one χ)
        simp only [h4, forall_const]
        exact (em _).imp id not_forall.1
      · refine .inr fun t => ?_
        obtain ⟨e1, e2, e3⟩ := h1 ⟨χ, hχ⟩ t
        by_contra hcon
        push Not at hcon
        have h4 : ∀ c, slopeValue j c (χ * character (T ⟨χ, hχ⟩ t • handleLine u s j)) ^ 2 = 1 :=
          fun c => by
            rw [slopeValue_apply, mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm,
              zpow_comm _ c.1, zpow_natCast, zpow_natCast, hcon, hcon, one_zpow, one_zpow, one_mul]
        have h5 : slopeValue j σ (χ * character (T ⟨χ, hχ⟩ t • handleLine u s j)) =
            Circle.exp (2 * π * (bendAngle δ e t (2 * π * θ ⟨χ, hχ⟩ t) / (2 * π))) := by
          rw [e2]
          exact hS.left_mul ⟨χ, hχ⟩ (T ⟨χ, hχ⟩ t)
        have h6 : slopeValue j τ (χ * character (T ⟨χ, hχ⟩ t • handleLine u s j)) =
            (Circle.exp (2 * π * (bendAngle δ (-e) t (2 * π * θ ⟨χ, hχ⟩ t) / (2 * π))))⁻¹ := by
          have h7 : slopeValue j σ χ * slopeValue j τ χ = 1 := hχ1
          have h8 : slopeValue j τ (character (T ⟨χ, hχ⟩ t • handleLine u s j)) =
            Circle.exp (2 * π * (q * T ⟨χ, hχ⟩ t)) := hS.right _
          rw [map_mul, h8, eq_inv_of_mul_eq_one_right h7, e3, mul_sub, Circle.exp_sub, inv_div]
          exact (congrArg (·⁻¹ * _) (exp_turn (slopeValue j σ χ)).symm).trans (mul_comm _ _)
        rw [not_or] at h3
        rcases harc.slide_eq_zero_or h0 h0' (neg_half_lt_turn _) e1 e2 e3 with h | h | h | h
        · exact h3.1 h
        · exact h3.2 h
        · exact h (h5 ▸ h4 σ)
        · refine h ?_
          rw [← inv_inj, ← inv_pow, ← h6, h4, inv_one]

end Slide

end Sweep

end ComparisonTheorems.Walker
