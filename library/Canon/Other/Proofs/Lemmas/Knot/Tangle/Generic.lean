import Canon.Other.Proofs.Knot.Tangle.Generic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Examples

/-!
# Tangles with generic projections

The vertical tangle, the bulge and the strand with one curl have generic projections, the stalled
strand has not; isotopy of diagrams is symmetrical.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace Tangle

lemma deriv_shadow {n m : ℕ} (T : Tangle n m) (c : T.Component) (t : ℝ) :
    deriv (T.shadow c) t = (deriv (T.curve c) t 0, deriv (T.curve c) t 2) := by
  have hd : DifferentiableAt ℝ (T.curve c) t := by
    rcases c with i | i
    · exact (T.contDiff_arc i).differentiable (by simp) t
    · exact (T.contDiff_circle i).differentiable (by simp) t
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    hd.hasDerivAt).prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt)).deriv

theorem vertical_isGeneric (n : ℕ) : (vertical n).IsGeneric := by
  have inj : ∀ p q : (vertical n).Component × ℝ,
      (vertical n).Meets p q → p = q := by
    rintro ⟨a | a, u⟩ ⟨b | b, v⟩ h
    · change ((vertical n).arc a u 0, (vertical n).arc a u 2) =
        ((vertical n).arc b v 0, (vertical n).arc b v 2) at h
      simp [vertical] at h
      exact Prod.ext (congrArg Sum.inl (Fin.ext h.1)) h.2
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  refine ⟨fun c t _ => ?_, fun p q r _ _ _ h _ => Or.inl (inj p q h),
    fun p q _ _ hne h => absurd (inj p q h) hne⟩
  rcases c with i | i
  · intro h0
    rw [deriv_shadow] at h0
    have h2 := (Prod.ext_iff.1 h0).2
    have hd := ((vertical n).contDiff_arc i).differentiable (by simp) t
    change deriv ((vertical n).arc i) t 2 = 0 at h2
    rw [← deriv_coord hd] at h2
    simp [vertical] at h2
  · exact i.elim0

theorem bulge_isGeneric (a : ℝ) : (bulge a).IsGeneric := by
  have inj : ∀ p q : (bulge a).Component × ℝ, (bulge a).Meets p q → p = q := by
    rintro ⟨i | i, u⟩ ⟨j | j, v⟩ h
    · change ((bulge a).arc i u 0, (bulge a).arc i u 2) =
        ((bulge a).arc j v 0, (bulge a).arc j v 2) at h
      exact Prod.ext (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i j)) (by
        simpa [bulge, ofArc] using congrArg Prod.snd h)
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  refine ⟨fun c t _ => ?_, fun p q r _ _ _ h _ => Or.inl (inj p q h),
    fun p q _ _ hne h => absurd (inj p q h) hne⟩
  rcases c with i | i
  · intro h0
    rw [deriv_shadow] at h0
    have h2 := (Prod.ext_iff.1 h0).2
    have hd := ((bulge a).contDiff_arc i).differentiable (by simp) t
    change deriv ((bulge a).arc i) t 2 = 0 at h2
    rw [← deriv_coord hd] at h2
    simp [bulge, ofArc] at h2
  · exact i.elim0

lemma curl_velocity (s : ℝ) (hs : s ≠ 0) (c : (curl s hs).Component) (t : ℝ) :
    deriv ((curl s hs).shadow c) t =
      (deriv tangleBump (t - 1 / 2) / 8, deriv curlHeight (t - 1 / 2)) := by
  rcases c with i | i
  · rw [deriv_shadow]
    change (deriv (curlCurve s) t 0, deriv (curlCurve s) t 2) = _
    have hd := (contDiff_curlCurve s).differentiable (by simp) t
    rw [← deriv_coord hd, ← deriv_coord hd, deriv_curlCurve_x, deriv_curlCurve_z]
  · exact i.elim0

lemma curl_meets (s : ℝ) (hs : s ≠ 0) {p q : (curl s hs).Component × ℝ}
    (h : (curl s hs).Meets p q) :
    p = q ∨ (q.1 = p.1 ∧ q.2 - 1 / 2 = -(p.2 - 1 / 2) ∧ p.2 - 1 / 2 ≠ 0 ∧
      tangleBump (p.2 - 1 / 2) = 1 / 2) := by
  obtain ⟨a | a, u⟩ := p
  · obtain ⟨b | b, v⟩ := q
    · have hb : a = b := Subsingleton.elim (α := Fin 1) a b
      subst hb
      have h' : (curlCurve s u 0, curlCurve s u 2) =
          (curlCurve s v 0, curlCurve s v 2) := h
      simp only [Prod.mk.injEq, curlCurve, Matrix.cons_val, add_right_inj] at h'
      rcases curl_shadow_inj (by linarith [h'.1]) h'.2 with e | ⟨e, e0, ehalf⟩
      · exact Or.inl (Prod.ext rfl (by linarith))
      · exact Or.inr ⟨rfl, e, e0, ehalf⟩
    · exact b.elim0
  · exact a.elim0

theorem curl_isGeneric (s : ℝ) (hs : s ≠ 0) : (curl s hs).IsGeneric := by
  refine ⟨fun c t _ => ?_, fun p q r _ _ _ hpq hpr => ?_, fun p q _ _ hne h => ?_⟩
  · rw [curl_velocity]
    intro h0
    rw [Prod.mk_eq_zero] at h0
    rcases curl_velocity_ne_zero (t - 1 / 2) with h | h
    · exact h (by linarith [h0.1])
    · exact h h0.2
  · rcases curl_meets s hs hpq with h | ⟨e1, e2, -⟩
    · exact Or.inl h
    · rcases curl_meets s hs hpr with h | ⟨f1, f2, -⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Prod.ext (e1.trans f1.symm) (by linarith)))
  · rcases curl_meets s hs h with e | ⟨-, e, e0, ehalf⟩
    · exact absurd e hne
    · rw [curl_velocity, curl_velocity, e]
      have habs : |p.2 - 1 / 2| < 1 / 4 := by
        by_contra hn
        rw [tangleBump_eq_zero (not_lt.1 hn)] at ehalf
        norm_num at ehalf
      have hx := deriv_tangleBump_ne_zero habs e0
      set u := p.2 - 1 / 2
      simp only [(hasDerivAt_curlHeight _).deriv, tangleBump_neg, deriv_tangleBump_neg, ehalf]
      intro h0
      apply mul_ne_zero (mul_ne_zero (show (-1 / 2 : ℝ) ≠ 0 by norm_num) e0) (mul_ne_zero hx hx)
      linear_combination h0

/-- Isotopy of diagrams is symmetrical. -/
theorem isDiagramIsotopic_symm {n m : ℕ} {T T' : Tangle n m} (h : T.IsDiagramIsotopic T') :
    T'.IsDiagramIsotopic T := by
  obtain ⟨F, a, c, ea, ec, ha, hc, hg, h₀, h₁⟩ := h
  have hflip : Continuous fun p : ℝ × ℝ => (1 - p.1, p.2) := by fun_prop
  refine ⟨fun s => F (1 - s), a, c, fun s => ea (1 - s), fun s => ec (1 - s), fun i => ?_,
    fun i => ?_, fun s hs => hg _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simpa using h₁,
    by simpa using h₀⟩
  · exact (ha i).comp hflip.continuousOn fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  · exact (hc i).comp hflip.continuousOn fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

/-- An injective projection with a stationary point is not generic. -/
theorem stall_not_isGeneric : ¬ stall.IsGeneric := by
  intro h
  refine h.immersed (Sum.inl (0 : Fin 1)) (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  have hd := contDiff_stallCurve.differentiable (by simp) (1 / 2 : ℝ)
  rw [deriv_shadow]
  change (deriv stallCurve (1 / 2) 0, deriv stallCurve (1 / 2) 2) = 0
  rw [← deriv_coord hd, ← deriv_coord hd, deriv_stallCurve_z]
  simp [stallCurve]

end Tangle

end Canon
