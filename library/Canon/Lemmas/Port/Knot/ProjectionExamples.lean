import Canon.Lemmas.Port.Knot.DiagramExamples
import Canon.Lemmas.Port.Knot.ExampleCurves
import Canon.Lemmas.Port.Knot.ProjectionBasic

/-!
# Diagrams of explicit links

The standard unlink projects to free circles, an unknot over a figure-eight curve to a curl of
either sign, and a Hopf link of two ellipses to the closure of the braid `σ₁²`.
-/

noncomputable section

open scoped ContDiff Real

namespace Port.KnotExample

lemma two_pi_half : 2 * π * 2⁻¹ = π := by ring

lemma curlKnot_isGeneric : curlKnot.IsGeneric := by
  have hi : ∀ i : Fin curlKnot.numComponents, i = ⟨0, Nat.zero_lt_one⟩ :=
    fun i => Fin.ext (Nat.lt_one_iff.1 i.2)
  have key : ∀ p q : Fin curlKnot.numComponents × ℝ,
      p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
      curlKnot.shadow p.1 p.2 = curlKnot.shadow q.1 q.2 →
      p = q ∨ p.2 = 0 ∧ q.2 = 1 / 2 ∨ p.2 = 1 / 2 ∧ q.2 = 0 := by
    intro p q hp hq h
    simp only [Link.shadow, curlKnot, curlCurve, Prod.mk.injEq] at h
    rcases curl_shadow_eq hp hq (by simpa using h.1) (by simpa using h.2) with e | e | e
    · exact Or.inl (Prod.ext ((hi _).trans (hi _).symm) e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  refine ⟨fun i t h => ?_, fun p q r hp hq hr h₁ h₂ => ?_, fun p q hp hq hne h => ?_⟩
  · have h' := (deriv_curl_shadow t).symm.trans h
    simp [Real.pi_ne_zero, Real.cos_two_mul] at h'
    obtain ⟨h₁, h₂⟩ := h'
    rw [h₂] at h₁
    norm_num at h₁
  · rcases key p q hp hq h₁ with e | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl e
    all_goals
      rcases key p r hp hr h₂ with e | ⟨a', b'⟩ | ⟨a', b'⟩
      · exact Or.inr (Or.inl e)
      all_goals
        first
        | exact Or.inr (Or.inr (Prod.ext ((hi _).trans (hi _).symm) (b.trans b'.symm)))
        | (exfalso; linarith)
  · rcases key p q hp hq h with e | ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd e hne
    all_goals
      rw [show deriv (curlKnot.shadow p.1) p.2 = _ from deriv_curl_shadow _,
        show deriv (curlKnot.shadow q.1) q.2 = _ from deriv_curl_shadow _, a, b]
      simp [Link.planeCross, two_pi_half]
      intro h'
      nlinarith [mul_pos Real.pi_pos Real.pi_pos]

lemma curl_isDoublePoint {p : Fin curlKnot.numComponents × ℝ}
    (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) : curlKnot.IsDoublePoint p ↔ p.2 = 0 ∨ p.2 = 1 / 2 := by
  constructor
  · rintro ⟨q, hq, hne, h⟩
    simp only [Link.shadow, curlKnot, curlCurve, Prod.mk.injEq] at h
    rcases curl_shadow_eq hp hq (by simpa using h.1.symm) (by simpa using h.2.symm)
      with e | ⟨e, -⟩ | ⟨e, -⟩
    · refine absurd ⟨?_, 0, by simp [e]⟩ hne
      exact Fin.ext ((Nat.lt_one_iff.1 q.1.2).trans (Nat.lt_one_iff.1 p.1.2).symm)
    · exact Or.inl e
    · exact Or.inr e
  · intro h
    refine ⟨(p.1, if p.2 = 0 then 1 / 2 else 0), by split <;> norm_num, ?_, ?_⟩
    · rintro ⟨-, k, hk⟩
      rcases h with h | h <;> simp [h] at hk
      · have : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 this
        omega
      · have : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
        have := Int.cast_inj.1 this
        omega
    · rcases h with h | h <;>
        simp [Link.shadow, curlKnot, curlCurve, h,
          two_pi_half]

lemma unlink_not_isDoublePoint (n : ℕ) (p : Fin (Link.unlink n).numComponents × ℝ) :
    ¬ (Link.unlink n).IsDoublePoint p := by
  rintro ⟨q, -, hne, h⟩
  refine hne ?_
  obtain ⟨hi, k, hk⟩ := (Link.unlink n).eq_imp q.1 p.1 q.2 p.2 (by
    simp [Link.shadow, Link.unlink, Link.unitCircleAt] at h
    ext j
    fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, h.1, h.2])
  exact ⟨hi, k, hk⟩

lemma unlink_isGeneric (n : ℕ) : (Link.unlink n).IsGeneric := by
  refine ⟨fun i t h => ?_, fun p q r hp hq _ h _ => ?_, fun p q hp hq hne h => ?_⟩
  · have e : deriv ((Link.unlink n).shadow i) t =
        (-(2 * π) * Real.sin (2 * π * t), 2 * π * Real.cos (2 * π * t)) := by
      rw [← deriv_circle_shadow (3 * (i : ℕ)) 0 (fun _ => 0) t]
      refine congrArg (fun f => deriv f t) (funext fun u => ?_)
      simp [Link.shadow, Link.unlink, Link.unitCircleAt, overCircle]
    rw [e] at h
    simp [Real.pi_ne_zero] at h
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    simp_all
  · by_contra hne
    push Not at hne
    exact unlink_not_isDoublePoint n p ⟨q, hq, fun ⟨e, k, hk⟩ =>
      hne.1 (Prod.ext e.symm (eq_of_eq_add_int hq hp hk)), h.symm⟩
  · exact absurd ⟨q, hq, fun ⟨e, k, hk⟩ =>
      hne (Prod.ext e.symm (eq_of_eq_add_int hq hp hk)), h.symm⟩ (unlink_not_isDoublePoint n p)

lemma circles_isProjectionOf_unlink (n : ℕ) :
    (LinkDiagram.circles n).IsProjectionOf (Link.unlink n) :=
  ⟨unlink_isGeneric n, fun x => x.1.elim0, fun x => x.1.elim0,
    fun p => ⟨fun ⟨x, _⟩ => x.1.elim0, fun h => absurd h.2 (unlink_not_isDoublePoint n p)⟩,
    fun c => c.elim0, fun c => c.elim0, by
      show n = _
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0)]
      simp [Link.unlink]⟩

end Port.KnotExample
