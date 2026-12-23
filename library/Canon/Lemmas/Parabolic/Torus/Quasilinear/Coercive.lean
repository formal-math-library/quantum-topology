/-
Coercivity of the principal part and reduction of the energy to single derivatives.
-/
import Canon.Lemmas.Parabolic.Torus.FieldJet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coercivity and the energy sums

* `Parabolic.ip_le_of_forall`: a bound of `∫ ∂^l f ∂^l h` for every derivative of order at most
  `k` gives a bound of `ip k f h` by the dissipation.
* `Parabolic.QuasilinearSystem.IsAdmissible.exists_coercive`: the principal part is uniformly positive
  definite for bounded times and values.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The dissipation is non-negative. -/
theorem fieldSob_nonneg (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) (k : ℕ) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ fieldSob X k f := by
  induction k generalizing f with
  | zero => exact Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _
  | succ k ih =>
    exact add_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun x => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => ih _)

/-- The number of derivatives summed in an energy of order `k`. -/
def wordCount (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + d * wordCount d k

/-- A bound of `∫ ∂^l f ∂^l h` for every derivative of order at most `k` by minus the dissipation
of that derivative, up to a constant, gives the bound of `ip k f h`. -/
theorem ip_le_of_forall (X : Fin L → (Fin d → ℝ) → Fin d → ℝ) {c B : ℝ} :
    ∀ (k : ℕ) (f h : (Fin d → ℝ) → ℝ),
      (∀ l : List (Fin d), l.length ≤ k →
        ∫ x in cube d, pdl l f x * pdl l h x ≤
          -c * ∑ a, (∫ x in cube d, alongField (X a) (pdl l f) x ^ 2) + B) →
      ip k f h ≤ -c * fieldSob X k f + wordCount d k * B := by
  intro k
  induction k with
  | zero =>
    intro f h H
    simpa [ip, fieldSob, wordCount] using H [] (by simp)
  | succ k ih =>
    intro f h H
    have h0 : ∫ x in cube d, f x * h x ≤
        -c * ∑ a, (∫ x in cube d, alongField (X a) f x ^ 2) + B := H [] (by simp)
    have hs : ∀ i, ip k (pd i f) (pd i h) ≤ -c * fieldSob X k (pd i f) + wordCount d k * B := by
      intro i
      refine ih _ _ fun l hl => ?_
      have e : ∀ q, pdl (l ++ [i]) q = pdl l (pd i q) := fun q => by rw [pdl_append]; rfl
      have := H (l ++ [i]) (by simp; omega)
      rwa [e, e] at this
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    simp only [ip, fieldSob, wordCount, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    nlinarith

/-- On a compact set of times and values the principal part is uniformly positive definite. -/
theorem QuasilinearSystem.IsAdmissible.exists_coercive {S : QuasilinearSystem d m L} (hS : S.IsAdmissible) (τ R : ℝ) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) τ, ∀ x (u : Fin m → ℝ), ‖u‖ ≤ R → ∀ ξ : Fin L → ℝ,
      c * ∑ a, ξ a ^ 2 ≤ ∑ a, ∑ b, S.A t x u a b * ξ a * ξ b := by
  classical
  set K : Set (ℝ × (Fin d → ℝ) × (Fin m → ℝ) × (Fin L → ℝ)) :=
    Icc 0 τ ×ˢ cube d ×ˢ Metric.closedBall 0 R ×ˢ {ξ | ∑ a, ξ a ^ 2 = 1} with hK
  set Q : ℝ × (Fin d → ℝ) × (Fin m → ℝ) × (Fin L → ℝ) → ℝ :=
    fun z => ∑ a, ∑ b, S.A z.1 z.2.1 z.2.2.1 a b * z.2.2.2 a * z.2.2.2 b with hQ
  have hsphere : IsCompact {ξ : Fin L → ℝ | ∑ a, ξ a ^ 2 = 1} := by
    refine (isCompact_Icc (a := (-1 : Fin L → ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun ξ hξ => ?_
    have hb : ∀ a, |ξ a| ≤ 1 := fun a => abs_le_one_iff_mul_self_le_one.2 <| by
      have := Finset.single_le_sum (f := fun b => ξ b ^ 2) (fun b _ => sq_nonneg _)
        (Finset.mem_univ a)
      simp only [show ∑ b, ξ b ^ 2 = 1 from hξ] at this
      nlinarith
    exact ⟨fun a => (abs_le.1 (hb a)).1, fun a => (abs_le.1 (hb a)).2⟩
  have hKc : IsCompact K :=
    isCompact_Icc.prod (isCompact_cube.prod ((isCompact_closedBall _ _).prod hsphere))
  have hQc : Continuous Q := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    refine (Continuous.mul ?_ (by fun_prop)).mul (by fun_prop)
    exact (hS.contDiff_A a b).continuous.comp
      (by fun_prop : Continuous fun z : ℝ × (Fin d → ℝ) × (Fin m → ℝ) × (Fin L → ℝ) =>
        (z.1, z.2.1, z.2.2.1))
  obtain ⟨c, hc, hmin⟩ : ∃ c > 0, ∀ z ∈ K, c ≤ Q z := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z, hz, hz'⟩ := hKc.exists_isMinOn h hQc.continuousOn
    refine ⟨Q z, hS.pos_A _ _ _ _ ?_, fun w hw => hz' hw⟩
    rintro h0
    have : ∑ a, z.2.2.2 a ^ 2 = 1 := hz.2.2.2
    simp [h0] at this
  refine ⟨c, hc, fun t ht x u hu ξ => ?_⟩
  rcases (Finset.sum_nonneg fun a _ => sq_nonneg (ξ a) : 0 ≤ ∑ a, ξ a ^ 2).eq_or_lt with h0 | h0
  · have hz : ξ = 0 := funext fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (ξ b)).1 h0.symm a
        (Finset.mem_univ a)
      simpa using this
    simp [hz]
  obtain ⟨y, hy, hyx⟩ := IsPeriodic.exists_mem_cube
    (f := fun y => ∑ a, ∑ b, S.A t y u a b * ξ a * ξ b)
    (fun y p => by simp only [hS.periodic_A]) x
  set r := Real.sqrt (∑ a, ξ a ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h0
  have hr2 : r ^ 2 = ∑ a, ξ a ^ 2 := Real.sq_sqrt h0.le
  have hmem : (t, y, u, fun a => ξ a / r) ∈ K :=
    ⟨ht, hy, mem_closedBall_zero_iff.2 hu, by
      simp only [mem_ofPred_eq, div_pow, ← Finset.sum_div, hr2, div_self h0.ne']⟩
  have h := hmin _ hmem
  simp only [hQ] at h
  rw [hyx]
  have e : ∑ a, ∑ b, S.A t y u a b * (ξ a / r) * (ξ b / r) =
      (∑ a, ∑ b, S.A t y u a b * ξ a * ξ b) / r ^ 2 := by
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by field_simp
  rw [e, le_div_iff₀ (pow_pos hr0 2), hr2] at h
  exact h

end Parabolic
