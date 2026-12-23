/-
A bound of the curvature of a standard solution bounds all its derivatives.
-/
import Canon.Lemmas.RicciFlow.Continuation.DerivBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapExhaustion
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ExhaustionMaximum
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.InitialData

/-!
# Derivative bounds of standard solutions

All `|∇ᵏRm|²` of the cap are bounded, so by the argument of Bernstein and the maximum principle
with the logarithmic exhaustion a bound of `|Rm|²` on `[0, τ]` bounds all `|∇ᵏRm|²` there, by
constants of the dimension, `k`, `τ` and that bound alone.

* `Riemannian.IsStandardSolution.exists_derivSq_le_step`: one step of the induction.
* `Riemannian.IsStandardSolution.exists_derivSq_le`: the bounds.
-/

open scoped ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

namespace Riemannian.IsStandardSolution

/-- Bounds of `|∇ⁱRm|²` for `i ≤ k` give one for `k + 1`, uniformly in the standard solution. -/
theorem exists_derivSq_le_step (n k : ℕ) (τ S : ℝ) (hS : 1 ≤ S) :
    ∃ B : ℝ, ∀ (G : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ τ' ≤ τ, τ' < T →
      (∀ i ≤ k, ∀ t ∈ Icc 0 τ', ∀ y, √(Coord.derivSq (G t) i y) ≤ S) →
      ∀ t ∈ Icc 0 τ', ∀ y, Coord.derivSq (G t) (k + 1) y ≤ B := by
  obtain ⟨c, hc, hkey⟩ := Coord.exists_heat_derivSq_le n (k + 1)
  obtain ⟨c', hc', hkey'⟩ := Coord.exists_heat_derivSq_le n k
  set A : ℝ := c * (k + 2) * S ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C₁, hC₁⟩ := StandardCap.exists_derivSq_capCoord_le (n := n) (k + 1)
  set D : ℝ := A + A * (c' * ((k + 1) * S ^ 3)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C₁ + A * S ^ 2 + D * |τ|, fun G T h τ' hτ' hτ hS' t ht y => ?_⟩
  have hI' : (Ico 0 T).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Ico.2 h.pos) (show T / 2 ∈ Ico 0 T from
      ⟨by linarith [h.pos], by linarith [h.pos]⟩) (by linarith [h.pos])
  have hsub : Icc 0 τ' ⊆ Ico 0 T := Icc_subset_Ico_right hτ
  have hm : ∀ s, IsMetricOn (G s) (univ : Set (Coord.Space n)) := h.isFlowOn.isMetricOn
  have hcd : ∀ j, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord.Space n => Coord.derivSq (G p.1) j p.2) (Ico 0 T ×ˢ univ) :=
    fun j => h.isFlowOn.contDiffOn_derivSq ordConnected_Ico hI' j
  have hsmooth : ∀ (s : ℝ) j, ContDiff ℝ ∞ (Coord.derivSq (G s) j) := fun s j =>
    contDiffOn_univ.1 (Coord.contDiffOn_derivSq (hm s) j)
  -- the exhaustion for this solution
  obtain ⟨K₀, hK₀⟩ := h.exists_bound_ricComp hτ 0
  obtain ⟨K₁, hK₁⟩ := h.exists_bound_ricComp hτ 1
  obtain ⟨P, hP⟩ := h.bounded τ' hτ (k + 1)
  obtain ⟨Q, hQ⟩ := h.bounded τ' hτ k
  set f : ℕ → ℝ → Coord.Space n → ℝ := fun j s z => Coord.derivSq (G s) j z with hf
  set v : ℝ → Coord.Space n → ℝ := fun s z =>
    f (k + 1) s z + A * f k s z - (C₁ + A * S ^ 2 + D * s) with hv
  have hd : ∀ s ∈ Ioc 0 τ', ∀ z, ∃ d, HasDerivWithinAt (fun r => v r z) d (Icc 0 s) s ∧
      d ≤ Coord.lap (G s) (v s) z + 0 * v s z := by
    intro s hs z
    have hs' : s ∈ Ico 0 T := hsub (Ioc_subset_Icc_self hs)
    obtain ⟨d₁, hd₁, hle₁⟩ :=
      hkey _ _ _ h.isFlowOn ordConnected_Ico hI' s hs' z (mem_univ z)
    obtain ⟨d₀, hd₀, hle₀⟩ :=
      hkey' _ _ _ h.isFlowOn ordConnected_Ico hI' s hs' z (mem_univ z)
    refine ⟨d₁ + A * d₀ - D, ?_, ?_⟩
    · have hI : Icc 0 s ⊆ Ico 0 T := Icc_subset_Ico_right hs'.2
      exact ((hd₁.mono hI).add ((hd₀.mono hI).const_mul A)).sub
        (((hasDerivWithinAt_id s _).const_mul D).const_add (C₁ + A * S ^ 2) |>.congr_deriv
          (mul_one D))
    have hfS : ∀ i < k + 1, √(f i s z) ≤ S := fun i hi =>
      hS' i (Nat.lt_succ_iff.1 hi) s (Ioc_subset_Icc_self hs) z
    have hf0 : ∀ i, 0 ≤ f i s z := fun i => Coord.compSq_nonneg (hm s) (mem_univ z) _
    have h1 : (∑ i ∈ Finset.range (k + 1 + 1), √(f i s z) * √(f (k + 1 - i) s z)) *
        √(f (k + 1) s z) ≤ (k + 2) * (S ^ 2 * (1 + f (k + 1) s z)) := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => quadTerm_le
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (fun j => f j s z) hS hfS (hf0 _)
          (Nat.succ_pos k)).trans (le_of_eq ?_)
      rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have h0 : (∑ i ∈ Finset.range (k + 1), √(f i s z) * √(f (k - i) s z)) * √(f k s z) ≤
        (k + 1) * S ^ 3 := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ (S ^ 3) fun i hi => ?_).trans (le_of_eq (by simp))
      rw [Finset.mem_range] at hi
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul (hfS i hi) (hfS _ (by omega)) (Real.sqrt_nonneg _)
        (by linarith)) (hfS k (Nat.lt_succ_self k)) (Real.sqrt_nonneg _) (by positivity)
    have hlap : Coord.lap (G s) (v s) z =
        Coord.lap (G s) (f (k + 1) s) z + A * Coord.lap (G s) (f k s) z := by
      have hfA : ContDiffOn ℝ ∞ (A • f k s) univ := ((hsmooth s k).const_smul A).contDiffOn
      have hf1 : ContDiffOn ℝ ∞ (f (k + 1) s) univ := (hsmooth s (k + 1)).contDiffOn
      have hfsum : ContDiffOn ℝ ∞ (f (k + 1) s + A • f k s) univ := hf1.add hfA
      rw [show v s = (f (k + 1) s + A • f k s) -
          (fun _ => C₁ + A * S ^ 2 + D * s) from rfl,
        Coord.lap_sub isOpen_univ hfsum contDiffOn_const (mem_univ z),
        Coord.lap_add isOpen_univ hf1 hfA (mem_univ z),
        Coord.lap_const_smul isOpen_univ (hsmooth s k).contDiffOn (mem_univ z), Coord.lap_const,
        sub_zero]
    have h1' := mul_le_mul_of_nonneg_left h1 hc
    have h0' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hc') hA0
    have hle₀' := mul_le_mul_of_nonneg_left hle₀ hA0
    have hA' : c * ((k + 2) * (S ^ 2 * (1 + f (k + 1) s z))) = A * (1 + f (k + 1) s z) := by
      rw [hA]; ring
    rw [hlap, zero_mul, add_zero, hD]
    simp only [hf] at h1' h0' hA' hle₀' hle₁ hf0 ⊢
    nlinarith [hf0 (k + 1 + 1), mul_nonneg hA0 (hf0 (k + 1))]
  choose! v' hv' hv'le using hd
  have key : v t y ≤ 0 := by
    refine Coord.nonpos_of_exhaustion (B := P + |A * Q| + |C₁ + A * S ^ 2| + |D * τ'|)
      (fun s _ => hm s) StandardCap.contDiff_radius StandardCap.radius_nonneg
      StandardCap.isCompact_radius_le
      (fun s hs z => (le_abs_self _).trans (h.exhaustion_bounds
        (lt_of_lt_of_le hs.1 hs.2) hτ z (fun r hr => hK₀ r hr z)
        (fun r hr => hK₁ r hr z) (Ioc_subset_Icc_self hs)).2) ?_ ?_ ?_
      hv' (fun s hs z _ => hv'le s hs z) ?_ ht y
    · refine ContinuousOn.sub (ContinuousOn.add ?_ (continuousOn_const.mul ?_))
        (continuousOn_const.add (continuousOn_const.mul continuousOn_fst))
      · exact (hcd (k + 1)).continuousOn.mono (prod_mono hsub subset_rfl)
      · exact (hcd k).continuousOn.mono (prod_mono hsub subset_rfl)
    · intro s _
      exact ((hsmooth s _).add (contDiff_const.mul (hsmooth s _))).sub contDiff_const
    · intro s hs z
      have h3 := mul_le_mul_of_nonneg_left (hQ s hs z) hA0
      have h4 : 0 ≤ D * s := mul_nonneg hD0 hs.1
      show f (k + 1) s z + A * f k s z - (C₁ + A * S ^ 2 + D * s) ≤ _
      linarith [hP s hs z, le_abs_self (A * Q), neg_abs_le (C₁ + A * S ^ 2),
        abs_nonneg (D * τ')]
    · intro z
      have h5 := hS' k le_rfl 0 (left_mem_Icc.2 (ht.1.trans ht.2)) z
      rw [Real.sqrt_le_left (by linarith)] at h5
      have h6 := hC₁ z
      rw [← h.initial] at h6
      show f (k + 1) 0 z + A * f k 0 z - (C₁ + A * S ^ 2 + D * 0) ≤ 0
      simp only [hf]
      linarith [mul_le_mul_of_nonneg_left h5 hA0]
  have h7 : 0 ≤ Coord.derivSq (G t) k y := Coord.compSq_nonneg (hm t) (mem_univ y) _
  have h8 : D * t ≤ D * |τ| := mul_le_mul_of_nonneg_left
    ((ht.2.trans hτ').trans (le_abs_self τ)) hD0
  simp only [hv, hf] at key
  show Coord.derivSq (G t) (k + 1) y ≤ _
  linarith [mul_nonneg hA0 h7]

/-- **A bound of the curvature bounds all its derivatives**, by constants of the dimension, the
order, a bound of the time and the bound alone. -/
theorem exists_derivSq_le (n k : ℕ) (K τ : ℝ) :
    ∃ C : ℝ, ∀ (G : ℝ → Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → ∀ τ' ≤ τ, τ' < T →
      (∀ t ∈ Icc 0 τ', ∀ y, Coord.derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ', ∀ y, Coord.derivSq (G t) k y ≤ C := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨K, fun G T _ _ _ _ hK => hK⟩
    · choose B hB using fun i : Fin (k + 1) => ih i.1 i.2
      set S : ℝ := 1 + ∑ i, |B i| with hS
      have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
      obtain ⟨C, hC⟩ := exists_derivSq_le_step n k τ S hS1
      refine ⟨C, fun G T h τ' hτ' hτ hK => hC G T h τ' hτ' hτ fun i hi t ht y => ?_⟩
      have h1 := (hB ⟨i, Nat.lt_succ_of_le hi⟩ G T h τ' hτ' hτ hK t ht y).trans (le_abs_self _)
      have h2 : |B ⟨i, Nat.lt_succ_of_le hi⟩| ≤ ∑ j, |B j| :=
        Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith

end Riemannian.IsStandardSolution
