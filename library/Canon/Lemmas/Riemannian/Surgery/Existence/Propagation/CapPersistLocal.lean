/-
Caps near blow-up points persist.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CapPersistence
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapScale
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Core

/-!
# Persistence of the caps near blow-up points

A cap which made a point at bounded distance from the base points of a blow-up sequence, with `R`
bounded since on their scale, has that scale, as young caps persist. So near the trajectory of that
point the sequence bounds the rate where `R` is large at the scale of the cap, and balls are not
collapsed there: the cap persists up to every age below one.

* `Riemannian.Surgery.BlowUpSequence.isControlled_of_scale_le`: the caps are controlled.
* `Riemannian.Surgery.BlowUpSequence.capsPersistAlong`: the persistence.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery.BlowUpSequence

open Coord (Space)

universe u

variable {ε C κ A K T M : ℝ}

/-- **The caps are controlled**, where the scale of the base points is at most a multiple of
theirs. -/
theorem isControlled_of_scale_le (B : BlowUpSequence.{u} ε C κ)
    {w : ∀ k, (B.S k).space.carrier} {s q : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hmade : ∀ k, (B.H k).IsMadeByCap (B.P k) (s k) (q k) (w k))
    (hM : ∀ k, B.scale k ≤ M * q k) :
    History.IsControlled B.P B.H s q w C (4 * M) κ := by
  have hq : ∀ k, 0 < q k := fun k =>
    lt_of_lt_of_le (by have := B.h_pos k; positivity) (hmade k).scale_mem.1
  have hMpos : 0 < M := pos_of_mul_pos_left ((hV 0).trans_le (hM 0)) (hq 0).le
  have hrel : ∀ k (a : ℝ), 0 ≤ a → a / √(q k) ≤ a * √M / √(B.scale k) := fun k a ha => by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (hq k)) (Real.sqrt_pos.2 (hV k)), mul_assoc,
      ← Real.sqrt_mul hMpos.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hM k)) ha
  have hmem : ∀ k {A' : ℝ}, A ≤ A' →
      w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (A' / √(B.scale k)) :=
    fun k A' hA' => ball_subset_ball (div_le_div_of_nonneg_right hA' (Real.sqrt_nonneg _)) (hw k)
  have htime : ∀ k {A' : ℝ}, T ≤ A' → (B.S k).finish - A' / B.scale k ≤ s k := fun k A' hA' =>
    (sub_le_sub_left (div_le_div_of_nonneg_right hA' (hV k).le) _).trans (hs k).1
  have hbound : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => max K 1 * B.scale k) (w k) := fun k =>
    (hK k).mono fun _ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hV k).le
  refine ⟨B.bubbling, B.δ_pos, B.δ_tendsto, B.h_pos, hmade, ?_, fun A₁ hA₁ => ?_,
    fun A₁ hA₁ => ?_⟩
  · refine tendsto_atTop_mono (fun k => ?_)
      ((tendsto_atTop_add_const_right _ (-T) B.scal_mul_finish_tendsto).atTop_div_const hMpos)
    change (B.scale k * (B.S k).finish + -T) / M ≤ q k * (1 + s k)
    rw [div_le_iff₀ hMpos]
    have h1 := mul_le_mul_of_nonneg_left (hs k).1 (hV k).le
    rw [mul_sub, mul_div_cancel₀ _ (hV k).ne'] at h1
    nlinarith [mul_le_mul_of_nonneg_right (hM k)
      ((hmade k).mem_Ico (B.bubbling k)).1, mul_pos hMpos (hq k)]
  · set A' := max (max A T) (max (A₁ * √M) 1)
    have hA' : 0 < A' := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
    filter_upwards [B.canonical A' hA' (max K 1) (lt_max_of_lt_right one_pos)] with k hk
    refine (hk (w k) (hmem k ((le_max_left _ _).trans (le_max_left _ _))) (s k)
      (htime k ((le_max_right _ _).trans (le_max_left _ _))) (hs k).2 (hbound k)).imp
      fun S' t x h hst x₁ hx₁ hR => ?_
    refine (h hst x₁ (ball_subset_ball ((hrel k A₁ hA₁.le).trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _))) hx₁) ?_).2.2
    change 4 * B.scale k ≤ _
    exact le_trans (by linarith [hM k]) hR
  · set A' := max (max A T) (max (A₁ * √M) 1)
    have hA' : 0 < A' := lt_max_of_lt_right (lt_max_of_lt_right one_pos)
    filter_upwards [B.noncollapsed A' hA' (max K 1) (lt_max_of_lt_right one_pos)] with k hk
    refine (hk (w k) (hmem k ((le_max_left _ _).trans (le_max_left _ _))) (s k)
      (htime k ((le_max_right _ _).trans (le_max_left _ _))) (hs k).2 (hbound k)).imp
      fun S' t x h x₁ hx₁ r hr hrA => ?_
    have hsub : A₁ / √(q k) ≤ A' / √(B.scale k) := (hrel k A₁ hA₁.le).trans
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    refine h x₁ (ball_subset_ball hsub hx₁) r hr ?_
    change r * √(B.scale k) ≤ A'
    rw [← le_div_iff₀ (Real.sqrt_pos.2 (hV k))]
    exact ((le_div_iff₀ (Real.sqrt_pos.2 (hq k))).2 hrA).trans hsub

/-- **Persistence of the caps near blow-up points.** Caps which made points at bounded distance
from the base points of a blow-up sequence, with `R` bounded since on their scale, persist up to
every age below one. -/
theorem capsPersistAlong (hκ : 0 < κ) (B : BlowUpSequence.{u} ε C κ)
    {w : ∀ k, (B.S k).space.carrier} {s q : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hmade : ∀ k, (B.H k).IsMadeByCap (B.P k) (s k) (q k) (w k)) :
    B.CapsPersistAlong s q w := by
  obtain ⟨M, -, hM⟩ := B.exists_scale_le_capScale hV hw hs hK hmade
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  have hsh := tendsto_add_atTop_nat N
  have hc := (B.comp (· + N) hsh).isControlled_of_scale_le (w := fun k => w (k + N))
    (s := fun k => s (k + N)) (q := fun k => q (k + N)) (M := M) (fun k => hV _) (fun k => hw _)
    (fun k => hs _) (fun k => hK _) (fun k => hmade _) fun k => (hN _ (Nat.le_add_left N k)).1
  intro θ hθ
  obtain ⟨B₀, hB₀⟩ := History.exists_isCapChart_of_isControlled.{u} hθ hκ
  refine ⟨2 * max B₀ (4 * M), fun L => ?_⟩
  rw [← map_add_atTop_eq_nat N, eventually_map]
  exact (hB₀ hc L).mono fun k hk A HA Φ hE _ hs hage => hk hE hs hage

end Riemannian.Surgery.BlowUpSequence

end
