/-
What horn sequences supply to blow-ups at the scale of the surgery.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# The data of blow-ups at the scale of the surgery

In a sequence of solutions with fixed constants of canonical neighbourhoods and of non-collapsing,
and scales `Q → ∞`, eventually on every slice the points with `R ≥ 4 Q` have canonical
neighbourhoods, so `R` changes there at a rate at most `C R²`, and balls with radius a multiple of
`Q^(-1/2)` are not collapsed.

* `Riemannian.Surgery.History.forallTimes_hasCanonicalNeighbourhoods`: no horizon is needed.
* `Riemannian.Surgery.History.IsBubblingOff.with_C`, `CanonicalBefore.with_C`: the constant `C`
  may be increased.
* `Riemannian.Surgery.tendsto_inv_sq_atTop`: the scale `h⁻²`.
* `Riemannian.Surgery.eventually_forallTimes_isCanonicalAt`: canonical neighbourhoods.
* `Riemannian.Surgery.eventually_valueBack_rate`: the rate along trajectories.
* `Riemannian.Surgery.eventually_forallTimes_isNoncollapsedAt`: non-collapsing.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

namespace History

/-- Canonical neighbourhoods before every time are canonical neighbourhoods at all times. -/
theorem forallTimes_hasCanonicalNeighbourhoods {P : SurgeryParams} :
    ∀ {S : Stage.{u}} {H : History S}, (∀ b, H.CanonicalBefore P b) →
      H.ForallTimes fun S t => HasCanonicalNeighbourhoods (S.metric t) P.ε P.C P.r
  | _, .start _, h => fun t ht => h (t + 1) t ht (lt_add_one t)
  | _, .surgery _ _ _, h => ⟨forallTimes_hasCanonicalNeighbourhoods fun b => (h b).1,
      fun t ht => (h (t + 1)).2 t ht (lt_add_one t)⟩

/-- The constant of canonical neighbourhoods plays no part in bubbling-off. -/
theorem IsBubblingOff.with_C {P : SurgeryParams} (C : ℝ) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.IsBubblingOff { P with C := C }
  | _, .start _, h => ⟨h.1, ⟨h.2.1.1, h.2.1.2, h.2.1.3, h.2.1.4⟩, h.2.2⟩
  | _, .surgery _ _ _, h => ⟨IsBubblingOff.with_C C h.1,
      ⟨h.2.1.1, h.2.1.2, h.2.1.3, h.2.1.4, h.2.1.5, h.2.1.6, h.2.1.7, h.2.1.8, h.2.1.9⟩,
      ⟨h.2.2.1, h.2.2.2, h.2.2.3, h.2.2.4⟩⟩

/-- The constant of canonical neighbourhoods may be increased. -/
theorem CanonicalBefore.with_C {P : SurgeryParams} {C b : ℝ} {S : Stage.{u}} {H : History S}
    (hr : 0 < P.r) (hC : P.C ≤ C) (h : H.CanonicalBefore P b) :
    H.CanonicalBefore { P with C := C } b :=
  ForallTimes.imp (fun _ _ hp hlt => (hp hlt).mono le_rfl hC hr le_rfl) h

end History

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)} {Q : ℕ → ℝ}
  {ε C r κ : ℝ}

/-- The scales `h⁻²` tend to infinity as `h` tends to zero. -/
theorem tendsto_inv_sq_atTop {h : ℕ → ℝ} (hh : ∀ k, 0 < h k) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k => (h k ^ 2)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨by simpa using h0.pow 2, Eventually.of_forall fun k => pow_pos (hh k) 2⟩)

/-- Eventually the points of every slice with `R ≥ 4 Q` have canonical neighbourhoods. -/
theorem eventually_forallTimes_isCanonicalAt
    (hP : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r)
    (hcn : ∀ k b, (H k).CanonicalBefore (P k) b) (hQ : Tendsto Q atTop atTop) :
    ∀ᶠ k in atTop, (H k).ForallTimes fun S' t =>
      ∀ z, 4 * Q k ≤ Global.scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z := by
  filter_upwards [hQ.eventually_ge_atTop ((r ^ 2)⁻¹)] with k hk
  obtain ⟨hε, hC, hr⟩ := hP k
  refine History.ForallTimes.imp (fun S' t h z hz => ?_)
    (History.forallTimes_hasCanonicalNeighbourhoods (hcn k))
  rw [← hε, ← hC]
  refine h z (le_trans ?_ hz)
  rw [hr]
  linarith [inv_nonneg.2 (sq_nonneg r)]

/-- Eventually `|∂R/∂t| ≤ C R²` along every unscathed trajectory where `R ≥ 4 Q`. -/
theorem eventually_valueBack_rate (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hP : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r)
    (hcn : ∀ k b, (H k).CanonicalBefore (P k) b) (hQ : Tendsto Q atTop atTop) :
    ∀ᶠ k in atTop, ∀ u ≤ (S k).finish, ∀ w, (H k).IsUnscathed u w →
      (H k).valueBack (fun S' u z => S'.start < u → 4 * Q k ≤ Global.scal (S'.metric u) z →
        |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
          2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w := by
  filter_upwards [eventually_forallTimes_isCanonicalAt hP hcn hQ] with k hk u hu w hw
  exact (hk.forallBack (q := fun S' u z => S'.start < u → 4 * Q k ≤ Global.scal (S'.metric u) z →
    |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
      2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2)
    (fun _ _ h z _ hz => (h z hz).2.2) w).valueBack (hH k) hw ⟨le_rfl, hu⟩

/-- Eventually balls with radius a multiple of `Q^(-1/2)` are collapsed at no time. -/
theorem eventually_forallTimes_isNoncollapsedAt (hnc : ∀ k, (H k).IsNoncollapsed κ 1)
    (hQ : Tendsto Q atTop atTop) (A : ℝ) :
    ∀ᶠ k in atTop, (H k).ForallTimes fun S' t =>
      ∀ z r, 0 < r → r * √(Q k) ≤ A → S'.IsNoncollapsedAt κ t z r := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp hQ).eventually_ge_atTop A,
    hQ.eventually_gt_atTop 0] with k hk hQ0
  refine History.ForallTimes.imp (fun S' t h z r hr hrA => h z r hr ?_) (hnc k)
  refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 hQ0)
  rw [one_mul]
  exact hrA.trans hk

end Riemannian.Surgery

end
