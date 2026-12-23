/-
The sequences of points at which canonical neighbourhoods are propagated.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.CapChart
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# Blow-up sequences of bubbling-off solutions

Canonical neighbourhoods are propagated by contradiction: a sequence of bubbling-off solutions,
with surgery necks of quality tending to zero, has points at the last times whose scalar curvature
`Q` is large against the reciprocal of the time. On larger and larger balls at the scale `Q` the
points with `R ≥ 4 Q` have canonical neighbourhoods, of any fixed constant, and the balls are not
collapsed; the same holds at earlier times near the trajectories of these points, as far back as
`R` stays bounded along them at a scale small against that of the surgery necks. A limit of the
rescaled solutions then shows that the points themselves have canonical neighbourhoods, with a
constant that only depends on the non-collapsing.  As `R` is controlled only above `4 Q`, the
sequences also know that young caps persist: so a cap near the points has the scale `Q`.

The conditions near a trajectory are asked only where the curvature along it is bounded, as the
distances from a base point are controlled only there; so the sequences serve at all horizons and
also near a controlled ball at late times.

* `Riemannian.Surgery.BlowUpSequence`: the sequences.
* `Riemannian.Surgery.BlowUpSequence.scale`: the scalar curvature at the points.
* `Riemannian.Surgery.BlowUpSequence.ofForallTimes`: conditions on whole solutions suffice.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Riemannian.Surgery

universe u

/-- A sequence of bubbling-off solutions with points `x k` at their last times along which
canonical neighbourhoods with constants `ε`, `C` and non-collapsing with constant `κ` hold at the
scale of the scalar curvature. -/
structure BlowUpSequence (ε C κ : ℝ) : Type (u + 1) where
  /-- The parameters. -/
  P : ℕ → SurgeryParams
  /-- The last stages. -/
  S : ℕ → Stage.{u}
  /-- The histories. -/
  H : ∀ k, History (S k)
  /-- The points. -/
  x : ∀ k, (S k).space.carrier
  /-- They are bubbling-off solutions. -/
  bubbling : ∀ k, (H k).IsBubblingOff (P k)
  /-- The quality of the surgery necks is positive. -/
  δ_pos : ∀ k, 0 < (P k).δ
  /-- It tends to zero. -/
  δ_tendsto : Tendsto (fun k => (P k).δ) atTop (𝓝 0)
  /-- The scale of the surgery necks is positive. -/
  h_pos : ∀ k, 0 < (P k).h
  /-- The time that has passed tends to infinity at this scale. -/
  scal_mul_finish_tendsto :
    Tendsto (fun k => Global.scal ((S k).metric (S k).finish) (x k) * (S k).finish) atTop atTop
  /-- Young caps persist, with `R` bounded on the scale of the cap. -/
  young_caps : ∃ θ > (0 : ℝ), ∃ B : ℝ, ∀ L : ℝ, ∀ᶠ k in atTop, (H k).CapsPersist (P k) θ B L
  /-- Larger curvature nearby at the last time has canonical neighbourhoods. -/
  canonical₀ : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
    4 * Global.scal ((S k).metric (S k).finish) (x k) ≤ Global.scal ((S k).metric (S k).finish) z →
      IsCanonicalAt ((S k).metric (S k).finish) ε C z
  /-- So has larger curvature near the trajectory of a nearby point, while `R` along it is
  bounded. -/
  canonical : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop,
    ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
    ∀ s, (S k).finish - A / Global.scal ((S k).metric (S k).finish) (x k) ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Global.scal ((S k).metric (S k).finish) (x k)) w →
    (H k).ForallBack (fun S' t y => S'.start < t →
      ∀ z ∈ Riemannian.ball (S'.metric t) y
        (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
      4 * Global.scal ((S k).metric (S k).finish) (x k) ≤ Global.scal (S'.metric t) z →
        IsCanonicalAt (S'.metric t) ε C z) s w
  /-- Balls nearby at the last time are not collapsed. -/
  noncollapsed₀ : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
    ∀ r, 0 < r → r * √(Global.scal ((S k).metric (S k).finish) (x k)) ≤ A →
      (S k).IsNoncollapsedAt κ (S k).finish z r
  /-- Nor are balls near the trajectory of a nearby point, while `R` along it is bounded. -/
  noncollapsed : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop,
    ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
      (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
    ∀ s, (S k).finish - A / Global.scal ((S k).metric (S k).finish) (x k) ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Global.scal ((S k).metric (S k).finish) (x k)) w →
    (H k).ForallBack (fun S' t y =>
      ∀ z ∈ Riemannian.ball (S'.metric t) y
        (A / √(Global.scal ((S k).metric (S k).finish) (x k))),
      ∀ r, 0 < r → r * √(Global.scal ((S k).metric (S k).finish) (x k)) ≤ A →
        S'.IsNoncollapsedAt κ t z r) s w

namespace BlowUpSequence

variable {ε C κ : ℝ}

/-- The scalar curvature at the point. -/
def scale (B : BlowUpSequence.{u} ε C κ) (k : ℕ) : ℝ :=
  Global.scal ((B.S k).metric (B.S k).finish) (B.x k)

/-- A sequence in which the conditions hold on whole solutions. -/
def ofForallTimes (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u}) (H : ∀ k, History (S k))
    (x : ∀ k, (S k).space.carrier) (bubbling : ∀ k, (H k).IsBubblingOff (P k))
    (δ_pos : ∀ k, 0 < (P k).δ) (δ_tendsto : Tendsto (fun k => (P k).δ) atTop (𝓝 0))
    (h_pos : ∀ k, 0 < (P k).h)
    (scal_tendsto : Tendsto (fun k => Global.scal ((S k).metric (S k).finish) (x k)) atTop atTop)
    (scal_mul_finish_tendsto :
      Tendsto (fun k => Global.scal ((S k).metric (S k).finish) (x k) * (S k).finish) atTop atTop)
    (young_caps : ∃ θ > (0 : ℝ), ∃ B : ℝ, ∀ L : ℝ, ∀ᶠ k in atTop,
      (H k).CapsPersist (P k) θ B L)
    (canonical : ∀ k, (H k).ForallTimes fun S' t => ∀ z,
      4 * Global.scal ((S k).metric (S k).finish) (x k) ≤ Global.scal (S'.metric t) z →
        IsCanonicalAt (S'.metric t) ε C z)
    {ρ : ℝ} (hρ : 0 < ρ) (noncollapsed : ∀ k, (H k).IsNoncollapsed κ ρ) :
    BlowUpSequence.{u} ε C κ where
  P := P
  S := S
  H := H
  x := x
  bubbling := bubbling
  δ_pos := δ_pos
  δ_tendsto := δ_tendsto
  h_pos := h_pos
  scal_mul_finish_tendsto := scal_mul_finish_tendsto
  young_caps := young_caps
  canonical₀ _ _ := Eventually.of_forall fun k z _ =>
    (canonical k).last (right_mem_Icc.2 (S k).start_lt_finish.le) z
  canonical _ _ _ _ := Eventually.of_forall fun k w _ _ _ _ _ =>
    (canonical k).forallBack (fun _ _ h _ _ z _ => h z) w
  noncollapsed₀ A _ := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp scal_tendsto).eventually_ge_atTop (A / ρ),
      scal_tendsto.eventually_gt_atTop 0] with k hk hQ z _ r hr hrA
    refine (noncollapsed k).last (right_mem_Icc.2 (S k).start_lt_finish.le) z r hr ?_
    rw [Function.comp_apply, div_le_iff₀ hρ] at hk
    exact le_of_mul_le_mul_right (hrA.trans (hk.trans_eq (mul_comm _ _))) (Real.sqrt_pos.2 hQ)
  noncollapsed A _ B _ := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp scal_tendsto).eventually_ge_atTop (A / ρ),
      scal_tendsto.eventually_gt_atTop 0] with k hk hQ w _ s _ _ _
    refine (noncollapsed k).forallBack (fun _ _ h _ z _ r hr hrA => h z r hr ?_) w
    rw [Function.comp_apply, div_le_iff₀ hρ] at hk
    exact le_of_mul_le_mul_right (hrA.trans (hk.trans_eq (mul_comm _ _))) (Real.sqrt_pos.2 hQ)

end BlowUpSequence

end Riemannian.Surgery
