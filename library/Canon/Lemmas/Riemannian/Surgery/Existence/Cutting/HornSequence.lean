/-
Necks at the scale of the surgery from sequences of horn points.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornLimit
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.OfSequences

/-!
# Necks at the scale of the surgery from sequences

That the points with `R = h⁻²` between `R ≤ 2 r⁻²` and `R ≥ Θ / 2` at the threshold are centres of
good necks is shown by contradiction: otherwise there are bubbling-off solutions with the same
`ε`, `C`, `r`, `δ`, with `h → 0` and `Θ h² → ∞`, and such points in them none of which is the
centre of a neck of the quality asked.  The quality `δ` of the surgery caps stays fixed along the
sequence.

* `Riemannian.Surgery.exists_necks_of_horn_sequences`: the reduction.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u

/-- **Necks from sequences of horn points.**  Assume that in every sequence of bubbling-off
solutions with fixed `ε`, `C`, `r`, `δ`, canonical neighbourhoods, non-collapsing, `h → 0`,
`Θ h² → ∞` and horn points `x` with `R = h⁻²` some point is the centre of a `δ₁`-neck.  Then
for small `h` and a large ratio `D` of `Θ` and `h⁻²` all such points are. -/
theorem exists_necks_of_horn_sequences
    (hlimit : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∀ (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u}) (H : ∀ k, History (S k))
        (x : ∀ k, (S k).space.carrier),
        (∀ k, (H k).IsBubblingOff (P k)) →
        (∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ (P k).δ = δ ∧ 0 < (P k).h) →
        (∀ k b, (H k).CanonicalBefore (P k) b) → (∀ k, (H k).IsNoncollapsed κ 1) →
        Tendsto (fun k => (P k).h) atTop (𝓝 0) →
        Tendsto (fun k => (P k).Θ * (P k).h ^ 2) atTop atTop →
        Tendsto (fun k => ((P k).h ^ 2)⁻¹ * (S k).finish) atTop atTop →
        (∀ k, scal ((S k).metric (S k).finish) (x k) = ((P k).h ^ 2)⁻¹) →
        (∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
          ((P k).h ^ 2)⁻¹ (x k)) →
        ∀ δ₁ > (0 : ℝ), ∃ k, IsNeckCentre ((S k).metric (S k).finish) δ₁ (x k)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ δ₁ > (0 : ℝ), ∃ D > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → P.δ = δ → 0 < P.h → P.h ≤ h₀ →
        D * (P.h ^ 2)⁻¹ ≤ P.Θ →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → (∀ b, H.CanonicalBefore P b) →
        H.IsNoncollapsed κ 1 →
        S.finish < P.T → (∃ x, scal (S.metric S.finish) x = P.Θ) →
        ∀ x z (Y : Set S.space.carrier), scal (S.metric S.finish) x = (P.h ^ 2)⁻¹ →
          scal (S.metric S.finish) z ≤ 2 * (P.r ^ 2)⁻¹ →
          x ∈ closure (connectedComponentIn
            {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z) → IsPreconnected Y →
          (∀ z', scal (S.metric S.finish) z' ≤ 2 * (P.r ^ 2)⁻¹ → Disjoint (closure
            (connectedComponentIn {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z')) Y) →
          (∃ y ∈ Y, P.Θ / 2 ≤ scal (S.metric S.finish) y) → x ∈ closure Y →
          ∃ Q φ, IsNeck (S.metric S.finish) δ₁ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x := by
  obtain ⟨ε₀, hε₀, hlimit⟩ := hlimit
  refine ⟨ε₀, hε₀, fun ε hε κ hκ C hC => ?_⟩
  obtain ⟨r₀, hr₀, hlimit⟩ := hlimit ε hε κ hκ C hC
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, hlimit⟩ := hlimit r hr
  refine ⟨δ₀, hδ₀, fun δ hδ δ₁ hδ₁ => ?_⟩
  by_contra hfail
  push Not at hfail
  choose P hPε hPC hPr hPδ hh hhle hΘ S H hH hcn hnc _ _ x z Y hx hz hzx hY hdis hY2 hxY hbad
    using fun k : ℕ => hfail ((k : ℝ) + 1) (by positivity) (min (1 / ((k : ℝ) + 1)) (r / 2))
      (lt_min (by positivity) (half_pos hr.1))
  have hlt : ∀ k, 2 * (r ^ 2)⁻¹ < ((P k).h ^ 2)⁻¹ := fun k => by
    have h1 : (P k).h ^ 2 ≤ (r / 2) ^ 2 :=
      pow_le_pow_left₀ (hh k).le ((hhle k).trans (min_le_right _ _)) 2
    refine lt_of_lt_of_le ?_ (inv_anti₀ (pow_pos (hh k) 2) h1)
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (by norm_num) (inv_pos.2 (pow_pos hr.1 2))
  have hbetween : ∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
      ((P k).h ^ 2)⁻¹ (x k) := fun k =>
    isBetween_of_mem_closure (hlt k) (hPr k ▸ hz k) (hzx k) (hY k)
      ((hdis k _ (hz k)).mono_left subset_closure) (hxY k) (hY2 k)
  have hk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun k => (P k).h) atTop (𝓝 0) :=
    squeeze_zero (fun k => (hh k).le) (fun k => (hhle k).trans (min_le_left _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hrat : Tendsto (fun k => (P k).Θ * (P k).h ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hk
    rw [← div_le_iff₀ (pow_pos (hh k) 2), div_eq_mul_inv]
    exact hΘ k
  have hinv : Tendsto (fun k => ((P k).h ^ 2)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => pow_pos (hh k) 2⟩)
    simpa using h0.pow 2
  have htime : Tendsto (fun k => ((P k).h ^ 2)⁻¹ * (S k).finish) atTop atTop := by
    obtain ⟨c, hc, B, -, hB⟩ := History.exists_le_finish_of_lt_scal.{u}
    refine tendsto_atTop_mono' atTop ?_ (hinv.atTop_mul_const hc)
    filter_upwards [hinv.eventually_gt_atTop B] with k hkB
    exact mul_le_mul_of_nonneg_left (hB (hH k) (x k) (by rw [hx k]; exact hkB))
      (inv_nonneg.2 (sq_nonneg _))
  obtain ⟨k, Q, φ, hφ, y, hy, hyx⟩ := hlimit δ hδ P S H x hH
    (fun k => ⟨hPε k, hPC k, hPr k, hPδ k, hh k⟩) hcn hnc h0 hrat htime hx hbetween δ₁ hδ₁
  exact hbad k Q φ hφ y hy hyx

end Riemannian.Surgery

end
