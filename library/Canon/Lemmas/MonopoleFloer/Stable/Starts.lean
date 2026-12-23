/-
The starts of flow lines for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Stable.NearMonopoles
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The starts of flow lines near an isolated system

Let an isolated system of monopoles be given, and monopoles for small nondegenerate changes of the
perturbation which tend to them.  Flow lines of bounded energy for these changes which end at the
monopoles begin there.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.eventually_exists_tendsToField`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c →
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c)
  {G : Type*} [Finite G] {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x) {x' : ℕ → G → MonopoleFloer.Field D.Slice}
  (hx' : ∀ n m, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m))
  (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0))

include hε hc h hx' hx

/-- **Flow lines for small changes** which end near an isolated system begin near it. -/
theorem IsIsolatedSystem.eventually_exists_tendsToField : ∀ᶠ n in atTop,
    ∀ (m : G) (y : ℝ → MonopoleFloer.Field D.Slice), IsSmoothFamily y →
      (∀ t, timeDeriv 1 y t =
        -gradient D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (y t)) →
      (∀ t, (D.change Q (ε n)).functional (y t) ≤ (D.change Q (ε n)).functional (x' n m) + A) →
      TendsToField D.frame atTop y (x' n m) → ∃ m', ∃ g ∈ gaugeGroup D.Slice,
        TendsToField D.frame atBot y (gaugeField D.isLocalFrameOn D.field g (x' n m')) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  refine eventually_all.2 fun m₁ => ?_
  by_contra H
  obtain ⟨χ, hχ, H⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  push Not at H
  choose y hys hyf hyA hyx hne using H
  have hε' := hε.comp hχ.tendsto_atTop
  have hy (n : ℕ) : IsFlowOn D.isLocalFrameOn D.field
      (fun _ => (D.change Q (ε (χ n))).perturbation) univ (y n) := ⟨hys n, fun t _ => hyf n t⟩
  obtain ⟨ρ₀, hρ₀, hiso, hM⟩ := exists_isMorse_nearPairs hu hu0 D.isTame
    fun m => (h.isNondegenerate m).isMorseAt
  obtain ⟨φ, hφ, N, τ, R, hR⟩ := h.exists_forall_isNearPair (Q := Q) hε' (m₁ := m₁)
    (fun n => (hx' (χ n) m₁).smooth) (fun k => (hx m₁ k).comp hχ.tendsto_atTop) hy hyx hyA hiso
    (ρ := ρ₀ / 4) (by positivity) (by linarith) (hM _ (div_lt_self hρ₀ (by norm_num)))
  -- the starts of the flow lines
  have hstart (n : ℕ) : ∃ c, IsStationary D.isLocalFrameOn D.field
      (D.change Q (ε (χ n))).perturbation c ∧ TendsToField D.frame atBot (y n) c := by
    obtain ⟨_, -, h1⟩ := (isMorse_of_isNondegenerate hu hu0 (D.change Q (ε (χ n))).isTame
      (hc (χ n))).exists_tendsToField_atBot hu hu0 (D.change Q (ε (χ n))).isTame
    obtain ⟨c, hc, hyc, -⟩ := h1 (y n) 0 (4 * A) fun a ha =>
      ⟨⟨(hy n).mono (subset_univ _), fun _ _ => mem_univ _⟩,
        (integral_fieldNorm_sq_le (D := D.change Q (ε (χ n))) ha ((hy n).mono
          (subset_univ _))).trans (mul_le_mul_of_nonneg_left (functional_change_sub_le
            (fun n => (hx' (χ n) m₁).smooth) hy hyx hyA n a 0) (by norm_num))⟩
    exact ⟨c, hc, hyc⟩
  choose c hc0 hyc using hstart
  -- they are near the system
  have hnear : ∀ᶠ n in atTop, ∃ m,
      IsNearPair D.isLocalFrameOn D.field 0 (ρ₀ / 2) (c (φ n)) (x m) := by
    filter_upwards [hR] with n hR
    have hs := isSmoothField_slice (hys (φ n))
    have hcs := (hc0 (φ n)).smooth
    have h1 : ∀ᶠ s in atBot, ∀ i, R ≤ |s - τ i n| := eventually_all.2 fun i =>
      (eventually_le_atBot (τ i n - R)).mono fun s hs => by
        linarith [neg_abs_le (s - τ i n)]
    obtain ⟨s, h2, h3⟩ := (h1.and (((tendsToField_iff D.isLocalFrameOn hs hcs).1 (hyc (φ n))
      0).eventually_le_const (show 0 < ρ₀ / 4 by positivity))).exists
    obtain ⟨m, hm⟩ := hR s h2
    have h4 : IsNearPair D.isLocalFrameOn D.field 0 (ρ₀ / 4) (y (φ n) s) (c (φ n)) :=
      ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
    exact ⟨m, (h4.trans hu hu0 hm (hs s) hcs (h.isNondegenerate m).1.smooth).mono le_rfl
      (by linarith)⟩
  obtain ⟨n, ⟨m, h1⟩, h2⟩ := (hnear.and (hφ.tendsto_atTop.eventually (eventually_all.2 fun m =>
    (h.isNondegenerate m).eventually_forall_isNearPair (Q := Q) hε'
      (fun n => (hx' (χ n) m).toIsStationary) (fun k => (hx m k).comp hχ.tendsto_atTop)
        (h.isNondegenerate m).1.smooth (half_lt_self hρ₀) fun y hy => hiso y hy m))).exists
  obtain ⟨g, hg, h3⟩ := h2 m _ (hc0 (φ n)) h1
  refine hne (φ n) m _ (inv_mem_gaugeGroup hg) ?_
  rw [← h3, gaugeField_inv_gaugeField hu0 hg]
  exact hyc _

end FurtherProofs.MonopoleKnot.SliceDatum
