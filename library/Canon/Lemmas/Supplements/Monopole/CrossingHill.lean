/-
A hill which turns the lowest boundary stable class into an unstable one.
-/
import Canon.Lemmas.Supplements.Monopole.FlatPush
import Canon.Lemmas.Supplements.Monopole.HillBoundary
import Canon.Lemmas.Supplements.Monopole.LowHill
import Canon.Lemmas.Supplements.Monopole.RelativeDegree
import Canon.Lemmas.MonopoleFloer.Degrees.LiftLimits

/-!
# A class that crosses the boundary

Let the gradient have a single zero up to gauge, a reducible one.  So all critical classes are
reducible, one for each eigenvalue of the Dirac operator.  A hill whose bottom lies between minus the
second and minus the first positive eigenvalue makes the class of the first one unstable, and one
irreducible class appears near the reducible zero.

## Main definition

* `Supplements.Monopole.IsCrossing F k`: the hills.

## Main results

* `Supplements.Monopole.exists_isCrossing`: such hills exist.
* `Supplements.Monopole.IsCrossing.exists_irreducibleClass`: the irreducible class.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (HasGap)
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements.Monopole

variable {D : SliceDatum} {a : D.Slice → Fin 3 → ℝ}
  {F : DiracBasis D.isLocalFrameOn D.field D.perturbation a} {k : ℝ → ℝ}

/-- The hill of the profile `k` is less high than the absolute values of the negative eigenvalues, and
its bottom lies between minus the second and minus the first positive eigenvalue. -/
structure IsCrossing (F : DiracBasis D.isLocalFrameOn D.field D.perturbation a) (k : ℝ → ℝ) :
    Prop where
  exists_isHillProfile : ∃ C K, IsHillProfile k C K
  half_nonneg : 0 ≤ k (1 / 2)
  half_lt : k (1 / 2) < -F.value (-1)
  quarter_lt : k (1 / 4) < -F.value 0
  lt_zero : -F.value 1 < k 0

/-- Such hills exist. -/
theorem exists_isCrossing (F : DiracBasis D.isLocalFrameOn D.field D.perturbation a) :
    ∃ k, IsCrossing F k := by
  have h0 := F.value_pos 0 le_rfl
  have h1 := F.strictMono_value (show (0 : ℤ) < 1 by norm_num)
  have h2 := F.value_neg (-1) (by norm_num)
  obtain ⟨k, hk, h⟩ := exists_isHillProfile_lt (C := (F.value 0 + F.value 1) / 2)
    (K := -F.value (-1) / 2) (η := (F.value 1 - F.value 0) / 2) (by linarith) (by linarith)
    (by linarith)
  refine ⟨k, ⟨_, _, hk⟩, ?_, ?_, ?_, by linarith⟩
  · rw [hk.apply_half]
    linarith
  · rw [hk.apply_half]
    linarith
  · rw [hk.apply_quarter]
    linarith

/-- Between neighbouring eigenvalues there is no eigenvalue. -/
private theorem value_ne {x : ℝ} {m : ℤ} (h0 : F.value m < x) (h1 : x < F.value (m + 1)) (n : ℤ) :
    F.value n ≠ x := by
  rintro rfl
  have h2 := F.strictMono_value.lt_iff_lt.1 h0
  have h3 := F.strictMono_value.lt_iff_lt.1 h1
  omega

variable (h : HasOneZero D.isLocalFrameOn D.field D.perturbation a) {N : ℤ ≃ D.BlownUpClass}
  (hN : ∀ n, (N n).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation ⟨a, 0, F.vector n⟩)
include h hN

/-- The critical points and their rates. -/
private theorem exists_rate_eq {c : BlownUp D.Slice}
    (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c) : ∃ n,
      (N n).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation c ∧ c.radius = 0 ∧
        rate D.isLocalFrameOn D.field D.perturbation c = F.value n := by
  obtain ⟨n, hn⟩ := N.surjective (Quot.mk _ ⟨c, hc⟩)
  have h1 : (N n).IsRepresentedBy _ _ _ c := ⟨hc, hn.symm⟩
  exact ⟨n, h1, (h.isCriticalPoint_iff.1 hc).2.1, ((hN n).rate_eq D.contMDiff_field D.field_ne_zero
    D.isTame h1).2.trans (h.isCriticalPoint_vector F n).2⟩

namespace IsCrossing

variable (hk : IsCrossing F k)
include hk

/-- The hill suits the datum. -/
theorem isHillFor : D.IsHillFor 0 k := by
  obtain ⟨C, K, hk'⟩ := hk.exists_isHillProfile
  have h0 := F.value_pos 0 le_rfl
  have h1 := hk.quarter_lt
  have h2 := hk.half_nonneg
  have h3 := hk'.strictMonoOn (by norm_num : (0 : ℝ) ∈ Iic (1 / 2))
    (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) (by norm_num)
  refine ⟨⟨C, K, ?_, ?_, hk'⟩, fun c hc _ x hx => ?_⟩
  · rw [hk'.apply_quarter] at h1
    linarith
  · rwa [hk'.apply_half] at h2
  · obtain ⟨n, -, -, hn⟩ := exists_rate_eq h hN hc
    rw [hn]
    rcases hx with rfl | rfl | rfl
    · exact value_ne (m := 0) (by linarith) (by simpa using neg_lt.1 hk.lt_zero) n
    · exact value_ne (m := 0) (by linarith) (by simpa using neg_lt.1 (hk.lt_zero.trans h3)) n
    · exact value_ne (m := -1) (by linarith [hk.half_lt]) (by simp; linarith) n

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} (P : D.Push p σ k)

/-- **One irreducible class** appears near the reducible zero: a lift of the lowest boundary stable
class. -/
theorem exists_irreducibleClass : ∃ x : ∀ n, (P.datum n).BlownUpClass,
    P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x (N 0) ∧ ∀ᶠ n in atTop,
      ∀ y ∈ irreducibleClasses (P.datum n).isLocalFrameOn (P.datum n).field
        (P.datum n).perturbation, y = x n := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have ha := h.isAdmissiblePerturbation
  have hk' := hk.isHillFor h hN
  obtain ⟨C, K, hC⟩ := hk.exists_isHillProfile
  obtain ⟨Q, i, j, hQ, hQ', hev⟩ := P.exists_isLiftFamily ha hk'
  have hS : N 0 ∈ stableClasses _ _ _ := (h.mem_stableClasses_iff hN 0).2 le_rfl
  have h0 := F.value_pos 0 le_rfl
  -- the classes on and beyond the inner slope
  have hQ0 (b : D.BlownUpClass) : b ∈ Q ↔ b = N 0 := by
    rw [hQ']
    constructor
    · rintro ⟨c, hc, hr⟩
      obtain ⟨n, hn, h1, h2⟩ := exists_rate_eq h hN hc.1
      have h3 := hr h1
      rw [h2] at h3
      have h4 : -1 < n := F.strictMono_value.lt_iff_lt.1 (by linarith [h3.1, hk.half_lt])
      have h5 : n < 1 := F.strictMono_value.lt_iff_lt.1 (by
        linarith [h3.2, hk.lt_zero, hC.strictMonoOn (by norm_num : (0 : ℝ) ∈ Iic (1 / 2))
          (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) (by norm_num)])
      obtain rfl : n = 0 := by omega
      exact hc.unique hn
    · rintro rfl
      refine ⟨_, hN 0, fun _ => ?_⟩
      rw [(h.isCriticalPoint_vector F 0).2]
      exact ⟨by linarith [hk.half_nonneg], by linarith [hk.quarter_lt]⟩
  -- there are none below
  have hlow : ∀ᶠ n in atTop, ∀ c, IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c →
      0 < c.radius → P.radius n / 2 ≤ c.radius := by
    by_contra hf
    simp only [not_eventually, not_forall, not_le] at hf
    obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hf
    choose c hc hr hlt using hf
    obtain ⟨ψ, hψ, g, hg, c₀, h₀, hlim, hs⟩ := exists_tendsToPair_of_isCriticalPoint hu hu0 D.isTame
      ha.1 hC (P.isPush.comp hφ) hc hr
    obtain ⟨n, -, hr₀, hn⟩ := exists_rate_eq h hN h₀
    obtain ⟨s, hs, hks, hlim'⟩ := hs.resolve_left hr₀.not_gt
    have hs1 : s ≤ 1 / 4 := le_of_tendsto' hlim' fun m => by
      have h1 := P.isPush.pos (φ (ψ m))
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hr (ψ m), hlt (ψ m)]
    have h1 := hC.strictMonoOn.monotoneOn (show s ∈ Iic (1 / 2) by
      simp only [mem_Iic]; linarith) (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) hs1
    have h2 := hC.strictMonoOn.monotoneOn (by norm_num : (0 : ℝ) ∈ Iic (1 / 2))
      (show s ∈ Iic (1 / 2) by simp only [mem_Iic]; linarith) hs.1
    rw [hn] at hks
    exact value_ne (m := 0) (x := -k s) (by linarith [hk.quarter_lt])
      (by simp only [zero_add]; linarith [hk.lt_zero]) n (by linarith)
  refine ⟨fun n => i n (N 0), ?_, ?_⟩
  · have h1 := hQ.isFirstLift ((hQ0 _).2 rfl)
    rwa [SliceDatum.Push.IsFirstLift, if_pos hS] at h1
  · filter_upwards [hev, hlow] with n h1 h2 y ⟨c, hc, hr⟩
    rcases h1 y ⟨c, hc, h2 c ((P.isCriticalPoint_iff n c).1 hc.1) hr⟩ with ⟨b, hb, rfl⟩ | ⟨b, hb, -⟩
    · rw [(hQ0 b).1 hb]
    · obtain rfl := (hQ0 b).1 hb.1
      exact absurd hb.2 fun h3 => ((h.mem_unstableClasses_iff hN 0).1 h3).false

end IsCrossing

end Supplements.Monopole
