/-
Bounds for the rates along trajectories between lifts.
-/
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryRates
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.MonopoleFloer.Push.Perturbation
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# The rates along trajectories between lifts

The rates along all trajectories between two critical classes, and between their lifts near small
hills, have a common bound.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_abs_rate_le`: **the common bound**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **The rates along trajectories** between two classes, and between their lifts, have a common
bound. -/
theorem exists_abs_rate_le (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (a b : D.BlownUpClass) : ∃ B,
      (∀ γ, IsTrajectory _ _ _ a b γ →
        ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B) ∧
      ∀ {p σ k} (P : D.Push p σ k) x y, D.IsHillFor 0 k → P.IsLiftIn univ x a →
        P.IsLiftIn univ y b → ∀ᶠ n in atTop, ∀ γ, IsTrajectory _ _ _ (x n) (y n) γ →
          ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ B := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨c', hc'⟩, rfl⟩ := Quot.exists_rep b
  obtain ⟨B, hB⟩ := exists_abs_rate_le_of_near hu hu0 hq ha.1 hf ℝ
    (rate D.isLocalFrameOn D.field D.perturbation c)
    (rate D.isLocalFrameOn D.field D.perturbation c')
  obtain ⟨B', hB'⟩ := exists_abs_rate_le_of_near hu hu0 hq ha.1 hf (lp (fun _ : ℕ => ℝ) 1)
    (rate D.isLocalFrameOn D.field D.perturbation c)
    (rate D.isLocalFrameOn D.field D.perturbation c')
  refine ⟨max B B', fun γ hγ t => ?_, fun P x y hk hx hy => ?_⟩
  · -- a constant sequence of perturbations
    obtain ⟨Q, -⟩ := hq.exists_tameFamily
    have h1 : TendsToPerturbation Q 0 D.perturbation 0 (fun n => 1 / ((n : ℝ) + 1))
        fun _ => D.perturbation :=
      ⟨contDiff_const, fun _ _ => rfl, tendsto_const_nhds, fun n => Nat.one_div_pos_of_nat,
        tendsto_one_div_add_atTop_nhds_zero_nat, fun n => by
          funext x
          simp [radialTerm]⟩
    have h2 {c : BlownUp D.Slice}
        (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c) :
        ∀ᶠ _ : ℕ in atTop, ∀ d,
          MonopoleFloer.CriticalClass.IsRepresentedBy _ _ _ (Quot.mk _ ⟨c, hc⟩) d →
            |rate D.isLocalFrameOn D.field D.perturbation d -
              rate D.isLocalFrameOn D.field D.perturbation c| < 1 :=
      (tendsToPair_const (he := D.isLocalFrameOn) hc.1.1).eventually_abs_rate_sub_lt hu hu0 hq
        (q' := fun _ => D.perturbation) hc.1 (.of_forall fun _ => ⟨hc, rfl⟩) one_pos
    exact ((hB _ _ _ _ _ h1 _ _ (h2 hc) (h2 hc')).exists.choose_spec γ hγ t).trans (le_max_left _ _)
  · obtain ⟨C, K, -, -, hk⟩ := hk.exists_isHillProfile
    have h1 {x : ∀ n, (P.datum n).BlownUpClass} {c : BlownUp D.Slice}
        (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c)
        (h : P.IsLiftIn univ x (Quot.mk _ ⟨c, hc⟩)) :
        ∀ᶠ n in atTop, ∀ d, (x n).IsRepresentedBy _ _ _ d →
          |rate D.isLocalFrameOn D.field D.perturbation d -
            rate D.isLocalFrameOn D.field D.perturbation c| < 1 := by
      obtain ⟨c', c₀, h₀, h2, h3⟩ := h
      have h4 : MonopoleFloer.CriticalClass.IsRepresentedBy _ _ _ (Quot.mk _ ⟨c, hc⟩) c :=
        ⟨hc, rfl⟩
      rw [← (h4.rate_eq hu hu0 hq h₀).2]
      exact h2.eventually_abs_rate_sub_lt hu hu0 hq h₀.1.1 (h3.mono fun n hn => hn.1) one_pos
    exact (hB' _ _ _ _ _ (P.tendsToPerturbation hk) _ _ (h1 hc hx) (h1 hc' hy)).mono
      fun n hn γ hγ t => (hn γ hγ t).trans (le_max_right _ _)

end FurtherProofs.MonopoleKnot.SliceDatum
