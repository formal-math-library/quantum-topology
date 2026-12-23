/-
Data of small values near a one-form whose stationary pairs have labels.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LowChange
import Canon.Lemmas.MonopoleFloer.Lines.NearStationary

/-!
# Data of small values with labels

Let the reducible zeros for a one-form have larger values than the stationary pairs with labels.
Then this holds for near perturbations, too.  So a bound in between gives regular data that contain
all pairs with labels.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_isRegular_lowChange`
-/

open Filter MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ}
  {b : ℝ → ℝ} {a η E : ℝ}

/-- **Regular data of small values** near a one-form, if the reducible zeros have larger values than
the pairs with labels. -/
theorem eventually_isRegular_lowChange (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ}
    (ht : t ∈ Icc 0 1) {v v' : ℝ} (hT : HasFlatConnection D.isLocalFrameOn D.field →
      ∀ x, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → (D.perturb (h.isTame t)).value x 0 ≤ v) ∧
          (x.2 = 0 → v' ≤ (D.perturb (h.isTame t)).value x 0))
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (w t)) {α : ℝ} (hα : α ∈ Ioo v v') :
    ∀ᶠ n in atTop, ∀ hq : IsTame D.isLocalFrameOn D.field (q n),
      IsAdmissiblePerturbation D.isLocalFrameOn D.field (q n) →
        (D.lowChange hq α).datum.IsRegular ∧ ∀ {x m},
          IsStationary D.isLocalFrameOn D.field (q n) x → x ∈ lab m → A m.label ≤ a →
            x ∈ (D.lowChange hq α).allowed := by
  have h1 : 0 < min (α - v) (v' - α) / 2 :=
    half_pos (lt_min (sub_pos.2 hα.1) (sub_pos.2 hα.2))
  filter_upwards [hq.eventually_exists_isStationary h.isLabelling (h.isTame t) (fun x hx hl =>
    (h.keepsLabels ht 0 0).exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
      (by simpa using hx) hl) h1] with n hn hq ha
  refine ⟨isRegular_lowChange hq ha fun hf x hx hx0 => ?_, fun {x m} hx hm hmA hf => ?_⟩
  · obtain ⟨x₀, h2, -, h3, -, h4⟩ := hn hq x hx
    have h5 := (hT hf x₀ h2).2 (h4 hx0)
    have h6 := min_le_right (α - v) (v' - α)
    linarith [(abs_le.1 h3).1, hα.2]
  · obtain ⟨x₀, h2, -, h3, h4, -⟩ := hn hq x hx
    have h5 := (hT hf x₀ h2).1 ⟨m, (h4 m).1 hm, hmA⟩
    have h6 := min_le_left (α - v) (v' - α)
    refine ⟨_, const_mem_gaugeGroup norm_one, ?_⟩
    rw [gaugeField_one]
    linarith [(abs_le.1 h3).2, hα.1]

end FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling
