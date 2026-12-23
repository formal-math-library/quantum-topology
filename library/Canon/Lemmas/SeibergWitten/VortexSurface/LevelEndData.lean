/-
Data of small values near the one-form at an end of a line.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLineEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Data near the ends of a line

At an end of a line of exact one-forms the monopoles have labels. So do the critical classes of
admissible perturbations near this one-form.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelEnd.exists_labelledDatum`: such data exist.
-/

open Filter MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Data with labels exist** near the one-form at an end of a line. They allow the reducible pairs
of values below `α`. -/
theorem IsLevelEnd.exists_labelledDatum {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {h b a ε E v v' α : ℝ}
    {ξ : D.Slice → Fin 3 → ℝ} (H : D.IsLevelEnd lab h b a ε E v v' ξ) (ha : ∃ l, a < A l)
    (hα : α ∈ Ioo v v') : ∃ X : ℕ → D.LabelledDatum lab a,
      D.TendsToForm (fun n => (X n).perturbation) (exactForm D.isLocalFrameOn ξ) ∧
        ∀ n, (X n).toChange = D.lowChange (X n).isTame α := by
  obtain ⟨l₀, hl₀⟩ := ha
  have hξ := H.isClusterLabelling.isTame 0
  obtain ⟨q, hq, hqa, hqξ⟩ := exists_tendsToForm hξ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.isClusterLabelling.exists_labelledDatum_lowChange (t := 0)
    (by simp) (fun hf x hx => H.value_mem hξ hf hx) hl₀ hqξ hq hqa hα)
  choose X hX using fun n => hN (n + N) (by lia)
  refine ⟨X, ?_, fun n => eq_lowChange (hX n)⟩
  have h1 (n : ℕ) : (X n).perturbation = q (n + N) := congrArg Change.perturbation (hX n)
  simpa only [h1] using hqξ.comp (tendsto_add_atTop_nat N)

end FurtherProofs.MonopoleKnot.SliceDatum
