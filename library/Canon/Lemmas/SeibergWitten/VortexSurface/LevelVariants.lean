/-
Data near the end of a line, with other allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledExists
import Canon.Lemmas.MonopoleFloer.Lines.Restrictions
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Other allowed pairs near the end of a line

Data near the end of a line have variants where the pairs of small values are allowed, and no other
ones.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelEnd.eventually_exists_isRestriction`
-/

open Filter MonopoleFloer Set

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- Data with other allowed pairs, near the end of a line. -/
theorem IsLevelEnd.eventually_exists_isRestriction {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {h b a ε E v v' α : ℝ}
    {ξ : D.Slice → Fin 3 → ℝ} (H : D.IsLevelEnd lab h b a ε E v v' ξ) (ha : ∃ l, a < A l)
    (hα : α ∈ Ioo v v') {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (exactForm D.isLocalFrameOn ξ)) : ∀ᶠ n in atTop,
      ∀ X : D.LabelledDatum lab a, X.perturbation = q n → ∃ (Z : D.LabelledDatum lab a) (E : _),
        X.IsRestriction Z E ∧ X.IsEquiv Z E ∧ Z.toChange = D.lowChange Z.isTame α := by
  have hH := H.isClusterLabelling
  obtain ⟨l₀, h₀⟩ := ha
  filter_upwards [hH.eventually_isRegular_lowChange (t := 0) ⟨le_rfl, zero_le_one⟩
    (fun hf x hx => H.value_mem (hH.isTame 0) hf hx) hq hα] with n h1 X hX
  generalize q n = p at h1 hX
  subst hX
  obtain ⟨hr, hm⟩ := h1 X.isTame X.isAdmissible
  obtain ⟨l, deg, hc⟩ := hH.exists_hasClusters h₀ (D.lowChange X.isTame α)
  let Z := X.withAllowed (D.lowChange X.isTame α).gaugeField_mem hr hc hm
  have hZ : X.IsVariant Z := ⟨_, _, _, _, _, _, _, rfl⟩
  obtain ⟨F, hF⟩ := hZ.exists_isRestriction
  exact ⟨Z, F, hF, hF.isEquiv, rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
