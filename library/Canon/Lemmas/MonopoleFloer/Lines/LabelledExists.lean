/-
Data whose generators have labels, near a path of one-forms.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Lines.ClusterClasses
import Canon.Lemmas.MonopoleFloer.Lines.LowLabels
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps

/-!
# Data with labels exist

The stationary pairs of a path of one-forms may lie in clusters with labels.  Near each one-form of
the path there are admissible perturbations, and in the end their generators have labels, too.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_labelledDatum_lowChange`: data
  of small values for given perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_labelledDatum`: data near each
  exact one-form of a path.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling

variable {Λ : Type*} {A : Λ → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E v v' t : ℝ} {l₀ : Λ}

/-- **Data of small values have labels** in the end, for admissible perturbations that tend to a
one-form.  In torsion classes the pairs with labels must have smaller values than the reducible
ones. -/
theorem exists_labelledDatum_lowChange {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) (ht : t ∈ Icc 0 1)
    (hT : HasFlatConnection D.isLocalFrameOn D.field → ∀ x,
      IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → (D.perturb (h.isTame t)).value x 0 ≤ v) ∧
          (x.2 = 0 → v' ≤ (D.perturb (h.isTame t)).value x 0)) (h₀ : a < A l₀)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hqw : D.TendsToForm q (w t)) (hq : ∀ n, IsTame D.isLocalFrameOn D.field (q n))
    (ha : ∀ n, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q n)) {α : ℝ}
    (hα : α ∈ Ioo v v') : ∀ᶠ n in atTop, ∃ X : D.LabelledDatum lab a,
      X.toChange = D.lowChange (hq n) α := by
  filter_upwards [h.eventually_isRegular_lowChange ht hT hqw hα] with n hn
  obtain ⟨hr, hm⟩ := hn (hq n) (ha n)
  obtain ⟨d⟩ := nonempty_orientationData D.contMDiff_field D.field_ne_zero (hq n) (ha n).1
  obtain ⟨p⟩ : Nonempty D.Slice := inferInstance
  obtain ⟨σ, hσ⟩ := exists_isGenericSection D.contMDiff_field D.field_ne_zero (hq n) (ha n) p
  obtain ⟨l, deg, hl⟩ := h.exists_hasClusters h₀ (D.lowChange (hq n) α)
  exact ⟨{ D.lowChange (hq n) α with
    isAdmissible := ha n
    isRegular := hr
    orientation := d
    point := p
    cut := ⟨σ, hσ⟩
    label := l
    degree := deg
    hasClusters := hl
    mem_allowed := hm }, rfl⟩

/-- **Data with labels exist** near each exact one-form of a path. -/
theorem exists_labelledDatum {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {P : DataPath Y} {s : ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {ξ ξ' : Y → Fin 3 → ℝ} {hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ}
    {hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'}
    (h : (P.datum s).IsClusterLabelling lab (P.exactLine s hξ hξ').form κ b a η E) (hv : v < v')
    (hT : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : MonopoleFloer.Field Y,
        IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
          (fun _ => ((P.exactLine s hξ hξ').form t, 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → ((P.datum s).perturb (h.isTame t)).value x 0 ≤ v) ∧
          (x.2 = 0 → v' ≤ ((P.datum s).perturb (h.isTame t)).value x 0)) (h₀ : a < A l₀)
    (ht : t ∈ Icc 0 1) : ∃ q, (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form t) ∧
      ∀ᶠ n in atTop, ∃ X : (P.datum s).LabelledDatum lab a, X.perturbation = q n := by
  have hu := (P.datum s).contMDiff_field
  have hu0 := (P.datum s).field_ne_zero
  have hw := h.isTame t
  obtain ⟨F, _, _, _, Q, hQ⟩ := exists_tameFamily_isAdmissiblePerturbation hu hu0 hw
    (hξ.add ((t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hξ')) fun _ _ => rfl
  choose ε hε ha using fun n : ℕ => hQ (1 / (n + 1)) (by positivity)
  have hq : (P.datum s).TendsToForm _ ((P.exactLine s hξ hξ').form t) :=
    ⟨F, _, _, ‹_›, Q, ε, squeeze_zero_norm (fun n => (hε n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat, fun _ _ => rfl⟩
  exact ⟨_, hq, (h.exists_labelledDatum_lowChange ht (fun hf => hT hf t ht) h₀ hq
    (fun n => isTame_add hu hu0 hw (Q.isTame (ε n))) ha (exists_between hv).choose_spec).mono
      fun _ ⟨X, hX⟩ => ⟨X, congrArg Change.perturbation hX⟩⟩

end FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling
