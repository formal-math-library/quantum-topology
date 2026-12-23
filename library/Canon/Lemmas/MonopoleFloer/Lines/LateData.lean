/-
Late data of a family whose stationary pairs lie in clusters.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.ClusterFamilies
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.MonopoleFloer.Lines.LabelledExists
import Canon.Lemmas.MonopoleFloer.Lines.OnlyGenerators
import Canon.Lemmas.MonopoleFloer.Lines.WayEntries

/-!
# Late data of a family with clusters

Let the stationary pairs of a family of data lie in clusters, and let admissible perturbations tend
to the one-form of a member of the family. Then the late data have labels, and their differentials
respect the clusters. If one monopole of the member is alone with its label, then the late data have
one generator with this label.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.eventually_isClusterMap`: the differentials.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_labelledDatum`: late data with labels.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.hasOnly`: one generator with a given label.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath.HasClusters

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a κ γ η E i : ℝ} {b : V → ℝ}
  {P : DataPath Y V} {C : Set V} (h : P.HasClusters C lab a κ b γ η E i)
include h

/-- The differentials of late data respect the clusters. -/
theorem eventually_isClusterMap {p : V} (hp : p ∈ C) {q}
    (hq : (P.datum p).TendsToForm q (P.form p)) : ∀ᶠ n in atTop,
      ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q n →
        IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential := by
  have hE : 5 * ((a + 4) / κ) + 2 ≤ E := by
    have := h.factor_pos
    have h1 : (a + 4) / κ ≤ (|a| + 4) / κ := by gcongr; exact le_abs_self a
    have h2 : 0 ≤ (|a| + 4) / κ := by positivity
    linarith [h.le_energy]
  exact (SliceDatum.IsClusterLabelling.eventually_isClusterMap
    (P := P.comp (contDiff_const (c := p))) (s := 0) (h.isClusterLabelling hp) h.factor_pos
    h.error_le_one hE ⟨le_rfl, zero_le_one⟩ hq).mono fun n hn X hX => (hn X hX).1

/-- **Late data have labels**, for some admissible perturbations that tend to the one-form of a
point. -/
theorem exists_labelledDatum {p : V} (hp : p ∈ C) : ∃ q, P.TendsTo p q ∧
    ∀ᶠ k in atTop, ∃ X : (P.datum p).LabelledDatum lab a, X.perturbation = q k := by
  have := h.pos
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  obtain ⟨q, hq, ha, hqw⟩ := SliceDatum.exists_tendsToForm (D := P.datum p) (P.isTame p)
  exact ⟨q, ⟨hqw, ha⟩, ((h.isClusterLabelling hp).exists_labelledDatum_lowChange
    ⟨le_rfl, zero_le_one⟩ (h.value hp) h₀ hqw hq ha (α := i) ⟨by linarith, by linarith⟩).mono
      fun k ⟨X, hX⟩ => ⟨X, congrArg SliceDatum.Change.perturbation hX⟩⟩

/-- **One monopole with a label** gives one generator with it, for some late data. It has a sign, if
all late data have signs. -/
theorem hasOnly {p : V} (hp : p ∈ C) {x : MonopoleFloer.Field Y} {m : GradedLabel A}
    (hx : ((P.datum p).perturb (P.isTame p)).IsNondegenerate x) (hxm : x ∈ lab m)
    (hu : ∀ y, IsStationary (P.datum p).isLocalFrameOn (P.datum p).field (fun _ => (P.form p, 0))
      y → ∀ l, y ∈ lab l → l.label = m.label →
        ∃ g ∈ gaugeGroup Y, gaugeField (P.datum p).isLocalFrameOn (P.datum p).field g x = y)
    (ha : A m.label ≤ a) {σ : SignSystem A a} (hσ : ∀ {q}, P.TendsTo p q → ∀ᶠ k in atTop,
      ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q k → ∀ g, X.label g = m.label →
        ∃ μ : ℤˣ, σ _ _ X g μ) : P.HasOnly lab m.label σ p := by
  obtain ⟨q, hq, h1⟩ := h.exists_labelledDatum hp
  refine ⟨q, hq, ?_⟩
  filter_upwards [h1, hσ hq, (h.isClusterLabelling hp).eventually_exists_label_eq_iff
    ⟨le_rfl, zero_le_one⟩ hq.1 hx hxm hu ha] with k ⟨X, hX⟩ h2 h3
  obtain ⟨g, hg⟩ := h3 X hX
  obtain ⟨μ, hμ⟩ := h2 X hX g ((hg g).2 rfl)
  exact ⟨X, g, μ, hX, hg, hμ⟩

end FurtherProofs.MonopoleKnot.DataPath.HasClusters
