/-
Normal maps between late data exist.
-/
import Canon.Lemmas.MonopoleFloer.Lines.EquivalentSteps
import Canon.Lemmas.MonopoleFloer.Lines.OtherPairs
import Canon.Lemmas.MonopoleFloer.Lines.WayEntries

/-!
# Normal maps exist

Let the stationary pairs of a family of data lie in clusters. Late data near two members of the
family are joined by a step, if these members are near each other. So over a connected set finitely
many steps lead from late data near one member to late data near any other one. Their maps are
equivalences of complexes that respect the clusters.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_forall_isLabelledStep`: steps.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_isNormalWay`: **normal maps exist.**
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath.HasClusters

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a κ γ η E i : ℝ} {b : V → ℝ}
  {P : DataPath Y V} {C : Set V} (h : P.HasClusters C lab a κ b γ η E i)
include h

/-- **Late data over near points** are joined by a labelled step. -/
theorem exists_forall_isLabelledStep {t : V} (ht : t ∈ C) {σ : ℝ} (hσ : 0 < σ) : ∃ δ > 0,
    ∀ s ∈ C, ∀ s' ∈ C, ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∀ (X : (P.datum s).LabelledDatum lab a)
        (X' : (P.datum s').LabelledDatum lab a), X.perturbation = q n → X'.perturbation = q' n →
          ∃ F, P.IsLabelledStep σ i (2 * i) X X' F ∧ IsActionEquiv A a X.label X.degree X'.label
            X'.degree X.counted.differential X.action X'.counted.differential X'.action F := by
  have hi := h.pos
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isEquiv ht hσ
  refine ⟨δ, hδ, fun s hs s' hs' hst hst' q q' hq hq' => ?_⟩
  have hS {u : V} (hu : u ∈ C) {q} (hq : (P.datum u).TendsToForm q (P.form u)) {α : ℝ}
      (hα : α ∈ Ioo (i / 2) (4 * i)) : ∀ᶠ n in atTop, ∀ X : (P.datum u).LabelledDatum lab a,
        X.perturbation = q n → P.IsStop 1 κ (b u) 1 α α X :=
    eventually_isStop (h.isClusterLabelling hu) (h.value hu) hq one_pos one_pos
      (by linarith [h.error_le_one]) hα hα
  filter_upwards [h1 s hs s' hs' hst hst' hq hq', hS hs hq (α := i) ⟨by linarith, by linarith⟩,
    hS hs' hq' (α := 2 * i) ⟨by linarith, by linarith⟩] with n h1 s1 s1' X X' hX hX'
  replace s1 := s1 X hX
  replace s1' := s1' X' hX'
  -- the pairs of small values
  obtain ⟨l, deg, hc⟩ :=
    (h.isClusterLabelling hs).exists_hasClusters h₀ ((P.datum s).lowChange X.isTame i)
  obtain ⟨l', deg', hc'⟩ :=
    (h.isClusterLabelling hs').exists_hasClusters h₀ ((P.datum s').lowChange X'.isTame (2 * i))
  let Z := X.withAllowed ((P.datum s).lowChange X.isTame i).gaugeField_mem s1.isRegular hc
    s1.mem_allowed
  let Z' := X'.withAllowed ((P.datum s').lowChange X'.isTame (2 * i)).gaugeField_mem s1'.isRegular
    hc' s1'.mem_allowed
  have hXZ : X.IsVariant Z := ⟨_, _, _, _, _, _, _, rfl⟩
  have hZX : Z'.IsVariant X' :=
    ⟨_, X'.gaugeField_mem, X'.isRegular, _, _, X'.hasClusters, X'.mem_allowed, rfl⟩
  obtain ⟨D, hD, hD'⟩ := SliceDatum.LabelledDatum.exists_isEquiv_of_isVariant hXZ
  obtain ⟨D₁, hD₁, hD₁'⟩ := SliceDatum.LabelledDatum.exists_isEquiv_of_isVariant hZX
  obtain ⟨G, hG, -, hGe⟩ := h1 Z Z' hX hX' rfl rfl one_pos
  exact ⟨D₁ ∘ₗ G ∘ₗ D, ⟨Z, Z', D, G, D₁, ⟨hXZ, hD'⟩, ⟨hZX, hD₁'⟩, rfl, rfl, hG, rfl⟩,
    hD₁.comp (hGe.comp hD)⟩

/-- **Late data are joined by normal maps** of each net, and these are equivalences. -/
theorem exists_isNormalWay (hC : IsPreconnected C) (N : P.Net C) {p p' : V} (hp : p ∈ C)
    (hp' : p' ∈ C) {q q'} (hq : P.TendsTo p q) (hq' : P.TendsTo p' q') : ∀ᶠ k in atTop,
      ∀ (X : (P.datum p).LabelledDatum lab a) (X' : (P.datum p').LabelledDatum lab a),
        X.perturbation = q k → X'.perturbation = q' k → ∃ F, IsNormalWay N i X X' F ∧
          IsActionEquiv A a X.label X.degree X'.label X'.degree X.counted.differential X.action
            X'.counted.differential X'.action F := by
  refine hC.induction₂' (fun p p' => ∀ q q', P.TendsTo p q → P.TendsTo p' q' → ∀ᶠ k in atTop,
      ∀ (X : (P.datum p).LabelledDatum lab a) (X' : (P.datum p').LabelledDatum lab a),
        X.perturbation = q k → X'.perturbation = q' k → ∃ F, IsNormalWay N i X X' F ∧
          IsActionEquiv A a X.label X.degree X'.label X'.degree X.counted.differential X.action
            X'.counted.differential X'.action F) (fun t ht => ?_)
    (fun u t u' _ ht _ h1 h2 q q' hq hq' => ?_) hp hp' q q' hq hq'
  · obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isLabelledStep ht N.size_pos
    have h2 {u u'} (hu : u ∈ C) (hu' : u' ∈ C) (hut : ‖u - t‖ ≤ δ) (hut' : ‖u' - t‖ ≤ δ) {q q'}
        (hq : P.TendsTo u q) (hq' : P.TendsTo u' q') : ∀ᶠ k in atTop,
          ∀ (X : (P.datum u).LabelledDatum lab a) (X' : (P.datum u').LabelledDatum lab a),
            X.perturbation = q k → X'.perturbation = q' k → ∃ F, IsNormalWay N i X X' F ∧
              IsActionEquiv A a X.label X.degree X'.label X'.degree X.counted.differential X.action
                X'.counted.differential X'.action F := by
      filter_upwards [h1 u hu u' hu' hut hut' hq.1 hq'.1, N.eventually_mem hu hq,
        N.eventually_mem hu' hq'] with k h1 h2 h3 X X' hX hX'
      obtain ⟨F, hF, hF'⟩ := h1 X X' hX hX'
      exact ⟨F, .step hu hu' (hX ▸ h2) (hX' ▸ h3) hF, hF'⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hδ)] with u hu hut
    rw [Metric.mem_closedBall, dist_eq_norm] at hut
    have h3 : ‖t - t‖ ≤ δ := by simpa using hδ.le
    exact ⟨fun _ _ => h2 ht hu h3 hut, fun _ _ => h2 hu ht hut h3⟩
  · obtain ⟨w, hw, h3⟩ := h.exists_labelledDatum ht
    filter_upwards [h1 q w hq hw, h2 w q' hw hq', h3] with k h1 h2 ⟨Z, hZ⟩ X X' hX hX'
    obtain ⟨F, hF, hF'⟩ := h1 X Z hX hZ
    obtain ⟨G, hG, hG'⟩ := h2 Z X' hZ hX'
    exact ⟨_, hF.comp hG, hG'.comp hF'⟩

end FurtherProofs.MonopoleKnot.DataPath.HasClusters
