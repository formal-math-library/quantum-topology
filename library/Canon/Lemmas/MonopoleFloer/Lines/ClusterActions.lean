/-
The differential and the action of monopole Floer theory respect the clusters.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterClasses
import Canon.Lemmas.MonopoleFloer.Lines.ClusterLabels
import Canon.Lemmas.MonopoleFloer.Lines.JoinedClasses
import Canon.Lemmas.MonopoleFloer.Lines.NearForms

/-!
# The complex of a datum with labels

The stationary pairs of a one-form may lie in clusters with labels that do not rise along
trajectories.  Then the differential and the action of near regular data respect the clusters.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm.exists_keepsLabels`: labels persist.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_isClusterMap`: the maps.
-/

open Filter Manifold MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix_single_apply)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ}

/-- Labels that do not rise along the trajectories of a one-form persist for near perturbations. -/
theorem TendsToForm.exists_keepsLabels {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : D.Slice → Fin 3 → ℝ}
    (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) {B : ℕ → ℝ} {N : ℕ} {E : ℝ}
    (h : KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w, 0)) B N 0 E)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q w) :
    ∃ ρ > 0, ∀ᶠ n in atTop,
      KeepsLabels D.isLocalFrameOn D.field lab (fun _ : Unit => q n) B N ρ E :=
  h.exists_eventually D.contMDiff_field D.field_ne_zero (q := fun n _ => q n)
    (fun _ => (hq.isTameFamily hw).1) (fun _ => hw) (fun _ => (hq.isTameFamily hw).2) hlab

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {w : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ}
  {a η E : ℝ}

/-- **The differential and the action** respect the clusters. -/
theorem IsClusterLabelling.eventually_isClusterMap
    (h : (P.datum s).IsClusterLabelling lab w κ b a η E) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {t : ℝ} (ht : t ∈ Icc 0 1) {q}
    (hq : (P.datum s).TendsToForm q (w t)) :
    ∀ᶠ n in atTop, ∀ X : (P.datum s).LabelledDatum lab a, X.perturbation = q n →
      IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential ∧
        IsFilteredMap A a X.label X.label X.action := by
  obtain ⟨ρ, hρ, h1⟩ := hq.exists_keepsLabels h.isLabelling (h.isTame t)
    (h.keepsLabels ht (fun _ => 1) 0)
  filter_upwards [h1, h.eventually_isLevelled rfl ht hq (ε := 1) (by linarith) one_pos]
    with n h1 h2 X hX
  rw [← hX] at h1 h2
  have h3 : X.toChange.datum.IsLevelled lab κ (b t) a 1 := by
    have h3 := h2 X.isTame
    exact ⟨h3.neg_two_le, h3.exists_mem, h3.abs_sub_le⟩
  have key {e : ℤ} (he : e ≤ 0) {F : Module.End ℤ (X.toChange.datum.CriticalClass →₀ ℤ)}
      (hF : ∀ g g', F (.single g 1) g' ≠ 0 →
        X.toChange.AreJoined X.toChange (fun _ : Unit => X.perturbation) (fun _ => 1) 0 ρ e g g') :
      IsClusterMap A a X.label X.degree X.label X.degree e F :=
    isClusterMap_of_areJoined h.isLabelling h1 ⟨(), rfl⟩ hκ h3 h3 (by simp) le_rfl hE X.hasClusters
      X.hasClusters he hF
  have := X.isRegular.finite_criticalClass
  refine ⟨key (by norm_num) fun g g' hg => Change.areJoined_of_differential X.isRegular
    X.orientation (i := ()) rfl le_rfl (fun _ => zero_le_one) hρ.le hg,
    (key (e := -2) (by norm_num) fun g g' hg => ?_).isFilteredMap⟩
  have h4 : X.action (.single g 1) g' = integralCut X.orientation X.cut g g' :=
    (mapOfMatrix_single_apply _ g 1 g').trans (one_mul _)
  rw [h4] at hg
  exact Change.areJoined_of_integralCut X.isRegular X.orientation X.cut (i := ()) rfl le_rfl
    (fun _ => zero_le_one) hρ.le hg

end FurtherProofs.MonopoleKnot.SliceDatum
