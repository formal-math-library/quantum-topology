/-
Late data with fewer allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterFamilies
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.LevelVariants
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily

/-!
# Late data with fewer allowed pairs

The pairs which are allowed for late data can be cut down to those of values less than a number
between the values of the pairs with small labels and those of the reducible pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_subset`
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_exists_isRestriction`: near the beginning of
  a family of lines, with fewer pairs and with all pairs of small values.
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

/-- The pairs which are allowed for two regular data are allowed for a third one. -/
theorem IsRegular.inter {D : SliceDatum} (hD : D.IsRegular)
    {S : Set (MonopoleFloer.Field D.Slice)} {hS} (h : (D.allow S hS).IsRegular) :
    (D.allow (D.allowed ∩ S) fun g x hg hx =>
      ⟨D.gaugeField_mem g x hg hx.1, hS g x hg hx.2⟩).IsRegular where
  isMorse := hD.isMorse
  spinor_ne_zero hx := hD.spinor_ne_zero hx.1
  isRegular a b := hD.isRegular ⟨a.1, a.2.imp fun _ h => ⟨h.1.1, h.2⟩⟩
    ⟨b.1, b.2.imp fun _ h => ⟨h.1.1, h.2⟩⟩
  mem_allowed hx hz := ⟨hD.mem_allowed hx.1 hz, h.mem_allowed hx.2 hz⟩

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ}
  {b : ℝ → ℝ} {a η E : ℝ}

/-- **Late data with fewer allowed pairs**: those of values less than `α`. -/
theorem IsClusterLabelling.eventually_exists_subset (h : D.IsClusterLabelling lab w κ b a η E)
    (h₀ : ∃ l, a < A l) {t : ℝ} (ht : t ∈ Icc 0 1) {v v' : ℝ}
    (hT : HasFlatConnection D.isLocalFrameOn D.field →
      ∀ x, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x →
        ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → (D.perturb (h.isTame t)).value x 0 ≤ v) ∧
          (x.2 = 0 → v' ≤ (D.perturb (h.isTame t)).value x 0))
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (w t)) {α : ℝ} (hα : α ∈ Ioo v v') : ∀ᶠ n in atTop,
      ∀ X : D.LabelledDatum lab a, X.perturbation = q n → ∃ (Z : D.LabelledDatum lab a) (E : _),
        Z.IsRestriction X E ∧ Z.allowed ⊆ X.allowed ∧
          Z.allowed ⊆ (D.lowChange Z.isTame α).allowed := by
  obtain ⟨l₀, h₀⟩ := h₀
  filter_upwards [h.eventually_isRegular_lowChange ht hT hq hα] with n hn X hX
  generalize q n = p at hn hX
  subst hX
  obtain ⟨hr, hm⟩ := hn X.isTame X.isAdmissible
  obtain ⟨l, deg, hc⟩ := h.exists_hasClusters h₀ { X.toChange with
    allowed := X.allowed ∩ (D.lowChange X.isTame α).allowed
    gaugeField_mem := fun g x hg hx => ⟨X.gaugeField_mem g x hg hx.1,
      (D.lowChange X.isTame α).gaugeField_mem g x hg hx.2⟩ }
  let Z := X.withAllowed _ (X.isRegular.inter hr) hc fun hx hm' hA =>
    ⟨X.mem_allowed hx hm' hA, hm hx hm' hA⟩
  have hZ : Z.IsVariant X :=
    ⟨_, X.gaugeField_mem, X.isRegular, _, _, X.hasClusters, X.mem_allowed, rfl⟩
  obtain ⟨E, hE⟩ := hZ.exists_isRestriction
  exact ⟨Z, E, hE, inter_subset_left, inter_subset_right⟩

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}

/-- **(0) FEWER PAIRS.**  Late data near a one-form of small values: with fewer pairs, and with all
pairs of small values. -/
theorem exists_forall_exists_isRestriction {Λ : Type} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}
    (hΞ : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) (hv : v ∈ Ioo (α / 2) α)
    (hv' : α < v') {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w)
    (hwΞ : ∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) {κ γ η E' : ℝ} {b : ℝ → ℝ}
    (hcl : hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α)
    {X : ℕ → (P.datum s).LabelledDatum lab a}
    (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w 0)) : ∃ α₀ < v, ∀ᶠ n in atTop,
      ∃ (X₀ Z : (P.datum s).LabelledDatum lab a) (e : _) (e' : _), X₀.IsRestriction (X n) e ∧
        (X n).IsRestriction Z e' ∧ X₀.allowed ⊆ (X n).allowed ∧
        X₀.allowed ⊆ ((P.datum s).lowChange X₀.isTame α₀).allowed ∧
        Z.toChange = (P.datum s).lowChange Z.isTame α := by
  obtain ⟨_, c, -, hlev, -⟩ := (hΞ.isRegionLine (left_mem_Icc.2 zero_le_one)).exists_isLevelEnd
  have h1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h2 : (P.datum s).IsClusterLabelling lab (fun _ => w 0) h (fun _ => c) a ε E := by
    rw [hwΞ 0]
    exact hlev.isClusterLabelling
  refine ⟨(α / 2 + v) / 2, by linarith [hv.1], ?_⟩
  filter_upwards [h2.eventually_exists_subset hcl.exists_lt h1 (v := α / 2) (v' := 4 * α)
      (fun hf x hx => hcl.value h1 hf x hx) hX (α := (α / 2 + v) / 2)
      ⟨by linarith [hv.1], by linarith [hv.2, hcl.pos]⟩,
    hlev.eventually_exists_isRestriction hcl.exists_lt ⟨hv.2, hv'⟩ (hwΞ 0 ▸ hX)] with n h3 h4
  obtain ⟨X₀, e, h5, h6, h7⟩ := h3 (X n) rfl
  obtain ⟨Z, e', h8, -, h9⟩ := h4 (X n) rfl
  exact ⟨X₀, Z, e, e', h5, h8, h6, h7, h9⟩

end DataPath

end FurtherProofs.MonopoleKnot
