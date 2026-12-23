/-
Short steps between late data with clusters are equivalences.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FactoredClusters
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.ClusterFamilies
import Canon.Lemmas.MonopoleFloer.Lines.LabelledSteps
import Canon.Lemmas.MonopoleFloer.Lines.LateData
import Canon.Lemmas.MonopoleFloer.Lines.NextLabels
import Canon.Lemmas.MonopoleFloer.Lines.NormalMaps
import Canon.Lemmas.MonopoleFloer.Lines.ShortKeeps
import Canon.Lemmas.MonopoleFloer.Lines.SlowActions
import Canon.Lemmas.MonopoleFloer.Lines.StepLabels

/-!
# Short steps are equivalences

Let the stationary pairs of a family of data lie in clusters.  Late data near one member of the
family are joined to late data near another one by a short step, from all pairs of small values to
pairs of values that may be twice as large.  Its continuation map respects the clusters, and it is
an equivalence of complexes.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.eventually_exists_isRestriction`: late data
  where all pairs of small values are allowed.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.exists_forall_isEquiv`: **the equivalences**.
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

/-- **Late data where all pairs of small values are allowed**, with the perturbations of given data
with labels. -/
theorem eventually_exists_isRestriction {p : V} (hp : p ∈ C) {q}
    (hq : (P.datum p).TendsToForm q (P.form p)) {α : ℝ} (hα : α ∈ Ioo (i / 2) (4 * i)) :
    ∀ᶠ n in atTop, ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q n →
      ∃ (Z : (P.datum p).LabelledDatum lab a) (E : _), Z.IsRestriction X E ∧
        Z.toChange = (P.datum p).lowChange X.isTame α ∧
        Z.toChange = (P.datum p).lowChange Z.isTame α := by
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  filter_upwards [eventually_isStop (h.isClusterLabelling hp) (h.value hp) hq one_pos one_pos
    (by linarith [h.error_le_one]) hα hα] with n hn X hX
  obtain ⟨l, deg, hc⟩ :=
    (h.isClusterLabelling hp).exists_hasClusters h₀ ((P.datum p).lowChange X.isTame α)
  let Z := X.withAllowed ((P.datum p).lowChange X.isTame α).gaugeField_mem (hn X hX).isRegular hc
    (hn X hX).mem_allowed
  obtain ⟨E, hE⟩ := SliceDatum.LabelledDatum.IsVariant.exists_isRestriction (X := Z) (Z := X)
    ⟨_, X.gaugeField_mem, X.isRegular, _, _, X.hasClusters, X.mem_allowed, rfl⟩
  exact ⟨Z, E, hE, rfl, rfl⟩

/-- Degrees and values that hardly rise belong to labels that do not rise. -/
private theorem label_le {s s' : V} (hs : s ∈ C) {θ : ℝ} (hθ : 0 < θ) (hθγ : θ ≤ γ / 5)
    (hb : |b s - b s'| ≤ θ) {c : (P.datum s).Change} {c' : (P.datum s').Change}
    (hc : c.datum.IsLevelled lab κ (b s) a θ) (hc' : c'.datum.IsLevelled lab κ (b s') a θ)
    {l deg l' deg'} (hl : c.datum.HasClusters lab a l deg)
    (hl' : c'.datum.HasClusters lab a l' deg') {j : ℤ} (hj : j ≤ 1) {g g'} (hg : A (l g) ≤ a)
    (hn : c.datum.IsNext c'.datum j 1 g g') :
    A (l' g') ≤ A (l g) := by
  have h1 : κ * (1 + 2 * Real.pi ^ 2 * j) ≤ κ * (200 + 20 * Real.pi ^ 2) / 10 := by
    have h2 : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have h3 := h.factor_pos
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ * Real.pi ^ 2 by positivity)]
  exact SliceDatum.IsLevelled.label_le_of_isNext (h.isClusterLabelling hs).isLabelling h.gap
    h.factor_pos.le hθ hc hc' hl hl' (by linarith [h.factor_le]) hn hg

/-- **Late data over near points**: the continuation map of a short step from all pairs of small
values to pairs of values that may be twice as large is an equivalence.  It counts the monopoles of
one equation. -/
theorem exists_forall_isEquiv {t : V} (ht : t ∈ C) {σ : ℝ} (hσ : 0 < σ) : ∃ δ > 0,
    ∀ s ∈ C, ∀ s' ∈ C, ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∀ (X : (P.datum s).LabelledDatum lab a)
        (X' : (P.datum s').LabelledDatum lab a), X.perturbation = q n → X'.perturbation = q' n →
          X.toChange = (P.datum s).lowChange X.isTame i →
          X'.toChange = (P.datum s').lowChange X'.isTame (2 * i) → ∀ {ε : ℝ}, 0 < ε → ∃ F,
            P.IsShortMap s σ X.isRegular X.orientation X'.isRegular X'.orientation F ∧
            P.IsStepCount t ε X.isRegular X.orientation X'.isRegular X'.orientation F ∧
            IsActionEquiv A a X.label X.degree X'.label X'.degree X.counted.differential X.action
              X'.counted.differential X'.action F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hi := h.pos
  have hγ := h.gap_pos
  have hE : 256 * ((a + 4) / κ) + 256 ≤ E := le_trans (by
    have := h.factor_pos
    gcongr
    exact le_abs_self a) h.le_energy
  obtain ⟨l₀, h₀⟩ := h.exists_lt
  obtain ⟨n₀, h1⟩ := P.exists_isFactored_of_keepsNear t one_pos
  obtain ⟨ρ₁, hρ₁, h2⟩ := P.exists_forall_keepsNear t (max n₀ 98) (half_pos hi)
  obtain ⟨ρ₂, hρ₂, h1⟩ := h1 ρ₁ hρ₁
  obtain ⟨ρ₃, hρ₃, h3⟩ := P.exists_action_sub_eq_of_isMapOf t one_pos
  obtain ⟨ρ₄, hρ₄, h4⟩ := P.exists_forall_eventually_isShortMap h.continuousOn
    (fun _ => h.isClusterLabelling) (fun _ hs _ ht m _ hx => h.transfer_mem_iff hs ht hx m)
    h.factor_pos h.error_le_one hE ht hρ₁
  obtain ⟨θ, hθ, hηθ, hθγ⟩ : ∃ θ > 0, η < θ ∧ θ ≤ γ / 5 :=
    ⟨γ / 5, by positivity, by linarith [h.error_le], le_rfl⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousOn_iff.1 h.continuousOn t ht (θ / 2) (half_pos hθ)
  obtain ⟨ρ, hρ, e2, e3, e4, eσ⟩ : ∃ ρ > 0, ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ ≤ ρ₄ ∧ ρ ≤ σ / 2 :=
    ⟨min ρ₂ (min ρ₃ (min ρ₄ (σ / 2))), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨min (ρ / 16) (δ / 2), by positivity, fun s hs s' hs' hst hst' q q' hq hq' => ?_⟩
  simp only [le_min_iff] at hst hst'
  have hbb : |b s - b s'| ≤ θ := by
    have h3 := hb s hs (by rw [dist_eq_norm]; linarith)
    have h4 := hb s' hs' (by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq] at h3 h4
    have h5 := abs_sub_le (b s) (b t) (b s')
    rw [abs_sub_comm (b t)] at h5
    linarith
  have hbb' : |b s' - b s| ≤ θ := abs_sub_comm (b s) (b s') ▸ hbb
  have hbb₀ (u : V) : |b u - b u| ≤ θ := by simpa using hθ.le
  have hS {u : V} (hu : u ∈ C) {q} (hq : (P.datum u).TendsToForm q (P.form u)) {α : ℝ}
      (hα : i / 2 < α) (hα' : α < 4 * i) : ∀ᶠ n in atTop,
        ∀ X : (P.datum u).LabelledDatum lab a, X.perturbation = q n → P.IsStop ρ κ (b u) θ α α X :=
    eventually_isStop (h.isClusterLabelling hu) (h.value hu) hq hρ hθ hηθ ⟨hα, hα'⟩ ⟨hα, hα'⟩
  filter_upwards [h4 ρ ⟨hρ, e4⟩ s hs s' hs' hst.1 hst'.1 hq hq',
    hS hs hq (α := 5 / 2 * i) (by linarith) (by linarith),
    hS hs' hq' (α := 3 * i) (by linarith) (by linarith), h.eventually_isClusterMap hs hq,
    h.eventually_isClusterMap hs' hq'] with n h4 s₁ s₁' hd hd' X X' hX hX' hX₀ hX₀' ε hε
  replace s₁ := s₁ X hX
  replace s₁' := s₁' X' hX'
  have hk {u u' : V} {c : (P.datum u).Change} {c' : (P.datum u').Change} {α α' : ℝ}
      (hc : c = (P.datum u).lowChange c.isTame α) (hc' : c' = (P.datum u').lowChange c'.isTame α')
      (hα : α + i / 2 ≤ α') {m : ℕ} (hm : m ≤ max n₀ 98) : P.KeepsNear t ρ₁ m c c' := by
    rw [hc, hc']
    exact KeepsNear.of_le (fun {_} => h2 _ _ hα) hm
  obtain ⟨F, hF, hFb, hFc⟩ := h4 X X' hX hX' (hk hX₀ hX₀' (by linarith) (le_max_right _ _)) hε
  obtain ⟨L, hL1, hL, e, he, hFm⟩ := hF
  refine ⟨F, ⟨L, hL1, ⟨fun τ => (norm_sub_le_norm_sub_add_norm_sub _ t _).trans ?_,
    fun τ => (hL.norm_deriv_le τ).trans (by linarith), hL.exists_eq⟩, e, he, hFm.mono fun ζ hζ =>
      ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans (by linarith)⟩⟩, hFb, ?_⟩
  · rw [norm_sub_rev t s]
    linarith [hL.norm_sub_le τ, hst.1]
  suffices hFe : IsActionEquiv A a X.label X.degree X'.label X'.degree X.counted.differential
      X.action X'.counted.differential X'.action (e • F) by
    have h5 : e • e • F = F := by rw [smul_smul, Int.units_mul_self, one_smul]
    exact h5 ▸ hFe.units_smul e
  replace hFc : IsClusterMap A a X.label X.degree X'.label X'.degree 0 (e • F) :=
    fun g hg g' h5 => hFc g hg g' fun h6 => h5 <| by
      rw [Units.smul_def, LinearMap.smul_apply, Finsupp.smul_apply, h6, smul_zero]
  -- more allowed pairs
  have hle {u : V} {p} (hp : IsTame (P.datum u).isLocalFrameOn (P.datum u).field p) {α α' : ℝ}
      (h : α ≤ α') : ((P.datum u).lowChange hp α).allowed ⊆ ((P.datum u).lowChange hp α').allowed :=
    fun x hx hf => (hx hf).imp fun g hg => ⟨hg.1, hg.2.trans_le h⟩
  have hS₀ : X.allowed = _ := congrArg SliceDatum.Change.allowed hX₀
  have hS₀' : X'.allowed = _ := congrArg SliceDatum.Change.allowed hX₀'
  let Z : X.counted.Enlargement :=
    { allowed := ((P.datum s).lowChange X.isTame (5 / 2 * i)).allowed
      gaugeField_mem := ((P.datum s).lowChange X.isTame (5 / 2 * i)).gaugeField_mem
      subset := hS₀.subset.trans (hle _ (by linarith))
      isRegular := s₁.isRegular }
  let Z' : X'.counted.Enlargement :=
    { allowed := ((P.datum s').lowChange X'.isTame (3 * i)).allowed
      gaugeField_mem := ((P.datum s').lowChange X'.isTame (3 * i)).gaugeField_mem
      subset := hS₀'.subset.trans (hle _ (by linarith))
      isRegular := s₁'.isRegular }
  let U := (P.toLine L).change X.toChange X'.toChange
  have hR := U.bundle.isFormRange_norm_le U.core hρ
  have hflat : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field ∧
      HasFlatConnection (P.datum s').isLocalFrameOn (P.datum s').field ∨
        X.allowed = univ ∧ X'.allowed = univ := by
    by_cases hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field
    · exact .inl ⟨hf, hasFlatConnection hf⟩
    · exact .inr ⟨hS₀.trans (eq_univ_of_forall fun _ h => (hf h).elim),
        hS₀'.trans (eq_univ_of_forall fun _ h => (hf (hasFlatConnection h)).elim)⟩
  obtain ⟨-, hF⟩ := h1 (L := L) (L' := .step s' s) hL1 rfl (hL.mono e2)
    (TimeLine.isSlow_step (hst'.1.trans (by linarith)) (hst.1.trans (by linarith)))
    (s₁.isNearChange.mono e2) (s₁'.isNearChange.mono e2) hflat (d := X.orientation)
    (d' := X'.orientation) (X := Z) (X' := Z') (hk hX₀ hX₀' (by linarith) (le_max_left _ _))
    (hk hX₀' (α' := 5 / 2 * i) rfl (by linarith) (le_max_left _ _))
    (hk hX₀ (α' := 5 / 2 * i) rfl (by linarith) (le_max_left _ _))
    (hk (α := 5 / 2 * i) (α' := 3 * i) rfl rfl (by linarith) (le_max_left _ _))
    (hk hX₀' (α' := 3 * i) rfl (by linarith) (le_max_left _ _)) hR fun ζ hζ x => (hζ.2.2 x).trans e2
  obtain ⟨G, F', H, H', hG, hF'⟩ := hF hFm
  obtain ⟨W, hW, hWn⟩ := h3 hL1 (hL.mono e3) (s₁.isNearChange.mono e3) (s₁'.isNearChange.mono e3) hR
    (fun ζ hζ x => (hζ.2.2 x).trans e3) hFm X.cut X'.cut
  obtain ⟨l, deg, hc⟩ :=
    (h.isClusterLabelling hs).exists_hasClusters h₀ ((P.datum s).lowChange X.isTame (5 / 2 * i))
  obtain ⟨l', deg', hc'⟩ :=
    (h.isClusterLabelling hs').exists_hasClusters h₀ ((P.datum s').lowChange X'.isTame (3 * i))
  -- the levels do not depend on the allowed pairs
  have hV (S) (hS) : SliceDatum.IsLevelled (SliceDatum.Change.datum
      { X.toChange with allowed := S, gaugeField_mem := hS }) lab κ (b s) a θ :=
    ⟨s₁.isLevelled.1, s₁.isLevelled.2, s₁.isLevelled.3⟩
  have hV' (S) (hS) : SliceDatum.IsLevelled (SliceDatum.Change.datum
      { X'.toChange with allowed := S, gaugeField_mem := hS }) lab κ (b s') a θ :=
    ⟨s₁'.isLevelled.1, s₁'.isLevelled.2, s₁'.isLevelled.3⟩
  have hl := X.hasClusters.exists_label_eq hc fun hx hm hA => Z.subset (X.mem_allowed hx hm hA)
  have hl₁ := hc.exists_label_eq (hS := X.gaugeField_mem) X.hasClusters X.mem_allowed
  have hl' := X'.hasClusters.exists_label_eq hc' fun hx hm hA => Z'.subset (X'.mem_allowed hx hm hA)
  have hl₁' := hc'.exists_label_eq (hS := X'.gaugeField_mem) X'.hasClusters X'.mem_allowed
  obtain ⟨F'', hFF⟩ := hG.exists_isClusterEquiv hF' (A := A) (a := a) (l := X.label)
    (l' := X'.label) (l₁ := l) (l₁' := l')
    (fun g hg => hg.elim (fun hg => (hl g hg).elim fun _ h => h.1)
      fun hg => (hl₁ _ hg).elim fun _ h => h.1.symm)
    (fun g hg => hg.elim (fun hg => (hl' g hg).elim fun _ h => h.1)
      fun hg => (hl₁' _ hg).elim fun _ h => h.1.symm)
    (fun g hg => (hl₁ g hg).elim fun h _ => ⟨⟨g.1, h⟩, rfl⟩)
    (fun g hg => (hl₁' g hg).elim fun h _ => ⟨⟨g.1, h⟩, rfl⟩) (hd X hX) (hd' X' hX') hFc
    (fun g hg g' h1 => h.label_le hs' hθ hθγ hbb' s₁'.isLevelled (hV _ Z.gaugeField_mem)
      X'.hasClusters hc zero_le_one hg (hG.isNext_right h1))
    (fun g hg g' h1 => h.label_le hs hθ hθγ hbb (hV _ Z.gaugeField_mem) (hV' _ Z'.gaugeField_mem) hc
      hc' zero_le_one hg (hF'.isNext_right h1))
    (fun g hg g' h1 => h.label_le hs hθ hθγ (hbb₀ s) s₁.isLevelled (hV _ Z.gaugeField_mem)
      X.hasClusters hc le_rfl hg (hG.isNext_homotopy h1))
    (fun g hg g' h1 => h.label_le hs' hθ hθγ (hbb₀ s') s₁'.isLevelled (hV' _ Z'.gaugeField_mem)
      X'.hasClusters hc' le_rfl hg (hF'.isNext_homotopy h1))
  exact ⟨⟨F'', hFF⟩, W, fun g hg g' h1 => h.label_le hs hθ hθγ hbb s₁.isLevelled s₁'.isLevelled
    X.hasClusters X'.hasClusters (by norm_num) hg (hWn h1),
      fun g _ => LinearMap.congr_fun hW (single g 1)⟩

end FurtherProofs.MonopoleKnot.DataPath.HasClusters
