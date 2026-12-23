/-
The solutions in the region of a line are counted by normal maps.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterSums
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.SeibergWitten.VortexSurface.EqualCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.FewerPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.LevelEndData
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLineMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionSteps
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingRegions

/-!
# Lines and normal maps

A family of lines begins with a line at rest, and each of the lines has a region of solutions.  Then
the solutions in the region of the last line are counted, between generators with one label, by a
composite of short steps.  The proof follows the family: the region of a line and a short step count
the solutions in the region of a near line.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNormalWay`
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open SliceDatum.LabelledDatum (label_eq)

/-- Classes of small action are generators of both data. -/
private theorem exists_isRepresentedBy {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X Z : D.LabelledDatum lab a}
    (h : X.IsVariant Z) {g : X.toChange.datum.CriticalClass} (hg : A (X.label g) ≤ a) :
    ∃ k : Z.toChange.datum.CriticalClass, Z.label k = X.label g ∧
      ∃ x, g.IsRepresentedBy x ∧ k.IsRepresentedBy x := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := X.hasClusters.exists_label_eq hc hm g hg
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  exact ⟨⟨g.1, h1⟩, h2, x, hx, hx⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- The solutions in the region of each line are counted by normal maps, if few pairs are allowed
before the line. -/
private theorem exists_forall_isNormalWay_of_subset (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0,
    ∀ {s : ℝ} {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
      {l : GradedLabel A} {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ},
    C₀ ≤ C → (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ →
    0 < h → ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E →
    A l.label ≤ a → v < α → α < v' → (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R → ∀ {α₀ : ℝ}, α₀ < v →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
    ∀ {κ γ η E' : ℝ} {b : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α →
    ∀ (N : hw.toPath.Net (Icc 0 1)) {X₀ X Z : ℕ → (P.datum s).LabelledDatum lab a}
      {e : ∀ n, ((X₀ n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
        ((X n).toChange.datum.CriticalClass →₀ ℤ)}
      {e' : ∀ n, ((X n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
        ((Z n).toChange.datum.CriticalClass →₀ ℤ)},
    (∀ n, (X₀ n).IsRestriction (X n) (e n)) → (∀ n, (X n).IsRestriction (Z n) (e' n)) →
    (∀ n, (X₀ n).allowed ⊆ ((P.datum s).lowChange (X₀ n).isTame α₀).allowed) →
    (∀ n, (Z n).toChange = (P.datum s).lowChange (Z n).isTame α) → ∀ {S' : ℝ}, S ≤ S' → 1 ≤ S' →
    ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ∀ {X' : ℕ → (P.datum s).LabelledDatum lab a},
    (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) →
    ∀ {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β : ℕ → ℝ},
    IsLineSequence X₀ X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) S' p →
    Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop,
      ∀ {σ : (X₀ n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) →
        (∀ g, (X₀ n).label g = l.label → g = σ) → ∀ {f},
        IsCountMap (X₀ n) (X' n) (p n) (fluxBorder P s (Ξ u) (φ u) R (β n)) f →
        ∃ F, (X n).IsEquiv (X' n) F ∧ IsNormalWay N α ((X n).on hw 0) ((X' n).on hw u) F ∧
          ∃ z : (X' n).toChange.datum.CriticalClass →₀ ℤ,
            (∀ g, z g ≠ 0 → (X' n).label g = l.label) ∧ ∀ g, (X' n).label g = l.label →
              f (single σ 1) g = F (e n (single σ 1)) g + (X' n).counted.differential z g := by
  obtain ⟨C₁, hC₁, hbase⟩ := exists_forall_isNormalWay_rest hP
  obtain ⟨C₂, hC₂, hcount⟩ := exists_forall_isCountMap_eq hP
  obtain ⟨C₃, hC₃, hregion⟩ := exists_isRegionMap hP
  obtain ⟨C₄, hC₄, hstep⟩ := exists_forall_isLabelledStep_comp hP
  refine ⟨max (max C₁ C₂) (max C₃ C₄), by positivity,
    fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC hΞ hφ hh hε hR hE₀ hE hl hv hv' h0 hφ0 {α₀} hα₀
      {w} hw hwΞ {κ γ η E' b} hcl N {X₀ X Z e e'} he he' hX₀ hZ {S'} hS' h1S' {u₁} hu₁ {X₁} hX₁
      {p₁ β₁} hp₁ hβ₁ => ?_⟩
  simp only [max_le_iff] at hC
  let Q (u : ℝ) : Prop := ∀ X' : ℕ → (P.datum s).LabelledDatum lab a,
    (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) →
    ∀ {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β : ℕ → ℝ},
    IsLineSequence X₀ X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) S' p →
    Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop,
      ∀ {σ : (X₀ n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) →
        (∀ g, (X₀ n).label g = l.label → g = σ) → ∀ {f},
        IsCountMap (X₀ n) (X' n) (p n) (fluxBorder P s (Ξ u) (φ u) R (β n)) f →
        ∃ F, (X n).IsEquiv (X' n) F ∧ IsNormalWay N α ((X n).on hw 0) ((X' n).on hw u) F ∧
          ∃ z : (X' n).toChange.datum.CriticalClass →₀ ℤ,
            (∀ g, z g ≠ 0 → (X' n).label g = l.label) ∧ ∀ g, (X' n).label g = l.label →
              f (single σ 1) g = F (e n (single σ 1)) g + (X' n).counted.differential z g
  suffices Q u₁ from this X₁ hX₁ hp₁ hβ₁
  -- from one line to a near one
  have key (u₀) (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      |u - u₀| ≤ δ → |u' - u₀| ≤ δ → Q u → Q u' := by
    obtain ⟨δ, hδ, hstep⟩ :=
      hstep hC.2.2 hΞ hφ hh hε hR hE₀ hE hl hα₀ hw hwΞ hcl N.size_pos hS' h1S' u₀ hu₀
    refine ⟨δ, hδ, fun u hu u' hu' huδ huδ' hQ X'' hX'' p'' β'' hp'' hβ'' => ?_⟩
    have hline := hΞ.isRegionLine hu
    obtain ⟨b₁, b₂, -, hl₂, -⟩ := hline.exists_isLevelEnd
    obtain ⟨b₁', b₂', -, hl₂', -⟩ := (hΞ.isRegionLine hu').exists_isLevelEnd
    obtain ⟨X', hX', hXc⟩ := hl₂.exists_labelledDatum hcl.exists_lt ⟨hv, hv'⟩
    have hX₁ := hp''.tendsToForm_left
    have hX₂ := hp''.tendsToForm_right
    rw [hΞ.eq_left u' (by linarith : -S' ≤ -S), ← hΞ.eq_left u le_rfl] at hX₁
    rw [hΞ.eq_right u' hS'] at hX₂
    have hX₃ : (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w u) := by rwa [hwΞ]
    have hX₄ : (P.datum s).TendsToForm (fun n => (X'' n).perturbation) (w u') := by rwa [hwΞ]
    have hX'a (n) : ((P.datum s).lowChange (X' n).isTame α).allowed ⊆ (X' n).allowed :=
      (congrArg SliceDatum.Change.allowed (hXc n)).ge
    obtain ⟨p', β', hp', hβ', hreg⟩ := hregion hC.2.1 hline hα₀ hX₁ hX' hX₀ hX'a hS' h1S'
    have hE' : 5 * ((a + 4) / h) + 2 ≤ E := by
      have h1 : (a + 4) / h ≤ (a + 5) / h := by gcongr; norm_num
      linarith
    have hl' (t) (ht : t ≤ -S') : Ξ u t = Ξ u (-S') :=
      (hline.eq_left (by linarith)).trans (hline.eq_left (by linarith)).symm
    have hr' (t) (ht : t ≥ S') : Ξ u t = Ξ u S' :=
      (hline.eq_right (by linarith)).trans (hline.eq_right hS').symm
    filter_upwards [hreg, hQ X' hXc hp' hβ',
      hstep u hu u' hu' huδ huδ' hX₀ hXc hX'' hp' hp'' hβ' hβ'',
      hcount hC.1.2 hΞ hφ hh hε hR hE₀ hE hl hα₀ hu hX₀ hX'a hl' hr' h1S' hl' hr' h1S' hp' hp' hβ'
        hβ', N.eventually_mem (p := u) hu ⟨hX₃, fun n => (X' n).isAdmissible⟩,
      N.eventually_mem (p := u') hu' ⟨hX₄, fun n => (X'' n).isAdmissible⟩,
      hl₂.isClusterLabelling.eventually_isClusterMap hh (by linarith) hE'
        (left_mem_Icc.2 zero_le_one) hX', hl₂'.isClusterLabelling.eventually_isClusterMap hh
        (by linarith) hE' (left_mem_Icc.2 zero_le_one) hX₂]
      with n ⟨f, hf⟩ h1 h2 h3 h4 h5 h6 h7 σ hσ hσ' f'' hf''
    obtain ⟨F, hF, hF', z, hz, hzf⟩ := h1 hσ hσ' hf.isCountMap
    obtain ⟨G, hG, hG', z', hz', hzf'⟩ := h2 hσ hσ' hf hf''
    obtain ⟨h8, -⟩ := h3 hσ hf.isCountMap
    obtain ⟨F₁, hF₁⟩ := (hF.comp (he n).isEquiv).exists_inverse
    obtain ⟨G₁, hG₁⟩ := hG'.exists_inverse
    obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z₁ : (X'' n).toChange.datum.CriticalClass →₀ ℤ,
        (∀ g, z₁ g ≠ 0 → (X'' n).label g = l.label) ∧ ∀ g, (X'' n).label g = l.label →
          G (f (single σ 1)) g =
            G (F (e n (single σ 1))) g + (X'' n).counted.differential z₁ g := by
      refine hG₁.isClusterMap.exists_eq_add (h6 (X' n) rfl).1 (h7 (X'' n) rfl).1
        hG₁.comp_differential hl (fun g hg => ?_) (fun g hg => ?_) hz hzf
      · obtain ⟨m, hm, hmg⟩ := h8 g hg
        rw [label_eq (X := X' n) hmg]
        exact hm.imp (congrArg _) And.left
      · rw [← label_eq (X := X₀ n) hσ] at hl ⊢
        exact (hF₁.isClusterMap σ hl g hg).imp And.left And.left
    refine ⟨G ∘ₗ F, hG'.comp hF, hF'.comp (.step hu hu' h4 h5 hG), z₁ + z', fun g hg => ?_,
      fun g hg => ?_⟩
    · by_contra h11
      exact hg (by simp [not_imp_comm.1 (hz₁ g) h11, not_imp_comm.1 (hz' g) h11])
    · rw [hzf' g hg, hz₁' g hg, add_assoc]
      exact congrArg _ (DFunLike.congr_fun (map_add (X'' n).counted.differential z₁ z') g).symm
  refine isPreconnected_Icc.induction₂' (fun u u' => Q u → Q u') (fun u₀ hu₀ => ?_)
    (fun _ _ _ _ _ _ h h' hQ => h' (h hQ)) (left_mem_Icc.2 zero_le_one) hu₁
    fun X' hX' p β hp hβ => hbase hC.1.1 hΞ hφ hh hε hR hE₀ hE hl h0 hφ0 hα₀ hw hwΞ hcl N he he' hX₀
      hZ hX' h1S' hp hβ
  obtain ⟨δ, hδ, hk⟩ := key u₀ hu₀
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds u₀ hδ)] with u hu huδ
  rw [Metric.mem_closedBall, Real.dist_eq] at huδ
  have h1 : |u₀ - u₀| ≤ δ := by simpa using hδ.le
  exact ⟨hk u₀ hu₀ u hu h1 huδ, hk u hu u₀ hu₀ huδ h1⟩

/-- **Lines and normal maps.**  A family of lines begins with a line at rest.  The solutions in the
region of the last line are counted by a normal map, up to a boundary, between generators with the
label `l`. -/
theorem exists_forall_isNormalWay (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a →
    v ∈ Ioo (α / 2) α → α < v' → (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
    ∀ {κ γ η E' : ℝ} {b : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α →
    ∀ (N : hw.toPath.Net (Icc 0 1)) {X X' : ℕ → (P.datum s).LabelledDatum lab a},
    (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) → ∀ {S' : ℝ},
    (∀ t ≤ -S', Ξ 1 t = Ξ 1 (-S')) → (∀ t ≥ S', Ξ 1 t = Ξ 1 S') → 1 ≤ S' →
    ∀ {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β : ℕ → ℝ},
    IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ 1 t)) S' p →
    Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop,
      ∀ {σ : (X n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) →
        (∀ g, (X n).label g = l.label → g = σ) → ∀ {f},
        IsCountMap (X n) (X' n) (p n) (fluxBorder P s (Ξ 1) (φ 1) R (β n)) f →
        ∃ F, (X n).IsEquiv (X' n) F ∧ IsNormalWay N α ((X n).on hw 0) ((X' n).on hw 1) F ∧
          ∃ z : (X' n).toChange.datum.CriticalClass →₀ ℤ,
            (∀ g, z g ≠ 0 → (X' n).label g = l.label) ∧ ∀ g, (X' n).label g = l.label →
              f (single σ 1) g = F (single σ 1) g + (X' n).counted.differential z g := by
  obtain ⟨C₁, hC₁, hway⟩ := exists_forall_isNormalWay_of_subset hP
  obtain ⟨C₂, hC₂, hcount⟩ := exists_forall_isCountMap_eq hP
  obtain ⟨C₃, hC₃, hregion⟩ := exists_isRegionMap hP
  refine ⟨max C₁ (max C₂ C₃), by positivity,
    fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC hΞ hφ hh hε hR hE₀ hE hl hv hv' h0 hφ0 {w} hw
      hwΞ {κ γ η E' b} hcl N {X X'} hX' {S'} hl₁ hr₁ hS' {p β} hp hβ => ?_⟩
  simp only [max_le_iff] at hC
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hleft : Ξ 1 (-S') = Ξ 1 (-S) := by
    rcases le_total S S' with h | h
    · rw [hΞ.eq_left 1 (neg_le_neg h), hΞ.eq_left 1 le_rfl]
    · exact (hl₁ _ (neg_le_neg h)).symm
  have hright : Ξ 1 S' = Ξ 1 S := by
    rcases le_total S S' with h | h
    · exact hΞ.eq_right 1 h
    · exact (hr₁ _ h).symm
  -- fewer pairs
  have hXl := hp.tendsToForm_left
  obtain ⟨α₀, hα₀, hex⟩ := exists_forall_exists_isRestriction hΞ hv hv' hw hwΞ hcl (X := X)
    (by rwa [hwΞ, h0 S, ← hΞ.eq_left 1 le_rfl, ← hleft])
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hex
  choose X₀ Z e e' he he' hX₀ hX₀' hZ using fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  have hψ : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  have hp₁ := (hp.comp hψ).congr (Z := X₀) (fun n => (he n).1.perturbation_eq) fun _ => rfl
  have hX'a (n) : ((P.datum s).lowChange (X' (n + n₀)).isTame α).allowed ⊆ (X' (n + n₀)).allowed :=
    (congrArg SliceDatum.Change.allowed (hX' _)).ge
  have hXl := hp₁.tendsToForm_left
  have hXr := hp₁.tendsToForm_right
  simp only [hleft, hright] at hXl hXr
  -- another equation of the last line
  have hT : S ≤ max S S' := le_max_left _ _
  have hT' : 1 ≤ max S S' := hS'.trans (le_max_right _ _)
  have hline := hΞ.isRegionLine h1
  obtain ⟨p₂, β₂, hp₂, hβ₂, hreg⟩ := hregion hC.2.2 hline hα₀ hXl hXr hX₀' hX'a hT hT'
  rw [← map_add_atTop_eq_nat n₀, eventually_map]
  filter_upwards [hreg, hway hC.1 hΞ hφ hh hε hR hE₀ hE hl hv.2 hv' h0 hφ0 hα₀ hw hwΞ hcl N he he'
    hX₀' hZ hT hT' h1 (fun n => hX' (n + n₀)) hp₂ hβ₂,
    hcount hC.2.1 hΞ hφ hh hε hR hE₀ hE hl hα₀ h1 hX₀' hX'a hl₁ hr₁ hS'
      (fun t ht => (hline.eq_left (by linarith)).trans (hline.eq_left (by linarith)).symm)
      (fun t ht => (hline.eq_right (hT.trans ht)).trans (hline.eq_right hT).symm) hT' hp₁ hp₂
      (hβ.comp hψ) hβ₂] with n ⟨f₂, hf₂⟩ h1 h2 σ hσ hσ' f hf
  -- the generator with the label
  obtain ⟨σ₀, -, x, hx, hx₀⟩ := exists_isRepresentedBy (he n).1.symm
    ((congrArg A (label_eq (X := X (n + n₀)) hσ)).trans_le hl)
  have h3 : e n (single σ₀ 1) = single σ 1 := (he n).single_eq ⟨x, hx₀, hx⟩
  have h4 {y} (hy : σ.IsRepresentedBy y) : σ₀.IsRepresentedBy y := hx₀.iff.2 (hx.iff.1 hy)
  have h5 : ∃ y ∈ lab l, σ₀.IsRepresentedBy y := hσ.imp fun y hy => ⟨hy.1, h4 hy.2⟩
  have h6 (g) (hg : (X₀ n).label g = l.label) : g = σ₀ := by
    obtain ⟨k, hk, y, hgy, hky⟩ := exists_isRepresentedBy (he n).1 ((congrArg A hg).trans_le hl)
    obtain rfl := hσ' k (hk.trans hg)
    exact hgy.eq (h4 hky)
  obtain ⟨F, hF, hF', z, hz, hzf⟩ := h1 h5 h6 hf₂.isCountMap
  obtain ⟨z', hz', hzf'⟩ := (h2 h5 (hf.isRestriction_comp (he n) (hX₀ n))).2 h6 hf₂.isCountMap
  refine ⟨F, hF, hF', z - z', fun g hg => ?_, fun g hg => ?_⟩
  · by_contra h7
    exact hg (by simp [not_imp_comm.1 (hz g) h7, not_imp_comm.1 (hz' g) h7])
  · have h7 := hzf g hg
    rw [hzf' g hg, LinearMap.comp_apply, h3] at h7
    have h8 := DFunLike.congr_fun (map_sub (X' (n + n₀)).counted.differential z z') g
    exact ((eq_sub_of_add_eq h7).trans (add_sub_assoc _ _ _)).trans (congrArg _ h8.symm)

end DataPath

end FurtherProofs.MonopoleKnot
