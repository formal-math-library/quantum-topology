/-
Data near a path of one-forms whose stationary pairs lie in clusters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FactoredClusters
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.KeptMaps
import Canon.Lemmas.MonopoleFloer.Lines.LabelledExists
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.OfficialMaps
import Canon.Lemmas.MonopoleFloer.Lines.OtherPairs
import Canon.Lemmas.MonopoleFloer.Lines.ShortKeeps
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepMaps
import Canon.Lemmas.MonopoleFloer.Lines.SlowActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets

/-!
# Clusters along a path of one-forms

Let the stationary pairs for a path of exact one-forms lie in clusters with labels.  The complexes
of near data consist of clusters, too.  Those at near times are compared by the continuation map of
a short step: its entries come from trajectories, which do not raise labels, and there is a way
back.  So the clusters at all times are equivalent.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_forall_isOfficial`: near times.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_isOfficial`: all times.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {κ : ℝ} {b : ℝ → ℝ}
  {a η E : ℝ} {ξ ξ' : Y → Fin 3 → ℝ} {hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ}
  {hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ'}
  (h : (P.datum s).IsClusterLabelling lab (P.exactLine s hξ hξ').form κ b a η E) {v v' : ℝ}
  (hv : v < v') (hT : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field →
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : MonopoleFloer.Field Y,
      IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
        (fun _ => ((P.exactLine s hξ hξ').form t, 0)) x →
      ((∃ m, x ∈ lab m ∧ A m.label ≤ a) → ((P.datum s).perturb (h.isTame t)).value x 0 ≤ v) ∧
        (x.2 = 0 → v' ≤ ((P.datum s).perturb (h.isTame t)).value x 0)) {l₀ : Λ} (h₀ : a < A l₀)
  (hκ : 0 < κ) {γ : ℝ} (hγ : 0 < γ)
  (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l) (hη : 10 * η ≤ γ)
  (hη1 : 2 * η ≤ 1) (hκγ : κ * (200 + 20 * Real.pi ^ 2) ≤ γ) (hE : 5 * ((a + 4) / κ) + 2 ≤ E)

include h h₀ hκ hγ hA hη hη1 hκγ hE in
/-- **Data of small values** near both ends of a short step are compared by its continuation map. -/
private theorem exists_forall_isStepMap {t : ℝ} (ht : t ∈ Icc 0 1) {r : ℝ} (hr : 0 < r) (α : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - t| ≤ δ →
      |u' - t| ≤ δ → ∀ {q q'}, (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form u) →
        (P.datum s).TendsToForm q' ((P.exactLine s hξ hξ').form u') → ∀ᶠ n in atTop,
          ∀ {X Y : (P.datum s).LabelledDatum lab a}, X.perturbation = q n → Y.perturbation = q' n →
            X.toChange = (P.datum s).lowChange X.isTame α →
            Y.toChange = (P.datum s).lowChange Y.isTame (α + ε) →
            ((P.datum s).lowChange X.isTame (α + ε + ε)).datum.IsRegular →
            ((P.datum s).lowChange Y.isTame (α + ε + ε + ε)).datum.IsRegular →
              ∃ F, X.IsEquiv Y F ∧ P.IsStepMap s hξ hξ' t r X Y F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set W := P.exactLine s hξ hξ'
  choose B hB using SeibergWitten.HeegaardPlug.exists_abs_iteratedDeriv_smoothTransition_le
  have hB1 : 1 ≤ B 0 := by simpa [Real.smoothTransition.one_of_one_le] using hB 0 1
  obtain ⟨n₀, h8⟩ := W.exists_isFactored_of_keepsNear t one_pos
  obtain ⟨ρ₁, hρ₁, h7⟩ := W.exists_forall_keepsNear t n₀ hε
  obtain ⟨ρ₂, hρ₂, h8⟩ := h8 ρ₁ hρ₁
  obtain ⟨ρ₃, hρ₃, h9⟩ := W.exists_action_sub_eq_of_isMapOf t one_pos
  obtain ⟨ρ₄, hρ₄, h4⟩ := P.exists_isMapOf_step s hξ hξ' t hB
  obtain ⟨δ₁, hδ₁, hL⟩ := (P.datum s).exists_forall_eventually_keepsLabels hξ hξ' h.isLabelling hB1
    fun t ht => h.keepsLabels ht B 5
  -- the levels
  obtain ⟨θ, hθ, hηθ, hθγ, hθ1⟩ : ∃ θ > 0, η < θ ∧ θ ≤ γ / 5 ∧ θ ≤ 1 :=
    ⟨min (γ / 5) 1, by positivity, lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨δ₂, hδ₂, hb⟩ := Metric.continuousOn_iff.1 h.continuousOn t ht (θ / 2) (half_pos hθ)
  have hδ : 0 < min (min (min (ρ₂ / 4) (ρ₃ / 4)) r) (min ρ₄ (min (δ₁ / 2) (δ₂ / 2))) := by
    positivity
  refine ⟨_, hδ, fun u hu u' hu' hut hut' q q' hq hq' => ?_⟩
  simp only [le_min_iff] at hut hut'
  obtain ⟨⟨⟨hu2, hu3⟩, hur⟩, hu4, hu1, huδ⟩ := hut
  obtain ⟨⟨⟨hu2', hu3'⟩, hur'⟩, hu4', hu1', huδ'⟩ := hut'
  have hbu : |b u - b u'| ≤ θ := by
    have h1 := hb u hu (huδ.trans_lt (half_lt_self hδ₂))
    have h2 := hb u' hu' (huδ'.trans_lt (half_lt_self hδ₂))
    rw [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (b u) (b t) (b u')
    rw [abs_sub_comm (b t)] at h3
    linarith
  obtain ⟨ρ₅, hρ₅, hL⟩ := hL u hu u' hu' (by
    have h3 := abs_sub_le u' t u
    rw [abs_sub_comm t] at h3
    linarith) hq hq'
  obtain ⟨ρ, hρ, hρ2, hρ3, hρ4, hρ5, hρr⟩ : ∃ ρ > 0, ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧ ρ ≤ ρ₄ ∧ ρ ≤ ρ₅ ∧ ρ ≤ r :=
    ⟨min ρ₂ (min ρ₃ (min ρ₄ (min ρ₅ r))), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  filter_upwards [hL, hq.eventually_isNearChange hρ, hq'.eventually_isNearChange hρ,
    h.eventually_isLevelled rfl hu hq hηθ hθ, h.eventually_isLevelled rfl hu' hq' hηθ hθ,
    h.eventually_isClusterMap hκ hη1 hE hu hq, h.eventually_isClusterMap hκ hη1 hE hu' hq']
    with n hL hN hN' hV hV' hd hd' X Y hXq hYq hX hY hr₂ hr₃
  generalize q n = p at hL hN hV hd hXq
  generalize q' n = p' at hL hN' hV' hd' hYq
  subst hXq hYq
  have hN := hN X.toChange rfl
  have hN' := hN' Y.toChange rfl
  have hXα : X.allowed = ((P.datum s).lowChange X.isTame α).allowed := congrArg Change.allowed hX
  have hYα : Y.allowed = ((P.datum s).lowChange Y.isTame (α + ε)).allowed :=
    congrArg Change.allowed hY
  -- more allowed pairs
  have hle {p} (hp : IsTame (P.datum s).isLocalFrameOn (P.datum s).field p) {i j : ℝ} (h : i ≤ j) :
      ((P.datum s).lowChange hp i).allowed ⊆ ((P.datum s).lowChange hp j).allowed :=
    fun x hx hf => (hx hf).imp fun g hg => ⟨hg.1, hg.2.trans_le h⟩
  let X₂ : X.counted.Enlargement :=
    { allowed := ((P.datum s).lowChange X.isTame (α + ε + ε)).allowed
      gaugeField_mem := ((P.datum s).lowChange X.isTame (α + ε + ε)).gaugeField_mem
      subset := hXα.le.trans (hle _ (by linarith))
      isRegular := hr₂ }
  let Y₂ : Y.counted.Enlargement :=
    { allowed := ((P.datum s).lowChange Y.isTame (α + ε + ε + ε)).allowed
      gaugeField_mem := ((P.datum s).lowChange Y.isTame (α + ε + ε + ε)).gaugeField_mem
      subset := hYα.le.trans (hle _ (by linarith))
      isRegular := hr₃ }
  -- the maps
  let V := (W.toLine (.step u u')).change (P.onLine hξ hξ' u X.toChange)
    (P.onLine hξ hξ' u' Y.toChange)
  have hS := V.bundle.isFormRange_norm_le V.core hρ
  have hflat : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field ∧
      HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field ∨
        X.allowed = univ ∧ Y.allowed = univ := by
    by_cases hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field
    · exact .inl ⟨hf, hf⟩
    · rw [hXα, hYα]
      exact .inr ⟨eq_univ_of_forall fun _ h => (hf h).elim,
        eq_univ_of_forall fun _ h => (hf h).elim⟩
  have h7' {i j : ℝ} {c c' : (P.datum s).Change} {c'' : (W.datum j).Change} (hc : c = c')
      (h : W.KeepsNear t ρ₁ n₀ (P.onLine hξ hξ' i c') c'') :
      W.KeepsNear t ρ₁ n₀ (P.onLine hξ hξ' i c) c'' := hc ▸ h
  obtain ⟨hk, hF⟩ := h8 (L := .step u u') (L' := .step u' u) rfl rfl (TimeLine.isSlow_step hu2 hu2')
    (TimeLine.isSlow_step hu2' hu2) (c := P.onLine hξ hξ' u X.toChange)
    (c' := P.onLine hξ hξ' u' Y.toChange) (hN.mono hρ2) (hN'.mono hρ2) hflat (hr := X.isRegular)
    (d := X.orientation) (hr' := Y.isRegular) (d' := Y.orientation) (X := X₂) (X' := Y₂)
    (by rw [hX, hY]; exact h7 _ _ le_rfl) (h7' hY (h7 _ X.isTame le_rfl))
    (h7' hX (h7 _ X.isTame (by linarith))) (h7 X.isTame Y.isTame le_rfl)
    (h7' hY (h7 _ Y.isTame (by linarith))) hS fun ζ hζ x => (hζ.2.2 x).trans hρ2
  obtain ⟨F, hF', hFj⟩ := h4 hu4 hu4' (hN.mono hρ4) (hN'.mono hρ4) X.isRegular X.orientation
    Y.isRegular Y.orientation hρ hρ4 hk
  obtain ⟨G, F₁, H, H₁, hG, hF₁⟩ := hF hF'
  obtain ⟨Z, hZ, hZn⟩ := h9 rfl (TimeLine.isSlow_step hu3 hu3') (hN.mono hρ3) (hN'.mono hρ3) hS
    (fun ζ hζ x => (hζ.2.2 x).trans hρ3) hF' X.cut Y.cut
  obtain ⟨l, deg, hc⟩ := h.exists_hasClusters h₀ ((P.datum s).lowChange X.isTame (α + ε + ε))
  obtain ⟨l', deg', hc'⟩ := h.exists_hasClusters h₀
    ((P.datum s).lowChange Y.isTame (α + ε + ε + ε))
  -- the levels do not depend on the allowed pairs
  have hV (S) (hS) : IsLevelled (Change.datum
      { X.toChange with allowed := S, gaugeField_mem := hS }) lab κ (b u) a θ :=
    ⟨(hV X.isTame).1, (hV X.isTame).2, (hV X.isTame).3⟩
  have hV' (S) (hS) : IsLevelled (Change.datum
      { Y.toChange with allowed := S, gaugeField_mem := hS }) lab κ (b u') a θ :=
    ⟨(hV' Y.isTame).1, (hV' Y.isTame).2, (hV' Y.isTame).3⟩
  have hFc := isClusterMap_of_areJoined h.isLabelling (hL.anti hρ.le hρ5) ⟨3, rfl⟩ hκ
    (hV _ X.gaugeField_mem) (hV' _ Y.gaugeField_mem) (hbu.trans hθ1) hθ1 hE X.hasClusters
    Y.hasClusters le_rfl hFj
  have hγ0 : κ * (1 + 2 * Real.pi ^ 2) ≤ γ / 10 := by linarith
  have hγ1 : κ ≤ γ / 10 := le_trans (le_mul_of_one_le_right hκ.le (by nlinarith [Real.pi_pos])) hγ0
  have hbu' : |b u' - b u| ≤ θ := abs_sub_comm (b u) (b u') ▸ hbu
  have hl := X.hasClusters.exists_label_eq hc fun hx hm hA => X₂.subset (X.mem_allowed hx hm hA)
  have hl₁ := hc.exists_label_eq (hS := X.gaugeField_mem) X.hasClusters X.mem_allowed
  have hl' := Y.hasClusters.exists_label_eq hc' fun hx hm hA => Y₂.subset (Y.mem_allowed hx hm hA)
  have hl₁' := hc'.exists_label_eq (hS := Y.gaugeField_mem) Y.hasClusters Y.mem_allowed
  obtain ⟨F', hFF⟩ := hG.exists_isClusterEquiv hF₁ (A := A) (a := a) (l := X.label) (l' := Y.label)
    (l₁ := l) (l₁' := l')
    (fun g hg => hg.elim (fun hg => (hl g hg).elim fun _ h => h.1)
      fun hg => (hl₁ _ hg).elim fun _ h => h.1.symm)
    (fun g hg => hg.elim (fun hg => (hl' g hg).elim fun _ h => h.1)
      fun hg => (hl₁' _ hg).elim fun _ h => h.1.symm)
    (fun g hg => (hl₁ g hg).elim fun h _ => ⟨⟨g.1, h⟩, rfl⟩)
    (fun g hg => (hl₁' g hg).elim fun h _ => ⟨⟨g.1, h⟩, rfl⟩) (hd X rfl).1 (hd' Y rfl).1 hFc
    (fun g hg g' h1 => IsLevelled.label_le h.isLabelling hA hκ.le hθ (hV' _ Y.gaugeField_mem)
      (hV _ X₂.gaugeField_mem) Y.hasClusters hc
      (by push_cast; linarith) (hG.isNext_right h1) hg)
    (fun g hg g' h1 => IsLevelled.label_le h.isLabelling hA hκ.le hθ (hV _ X₂.gaugeField_mem)
      (hV' _ Y₂.gaugeField_mem) hc hc'
      (by push_cast; linarith) (hF₁.isNext_right h1) hg)
    (fun g hg g' h1 => IsLevelled.label_le h.isLabelling hA hκ.le hθ (hV _ X.gaugeField_mem)
      (hV _ X₂.gaugeField_mem) X.hasClusters hc
      (by push_cast; simp; linarith) (hG.isNext_homotopy h1) hg)
    (fun g hg g' h1 => IsLevelled.label_le h.isLabelling hA hκ.le hθ (hV' _ Y.gaugeField_mem)
      (hV' _ Y₂.gaugeField_mem) Y.hasClusters hc'
      (by push_cast; simp; linarith) (hF₁.isNext_homotopy h1) hg)
  refine ⟨F, ⟨⟨F', hFF⟩, Z, fun g hg g' h1 => ?_, fun g _ => LinearMap.congr_fun hZ (single g 1)⟩,
    u, u', hur, hur', hN.mono hρr, hN'.mono hρr,
    hF'.mono fun ζ hζ => ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans hρr⟩⟩
  exact IsLevelled.label_le h.isLabelling hA hκ.le hθ (hV _ X.gaugeField_mem)
    (hV' _ Y.gaugeField_mem) X.hasClusters Y.hasClusters
    (by push_cast; nlinarith [Real.pi_pos]) (hZn h1) hg

include hv hT h₀ hκ hγ hA hη hη1 hκγ hE

/-- **Near times have the same clusters.** -/
theorem exists_forall_isOfficial {ρ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 1) (hρ : 0 < ρ t) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - t| ≤ δ → |u' - t| ≤ δ → ∀ q q',
      (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form u) →
      (P.datum s).TendsToForm q' ((P.exactLine s hξ hξ').form u') →
      ∀ᶠ n in atTop, ∀ X Y : (P.datum s).LabelledDatum lab a, X.perturbation = q n →
        Y.perturbation = q' n → ∃ F, P.IsOfficial s hξ hξ' ρ X Y F := by
  obtain ⟨ε, hε, hvε⟩ : ∃ ε > 0, v + 5 * ε = v' := ⟨(v' - v) / 5, by linarith, by ring⟩
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isStepMap h₀ hκ hγ hA hη hη1 hκγ hE ht hρ (v + ε) hε
  refine ⟨δ, hδ, fun u hu u' hu' hut hut' q q' hq hq' => ?_⟩
  filter_upwards [h1 u hu u' hu' hut hut' hq hq',
    h.eventually_isRegular_lowChange hu (fun hf => hT hf u hu) hq (α := v + ε)
      ⟨by linarith, by linarith⟩,
    h.eventually_isRegular_lowChange hu (fun hf => hT hf u hu) hq (α := v + ε + ε + ε)
      ⟨by linarith, by linarith⟩,
    h.eventually_isRegular_lowChange hu' (fun hf => hT hf u' hu') hq' (α := v + ε + ε)
      ⟨by linarith, by linarith⟩,
    h.eventually_isRegular_lowChange hu' (fun hf => hT hf u' hu') hq' (α := v + ε + ε + ε + ε)
      ⟨by linarith, by linarith⟩] with n h1 h2 h3 h4 h5 X Y hX hY
  generalize q n = p at h1 h2 h3 hX
  generalize q' n = p' at h1 h4 h5 hY
  subst hX hY
  obtain ⟨hr, hm⟩ := h2 X.isTame X.isAdmissible
  obtain ⟨hr', hm'⟩ := h4 Y.isTame Y.isAdmissible
  obtain ⟨l, deg, hc⟩ := h.exists_hasClusters h₀ ((P.datum s).lowChange X.isTame _)
  obtain ⟨l', deg', hc'⟩ := h.exists_hasClusters h₀ ((P.datum s).lowChange Y.isTame _)
  let X₀ := X.withAllowed ((P.datum s).lowChange X.isTame _).gaugeField_mem hr hc hm
  let Y₀ := Y.withAllowed ((P.datum s).lowChange Y.isTame _).gaugeField_mem hr' hc' hm'
  have hX : X.IsVariant X₀ := ⟨_, _, _, _, _, _, _, rfl⟩
  have hY : Y₀.IsVariant Y :=
    ⟨_, Y.gaugeField_mem, Y.isRegular, _, _, Y.hasClusters, Y.mem_allowed, rfl⟩
  obtain ⟨F, hF, hF'⟩ := LabelledDatum.exists_isEquiv_of_isVariant hX
  obtain ⟨G, hG, hG'⟩ := LabelledDatum.exists_isEquiv_of_isVariant hY
  obtain ⟨H, hH, hH'⟩ := h1 (X := X₀) (Y := Y₀) rfl rfl rfl rfl (h3 X.isTame X.isAdmissible).1
    (h5 Y.isTame Y.isAdmissible).1
  exact ⟨_, ((DataPath.IsOfficial.restrict hF hX hF').comp (.step hH ht hH')).comp
    (.restrict hG hY hG')⟩

/-- **All times have the same clusters.** -/
theorem eventually_isOfficial {ρ : ℝ → ℝ} (hρ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t) {u u' : ℝ}
    (hu : u ∈ Icc 0 1) (hu' : u' ∈ Icc 0 1) {q q'}
    (hq : (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form u))
    (hq' : (P.datum s).TendsToForm q' ((P.exactLine s hξ hξ').form u')) :
    ∀ᶠ n in atTop, ∀ X Y : (P.datum s).LabelledDatum lab a, X.perturbation = q n →
      Y.perturbation = q' n → ∃ F, P.IsOfficial s hξ hξ' ρ X Y F := by
  refine isPreconnected_Icc.induction₂' (fun u u' => ∀ q q',
    (P.datum s).TendsToForm q ((P.exactLine s hξ hξ').form u) →
    (P.datum s).TendsToForm q' ((P.exactLine s hξ hξ').form u') →
    ∀ᶠ n in atTop, ∀ X Y : (P.datum s).LabelledDatum lab a, X.perturbation = q n →
      Y.perturbation = q' n → ∃ F, P.IsOfficial s hξ hξ' ρ X Y F) (fun t ht => ?_)
    (fun u t u' _ ht _ h1 h2 q q' hq hq' => ?_) hu hu' q q' hq hq'
  · obtain ⟨δ, hδ, h1⟩ :=
      h.exists_forall_isOfficial hv hT h₀ hκ hγ hA hη hη1 hκγ hE ht (hρ t ht)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hδ)] with u hu h2
    have h3 : |t - t| ≤ δ := by simpa using hδ.le
    exact ⟨h1 t ht u hu h3 h2, h1 u hu t ht h2 h3⟩
  · obtain ⟨p, hp, h3⟩ := h.exists_labelledDatum hv hT h₀ ht
    filter_upwards [h1 q p hq hp, h2 p q' hp hq', h3] with n h1 h2 ⟨Z, hZ⟩ X Y hX hY
    obtain ⟨F, hF⟩ := h1 X Z hX hZ
    obtain ⟨G, hG⟩ := h2 Z Y hZ hY
    exact ⟨_, hF.comp hG⟩

end FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling
