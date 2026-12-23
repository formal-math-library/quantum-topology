/-
Maps of short steps respect clusters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferNorm
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.MovingLabels
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepFlows

/-!
# Short steps respect the clusters

The data of a family may have the same clusters, with labels which do not rise along the
trajectories of any of them.  Then the continuation maps of short steps respect the clusters, for
near perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.eventually_forall_isNearChange`: near perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_isShortMap`: the maps.
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The value falls by a bounded amount from a pair with a label to a pair of a second datum. -/
private theorem SliceDatum.IsLevelled.value_sub_value_le {D D' : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {lab' : GradedLabel A → Set (MonopoleFloer.Field D'.Slice)} {b b' a ε κ : ℝ} (hκ : 0 < κ)
    {c : D.Change} {c' : D'.Change} (h : c.datum.IsLevelled lab κ b a ε)
    (h' : c'.datum.IsLevelled lab' κ b' a ε) (hb : |b - b'| ≤ 1) (hε : ε ≤ 1)
    {x : MonopoleFloer.Field D.Slice} {y : MonopoleFloer.Field D'.Slice} {k : ℤ} {m : GradedLabel A}
    (hx : IsStationary D.isLocalFrameOn D.field c.perturbation x) (hxk : c.datum.HasDegree x k)
    (hxm : x ∈ lab m) (hm : A m.label ≤ a)
    (hy : IsStationary D'.isLocalFrameOn D'.field c'.perturbation y)
    (hyk : c'.datum.HasDegree y k) : c.datum.value x 0 - c'.datum.value y 0 ≤ (a + 4) / κ := by
  have h1 := (abs_le.1 (h.abs_sub_le hx hxk hxm)).2
  have h2 := h'.neg_two_le hy hyk
  rw [le_div_iff₀ hκ]
  simp only [value] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  linarith [neg_le_abs (b - b')]

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- Near perturbations are near the one-form of the family. -/
theorem eventually_forall_isNearChange {s : V} {q} (h : (P.datum s).TendsToForm q (P.form s))
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, ∀ c : (P.datum s).Change, c.perturbation = q n →
      P.IsNearChange ρ c := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by simpa using hε.norm.const_mul C
  filter_upwards [h1.eventually_le_const hρ] with n hn c hc x hx
  have h3 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1 := by positivity
  exact (congrArg (fieldNorm (P.frame s) 0) ((congrArg (· - _) ((congrFun hc x).trans
    (hq n x))).trans (add_sub_cancel_left _ _))).trans_le ((hC _ x hx).trans
      (mul_le_mul_of_nonneg_right hn h3))

variable {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {C : Set V}
  {κ : ℝ} {b : V → ℝ} {a η E : ℝ}

/-- **Short steps respect the clusters.** -/
theorem exists_forall_eventually_isShortMap (hb : ContinuousOn b C)
    (h : ∀ t ∈ C, (P.datum t).IsClusterLabelling lab (fun _ => P.form t) κ (fun _ => b t) a η E)
    (hlab : ∀ s ∈ C, ∀ t ∈ C, ∀ m, ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      (P.transfer s t x ∈ lab m ↔ x ∈ lab m)) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 256 * ((a + 4) / κ) + 256 ≤ E) {t : V} (ht : t ∈ C) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, ∀ ρ ∈ Ioc 0 δ, ∀ s ∈ C, ∀ s' ∈ C, ‖s - t‖ ≤ ρ / 16 → ‖s' - t‖ ≤ ρ / 16 → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∀ (X : (P.datum s).LabelledDatum lab a) (Y : (P.datum s').LabelledDatum lab a),
        X.perturbation = q n → Y.perturbation = q' n → P.KeepsNear t ρ₀ 98 X.toChange Y.toChange →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ F, P.IsShortMap t ρ X.isRegular X.orientation Y.isRegular Y.orientation F ∧
            P.IsStepCount t ε X.isRegular X.orientation Y.isRegular Y.orientation F ∧
            IsClusterMap A a X.label X.degree Y.label Y.degree 0 F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk {s : V} (hs : s ∈ C) := (h s hs).keepsLabels h0 (fun _ => 1) 0
  obtain ⟨δ₁, hδ₁, h1⟩ := P.exists_forall_isShortMap t hρ₀
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_forall_exists_le_of_isLineFlow (E := E / 4) (h t ht).isLabelling
    ⟨(hk ht).exists_mem, fun hp hz hE' hl => (hk ht).exists_le hp hz (fun a b hab =>
      (hE' a b hab).trans (by
        have h3 := hE' 0 0 le_rfl
        rw [intervalIntegral.integral_same] at h3
        linarith)) hl⟩
  obtain ⟨δ₃, hδ₃, h3⟩ := P.exists_fieldNorm_transfer_le t
  obtain ⟨δ₄, hδ₄, h4⟩ := Metric.continuousOn_iff.1 hb t ht (1 / 2) (by norm_num)
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, fun ρ hρ s hs s' hs' hst hst' {q q'} hq hq' =>
    ?_⟩
  obtain ⟨hρ0, hρ⟩ := hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := (le_min_iff.1 hρ).imp le_min_iff.1 le_min_iff.1
  have hbs : |b s - b s'| ≤ 1 := by
    have h5 := h4 s hs (by rw [dist_eq_norm]; linarith)
    have h6 := h4 s' hs' (by rw [dist_eq_norm]; linarith)
    rw [Real.dist_eq, abs_lt] at h5 h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hss : ‖s' - s‖ ≤ ρ / 2 / 4 :=
    (norm_sub_le_norm_sub_add_norm_sub s' t s).trans (by rw [norm_sub_rev t s]; linarith)
  have hmem {r : V} (hr : r ∈ ({s, s'} : Set V)) : r ∈ C ∧ ‖r - t‖ ≤ ρ / 16 := by
    obtain rfl | rfl := hr
    exacts [⟨hs, hst⟩, ⟨hs', hst'⟩]
  by_contra hcon
  obtain ⟨ρ₁, hρ₁, h5⟩ := hq'.exists_keepsLabels (h s' hs').isLabelling (P.isTame s') (hk hs')
  obtain ⟨φ, hφ, h6⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    ((h5.and ((eventually_forall_isNearChange hq (half_pos hρ0)).and
      (eventually_forall_isNearChange hq' (half_pos hρ0)))).and
        (((h s hs).eventually_isLevelled rfl h0 hq (ε := 1) (by linarith) one_pos).and
          ((h s' hs').eventually_isLevelled rfl h0 hq' (ε := 1) (by linarith) one_pos))))
  simp only [not_forall, not_exists, not_and, exists_prop] at h6
  choose X X' hX hX' hXX ε₀ hε₀ hF using fun k => (h6 k).1
  have hsm (k : ℕ) : ∃ ε > 0, ε ≤ ε₀ k ∧ ∀ b, IsSmallForm (P.frame t) ε ![-1, 0] b →
      ∀ r ∈ ({t, s, s'} : Set V), IsSmallForm (P.frame r) (1 / ((k : ℝ) + 1)) ![-1, 0] b := by
    have h7 (r : V) := eventually_isSmallForm_of_frame (P.isLocalFrameOn t) (P.isLocalFrameOn r)
      (Nat.one_div_pos_of_nat (α := ℝ) (n := k))
    obtain ⟨ε, ⟨h8, h9, h10⟩, hε⟩ := (((h7 t).and ((h7 s).and (h7 s'))).and
      (Ioc_mem_nhdsGT (hε₀ k))).exists
    refine ⟨ε, hε.1, hε.2, fun b hb r hr => ?_⟩
    obtain rfl | rfl | rfl := hr
    exacts [h8 hb, h9 hb, h10 hb]
  choose ε hε hεε hεb using hsm
  choose F hFs hFc hFe using fun k => h1 (ρ / 2) (half_pos hρ0) (by linarith)
    (hst.trans (by linarith)) hss ((h6 k).2.1.2.1 _ (hX k)) ((h6 k).2.1.2.2 _ (hX' k)) (hXX k)
    (X k).isRegular (X k).orientation (X' k).isRegular (X' k).orientation (hε k)
  have h7 (k : ℕ) : ∃ g, A ((X k).label g) ≤ a ∧ ∃ g', F k (single g 1) g' ≠ 0 ∧
      ¬((X' k).label g' = (X k).label g ∧ (X' k).degree g' = (X k).degree g + 0 ∨
        A ((X' k).label g') < A ((X k).label g) ∧ (X k).degree g + 0 < (X' k).degree g') := by
    obtain ⟨L, hL, hL', e, he, h7⟩ := hFs k
    simpa only [IsClusterMap, not_forall, exists_prop] using hF k (F k) ⟨L, hL, ⟨fun τ =>
      (norm_sub_le_norm_sub_add_norm_sub _ s t).trans (by linarith [hL'.norm_sub_le τ]), fun τ =>
        (hL'.norm_deriv_le τ).trans (by linarith), hL'.exists_eq⟩, e, he, h7.mono fun ζ hζ =>
          ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans (by linarith)⟩⟩ ((hFc k).mono (hε k) (hεε k))
  choose g hg g' hgF hgg using h7
  choose β z x y hβ hz hzx hzy hgx hgy hdeg hen using fun k => hFe k (g k) (g' k) (hgF k)
  choose m hm using fun k =>
    (X k).hasClusters.exists_mem_of_isRepresentedBy (h s hs).isLabelling (hg k) (hgx k)
  choose j hj using fun k => SliceDatum.exists_hasFlow
    (SliceDatum.zeroPart_mem_symmOps (D := (X k).toChange.datum) (hgx k).isMonopole.smooth)
  have h8 (k : ℕ) := (X k).hasClusters.eq_of_mem (hgx k) (hj k) (hm k)
  have hL (k : ℕ) : (X k).toChange.datum.IsLevelled lab κ (b s) a 1 := by
    have h9 := (h6 k).2.2.1
    rw [← hX k] at h9
    exact ⟨(h9 (X k).isTame).1, (h9 (X k).isTame).2, (h9 (X k).isTame).3⟩
  have hL' (k : ℕ) : (X' k).toChange.datum.IsLevelled lab κ (b s') a 1 := by
    have h9 := (h6 k).2.2.2
    rw [← hX' k] at h9
    exact ⟨(h9 (X' k).isTame).1, (h9 (X' k).isTame).2, (h9 (X' k).isTame).3⟩
  have hval (k : ℕ) := (hL k).value_sub_value_le hκ (hL' k) hbs le_rfl
    (hgx k).isMonopole.toIsStationary (hj k) (hm k) ((h8 k).1 ▸ hg k)
    (hgy k).isMonopole.toIsStationary (hdeg k _ (hj k))
  obtain ⟨k, m', hm', h9⟩ := exists_exists_le_of_near (P := P) (t := t) (s := s) (s' := s')
    (lab := lab) (E := E / 4) (by
      rintro r (rfl | hr)
      exacts [(h _ ht).isLabelling, (h _ (hmem hr).1).isLabelling])
    (fun r hr m x hx => hlab r (hmem hr).1 t ht m x hx) (fun r hr => by
      rw [show 4 * (E / 4) = E by ring]
      exact hk (hmem hr).1) (fun r hr x hx => (h3 r ((hmem hr).2.trans (by linarith)) x hx).2)
    (h2 s s' (hst.trans (by linarith)) (hst'.trans (by linarith))
      fun r hr m x hx => hlab r (hmem hr).1 t ht m x hx)
    hq hq' hφ.tendsto_atTop
    (fun k => Nat.one_div_pos_of_nat (α := ℝ) (n := k)) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun k => hεb k _ (hβ k)) (z := z) (fun k => hX k ▸ hX' k ▸ hz k)
    (fun k a b hab => (hen k a b hab).trans (by linarith [hval k])) (l := m) fun k =>
      (h s hs).isLabelling.eventually_mem (hz k).1 (hgx k).isMonopole.smooth (hzx k) (hm k)
  have hys := (hgy k).isMonopole.smooth
  obtain ⟨m'', hm''⟩ := (h6 k).2.1.1.exists_mem (w := fun _ => 1) (x := y k) (fun _ => zero_le_one)
    (by simp) (by
      rw [← hX' k]
      simpa using (hgy k).isMonopole.toIsStationary) fun i r hr => by
    obtain ⟨τ, hτ, hτ'⟩ := (h9.and (((tendsToField_iff (P.isLocalFrameOn s')
      (isSmoothField_slice (hz k).1) hys).1 (hzy k) i).eventually_lt_const hr)).exists
    exact ⟨m', _, hτ, isSmoothField_slice (hz k).1 τ, hτ'⟩
  obtain ⟨τ, hτ, hτ'⟩ :=
    (h9.and ((h s' hs').isLabelling.eventually_mem (hz k).1 hys (hzy k) hm'')).exists
  obtain rfl := (h s' hs').isLabelling.eq_of_mem hτ hτ'
  obtain ⟨h10, h11⟩ := (X' k).hasClusters.eq_of_mem (hgy k) (hdeg k _ (hj k)) hm''
  refine hgg k ?_
  rw [h10, h11, (h8 k).1, (h8 k).2]
  obtain rfl | ⟨h12, h13⟩ := hm'
  · exact .inl ⟨rfl, by ring⟩
  · exact .inr ⟨h12, by linarith⟩

end DataPath

end FurtherProofs.MonopoleKnot
