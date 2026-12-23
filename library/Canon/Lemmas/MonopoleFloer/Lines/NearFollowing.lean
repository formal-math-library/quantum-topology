/-
Trajectories of monopole Floer theory for perturbations near a one-form follow given curves.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CurveLimits
import Canon.Lemmas.MonopoleFloer.Lines.NearWindows

/-!
# Trajectories for near perturbations follow curves

If the exact trajectories for a moving one-form follow given curves, then so do the trajectories for
near perturbations. Otherwise there is a sequence of trajectories for which this is false. It has
exact limits near all sequences of times, and these follow the curves.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_followsCurves`: trajectories for near
  perturbations follow curves.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

section Follows

variable {D : SliceDatum} {Λ κ Q : Type*} [PartialOrder Λ]
  {lab : Λ → Set (MonopoleFloer.Field D.Slice)} (hlab : IsLabelling D.isLocalFrameOn D.field lab)
  {l : Fin 2 → Λ} {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {x : Fin 2 → κ → ℝ}
  {c : Q → ℝ → κ → ℝ} {K : Finset κ} {ε : ℝ} {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ} {β : ℕ → ℝ}
  {w : ℝ → D.Slice → Fin 3 → ℝ} {R E : ℝ}
  {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (H : D.IsNearSequence B β w R E p z) {N : ℕ}
  (hw : IsSmoothFunctionFamily w) (hB : D.IsPathCondition B)
  (h : D.FollowsCurves lab l T x c {a | ∀ k ∈ K, dist (a.1 k) (a.2 k) < ε} B E fun t _ => (w t, 0))
  (hR : ∀ σ ∈ ({-1, 1} : Set ℝ), (∀ t, R ≤ σ * t → w t = w (σ * R)) ∧
    IsTame D.isLocalFrameOn D.field (fun _ => (w (σ * R), 0)) ∧
    KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w (σ * R), 0)) (fun _ => 1) N
      0 E ∧
    D.FollowsCurves lab l T x c {a | ∀ k ∈ K, dist (a.1 k) (a.2 k) < ε} (fun _ => -1) E
      fun _ _ => (w (σ * R), 0))
  (hl : StrictAnti l) {i j : Fin 2} (hi : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (l i))
  (hj : ∀ n, ∀ᶠ t in atTop, z n t ∈ lab (l j)) (hT : ∀ k, D.IsPathCondition fun z => T z k)
  (hl' : ∀ m, l 1 ≤ m → m ≤ l 0 → m = l 0 ∨ m = l 1)

include hlab H hw hB h hR hl hi hj hT hl'

/-- If trajectories have one label only, or keep one for long near the times `s n`, then some of
them have values near those of this label. -/
theorem IsNearSequence.exists_near {s : ℕ → ℝ} {a : Fin 2}
    (ha : i = a ∧ j = a ∨ ∀ t, ∀ᶠ n in atTop, z n (t + s n) ∈ lab (l a)) :
    ∃ n, ∀ k ∈ K, dist (x a k) (T (fun t => z n (t + s n)) k) < ε := by
  obtain ⟨φ, hφ, g, hg, v, hv, hzv, m, m', hm, hm', hf⟩ :=
    H.exists_window hlab hw hB h hR hl hi hj hT hl' s
  have hgz (n : ℕ) : IsSmoothFamily fun t =>
      gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) (t + s (φ n))) :=
    isSmoothFamily_gauge (isSmoothFamily_shift (H.isFlowOn _).1 _) (hg n)
  have hmove (h0 : ∀ t, ∀ᶠ n in atTop, z n (t + s n) ∈ lab (l a)) {t : ℝ} {m : Λ}
      (ht : v t ∈ lab m) : ∀ᶠ n in atTop, hlab.move (g n)⁻¹ m = l a := by
    filter_upwards [hφ.tendsto_atTop.eventually (h0 t), hlab.eventually_forall_mem hzv hgz hv
      (a := t) (b := t) fun r hr => le_antisymm hr.2 hr.1 ▸ ht] with n hn hn'
    have h1 := hlab.gaugeField_mem (inv_mem_gaugeGroup (hg n)) (hn' t ⟨le_rfl, le_rfl⟩)
      (isSmoothField_slice (hgz n) t)
    rw [gaugeField_inv_gaugeField D.field_ne_zero (hg n)] at h1
    exact hlab.eq_of_mem h1 hn
  have h1 : ∀ τ, ∀ k ∈ K, dist (x a k) (T (fun t => v (t + τ)) k) < ε := by
    obtain ⟨rfl, rfl⟩ | h0 := ha
    · obtain ⟨n, a, b, ha, hb, -, -, ⟨rfl, h⟩ | ⟨rfl, rfl, -⟩⟩ := hf.exists
      · exact le_antisymm ha hb ▸ h
      · exact absurd (ha.trans' hb) (by decide)
    · obtain ⟨t, ht⟩ := hm.exists
      obtain ⟨t', ht'⟩ := hm'.exists
      obtain ⟨n, ⟨a', b, -, -, h1, h2, h⟩, h3, h4⟩ :=
        (hf.and_eventually ((hmove h0 ht).and (hmove h0 ht'))).exists
      obtain ⟨rfl, h⟩ | ⟨rfl, rfl, -⟩ := h
      · exact hl.injective (h1.symm.trans h3) ▸ h
      · exact absurd (hl.injective ((h1.symm.trans h3).trans (h4.symm.trans h2))) (by decide)
  have h2 : ∀ᶠ n in atTop, ∀ k ∈ K, dist (x a k) (T (fun t => z (φ n) (t + s (φ n))) k) < ε :=
    (eventually_all_finset K).2 fun k hk => (tendsto_const_nhds.dist (hT k _ v g
      (fun n => ⟨isSmoothFamily_shift (H.isFlowOn _).1 _, hg n⟩) hv hzv)).eventually_lt_const
        (by simpa using h1 0 k hk)
  obtain ⟨n, hn⟩ := h2.exists
  exact ⟨φ n, hn⟩

variable (hε : 0 < ε) (hc : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
  (hx : ∃ k ∈ K, 5 * ε ≤ dist (x 0 k) (x 1 k))
include hε hc hx

/-- **Some of the trajectories follow the curves.** -/
theorem IsNearSequence.exists_follows :
    ∃ n, i = j ∧ (∀ τ, ∀ k ∈ K, dist (x i k) (T (fun t => z n (t + τ)) k) < 4 * ε) ∨
      i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ τ, ∀ k ∈ K,
        dist (c q τ k) (T (fun t => z n (t + (σ + τ))) k) < 4 * ε := by
  have hij : i = j ∨ i = 0 ∧ j = 1 := by
    obtain ⟨φ, hφ, g, hg, v, hv, hzv, m, m', hm, hm', hf⟩ :=
      H.exists_window hlab hw hB h hR hl hi hj hT hl' 0
    obtain ⟨n, a, b, ha, hb, -, -, h⟩ := hf.exists
    omega
  obtain rfl | ⟨rfl, rfl⟩ := hij
  · by_contra! hcon
    choose τ hτ using fun n => (hcon n).1 rfl
    obtain ⟨n, hn⟩ := H.exists_near hlab hw hB h hR hl hi hj hT hl' (s := τ) (.inl ⟨rfl, rfl⟩)
    obtain ⟨k, hk, hk'⟩ := hτ n
    linarith [hn k hk]
  have hnear {F : Filter ℝ} {a : Fin 2} (hF : ∀ n (r : ℝ), ∀ᶠ t in F, ∀ s ∈ Icc (t - r) (t + r),
      z n s ∈ lab (l a)) :
      ∀ᶠ n in atTop, ∀ᶠ t in F, ∀ k ∈ K, dist (x a k) (T (fun r => z n (r + t)) k) < ε := by
    by_contra hcon
    obtain ⟨ψ, hψ, hcon⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    choose s hs using fun n : ℕ =>
      ((not_eventually.1 (hcon n)).and_eventually (hF (ψ n) n)).exists
    obtain ⟨n, hn⟩ := (H.comp hψ.tendsto_atTop).exists_near hlab hw hB h hR hl (fun n => hi _)
      (fun n => hj _) hT hl' (s := s) (a := a) (.inr fun t => by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with n hn
        exact (hs n).2 _ ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
    exact (hs n).1 hn
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hnear (F := atBot) fun n r =>
    ((tendsto_atBot_add_const_right _ r tendsto_id).eventually_forall_le_atBot (hi n)).mono
      fun t ht s hs => ht s hs.2).and (hnear (F := atTop) fun n r =>
    ((tendsto_atTop_add_const_right _ (-r) tendsto_id).eventually_forall_ge_atTop (hj n)).mono
      fun t ht s hs => ht s hs.1))
  have hd {a b : K → ℝ} {r : ℝ} (hr : 0 < r) :
      dist a b < r ↔ ∀ k (hk : k ∈ K), dist (a ⟨k, hk⟩) (b ⟨k, hk⟩) < r := by
    rw [dist_pi_lt_iff hr, Subtype.forall]
  obtain ⟨n, q, σ, h2⟩ := exists_forall_dist_lt (x := fun i (k : K) => x i k)
    (c := fun q t (k : K) => c q t k) (f := fun n t (k : K) => T (fun r => z (n + M) (r + t)) k)
    (fun q => ⟨tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.1 (hc q).1 k,
      tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.1 (hc q).2 k⟩) hε (by
      obtain ⟨k, hk, h⟩ := hx
      exact h.trans (dist_le_pi_dist (fun k : K => x 0 k) (fun k => x 1 k) ⟨k, hk⟩))
    (fun ψ hψ s => by
      obtain ⟨φ, hφ, g, hg, v, hv, hzv, m, m', -, -, hf⟩ :=
        (H.comp ((strictMono_id.add_const M).comp hψ).tendsto_atTop).exists_window hlab hw hB h hR
          hl (fun n => hi _) (fun n => hj _) hT hl' s
      refine ⟨φ, hφ, fun t k => T (fun r => v (r + t)) k, fun t => tendsto_pi_nhds.2 fun k =>
        (hT k).tendsto_shift (fun n => (H.isFlowOn _).1) hg hv hzv t, ?_⟩
      obtain ⟨n, a, b, -, -, -, -, h⟩ := hf.exists
      exact h.imp (fun h => ⟨a, fun t => (hd hε).2 (h.2 t)⟩) fun ⟨_, _, q, σ, h⟩ =>
        ⟨q, σ, fun t => (hd hε).2 (h t)⟩)
    (fun n => (hM (n + M) (by simp)).1.mono fun t ht => ((hd hε).2 ht).trans (by linarith))
    (fun n => (hM (n + M) (by simp)).2.mono fun t ht => ((hd hε).2 ht).trans (by linarith))
  exact ⟨n + M, .inr ⟨rfl, rfl, q, σ, fun τ => (hd (by linarith)).1 (h2 τ)⟩⟩

/-- **Some of the trajectories have small values and follow the curves.** -/
theorem IsNearSequence.exists_lt :
    ∃ n, B (z n) < β n ∧
      (i = j ∧ (∀ τ, ∀ k ∈ K, dist (x i k) (T (fun t => z n (t + τ)) k) < 4 * ε) ∨
        i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ τ, ∀ k ∈ K,
          dist (c q τ k) (T (fun t => z n (t + (σ + τ))) k) < 4 * ε) := by
  obtain ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, m, m', hm, hm', hle, h1⟩ :=
    H.exists_between hlab hw hB h hR hl hi hj
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hB _ v g (fun n => ⟨(H.isFlowOn _).1, hg n⟩) hv.1
    hzv).eventually_lt (H.tendsto_level.comp hφ.tendsto_atTop) (h.exists_follows hlab hB
      (inv_mem_gaugeGroup (hg n)) hv hE hBv hm hT hl hl' hm' hle hn.1 hn.2).1)
  obtain ⟨n, hn⟩ := (H.comp (hφ.comp (strictMono_id.add_const M)).tendsto_atTop).exists_follows hlab
    hw hB h hR hl (fun n => hi _) (fun n => hj _) hT hl' hε hc hx
  exact ⟨_, hM (n + M) (by simp), hn⟩

end Follows

/-- **Trajectories for near perturbations follow curves**, too. -/
theorem exists_forall_followsCurves {κ Q : Type*} {x : Fin 2 → κ → ℝ} (hx : x 0 ≠ x 1)
    {c : Q → ℝ → κ → ℝ} (hc : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
    {V : Set ((κ → ℝ) × (κ → ℝ))} (hV : V ∈ 𝓤 (κ → ℝ)) : ∃ V' ∈ 𝓤 (κ → ℝ), ∀ {D : SliceDatum}
      {Λ : Type*} [PartialOrder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)},
      IsLabelling D.isLocalFrameOn D.field lab → ∀ {l : Fin 2 → Λ}, l 1 < l 0 →
      (∀ m, l 1 ≤ m → m ≤ l 0 → m = l 0 ∨ m = l 1) →
      ∀ {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ}, (∀ k, D.IsPathCondition fun z => T z k) →
      ∀ {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ}, D.IsPathCondition B →
      ∀ {w : ℝ → D.Slice → Fin 3 → ℝ}, IsSmoothFunctionFamily w → ∀ {S E : ℝ} {N : ℕ},
      (∀ σ ∈ ({-1, 1} : Set ℝ), (∀ t, S ≤ σ * t → w t = w (σ * S)) ∧
        IsTame D.isLocalFrameOn D.field (fun _ => (w (σ * S), 0)) ∧
        KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w (σ * S), 0)) (fun _ => 1) N
          0 E ∧
        D.FollowsCurves lab l T x c V' (fun _ => -1) E fun _ _ => (w (σ * S), 0)) →
      D.FollowsCurves lab l T x c V' B E (fun t _ => (w t, 0)) →
      ∀ {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice},
        IsTameFamily D.isLocalFrameOn D.field ⊤ p →
        (∀ t y, IsSmoothField y → Tendsto (fun n => fieldNorm D.frame 0 (p n t y - (w t, 0))) atTop
          (𝓝 0)) →
        (∃ S', ∀ σ ∈ ({-1, 1} : Set ℝ), ∀ n t, S' ≤ σ * t → p n t = p n (σ * S')) →
        ∀ {β : ℕ → ℝ}, Tendsto β atTop (𝓝 0) →
          ∀ᶠ n in atTop, D.FollowsCurves lab l T x c V (fun z => B z - β n) E (p n) := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hx
  rw [Pi.uniformity, ((HasBasis.iInf' fun k : κ => Metric.uniformity_basis_dist.comap
    fun a : (κ → ℝ) × (κ → ℝ) => (a.1 k, a.2 k)).mem_iff)] at hV
  obtain ⟨⟨K, r⟩, ⟨hK, hr⟩, hV⟩ := hV
  obtain ⟨ε, ⟨hεr, hεx⟩, hε⟩ :
      ∃ ε, ((∀ k ∈ K, 4 * ε ≤ r k) ∧ 5 * ε ≤ dist (x 0 k₀) (x 1 k₀)) ∧ 0 < ε := by
    refine ((Eventually.and ((eventually_all_finite hK).2 fun k hk => ?_) ?_).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (hr k hk) four_pos)] with ε hε
      linarith [hε.2]
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (dist_pos.2 hk₀) (by norm_num : (0 : ℝ) < 5))]
        with ε hε
      linarith [hε.2]
  classical
  refine ⟨{a | ∀ k ∈ insert k₀ hK.toFinset, dist (a.1 k) (a.2 k) < ε},
    (eventually_all_finset _).2 fun k _ => (Pi.uniformContinuous_proj (fun _ => ℝ) k).eventually
      (Metric.dist_mem_uniformity hε), ?_⟩
  intro D Λ _ lab hlab l hl hl' T hT B hB w hw S E N hrest hf p hp hpw hS' β hβ
  obtain ⟨S', hS'⟩ := hS'
  have hl₀ : StrictAnti l := Fin.strictAnti_iff_succ_lt.2 fun i => by
    simpa [Subsingleton.elim i 0] using hl
  have hsq {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) : σ * (σ * max S S') = max S S' := by
    obtain rfl | rfl := hσ <;> ring
  have hwR {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) : w (σ * max S S') = w (σ * S) :=
    (hrest σ hσ).1 _ ((le_max_left _ _).trans_eq (hsq hσ).symm)
  have hR (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
      (∀ t, max S S' ≤ σ * t → w t = w (σ * max S S')) ∧
      IsTame D.isLocalFrameOn D.field (fun _ => (w (σ * max S S'), 0)) ∧
      KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w (σ * max S S'), 0))
        (fun _ => 1) N 0 E ∧
      D.FollowsCurves lab l T x c {a | ∀ k ∈ insert k₀ hK.toFinset, dist (a.1 k) (a.2 k) < ε}
        (fun _ => -1) E fun _ _ => (w (σ * max S S'), 0) := by
    rw [hwR hσ]
    exact ⟨fun t ht => (hrest σ hσ).1 t ((le_max_left _ _).trans ht), (hrest σ hσ).2⟩
  have H {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
      (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (p (ψ n)) univ (z n))
      (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
      (hB : ∀ n, B (z n) - β (ψ n) ≤ 0) :
      D.IsNearSequence B (fun n => β (ψ n)) w (max S S') E (fun n => p (ψ n)) z :=
    ⟨hp.comp hψ.tendsto_atTop, fun t y hy => (hpw t y hy).comp hψ.tendsto_atTop,
      fun σ hσ n t ht => by
      rw [hS' σ hσ (ψ n) t ((le_max_right _ _).trans ht), hS' σ hσ (ψ n) (σ * max S S')
        ((le_max_right _ _).trans_eq (hsq hσ).symm)], hz, hE, fun n => by linarith [hB n],
      hβ.comp hψ.tendsto_atTop⟩
  have h1 : ∀ᶠ n in atTop, ∀ z m, IsFlowOn D.isLocalFrameOn D.field (p n) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) → B z - β n ≤ 0 →
        m ≤ l 0 → (∀ᶠ t in atBot, z t ∈ lab m) → ∃ m' ≤ m, ∀ᶠ t in atTop, z t ∈ lab m' := by
    by_contra hcon
    obtain ⟨ψ, hψ, hcon⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    simp only [not_forall] at hcon
    choose z m hz hE hBz hm hzm hcon using hcon
    obtain ⟨n, hn⟩ := (H hψ hz hE hBz).exists_late hlab hw hB hf hR hm hzm
    exact hcon n hn
  have h2 (i j : Fin 2) : ∀ᶠ n in atTop, ∀ z, IsFlowOn D.isLocalFrameOn D.field (p n) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) → B z - β n ≤ 0 →
        (∀ᶠ t in atBot, z t ∈ lab (l i)) → (∀ᶠ t in atTop, z t ∈ lab (l j)) →
          B z - β n < 0 ∧ (i = j ∧ (∀ τ, (x i, T fun t => z (t + τ)) ∈ V) ∨
            i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ τ, (c q τ, T fun t => z (t + (σ + τ))) ∈ V) := by
    by_contra hcon
    obtain ⟨ψ, hψ, hcon⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    simp only [not_forall] at hcon
    choose z hz hE hBz hi hj hcon using hcon
    obtain ⟨n, hn, h⟩ := (H hψ hz hE hBz).exists_lt hlab hw hB hf hR hl₀ hi hj hT hl' hε hc
      ⟨k₀, Finset.mem_insert_self _ _, hεx⟩
    have hV' {a b : κ → ℝ} (h : ∀ k ∈ insert k₀ hK.toFinset, dist (a k) (b k) < 4 * ε) :
        (a, b) ∈ V :=
      hV (mem_iInter₂.2 fun k hk => (h k
        (Finset.mem_insert_of_mem (hK.mem_toFinset.2 hk))).trans_le (hεr k hk))
    exact hcon n ⟨by linarith, h.imp (fun h => ⟨h.1, fun τ => hV' (h.2 τ)⟩) fun ⟨hi, hj, q, σ, h⟩ =>
      ⟨hi, hj, q, σ, fun τ => hV' (h τ)⟩⟩
  filter_upwards [h1, eventually_all.2 fun i => eventually_all.2 (h2 i)] with n hn hn'
  exact ⟨hn _ _, hn' _ _ _⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
