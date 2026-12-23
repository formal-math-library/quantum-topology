/-
The bound at the last time along a blow-up sequence.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BaseSlice
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Core

/-!
# The curvature at the last time

The rescaled last slices of a blow-up sequence without new points have, along a subsequence of
every subsequence, a complete limit of non-negative curvature. Near its points of large curvature
the canonical neighbourhoods give necks, so its universal covering has small separating sets
there unless it is compact, and either way its curvature is bounded. That bounds `R` by one
multiple of `Q` at every bounded distance from the base points, where the backward induction
starts.

* `Riemannian.Surgery.exists_scal_le_of_slice_separators`: the bound of one slice.
* `Riemannian.Surgery.exists_subseq_isBoundedBack_zero`: the start of the induction.
* `Riemannian.Surgery.exists_isBoundedBack_zero_of_bounded_distance`: for blow-up sequences.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open KappaSolutions (HasNonnegSectionalCurvature)

universe u

/-- A complete non-compact metric of non-negative curvature, with curvature bounded at bounded
distance and small separating sets where it is large, has bounded curvature. -/
theorem exists_scal_le_of_slice_separators {M : Type} [TopologicalSpace M] [T2Space M]
    [PreconnectedSpace M] [NoncompactSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (hc : IsComplete g) (hnn : HasNonnegSectionalCurvature g) (c Q₀ : ℝ) (K : ℝ → ℝ → ℝ)
    (hK : ∀ y A B', Global.scal g y ≤ B' →
      ∀ z ∈ Riemannian.ball g y A, Global.scal g z ≤ K B' A)
    (hsep : ∀ x, Q₀ ≤ Global.scal g x → ∃ (U A A' : Set M) (δ : ℝ), IsOpen A ∧ IsOpen A' ∧
      Disjoint A A' ∧ A ∪ A' = Uᶜ ∧ δ ≤ c / √(Global.scal g x) ∧
      (∀ p ∈ U, ∀ q ∈ U, q ∈ Riemannian.ball g p δ) ∧
      (∃ q ∈ U, x ∈ Riemannian.ball g q (c / √(Global.scal g x))) ∧
      (∃ a ∈ A, ∀ q ∈ U, a ∉ Riemannian.ball g q (2 * δ)) ∧
      ∃ b ∈ A', ∀ q ∈ U, b ∉ Riemannian.ball g q (2 * δ)) :
    ∃ B, ∀ x, Global.scal g x ≤ B := by
  obtain ⟨m₀, htop₀, hd₀⟩ := exists_metricSpace g
  subst htop₀
  have := properSpace_of_isComplete g hc hd₀
  have hX := hnn.isNonnegCurved hc hd₀
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x => (IsEmpty.false x).elim⟩
  have o : M := Classical.arbitrary M
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, LocalModels.farFunction o m ≤ LocalModels.farFunction o x := by
    refine (LocalModels.lipschitzWith_farFunction o).continuous.exists_forall_le
      (tendsto_atTop.2 fun C => mem_cocompact.2
        ⟨_, hX.isCompact_setOf_farFunction_le o C,
          fun x (hx : ¬LocalModels.farFunction o x ≤ C) => le_of_not_ge hx⟩)
  obtain ⟨W, ι, s, ρ, hW, hι, hmaps, hinv, hs0, hs, hWm⟩ :=
    Manifold.exists_involution_set (n := 3) (by norm_num) m
  obtain ⟨B, hB⟩ := LocalModels.IsNonnegCurved.exists_le_of_separators.{0} hX hm hW hι hmaps hinv
    hs0 hs hWm c 0 Q₀ fun B' A => K B' (A + 1)
  have hball : ∀ p q r, q ∈ Riemannian.ball g p r ↔ dist p q < r := fun p q r => by
    rw [Riemannian.ball, mem_ofPred_eq, hd₀, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h => h.1, fun h => ⟨h, dist_nonneg.trans_lt h⟩⟩
  refine ⟨B, hB M hX (Homeomorph.refl M) (fun _ _ => le_rfl)
    (fun a b => (add_zero (dist a b)).ge) (fun x => Global.scal g x)
    (fun y z A B' hy hz => ?_) fun x hx => ?_⟩
  · refine hK y (A + 1) B' hy z ((hball y z _).2 ?_)
    rw [dist_comm]
    linarith
  obtain ⟨U, A, A', δ, hA, hA', hAA', hcov, hδ, hU, ⟨q, hq, hxq⟩, ⟨a, ha, had⟩, b, hb, hbd⟩ :=
    hsep x hx
  obtain ⟨h1, h2, h3, h4⟩ := separator_data (S := U) (x := x) (δ := δ)
    (η := c / √(Global.scal g x)) (fun p hp p' hp' => (hball p p' δ).1 (hU p hp p' hp'))
    ⟨q, hq, (hball q x _).1 hxq⟩
  exact ⟨U, A, A', hA, hA', hAA', hcov, h1, ⟨q, hq⟩, h2.trans hδ, h3,
    ⟨a, ha, h4 a fun p hp => not_lt.1 fun h => had p hp ((hball p a _).2 h)⟩,
    b, hb, h4 b fun p hp => not_lt.1 fun h => hbd p hp ((hball p b _).2 h)⟩

/-- **The start of the induction.** Along histories without new points near the base points, with
`|∂R/∂t| ≤ C R²` on bounded trajectories where `R` is large, non-collapsed with canonical
neighbourhoods at the last times and with curvature bounded at bounded distance there, every
subsequence has one along which `R` at the last time is bounded by one multiple of `Q` at every
bounded distance. -/
theorem exists_subseq_isBoundedBack_zero :
    ∃ ε₀ > (0 : ℝ), ∀ ε ≤ ε₀, ∀ C ≥ (0 : ℝ), ∀ {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
      {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {κ : ℝ},
      (∀ k, (H k).IsBubblingOff (P k)) → (∀ k, 0 < Q k) →
      Tendsto (fun k => Q k * (S k).finish) atTop atTop → 0 < κ →
      (∀ k, Global.scal ((S k).metric (S k).finish) (x k) = Q k) →
      (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish)
        (x k) (a / √(Q k)), ∀ r, 0 < r → r * √(Q k) ≤ a →
          (S k).IsNoncollapsedAt κ (S k).finish z r) →
      (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish)
        (x k) (a / √(Q k)), 4 * Q k ≤ Global.scal ((S k).metric (S k).finish) z →
          IsCanonicalAt ((S k).metric (S k).finish) ε C z) →
      (∀ A K T : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
        (A / √(Q k)), ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
          (H k).ScalLEBack u (fun _ => K * Q k) w →
          (H k).valueBack (fun S' u z => S'.start < u → 4 * Q k ≤ Global.scal (S'.metric u) z →
            |Global.lap (S'.metric u) (Global.scal (S'.metric u)) z +
              2 * Global.ricNormSq (S'.metric u) z| ≤ C * Global.scal (S'.metric u) z ^ 2) u w) →
      (∃ η > 0, ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k)
        (A / √(Q k)), ∀ u ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
          (H k).ScalLEBack u (fun _ => K * Q k) w → ¬ (H k).IsNewAt u w) →
      ∀ {K : ℝ → ℝ → ℝ},
      (∀ A B' D : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ Riemannian.ball ((S k).metric (S k).finish) (x k) (D / √(Q k)),
          Global.scal ((S k).metric (S k).finish) w ≤ B' * Q k →
          ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish) w (A / √(Q k)),
            Global.scal ((S k).metric (S k).finish) z ≤ K B' A * Q k) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ, StrictMono σ ∧ IsBoundedBack H x Q (φ ∘ σ) 0 := by
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_separators_of_isCanonicalAt.{u}
  refine ⟨ε₀, hε₀, fun ε hε C hC => ?_⟩
  obtain ⟨c, -, hsep⟩ := hsep C
  intro P S H x Q κ hH hQ hfin hκ hR hnc hcan hrate ⟨η, hη, hnew⟩ K hK φ hφ
  have hdist : ∀ A : ℝ, ∃ K' : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        Global.scal ((S k).metric (S k).finish) w ≤ K' * Q k := fun A =>
    ⟨K 1 A, (hK A 1 1).mono fun k hk w hw => hk (x k)
      (mem_ball_self _ _ (div_pos one_pos (Real.sqrt_pos.2 (hQ k))))
      (by rw [hR, one_mul]) w hw⟩
  have hder := exists_eventually_derivSq_le_finish hH hQ hfin
    (exists_eventually_scalLEBack hH hQ hfin hC hrate hη hnew hdist)
  have hφt := hφ.tendsto_atTop
  obtain ⟨ψ, X, iM, iC, iI, h, p, F, hψ, hprop, hconn, hc, hnn, hlim⟩ :=
    exists_limitSlice_finish (P := fun k => P (φ k)) (S := fun k => S (φ k))
      (H := fun k => H (φ k)) (x := fun k => x (φ k)) (Q := fun k => Q (φ k))
      (fun k => hH _) (fun k => hQ _) (hfin.comp hφt) hκ
      (fun A => (hdist A).imp fun _ hK' => hφt.eventually hK')
      (fun A m => (hder A m).imp fun _ hc => hφt.eventually hc)
      fun a ha => hφt.eventually (hnc a ha)
  have hψt : Tendsto (fun i => φ (ψ i)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ, hψ, ?_⟩
  -- curvature bounded at bounded distance in the limit
  have hKX : ∀ y A B', Global.scal h y ≤ B' →
      ∀ z ∈ Riemannian.ball h y A, Global.scal h z ≤ K (B' + 1) (2 * A) := by
    refine hlim.scal_le_of_bounded_distance hc fun D A B' => ?_
    filter_upwards [hψt.eventually (hK A B' D)] with i hi w hw hwB z hz
    have hQi : 0 < Q (φ (ψ i)) := hQ _
    rw [ball_scaleMetric_eq _ hQi] at hw hz
    rw [Global.scal_scaleMetric hQi, inv_mul_le_iff₀ hQi, mul_comm] at hwB ⊢
    exact hi w hw hwB z hz
  -- so the limit has bounded curvature
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, Global.scal h y ≤ B := by
    by_cases hX : CompactSpace X
    · obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩
        (Global.contMDiff_scal h).continuous.continuousOn
      exact ⟨Global.scal h y, fun z => hy (mem_univ z)⟩
    have : NoncompactSpace X := not_compactSpace_iff.1 hX
    obtain ⟨Y, _, _, _, hY, q, _, hqc, hqs, hh⟩ := exists_cover_family (fun _ => h) hc
    have : NoncompactSpace Y := not_compactSpace_iff.1 fun hY' =>
      noncompact_univ X (hqs.range_eq ▸ isCompact_range hqc.continuous)
    obtain ⟨B, hB⟩ := exists_scal_le_of_slice_separators (hY 0) ((hh 0).isComplete hqc hc)
      ((hh 0).hasNonnegSectionalCurvature hnn) c 5 (fun B' A => K (B' + 1) (2 * A))
      (fun y a B' hy z hz => by
        rw [(hh 0).scal_eq] at hy ⊢
        exact hKX _ a B' hy _ (((hh 0).riemannianEDist_map_le y z).trans_lt hz))
      fun y hy => by
        rw [(hh 0).scal_eq] at hy
        refine hsep hlim hc (hh 0) hqc hε y (by linarith) ?_
        obtain ⟨R, hR'⟩ := hlim.exists_image_subset_ball hc (isCompact_singleton (x := q y))
        filter_upwards [hR', hψt.eventually (hcan (|R| + 1) (by positivity)),
          hlim.eventually_abs_scal_sub_lt (isCompact_singleton (x := q y)) one_pos]
          with i hRi hi hsc
        have hQi : 0 < Q (φ (ψ i)) := hQ _
        have h4 := (abs_lt.1 (hsc _ rfl)).1
        have hb := hRi ⟨_, rfl, rfl⟩
        rw [ball_scaleMetric_eq _ hQi] at hb
        rw [Global.scal_scaleMetric hQi] at h4
        have hcanon := hi _ (ball_subset_ball
          (div_le_div_of_nonneg_right (by linarith [le_abs_self R]) (Real.sqrt_nonneg _)) hb)
          (by rw [mul_comm, ← le_inv_mul_iff₀ hQi]; linarith)
        rw [← Global.scaleMetric_inv ((S (φ (ψ i))).metric _) hQi] at hcanon
        exact hcanon.of_scaleMetric (inv_pos.2 hQi)
    refine ⟨B, fun z => ?_⟩
    obtain ⟨y, rfl⟩ := hqs z
    exact ((hh 0).scal_eq y).ge.trans (hB y)
  refine ⟨B + 1, fun A => (hlim.eventually_scal_le hB A).mono fun i hi w hw => ?_⟩
  have hQi : 0 < Q (φ (ψ i)) := hQ _
  simp only [Function.comp_apply, zero_div, sub_zero] at hw ⊢
  refine History.scalLEBack_finish_of_le ?_
  have h1 := hi w (by rw [ball_scaleMetric_eq _ hQi]; exact hw)
  rwa [Global.scal_scaleMetric hQi, inv_mul_le_iff₀ hQi, mul_comm] at h1

/-- **The start of the induction in blow-up sequences**: if in such sequences without new points
curvature is bounded at bounded distance at the last time, every subsequence has one bounded by
one multiple of the scale at all bounded distances. -/
theorem exists_isBoundedBack_zero_of_bounded_distance
    (hdist : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints → ∀ A B' : ℝ,
        ∃ K : ℝ, ∀ D : ℝ, ∀ᶠ k in atTop,
          ∀ w ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k) (D / √(B.scale k)),
            Global.scal ((B.S k).metric (B.S k).finish) w ≤ B' * B.scale k →
            ∀ z ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) w (A / √(B.scale k)),
              Global.scal ((B.S k).metric (B.S k).finish) z ≤ K * B.scale k) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C ≥ (1 : ℝ),
      ∀ B : BlowUpSequence.{u} ε C κ, (∀ k, 0 < B.scale k) → B.HasNoNewPoints →
        ∀ φ : ℕ → ℕ, StrictMono φ →
          ∃ σ, StrictMono σ ∧ IsBoundedBack B.H B.x B.scale (φ ∘ σ) 0 := by
  obtain ⟨e₁, he₁, hdist⟩ := hdist
  obtain ⟨e₂, he₂, hbase⟩ := exists_subseq_isBoundedBack_zero.{u}
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε ⟨hε0, hε⟩ κ hκ C hC B hQ hnew => ?_⟩
  simp only [le_min_iff] at hε
  choose K hK using hdist ε ⟨hε0, hε.1⟩ κ hκ C hC B hQ hnew
  exact hbase ε hε.2 C (by linarith) B.bubbling hQ B.scal_mul_finish_tendsto hκ (fun _ => rfl)
    B.noncollapsed₀ B.canonical₀ B.eventually_rate
    ⟨1, one_pos, fun A K => (hnew A K 1).mono fun k hk w hw u hu hg hn =>
      hk w hw u (Ioc_subset_Icc_self hu) hn hg⟩ (K := fun B' A => K A B')
    (fun A B' D => hK A B' D)

end Riemannian.Surgery

end
