/-
Combinations of late paths of perturbations near one member of a family of lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearPaths
import Canon.Lemmas.MonopoleFloer.Lines.PlaceSequences
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual

/-!
# Combinations of late paths of perturbations

Exact one-forms depend on a parameter and on the time. Two sequences of paths of perturbations tend
to the lines for two near parameters, and then one of them makes a short step. Their combinations
belong to a path of parameters. They are near the line for the parameter in between, and they rest
off a bounded number of short intervals.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNearPath_mixedPath`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

/-- Some intervals of length one cover a long interval about any number `c`. -/
private theorem exists_forall_lt_or_lt {T : ℝ} (hT : 0 ≤ T) : ∃ N : ℕ, ∀ c, ∃ s : Fin N → ℝ,
    ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) → b < c - T ∨ c + T < a := by
  refine ⟨⌊2 * T⌋₊ + 1, fun c => ⟨fun i => c - T + i, fun a b hab h => ?_⟩⟩
  by_contra! H
  set m := max a (c - T) - (c - T)
  have h1 : 0 ≤ m := sub_nonneg.2 (le_max_right _ _)
  have h2 : m ≤ 2 * T := by
    have := max_le H.2 (show c - T ≤ c + T by linarith)
    simp only [m]
    linarith
  have h3 : max a (c - T) ≤ b := max_le hab H.1
  have h4 := Nat.floor_le h1
  have h5 := Nat.lt_floor_add_one m
  rcases h ⟨⌊m⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor h2)⟩ with h | h
  · have h6 : c - T + ⌊m⌋₊ + 1 < a := h
    linarith [le_max_left a (c - T)]
  · have h6 : b < c - T + ⌊m⌋₊ := h
    linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {P : DataPath Y} {s : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ}
  (hΞ : IsSmoothFunctionFamily fun x : ℝ × ℝ => Ξ x.1 x.2) {S : ℝ}
include hΞ

/-- Combinations of late paths of perturbations are near the line for the parameter in between. -/
theorem exists_forall_isNearPath_mixedPath (hS : 0 ≤ S) (hl : ∀ u, ∀ t ≤ -S, Ξ u t = Ξ u (-S))
    (hΞr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ≥ S, Ξ u t = Ξ u S) {S' : ℝ} (hS' : S ≤ S') :
    let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
    ∃ N : ℕ, ∀ (u₀ : ℝ) {ρ : ℝ}, 0 < ρ → ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → |u' - u₀| ≤ δ → ∀ {Λ : Type*} {A : Λ → ℝ}
        {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
        {X X' : ℕ → (P.datum s).LabelledDatum lab a} {c : ℕ → ℝ}
        {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        IsPlaceSequence X X' (w u) (fun t => w ((TimeLine.step u u').toFun t) S) S' c p →
        IsPlaceSequence X X' (w u') (fun _ => w u' S) S' c p' → ∀ {η : ℕ → ℝ},
        Tendsto η atTop (𝓝 0) → (∀ n, 0 < η n) → ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ,
          IsSmallForm (P.frame s) (η n) (fun _ : Fin 1 => 0) ζ →
            (P.datum s).IsNearPath (w (AffineMap.lineMap u u' r)) ρ N
              (mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ)) := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let : MeasurableSpace Y := borel Y
  intro w
  have he := P.isLocalFrameOn s
  have hΞs (u t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (Ξ u t) := hΞ.contMDiff (u, t)
  have hw (u t : ℝ) : IsTame he (P.datum s).field fun _ => (w u t, 0) :=
    isTame_exactPerturbation (hΞs u t)
  have hws (u t : ℝ) : IsSmoothField ((w u t, 0) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_exactForm (hΞs u t), contMDiff_const⟩
  obtain ⟨N, hN⟩ := exists_forall_lt_or_lt (T := S' + 2) (by linarith)
  refine ⟨N + N, fun u₀ ρ hρ => ?_⟩
  -- lines with near parameters
  have h1 : ∀ᶠ u in 𝓝 u₀, fieldNorm (P.frame s) 0 (w u S - w u₀ S, 0) ≤ ρ / 8 := by
    have h1 : IsSmoothFunctionFamily fun u => Ξ u S :=
      hΞ.comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
    have h2 : IsSmoothFamily fun u => ((w u S - w u₀ S, 0) : MonopoleFloer.Field Y) :=
      ⟨(SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl (he := he) h1).sub
        (isSmoothFunctionFamily_const (contMDiff_exactForm (hΞs u₀ S))), contMDiff_const⟩
    have h3 := (continuous_fieldNorm_sq he h2 0).tendsto u₀
    rw [sub_self, Prod.mk_zero_zero, fieldNorm_zero_right, zero_pow two_ne_zero] at h3
    exact (h3.eventually_le_const (show 0 < (ρ / 8) ^ 2 by positivity)).mono fun u hu =>
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 hu
  obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  refine ⟨δ, hδ, fun u hu u' hu' huδ huδ' Λ A lab a X X' c p p' hp hp' η hη hη0 => ?_⟩
  filter_upwards [hp.eventually_le (ρ := ρ / 4) (by positivity),
    hp'.eventually_le (ρ := ρ / 4) (by positivity), hη.eventually_le_const (half_pos (half_pos hρ)),
    hp.tendsto_atTop.eventually_ge_atTop 0] with n h2 h3 h4 hc r hr ζ hζ
  set v : ℝ := AffineMap.lineMap u u' r
  have hv : v ∈ Metric.closedBall u₀ δ := (convex_closedBall u₀ δ).lineMap_mem huδ huδ' hr
  have hfc (t : ℝ) : familyCorrection P s Ξ S (c n) u u' r t = twoPlaceForm P s Ξ S (c n) v u' t -
      ((1 - r) • twoPlaceForm P s Ξ S (c n) u u' t + r • twoPlaceForm P s Ξ S (c n) u' u' t) := by
    rw [← AffineMap.lineMap_apply_module]
    rfl
  have key (t : ℝ) (x : MonopoleFloer.Field Y) :
      mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ) t x - (w v t, 0) =
        ((1 - r) • (p n t x - (twoPlaceForm P s Ξ S (c n) u u' t, 0)) +
          r • (p' n t x - (twoPlaceForm P s Ξ S (c n) u' u' t, 0))) +
        ((ζ t, 0) + (w ((TimeLine.step v u').toFun (t - c n)) S - w v S, 0)) := by
    have h5 : twoPlaceForm P s Ξ S (c n) v u' t =
      w v t + (w ((TimeLine.step v u').toFun (t - c n)) S - w v S) := rfl
    rw [mixedPath, Pi.add_apply, hfc, h5]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst]
      module
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
      module
  have near (t : ℝ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : fieldNorm (P.frame s) 0
      (mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ) t x - (w v t, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) := by
    set K := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1
    have hK : 1 ≤ K := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h5 : twoPlaceForm P s Ξ S (c n) u u' t =
        w u t + w ((TimeLine.step u u').toFun (t - c n)) S -
          w ((TimeLine.step u u').toFun (-S')) S := by
      have h5 : (TimeLine.step u u').toFun (-S') = u := by
        simp [TimeLine.step, smoothTransition.zero_of_nonpos (show -S' ≤ 0 by linarith)]
      rw [h5, add_sub_assoc]
      rfl
    have h6 : twoPlaceForm P s Ξ S (c n) u' u' t = w u' t + w u' S - w u' S := by
      have h6 : (TimeLine.step u' u').toFun (t - c n) = u' := by simp [TimeLine.step]
      change w u' t + (w ((TimeLine.step u' u').toFun (t - c n)) S - w u' S) = _
      rw [h6, add_sub_assoc]
    have h7 : fieldNorm (P.frame s) 0 (ζ t, 0) ≤ ρ / 4 := by
      have h7 := hζ.fieldNorm_timeDeriv_le 0 0 t (by simp [(hη0 n).le])
      simp only [timeDeriv, iteratedDeriv_zero] at h7
      exact h7.trans (by linarith)
    have h8 : fieldNorm (P.frame s) 0 (w ((TimeLine.step v u').toFun (t - c n)) S - w v S, 0) ≤
        ρ / 4 := by
      have h8 : (TimeLine.step v u').toFun (t - c n) ∈ Metric.closedBall u₀ δ := by
        have h8 := (convex_closedBall u₀ δ).lineMap_mem hv huδ' (t := smoothTransition (t - c n))
          ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
        rwa [AffineMap.lineMap_apply_module', add_comm] at h8
      have h9 (u u' : ℝ) : IsSmoothField ((w u S - w u' S, 0) : MonopoleFloer.Field Y) :=
        ⟨(hws u S).1.sub (hws u' S).1, contMDiff_const⟩
      have h10 := fieldNorm_add_le he 0 (h9 ((TimeLine.step v u').toFun (t - c n)) u₀) (h9 u₀ v)
      rw [Prod.mk_add_mk, sub_add_sub_cancel, add_zero] at h10
      have h11 := fieldNorm_smul he 0 (h9 v u₀) (-1)
      rw [Prod.smul_mk, neg_one_smul, neg_sub, smul_zero, abs_neg, abs_one, one_mul] at h11
      linarith [h1 h8, h1 hv]
    have h9 : fieldNorm (P.frame s) 0 (p n t x - (twoPlaceForm P s Ξ S (c n) u u' t, 0)) ≤
        ρ / 4 * K := h5 ▸ h2 t x hx
    have h10 : fieldNorm (P.frame s) 0 (p' n t x - (twoPlaceForm P s Ξ S (c n) u' u' t, 0)) ≤
        ρ / 4 * K := h6 ▸ h3 t x hx
    have hT (u u' : ℝ) :
        IsSmoothField ((twoPlaceForm P s Ξ S (c n) u u' t, 0) : MonopoleFloer.Field Y) :=
      ⟨(hws _ _).1.add ((hws _ _).1.sub (hws _ _).1), contMDiff_const⟩
    have hpx {w w' p} (hp : IsPlaceSequence X X' w w' S' c p) (u u' : ℝ) :
        IsSmoothField (p n t x - (twoPlaceForm P s Ξ S (c n) u u' t, 0)) :=
      have hp := isSmoothField_slice (hp.isTameFamily.smooth n (fun _ => x)
        (isSmoothFamily_const hx)) t
      ⟨hp.1.sub (hT u u').1, hp.2.sub (hT u u').2⟩
    rw [key]
    have h11 := isSmoothField_smul (hpx hp u u') (1 - r)
    have h12 := isSmoothField_smul (hpx hp' u' u') r
    have h13 : IsSmoothField ((ζ t, 0) : MonopoleFloer.Field Y) :=
      ⟨hζ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
    have h14 : IsSmoothField ((w ((TimeLine.step v u').toFun (t - c n)) S - w v S, 0) :
        MonopoleFloer.Field Y) := ⟨(hws _ _).1.sub (hws _ _).1, contMDiff_const⟩
    have h15 : IsSmoothField ((ζ t, 0) + (w ((TimeLine.step v u').toFun (t - c n)) S - w v S, 0) :
        MonopoleFloer.Field Y) := ⟨h13.1.add h14.1, h13.2.add h14.2⟩
    have h16 := fieldNorm_add_le he 0 h11 h12
    have h17 := fieldNorm_add_le he 0 h13 h14
    rw [fieldNorm_smul he 0 (hpx hp u u'), fieldNorm_smul he 0 (hpx hp' u' u'),
      abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1] at h16
    have h18 := mul_le_mul_of_nonneg_left h9 (sub_nonneg.2 hr.2)
    have h19 := mul_le_mul_of_nonneg_left h10 hr.1
    have h20 := mul_le_mul_of_nonneg_left hK hρ.le
    refine (fieldNorm_add_le he 0 ⟨h11.1.add h12.1, h11.2.add h12.2⟩ h15).trans ?_
    linarith
  obtain ⟨s₁, hs₁⟩ := hN 0
  obtain ⟨s₂, hs₂⟩ := hN (c n)
  refine ⟨fun t x hx => near t hx, Fin.append s₁ s₂, fun a b hab h => ?_⟩
  have h5 := hs₁ a b hab fun i => Fin.append_left s₁ s₂ i ▸ h (Fin.castAdd N i)
  have h6 := hs₂ a b hab fun i => Fin.append_right s₁ s₂ i ▸ h (Fin.natAdd N i)
  -- everything rests
  have hp0 {w w' p} (hp : IsPlaceSequence X X' w w' S' c p) :
      IsTame he (P.datum s).field (p n a) ∧ ∀ t ∈ Icc a b, p n t = p n a := by
    rcases h5 with h5 | h5
    · have h7 {t : ℝ} (ht : t ≤ b) := hp.eq_left n t (by linarith)
      exact ⟨h7 hab ▸ (X n).isTame, fun t ht => (h7 ht.2).trans (h7 hab).symm⟩
    rcases h6 with h6 | h6
    · have h7 {t : ℝ} (ht : t ∈ Icc a b) :=
        hp.eq_middle n t (by linarith [ht.1]) (by linarith [ht.2])
      have h8 := h7 (left_mem_Icc.2 hab)
      exact ⟨h8 ▸ hp.isTame_middle n, fun t ht => (h7 ht).trans h8.symm⟩
    · have h7 {t : ℝ} (ht : a ≤ t) := hp.eq_right n t (by linarith)
      exact ⟨h7 le_rfl ▸ (X' n).isTame, fun t ht => (h7 ht.1).trans (h7 le_rfl).symm⟩
  have hw0 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc a b) : w u t = w u a := by
    refine congrArg (exactForm he) ?_
    rcases h5 with h5 | h5
    · rw [hl u t (by linarith [ht.2]), hl u a (by linarith)]
    · rw [hΞr u hu t (by linarith [ht.1]), hΞr u hu a (by linarith)]
  have hT0 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (u' : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
      twoPlaceForm P s Ξ S (c n) u u' t = twoPlaceForm P s Ξ S (c n) u u' a := by
    have h7 : smoothTransition (t - c n) = smoothTransition (a - c n) := by
      rcases h6 with h6 | h6
      · rw [smoothTransition.zero_of_nonpos (by linarith [ht.2]),
          smoothTransition.zero_of_nonpos (by linarith)]
      · rw [smoothTransition.one_of_one_le (by linarith [ht.1]),
          smoothTransition.one_of_one_le (by linarith)]
    change w u t + (w (u + smoothTransition (t - c n) • (u' - u)) S - w u S) =
      w u a + (w (u + smoothTransition (a - c n) • (u' - u)) S - w u S)
    rw [h7, hw0 hu ht]
  have hζ0 {t : ℝ} (ht : t ∈ Icc a b) : ζ t = 0 :=
    hζ.eq_zero fun _ h7 => h5.elim (fun h5 => by linarith [ht.2, h7.1]) fun h5 => by
      linarith [ht.1, h7.2]
  have hD {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hq : IsTame he (P.datum s).field q) (hq' : IsTame he (P.datum s).field q') :
      IsTame he (P.datum s).field (q + q') :=
    isTame_add (P.datum s).contMDiff_field (P.datum s).field_ne_zero hq hq'
  have hadd {c c' : Y → Fin 3 → ℝ} (h : IsTame he (P.datum s).field fun _ => (c, 0))
      (h' : IsTame he (P.datum s).field fun _ => (c', 0)) (r : ℝ) :
      IsTame he (P.datum s).field fun _ => (c + r • c', 0) := by
    let k (c : Y → Fin 3 → ℝ) (_ : MonopoleFloer.Field Y) : MonopoleFloer.Field Y := (c, 0)
    have h1 : k (c + r • c') = k c + r • k c' := funext fun x => Prod.ext rfl (by simp [k])
    change IsTame he (P.datum s).field (k (c + r • c'))
    rw [h1]
    exact hD h (h'.smul r)
  have hT (u u' : ℝ) :
      IsTame he (P.datum s).field fun _ => (twoPlaceForm P s Ξ S (c n) u u' a, 0) := by
    have h7 := hadd (hadd (hw u a) (hw ((TimeLine.step u u').toFun (a - c n)) S) 1) (hw u S) (-1)
    rwa [one_smul, neg_one_smul, add_assoc, ← sub_eq_add_neg] at h7
  have hv1 : v ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1).lineMap_mem hu hu' hr
  refine ⟨(1 - r) • p n a + r • p' n a + fun _ => (familyCorrection P s Ξ S (c n) u u' r a, 0), ?_,
    fun t ht => ⟨funext fun x => ?_, hw0 hv1 ht⟩⟩
  · refine hD (hD ((hp0 hp).1.smul _) ((hp0 hp').1.smul _)) ?_
    have h7 := hadd (hadd (hT v u') (hT u u') (-(1 - r))) (hT u' u') (-r)
    rwa [neg_smul, neg_smul, add_assoc, ← neg_add, ← sub_eq_add_neg, ← hfc] at h7
  · change (1 - r) • p n t x + r • p' n t x + (familyCorrection P s Ξ S (c n) u u' r t + ζ t, 0) =
      (1 - r) • p n a x + r • p' n a x + (familyCorrection P s Ξ S (c n) u u' r a, 0)
    rw [(hp0 hp).2 t ht, (hp0 hp').2 t ht, hfc, hfc, hT0 hv1 u' ht, hT0 hu u' ht, hT0 hu' u' ht,
      hζ0 ht, add_zero]

end FurtherProofs.MonopoleKnot.DataPath
