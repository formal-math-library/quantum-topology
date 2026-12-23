/-
Trajectories that end near a nondegenerate monopole, for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.IsolatedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Leaving

/-!
# Ends near a nondegenerate monopole

Let the perturbation change less and less, and consider trajectories with an end at a pair near a
nondegenerate monopole.  If the functional of the end is almost reached at some time, the same for
all trajectories, then all of them are near the monopole from some time on.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_isNearPair`: ends that are
  near the monopole in mean square are near it in all norms.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_mul_functional_le`: the
  functional near the ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.exists_forall_isNearPair`: **nothing is
  lost at the ends**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E}

/-- If the changes of the perturbation tend to zero, the differences of the functional change less
and less at pairs which are bounded up to gauge transformations. -/
theorem eventually_abs_functional_change_sub_le {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {x y : ℕ → MonopoleFloer.Field D.Slice} (hx : ∀ n, IsSmoothField (x n))
    (hy : ∀ n, IsSmoothField (y n)) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ z ∈ ({x n, y n} : Set (MonopoleFloer.Field D.Slice)),
      ∃ g ∈ gaugeGroup D.Slice, fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g z) ≤ K)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, |(D.change Q (ε n)).functional (y n) -
      (D.change Q (ε n)).functional (x n) - (D.functional (y n) - D.functional (x n))| ≤ δ := by
  obtain ⟨C, hC⟩ := exists_abs_functional_change_sub_le Q
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 : Tendsto (fun n => |C| * ‖ε n‖ * (2 * K + 1) ^ 2) atTop (𝓝 0) := by
    simpa using (hε.norm.const_mul |C|).mul_const ((2 * K + 1) ^ 2)
  -- the difference of the functionals is gauge invariant
  have h2 (n : ℕ) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      {z : MonopoleFloer.Field D.Slice} (hz : IsSmoothField z) :
      (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field g z) -
        D.functional (gaugeField D.isLocalFrameOn D.field g z) =
          (D.change Q (ε n)).functional z - D.functional z :=
    (add_sub_add_left_eq_sub _ _ _).trans ((congrArg₂ (· - ·)
      ((D.change Q (ε n)).isTame.exists_gradient.choose_spec.1 g hg z hz)
        (D.isTame.exists_gradient.choose_spec.1 g hg z hz)).trans
          (add_sub_add_left_eq_sub _ _ _).symm)
  filter_upwards [hK, h1.eventually_le_const hδ] with n h3 h5
  obtain ⟨g, hg, hgK⟩ := h3 _ (.inl rfl)
  obtain ⟨g', hg', hgK'⟩ := h3 _ (.inr rfl)
  have h6 := hC (ε n) _ _ (isSmoothField_gaugeField hn hg (hx n))
    (isSmoothField_gaugeField hn hg' (hy n))
  have h7 : C * ‖ε n‖ * (fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g (x n)) +
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g' (y n)) + 1) ^ 2 ≤ δ := by
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
      (pow_le_pow_left₀ ?_ (by linarith) 2) (sq_nonneg _) (by positivity)) h5
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one
  refine (congrArg abs ?_).trans_le (h6.trans h7)
  linarith [h2 n hg (hx n), h2 n hg' (hy n)]

/-- The norm of a pair near another one. -/
private theorem fieldNorm_le_add_one {y y' : MonopoleFloer.Field D.Slice} (hy : IsSmoothField y)
    (hy' : IsSmoothField y') (h : fieldNorm D.frame 0 (y - y') ≤ 1) :
    fieldNorm D.frame 0 y ≤ fieldNorm D.frame 0 y' + 1 := by
  have h1 := fieldNorm_add_le D.isLocalFrameOn 0 (x := y - y')
    ⟨hy.1.sub hy'.1, hy.2.sub hy'.2⟩ hy'
  rw [sub_add_cancel] at h1
  linarith

/-- The difference of the functional to that of pairs near a fixed one. -/
theorem eventually_abs_functional_sub_le {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {x' y : ℕ → MonopoleFloer.Field D.Slice} (hxs : ∀ n, IsSmoothField (x' n))
    (hy : ∀ n, IsSmoothField (y n))
    (hxx : ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 1 (x' n) x) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g (y n)) ≤ K)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, |(D.change Q (ε n)).functional (y n) -
      (D.change Q (ε n)).functional (x' n) - (D.functional (y n) - D.functional (x' n))| ≤ δ := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  refine eventually_abs_functional_change_sub_le hε hxs hy (K := max (fieldNorm D.frame 0 x + 1) K)
    ?_ hδ
  filter_upwards [hxx, hK] with n ⟨g, hg, h⟩ ⟨g', hg', h'⟩
  rintro _ (rfl | rfl)
  exacts [⟨g, hg, (fieldNorm_le_add_one (isSmoothField_gaugeField hn hg (hxs n)) hx h).trans
    (le_max_left _ _)⟩, ⟨g', hg', h'.trans (le_max_right _ _)⟩]

/-- Trajectories that move do not keep the functional. -/
theorem exists_functional_lt {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) univ z)
    (hne : ∃ t, z t ≠ z 0) : ∃ a b, a ≤ b ∧ D.functional (z b) < D.functional (z a) := by
  by_contra! H
  obtain ⟨t, ht⟩ := hne
  have hzs := isSmoothField_slice hz.1
  refine ht (eq_of_fieldNorm_sub_le_zero D.isLocalFrameOn (hzs t) (hzs 0) (k := 0)
    ((fieldNorm_sub_le_sqrt D.isLocalFrameOn hz.1 (E := 0) (a := -|t|) (b := |t|) ?_ (s := 0)
      (t := t) ⟨by simp, abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩).trans (by simp)))
  have h1 : -|t| ≤ |t| := by linarith [abs_nonneg t]
  linarith [integral_fieldNorm_sq_le h1 (hz.mono (subset_univ _)), H _ _ h1]

section End

variable {σ : ℝ} {l : Filter ℝ} (hσ : σ = -1 ∧ l = atBot ∨ σ = 1 ∧ l = atTop) {S : ℝ}
include hσ

omit [CompleteSpace E] in
/-- The times near the end. -/
private theorem times_of_end : l.NeBot ∧ (∀ t, |σ * t| = |t|) ∧
    (∀ c, Tendsto (fun t => t + c) l l) ∧ ∀ T, ∀ᶠ t in l, T ≤ σ * t := by
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨inferInstance, by simp, fun c => tendsto_atBot_add_const_right _ c tendsto_id,
      fun T => ?_⟩
    filter_upwards [eventually_le_atBot (-T)] with t ht using by linarith
  · refine ⟨inferInstance, by simp, fun c => tendsto_atTop_add_const_right _ c tendsto_id,
      fun T => ?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht using by linarith

/-- Along the end of a trajectory the functional is monotone. -/
private theorem mul_functional_le {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | S ≤ σ * t} z) {s t : ℝ}
    (hs : S ≤ σ * s) (hst : σ * s ≤ σ * t) : σ * D.functional (z t) ≤ σ * D.functional (z s) := by
  rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · linarith [functional_le_of_isFlowOn (D := D) (by linarith : t ≤ s)
      (hz.mono fun r hr => show S ≤ -1 * r by linarith [hr.2])]
  · linarith [functional_le_of_isFlowOn (D := D) (by linarith : s ≤ t)
      (hz.mono fun r hr => show S ≤ 1 * r by linarith [hr.1])]

/-- Along the end of a trajectory the functional is at least or at most that of the limit. -/
private theorem mul_functional_le_of_tendsToField {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | S ≤ σ * t} z)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hzx : TendsToField D.frame l z x)
    {s : ℝ} (hs : S ≤ σ * s) : σ * D.functional x ≤ σ * D.functional (z s) := by
  have hzs := isSmoothField_slice hz.1
  have h1 := (D.tendsto_functional hzs hx
    ((tendsToField_iff D.isLocalFrameOn hzs hx).1 hzx)).const_mul σ
  obtain ⟨_, -, -, h2⟩ := times_of_end hσ
  exact le_of_tendsto h1 ((h2 (σ * s)).mono fun t ht => mul_functional_le hσ hz hs ht)

variable {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {x : MonopoleFloer.Field D.Slice}
  (hx : D.IsNondegenerate x) {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (fun _ => (D.change Q (ε n)).perturbation)
    {t | S ≤ σ * t} (z n))
  {x' : ℕ → MonopoleFloer.Field D.Slice} (hxs : ∀ n, IsSmoothField (x' n))
  (hzx : ∀ n, TendsToField D.frame l (z n) (x' n))
  (hxx : ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' n) x)
include hε hx hz hxs hzx hxx

/-- Ends that are near the monopole in mean square are near it in all norms. -/
theorem IsNondegenerate.eventually_isNearPair (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ᶠ t in l, IsNearPair D.isLocalFrameOn D.field k r (z n t) x := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hM : IsMorseAt D.isLocalFrameOn D.field D.perturbation x :=
    IsMonopole.isMorseAt hu hu0 D.isTame hx.1 hx.2
  obtain ⟨ρ, hρ, h0⟩ := hM.exists_forall_isNearPair hu hu0 D.isTame hx.1.smooth
  obtain ⟨η, hη, h1⟩ := (isTameFamily_change hε).exists_isNearPair hu hu0 D.isTame
    (fun x hx => tendsto_perturbation_change hε hx)
    (S := {y | IsStationary D.isLocalFrameOn D.field D.perturbation y ∧
      ((∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x) → y = x)})
    (fun y hy => by
      by_cases h : ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x
      · obtain ⟨g, hg, rfl⟩ := h
        exact ⟨g, hg, hx.1.toIsStationary, fun _ => rfl⟩
      · exact ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one], fun h' =>
          (h (by rwa [gaugeField_one] at h')).elim⟩) k (lt_min hr (by positivity : 0 < ρ / 3))
  filter_upwards [h1, hxx (ρ / 3) (by positivity)] with n h1 h2
  have hzs := isSmoothField_slice (hz n).1
  have hlim := (tendsToField_iff D.isLocalFrameOn hzs (hxs n)).1 (hzx n)
  have hF := (D.change Q (ε n)).tendsto_functional hzs (hxs n) hlim
  obtain ⟨-, hσ1, hl, hS⟩ := times_of_end hσ
  have hF' := (hF.comp (hl (-2))).sub (hF.comp (hl 2))
  rw [sub_self] at hF'
  filter_upwards [hF'.eventually_le_const (by positivity : 0 < η / 4), hS (S + 2),
    (hlim 0).eventually_le_const (by positivity : 0 < ρ / 3)] with t h3 h4 h5
  have hI : Icc (t - 2) (t + 2) ⊆ {t | S ≤ σ * t} := fun s hs => by
    have h6 : |σ * (s - t)| ≤ 2 :=
      (hσ1 _).trans_le (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    show S ≤ σ * s
    linarith [(abs_le.1 h6).1, mul_sub σ s t]
  have h6 := integral_fieldNorm_sq_le (D := D.change Q (ε n)) (by linarith : t - 2 ≤ t + 2)
    ((hz n).mono hI)
  obtain ⟨y, ⟨hy, hyx⟩, h7⟩ := h1 (z n) t ((hz n).mono hI) (h6.trans (by
    simp only [Function.comp_apply, ← sub_eq_add_neg] at h3
    linarith))
  have h8 : IsNearPair D.isLocalFrameOn D.field 0 (ρ / 3) (z n t) (x' n) :=
    ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
  have h9 := ((h7.mono (Nat.zero_le k) (min_le_right _ _)).trans hu hu0 h8 (hzs t) hy.smooth
    (hxs n)).symm hu hu0 hy.smooth (hxs n)
  have h10 := h0 y hy ((h9.trans hu hu0 h2 (hxs n) hy.smooth hx.1.smooth).mono le_rfl (by linarith))
  exact hyx h10 ▸ h7.mono le_rfl (min_le_left _ _)

/-- If the pairs at a time near the end are bounded up to gauge transformations, their functional is
nearly on the right side of that of the end. -/
theorem IsNondegenerate.eventually_mul_functional_le {T K : ℝ} (hT : S ≤ T)
    (hK : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g (z n (σ * T))) ≤ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, σ * D.functional (x' n) ≤ σ * D.functional (z n (σ * T)) + δ := by
  filter_upwards [eventually_abs_functional_sub_le (Q := Q) hε hx.1.smooth hxs
    (fun n => isSmoothField_slice (hz n).1 (σ * T)) (hxx 1 one_pos) hK hδ] with n h1
  have h2 : S ≤ σ * (σ * T) := by
    rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  have h3 := mul_functional_le_of_tendsToField (D := D.change Q (ε n)) hσ (hz n) (hxs n) (hzx n) h2
  rw [abs_le] at h1
  rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith [h1.1, h1.2]

/-- **Nothing is lost at the ends** if the functional of the end is almost reached at some time, the
same for all trajectories: then all of them are near the monopole from some time on. -/
theorem IsNondegenerate.exists_forall_isNearPair {A : ℝ} (hA : ∀ᶠ n in atTop, ∀ a b, a ≤ b →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ A)
    (hrest : ∀ δ > 0, ∃ T K, S ≤ T ∧ ∀ᶠ n in atTop, (∃ g ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g (z n (σ * T))) ≤ K) ∧
        σ * (D.functional (z n (σ * T)) - D.functional (x' n)) ≤ δ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ T, ∀ᶠ n in atTop, ∀ t, T ≤ σ * t → IsNearPair D.isLocalFrameOn D.field k r (z n t) x := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hM : IsMorseAt D.isLocalFrameOn D.field D.perturbation x :=
    IsMonopole.isMorseAt hu hu0 D.isTame hx.1 hx.2
  refine (hM.forall_isNearPair_or_exists_isFlowOn hu hu0 (isTameFamily_change hε) D.isTame
    (fun x hx => tendsto_perturbation_change hε hx) hσ hz hA fun k r hr =>
      hx.eventually_isNearPair hσ hε hz hxs hzx hxx k hr).elim (fun h => h k r hr) ?_
  rintro ⟨ψ, τ, g, v, hψ, hτ, hg, hv, hne, -, hlim⟩
  exfalso
  obtain ⟨a, b, hab, hlt⟩ := exists_functional_lt hv hne
  set δ := (D.functional (v a) - D.functional (v b)) / 5 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  obtain ⟨T, K, hST, hT⟩ := hrest δ hδ0
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1
  have hvs := isSmoothField_slice hv.1
  have hlim' (t : ℝ) (k : ℕ) := hlim.tendsto_fieldNorm_gaugeField D.isLocalFrameOn hu hu0 hg
    (fun n => (hz (ψ n)).1) hv.1 (mem_univ t) (mem_univ (t + 1)) le_rfl (t := t)
      ⟨le_rfl, by linarith⟩ k
  -- the functional falls near the times `τ n`
  have h1 : Tendsto (fun n => D.functional (z (ψ n) (τ n + a)) - D.functional (z (ψ n) (τ n + b)))
      atTop (𝓝 (5 * δ)) := by
    have h1 (t : ℝ) := D.tendsto_functional (fun n => isSmoothField_gaugeField hn (hg n)
      (hzs (ψ n) (τ n + t))) (hvs t) (hlim' t)
    have h2 := (h1 a).sub (h1 b)
    rw [show D.functional (v a) - D.functional (v b) = 5 * δ by rw [hδ]; ring] at h2
    exact h2.congr fun n => functional_gaugeField_sub (hzs _ _) (hzs _ _) (hg n)
  -- these pairs are bounded up to gauge transformations
  have h2 (t : ℝ) : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice, fieldNorm D.frame 0
      (gaugeField D.isLocalFrameOn D.field g (z (ψ n) (τ n + t))) ≤ fieldNorm D.frame 0 (v t) + 1 :=
    ((hlim' t 0).eventually_le_const one_pos).mono fun n h =>
      ⟨g n, hg n, fieldNorm_le_add_one (isSmoothField_gaugeField hn (hg n) (hzs _ _)) (hvs t) h⟩
  have h4 := eventually_abs_functional_change_sub_le (Q := Q) (hε.comp hψ.tendsto_atTop)
    (fun n => hzs (ψ n) (τ n + a)) (fun n => hzs (ψ n) (τ n + b))
    (K := max (fieldNorm D.frame 0 (v a) + 1) (fieldNorm D.frame 0 (v b) + 1)) (by
      filter_upwards [h2 a, h2 b] with n ⟨g, hg, h⟩ ⟨g', hg', h'⟩
      rintro _ (rfl | rfl)
      exacts [⟨g, hg, h.trans (le_max_left _ _)⟩, ⟨g', hg', h'.trans (le_max_right _ _)⟩]) hδ0
  have h5 := eventually_abs_functional_sub_le (Q := Q) hε hx.1.smooth hxs (fun n => hzs n (σ * T))
    (hxx 1 one_pos) (hT.mono fun _ h => h.1) hδ0
  have h6 := hτ.eventually ((times_of_end hσ).2.2.2 (T + |a| + |b|))
  obtain ⟨n, h7, h8, h9, h10, h11⟩ := ((h1.eventually_const_lt (by linarith : 4 * δ < 5 * δ)).and
    (h4.and (h6.and ((hψ.tendsto_atTop.eventually h5).and
      (hψ.tendsto_atTop.eventually hT))))).exists
  have hf (t : ℝ) (ht : |t| ≤ |a| + |b|) := by
    have h12 : T ≤ σ * (τ n + t) := by
      rw [mul_add]
      linarith [(abs_le.1 (((times_of_end hσ).2.1 t).trans_le ht)).1]
    have h13 : σ * (σ * T) = T := by
      rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring
    exact And.intro (mul_functional_le (D := D.change Q (ε (ψ n))) hσ (hz (ψ n)) (s := σ * T)
      (t := τ n + t) (by rwa [h13]) (by rwa [h13]))
      (mul_functional_le_of_tendsToField (D := D.change Q (ε (ψ n))) hσ (hz (ψ n)) (hxs _) (hzx _)
        (hST.trans h12))
  have ha := hf a (by linarith [abs_nonneg b])
  have hb := hf b (by linarith [abs_nonneg a])
  rw [abs_le] at h8 h10
  simp only [Function.comp_apply] at h8
  have h12 := h11.2
  rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · linarith [ha.2, hb.1]
  · linarith [ha.1, hb.2]

end End

end FurtherProofs.MonopoleKnot.SliceDatum
