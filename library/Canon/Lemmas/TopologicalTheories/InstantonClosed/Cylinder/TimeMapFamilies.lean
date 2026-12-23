/-
Time maps from smooth families: linear families as paths of operators, and maps at rest far out.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Time maps from smooth families

A linear family of smooth maps with every derivative bounded by the norm of the parameter is a
smooth map to operators with every derivative bounded.  A smooth map behind a linear map is a time
map if its derivatives are bounded where the position is bounded, and so is a smooth map that is
constant at large times, for positions in a proper space.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_operatorFamily`: linear families.
* `FarTopology.InstantonClosed.Cylinder.isTimeMap_comp_clm`: smooth maps behind linear maps.
* `FarTopology.InstantonClosed.Cylinder.isTimeMap_of_eq_far`: maps constant at large times.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A linear family of smooth maps with derivatives bounded by the norm of the parameter, as a map
to operators: it has every derivative, with the same bounds. -/
theorem contDiff_operatorFamily {A E Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) {f : A → E → Y} (hadd : ∀ a b (r : ℝ) p, f (a + r • b) p = f a p + r • f b p)
    (hs : ∀ a, ContDiff ℝ ∞ (f a)) {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hb : ∀ j a p, ‖iteratedFDeriv ℝ j (f a) p‖ ≤ C j * ‖a‖) {L : E → A →L[ℝ] Y}
    (hL : ∀ p a, L p a = f a p) :
    ContDiff ℝ n L ∧ ∀ j, j ≤ n → ∀ p, ‖iteratedFDeriv ℝ j L p‖ ≤ C j := by
  induction n generalizing Y C with
  | zero =>
    have hd : ∀ a, Differentiable ℝ (f a) := fun a => (hs a).differentiable (by simp)
    have hlip : ∀ p q, ‖L q - L p‖ ≤ C 1 * ‖q - p‖ := fun p q => by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hC 1) (norm_nonneg _)) fun a => ?_
      rw [sub_apply, hL, hL, mul_right_comm]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd a x) (fun x _ => ?_)
        convex_univ (mem_univ p) (mem_univ q)
      rw [← norm_iteratedFDeriv_one]
      exact hb 1 a x
    refine ⟨?_, fun j hj p => ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact (LipschitzWith.of_dist_le_mul (K := ⟨C 1, hC 1⟩) fun q p => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlip p q).continuous
    · obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero]
      refine ContinuousLinearMap.opNorm_le_bound _ (hC 0) fun a => ?_
      rw [hL, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f a)]
      exact hb 0 a p
  | succ n ih =>
    -- the derivatives form a family of the same kind
    have hd : ∀ a, Differentiable ℝ (f a) := fun a => (hs a).differentiable (by simp)
    set g : A → E → E →L[ℝ] Y := fun a => fderiv ℝ (f a)
    have hg : ∀ a b (r : ℝ) p, g (a + r • b) p = g a p + r • g b p := fun a b r p => by
      show fderiv ℝ (f (a + r • b)) p = _
      rw [show f (a + r • b) = fun q => f a q + r • f b q from funext fun q => hadd a b r q,
        fderiv_fun_add (g := fun q => r • f b q) (hd a p) ((hd b p).const_smul r), fderiv_fun_const_smul (hd b p)]
    have hgs : ∀ a, ContDiff ℝ ∞ (g a) := fun a => (hs a).fderiv_right (by simp)
    have hgb : ∀ j a p, ‖iteratedFDeriv ℝ j (g a) p‖ ≤ C (j + 1) * ‖a‖ := fun j a p =>
      norm_iteratedFDeriv_fderiv.trans_le (hb (j + 1) a p)
    have hg0 : ∀ p a, ‖g a p‖ ≤ C 1 * ‖a‖ := fun p a =>
      (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f a)).symm.trans_le (hb 1 a p)
    have hz : ∀ p, g 0 p = 0 := fun p => by simpa using hg 0 0 1 p
    set D : E → A →L[ℝ] E →L[ℝ] Y := fun p => LinearMap.mkContinuous
      { toFun := fun a => g a p
        map_add' := fun a b => by simpa using hg a b 1 p
        map_smul' := fun r b => by simpa [hz] using hg 0 b r p } (C 1) (hg0 p)
    obtain ⟨hDs, hDb⟩ := ih hg hgs (C := fun j => C (j + 1)) (fun j => hC _) hgb (L := D)
      fun _ _ => rfl
    set Φ := ContinuousLinearMap.flipₗᵢ ℝ A E Y
    have hLd : ∀ p, HasFDerivAt L (Φ (D p)) p := fun p => by
      refine .of_isLittleO (Asymptotics.IsBigO.trans_isLittleO
        (g := fun q => ‖q - p‖ ^ 2) (.of_bound (C 2) (.of_forall fun q => ?_)) ?_)
      · rw [norm_pow, norm_norm]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hC 2) (sq_nonneg _)) fun a => ?_
        rw [sub_apply, sub_apply, hL, hL]
        show ‖f a q - f a p - g a p (q - p)‖ ≤ _
        have hle : ∀ x ∈ Metric.closedBall p ‖q - p‖,
            ‖g a x - g a p‖ ≤ C 2 * ‖a‖ * ‖q - p‖ := fun x hx => by
          refine (Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => (hgs a).differentiable (by simp) y) (fun y _ => ?_) convex_univ
            (mem_univ p) (mem_univ x)).trans (mul_le_mul_of_nonneg_left
              (mem_closedBall_iff_norm.1 hx) (mul_nonneg (hC 2) (norm_nonneg a)))
          rw [← norm_iteratedFDeriv_one]
          exact hgb 1 a y
        refine ((convex_closedBall p ‖q - p‖).norm_image_sub_le_of_norm_fderiv_le'
          (fun y _ => hd a y) hle (Metric.mem_closedBall_self (norm_nonneg _))
          (mem_closedBall_iff_norm.2 le_rfl)).trans (le_of_eq ?_)
        ring
      · exact (Asymptotics.isLittleO_norm_pow_id one_lt_two).comp_tendsto
          (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 p)))
    have hfd : fderiv ℝ L = Φ ∘ D := funext fun p => (hLd p).fderiv
    refine ⟨?_, fun j hj p => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hLd p).differentiableAt, fun h => ?_, ?_⟩
      · exact absurd h (by simp)
      · rw [hfd]
        exact (LinearIsometryEquiv.contDiff (E := A →L[ℝ] E →L[ℝ] Y) (F := E →L[ℝ] A →L[ℝ] Y) Φ).comp hDs
    · rcases j with _ | j
      · rw [norm_iteratedFDeriv_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ (hC 0) fun a => ?_
        rw [hL, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f a)]
        exact hb 0 a p
      · rw [← norm_iteratedFDeriv_fderiv, hfd]
        have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := E)
          (F := A →L[ℝ] E →L[ℝ] Y) (G := E →L[ℝ] A →L[ℝ] Y) Φ D p j
        exact h.le.trans (hDb j (by omega) p)

/-- **Linear families are smooth maps to operators** with every derivative bounded. -/
theorem exists_operatorFamily {A E Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : A → E → Y} (hadd : ∀ a b (r : ℝ) p, f (a + r • b) p = f a p + r • f b p)
    (hs : ∀ a, ContDiff ℝ ∞ (f a))
    (hb : ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ a p, ‖iteratedFDeriv ℝ j (f a) p‖ ≤ C * ‖a‖) :
    ∃ L : E → A →L[ℝ] Y, (∀ p a, L p a = f a p) ∧ ContDiff ℝ ∞ L ∧
      ∀ j : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ j L p‖ ≤ C := by
  choose C hC hb using hb
  have hz : ∀ p, f 0 p = 0 := fun p => by simpa using hadd 0 0 1 p
  refine ⟨fun p => LinearMap.mkContinuous
    { toFun := fun a => f a p
      map_add' := fun a b => by simpa using hadd a b 1 p
      map_smul' := fun r b => by simpa [hz] using hadd 0 b r p } (C 0) fun a => ?_,
    fun p a => rfl, contDiff_infty.2 fun n =>
      (contDiff_operatorFamily n hadd hs hC hb fun _ _ => rfl).1,
    fun j => ⟨C j, (contDiff_operatorFamily j hadd hs hC hb fun _ _ => rfl).2 j le_rfl⟩⟩
  exact (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f a)).symm.trans_le (hb 0 a p)

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A smooth map behind a linear map, with derivatives bounded where the position is bounded, is
a time map. -/
theorem isTimeMap_comp_clm {g : W → Y} (hg : ContDiff ℝ ∞ g) (L : ℝ × X →L[ℝ] W)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l g (L z)‖ ≤ C) :
    IsTimeMap fun z => g (L z) := by
  refine ⟨hg.comp L.contDiff, fun l r => ?_⟩
  obtain ⟨C, hC⟩ := hb l r
  refine ⟨|C| * ‖L‖ ^ l, fun z hz => ?_⟩
  show ‖iteratedFDeriv ℝ l (g ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg z (i := l) (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((hC z hz).trans (le_abs_self C)) (by positivity)

/-- A smooth map constant at large times is a time map, in a proper space of positions. -/
theorem isTimeMap_of_eq_far [ProperSpace X] {f : ℝ × X → Y} (hf : ContDiff ℝ ∞ f) {R : ℝ} {c : Y}
    (hc : ∀ t x, R < |t| → f (t, x) = c) : IsTimeMap f := by
  refine ⟨hf, fun l r => ?_⟩
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_closedBall (0 : X) r)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := l) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max C ‖c‖, fun z hz => ?_⟩
  obtain ⟨t, x⟩ := z
  rcases le_or_gt |t| R with h | h
  · exact (hC (t, x) ⟨abs_le.1 h, mem_closedBall_zero_iff.2 hz⟩).trans (le_max_left _ _)
  · have hev : f =ᶠ[𝓝 (t, x)] fun _ => c :=
      mem_of_superset ((isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
        h) fun y hy => hc y.1 y.2 hy
    rw [(hev.iteratedFDeriv ℝ l).self_of_nhds]
    rcases l with _ | l
    · rw [norm_iteratedFDeriv_zero]
      exact le_max_right _ _
    · rw [iteratedFDeriv_const_of_ne l.succ_ne_zero, Pi.zero_apply, norm_zero]
      exact (norm_nonneg c).trans (le_max_right _ _)

end FarTopology.InstantonClosed.Cylinder

end
