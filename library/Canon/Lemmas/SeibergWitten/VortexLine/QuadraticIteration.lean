/-
Solutions of quadratic equations of Dirac type with estimates in weak norms.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.QuadraticEquation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Quadratic equations and weak norms

On a closed three-manifold with a frame let `L` be a system of Dirac type that is onto. The equation
`L s + β(s, s) + f = 0` can be solved by iteration in a seminorm that is equivalent to the norm with
exponent four, if the quadratic term is small for this seminorm. The iterates are bounded in every
order, so the solution is smooth.

## Main results

* `SeibergWitten.VortexLine.exists_jetNorm_le_of_succ`: the iterates are bounded in every order.
* `SeibergWitten.VortexLine.exists_add_eq_zero_of_seminorm`: the solution.
-/

open Filter Manifold MeasureTheory Module Set
open FarTopology.InstantonClosed
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

section Norm

variable {V : Type*} [NormedAddCommGroup V] {f g : Y → V}

include he

theorem l4Norm_add_le (hf : Continuous f) (hg : Continuous g) :
    l4Norm e (f + g) ≤ l4Norm e f + l4Norm e g := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : MemLp f 4 (frameVolume e) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : MemLp g 4 (frameVolume e) :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [l4Norm, l4Norm, l4Norm, ← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
    (eLpNorm_add_le h1.1 h2.1 (by norm_num))

omit he [CompactSpace Y] in
theorem l4Norm_smul [NormedSpace ℝ V] (c : ℝ) (f : Y → V) :
    l4Norm e (c • f) = |c| * l4Norm e f := by
  rw [l4Norm, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs, l4Norm]

/-- Pointwise estimates give estimates of the norm with exponent four. -/
theorem l4Norm_le_mul {W : Type*} [NormedAddCommGroup W] {g : Y → W} {c : ℝ} (hc : 0 ≤ c)
    (hg : Continuous g) (h : ∀ y, ‖f y‖ ≤ c * ‖g y‖) : l4Norm e f ≤ c * l4Norm e g := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h2 : MemLp g 4 (frameVolume e) :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ h) 4)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, l4Norm]

/-- Products in mean square. -/
theorem meanNorm_le_l4Norm_mul {P Q R : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [NormedAddCommGroup R] {f : Y → P} {g : Y → Q} {h : Y → R} (hg : Continuous g)
    (hh : Continuous h) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, ‖f y‖ ≤ C * (‖g y‖ * ‖h y‖)) :
    meanNorm e f ≤ C * (l4Norm e g * l4Norm e h) := by
  have h1 := meanNorm_bilin_le_four he (ContinuousLinearMap.mul ℝ ℝ) hg.norm hh.norm
  simp only [l4Norm, eLpNorm_norm, ContinuousLinearMap.opNorm_mul, one_mul] at h1
  refine (meanNorm_le_mul he (hg.norm.mul hh.norm) hC fun y => ?_).trans
    (mul_le_mul_of_nonneg_left h1 hC)
  rw [Pi.mul_apply, norm_mul, norm_norm, norm_norm]
  exact hf y

/-- The norm in mean square is bounded by the norm with exponent four. -/
theorem exists_meanNorm_le_l4Norm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Y → V, Continuous f → meanNorm e f ≤ C * l4Norm e f := by
  refine ⟨l4Norm e (fun _ => (1 : ℝ)), l4Norm_nonneg _, fun f hf => ?_⟩
  simpa using meanNorm_le_l4Norm_mul he (f := f) (g := fun _ => (1 : ℝ)) continuous_const hf
    zero_le_one fun y => by simp

end Norm

variable [T2Space Y] [ConnectedSpace Y] {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P] {σ : Fin 3 → P →L[ℝ] P} {Z : Y → P →L[ℝ] P} {β : Y → P →L[ℝ] P →L[ℝ] P}

include he

set_option maxSynthPendingDepth 3 in
/-- **The iterates of a quadratic equation** of Dirac type are bounded in every order if they are
bounded in the norm with exponent four. -/
theorem exists_jetNorm_le_of_succ (hσ : IsCliffordSystem σ)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z)
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P →L[ℝ] P) ∞ β) {f : Y → P}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ f) {s : ℕ → Y → P}
    (hs : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ (s n))
    (h : ∀ n, systemApply σ Z e (s (n + 1)) = f + fun y => β y (s n y) (s n y)) {R : ℝ}
    (hR : ∀ n, l4Norm e (s n) ≤ R) (k : ℕ) : ∃ B, ∀ n, jetNorm e k (s n) ≤ B := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hR0 : 0 ≤ R := (l4Norm_nonneg _).trans (hR 0)
  have hq (n : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ fun y => β y (s n y) (s n y) :=
    (hβ.clm_apply (hs n)).clm_apply (hs n)
  -- a bound of the quadratic term gives a bound of the next order
  have key (k : ℕ) {B a b : ℝ} (hB : ∀ n, jetNorm e k (s n) ≤ B) (hb : 0 ≤ b)
      (hab : ∀ n, jetNorm e k (fun y => β y (s n y) (s n y)) ≤
        a + b * jetNorm e (k + 1) (s n) ^ (3 / 4 : ℝ)) :
      ∃ B, ∀ n, jetNorm e (k + 1) (s n) ≤ B := by
    obtain ⟨D, hD, hD'⟩ := jetNorm_succ_le_of_diracType he hσ.skew hσ.clifford hZ k
    set c := D * (jetNorm e k f + a + B)
    refine ⟨max (jetNorm e (k + 1) (s 0)) (4 * c + (D * b) ^ 4), fun n => ?_⟩
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have h1 := hD' _ (hs (n + 1))
      rw [h] at h1
      have h2 := (jetNorm_add_le he k hf (hq n)).trans (add_le_add le_rfl (hab n))
      have h3 := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (pow_nonneg (mul_nonneg hD hb) 4)
        (jetNorm_nonneg (e := e) (k + 1) (s n)) (by norm_num)
      rw [← Real.rpow_natCast (D * b) 4, ← Real.rpow_mul (mul_nonneg hD hb)] at h3
      norm_num at h3
      have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 (hB (n + 1))) hD
      have h5 : jetNorm e (k + 1) (s (n + 1)) ≤
          c + D * b * jetNorm e (k + 1) (s n) ^ (3 / 4 : ℝ) := by
        refine (h1.trans h4).trans_eq ?_
        simp only [c]
        ring
      have h6 := le_max_right (jetNorm e (k + 1) (s 0)) (4 * c + (D * b) ^ 4)
      linarith
  match k with
  | 0 =>
    obtain ⟨C, hC, hC'⟩ := exists_meanNorm_le_l4Norm he P
    exact ⟨C * R, fun n => (hC' _ (hs n).continuous).trans (mul_le_mul_of_nonneg_left (hR n) hC)⟩
  | 1 =>
    obtain ⟨B, hB⟩ := exists_jetNorm_le_of_succ hσ hZ hβ hf hs h hR 0
    obtain ⟨b, hb⟩ := (isCompact_range hβ.continuous.norm).bddAbove
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb ⟨Classical.arbitrary Y, rfl⟩)
    refine key 0 hB le_rfl (a := ‖ContinuousLinearMap.id ℝ (P →L[ℝ] P)‖ * (b * R * R)) fun n => ?_
    have h1 := meanNorm_bilin_le_four he (ContinuousLinearMap.id ℝ (P →L[ℝ] P))
      (hβ.clm_apply (hs n)).continuous (hs n).continuous
    have h2 : l4Norm e (fun y => β y (s n y)) ≤ b * R :=
      (l4Norm_le_mul he hb0 (hs n).continuous fun y => (β y).le_of_opNorm_le (hb ⟨y, rfl⟩) _).trans
        (mul_le_mul_of_nonneg_left (hR n) hb0)
    rw [zero_mul, add_zero]
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul h2 (hR n) (l4Norm_nonneg _)
      (by positivity)) (norm_nonneg _))
  | k + 2 =>
    obtain ⟨B, hB⟩ := exists_jetNorm_le_of_succ hσ hZ hβ hf hs h hR (k + 1)
    have hB0 : 0 ≤ B := (jetNorm_nonneg _ _).trans (hB 0)
    obtain ⟨C, hC, hC'⟩ := exists_jetNorm_bilin_le_interp he hE
      (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) (k := k + 1) (by omega)
    obtain ⟨D, hD, hD'⟩ := exists_jetNorm_clm_le he (k + 1)
      (Z := fun y => (β y : P →L[ℝ] P →L[ℝ] P)) hβ
    refine key (k + 1) hB (a := C * (D * B * B)) (b := C * (D * B * B ^ (1 / 4 : ℝ)))
      (by positivity) fun n => (hC' _ (hβ.clm_apply (hs n)) _ (hs n)).trans ?_
    have h1 : jetNorm e (k + 1) (fun y => β y (s n y)) ≤ D * B :=
      (hD' _ (hs n)).trans (mul_le_mul_of_nonneg_left (hB n) hD)
    have h2 := jetNorm_nonneg (e := e) (k + 1) (s n)
    have h3 := jetNorm_nonneg (e := e) (k + 2) (s n)
    calc _ ≤ C * (D * B * (B + B ^ (1 / 4 : ℝ) * jetNorm e (k + 2) (s n) ^ (3 / 4 : ℝ))) := by
          gcongr
          exacts [hB n, hB n]
      _ = _ := by ring

variable {he}

/-- **Solutions of quadratic equations in weak norms.** If the quadratic term is small for a
seminorm that is equivalent to the norm with exponent four, there is a small solution. -/
theorem exists_add_eq_zero_of_seminorm (hσ : IsCliffordSystem σ)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z)
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P →L[ℝ] P) ∞ β) {L : Module.End ℝ (FrameFields he P)}
    (hL : ∀ s, ⇑(L s) = systemApply σ Z e ⇑s) (hs : Function.Surjective L)
    (q : Seminorm ℝ (FrameFields he P)) {K r : ℝ} (hr : 0 < r)
    (hq : ∀ s : FrameFields he P, q s ≤ K * l4Norm e ⇑s)
    (hq' : ∀ s : FrameFields he P, l4Norm e ⇑s ≤ K * q s)
    (hqβ : ∀ s t v : FrameFields he P, (∀ y, L v y = β y (s y) (t y)) → r * q v ≤ q s * q t / 8)
    {f v : FrameFields he P} (hv : L v + f = 0) (hqv : q v ≤ r) :
    ∃ s : FrameFields he P, (∀ y, L s y + β y (s y) (s y) + f y = 0) ∧ q s ≤ 2 * r := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨C, hC, hC'⟩ := exists_meanNorm_le_l4Norm he P
  have hnorm (s : FrameFields he P) : ‖s‖ ≤ C * |K| * q s := by
    rw [FrameFields.norm_eq, mul_assoc]
    exact (hC' _ s.contMDiff.continuous).trans (mul_le_mul_of_nonneg_left ((hq' s).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (apply_nonneg q s))) hC)
  have hq0 {s : FrameFields he P} (h : q s ≤ 0) : s = 0 := by
    have h1 := hnorm s
    rw [le_antisymm h (apply_nonneg q s), mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun s h => hq0 <| by
    have h1 := hqβ 0 0 s fun y => by simp [h]
    rw [map_zero, mul_zero, zero_div] at h1
    exact nonpos_of_mul_nonpos_right h1 hr
  let G := Function.surjInv hs
  have hLG (s : FrameFields he P) : L (G s) = s := Function.surjInv_eq hs s
  let B (s t : FrameFields he P) : FrameFields he P :=
    .mk he (fun y => β y (s y) (t y)) ((hβ.clm_apply s.contMDiff).clm_apply t.contMDiff)
  have hGB (s t : FrameFields he P) : r * q (G (B s t)) ≤ q s * q t / 8 :=
    hqβ s t _ fun y => by rw [hLG]; rfl
  let Ψ (s : FrameFields he P) := v - G (B s s)
  have hlip (s t : FrameFields he P) : r * q (Ψ s - Ψ t) ≤ (q s + q t) * q (s - t) / 8 := by
    have h1 : Ψ t - Ψ s = G (B (s - t) s) + G (B t (s - t)) := hinj <| by
      simp only [Ψ, map_sub, map_add, hLG]
      exact FrameFields.ext' (funext fun y => by simp [B])
    have h2 := map_add_le_add q (G (B (s - t) s)) (G (B t (s - t)))
    rw [map_sub_rev, h1]
    linarith [mul_le_mul_of_nonneg_left h2 hr.le, hGB (s - t) s, hGB t (s - t)]
  -- the iterates
  let x (n : ℕ) : FrameFields he P := Ψ^[n] v
  have hxs (n : ℕ) : x (n + 1) = Ψ (x n) := Function.iterate_succ_apply' Ψ n v
  have hx2 (n : ℕ) : q (x n) ≤ 2 * r := by
    induction n with
    | zero => exact hqv.trans (le_mul_of_one_le_left hr.le one_le_two)
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left ((map_sub_le_add q v (G (B (x n) (x n)))).trans
        (add_le_add_left hqv _)) hr.le
      have h2 := mul_le_mul ih ih (apply_nonneg q (x n)) (by positivity)
      rw [hxs]
      refine le_of_mul_le_mul_left ?_ hr
      linarith [hGB (x n) (x n), mul_pos hr hr]
  have hstep (n : ℕ) : q (x (n + 1) - x n) ≤ 4 * r * (1 / 2) ^ n := by
    induction n with
    | zero => linarith [map_sub_le_add q (x 1) (x 0), hx2 1, hx2 0]
    | succ n ih =>
      have h1 := hlip (x (n + 1)) (x n)
      have h2 := mul_le_mul_of_nonneg_right (add_le_add (hx2 (n + 1)) (hx2 n))
        (apply_nonneg q (x (n + 1) - x n))
      have h3 := mul_le_mul_of_nonneg_left ih hr.le
      rw [← hxs, ← hxs] at h1
      rw [pow_succ]
      refine le_of_mul_le_mul_left ?_ hr
      linarith
  have hb := exists_jetNorm_le_of_succ (β := fun y => -β y) he hσ hZ hβ.neg (f := -⇑f)
    f.contMDiff.neg (s := fun n => ⇑(x n)) (fun n => (x n).contMDiff) (fun n => by
      have h1 : L (x (n + 1)) = L v - B (x n) (x n) := by rw [hxs, map_sub, hLG]
      rw [← hL, h1, eq_neg_of_add_eq_zero_left hv]
      exact funext fun y => sub_eq_add_neg _ _) (R := |K| * (2 * r)) fun n =>
        (hq' _).trans (mul_le_mul (le_abs_self K) (hx2 n) (apply_nonneg q _) (abs_nonneg K))
  obtain ⟨φ, F, hφ, hF, hlim⟩ := exists_subseq_tendsto_jetNorm he (fun n => (x n).contMDiff) hb
  set S : FrameFields he P := .mk he F hF
  have hS : Tendsto (fun n => q (x (φ n) - S)) atTop (𝓝 0) := by
    obtain ⟨D, hD, hD'⟩ := exists_l4Norm_le (V := P) he hE
    have h1 := (hlim 1).const_mul (|K| * D)
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => apply_nonneg q _) (fun n => ?_) h1
    rw [mul_assoc]
    exact (hq _).trans (mul_le_mul (le_abs_self K) (hD' _ ((x (φ n)).contMDiff.sub hF)).1
      (l4Norm_nonneg _) (abs_nonneg K))
  have hΨ : S = Ψ S := by
    refine sub_eq_zero.1 (hq0 (ge_of_tendsto (x := atTop) (f := fun n => q (x (φ n) - S) +
      (4 * r * (1 / 2) ^ φ n + (2 * r + q S) * q (x (φ n) - S) / 8 / r)) ?_
        (.of_forall fun n => ?_)))
    · simpa using hS.add ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp hφ.tendsto_atTop).const_mul (4 * r)).add
          (((hS.const_mul (2 * r + q S)).div_const 8).div_const r))
    · have h1 : S - Ψ S = S - x (φ n) + (x (φ n) - x (φ n + 1) + (Ψ (x (φ n)) - Ψ S)) := by
        rw [hxs]
        abel
      have h2 := mul_le_mul_of_nonneg_right (add_le_add (hx2 (φ n)) (le_refl (q S)))
        (apply_nonneg q (x (φ n) - S))
      rw [h1]
      refine (map_add_le_add q _ _).trans (add_le_add (map_sub_rev q _ _).le
        ((map_add_le_add q _ _).trans (add_le_add ((map_sub_rev q _ _).trans_le (hstep _)) ?_)))
      rw [le_div_iff₀' hr]
      exact (hlip _ _).trans (div_le_div_of_nonneg_right h2 (by norm_num))
  have hS2 : q S ≤ 2 * r := by
    have h1 := hS.add_const (2 * r)
    rw [zero_add] at h1
    refine ge_of_tendsto h1 (.of_forall fun n => ?_)
    have h1 := map_sub_le_add q (x (φ n)) (x (φ n) - S)
    rw [sub_sub_cancel] at h1
    linarith [hx2 (φ n)]
  refine ⟨S, fun y => ?_, hS2⟩
  have h1 : L S = L v - B S S := by
    conv_lhs => rw [hΨ]
    rw [map_sub, hLG]
  rw [h1, eq_neg_of_add_eq_zero_left hv]
  show -f y - β y (S y) (S y) + β y (S y) (S y) + f y = 0
  abel

end SeibergWitten.VortexLine
