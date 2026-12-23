/-
The interior estimate with a defect that contains a small multiple of one order more.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.InteriorEstimate
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Absorption in the interior estimate

Multiplied by a cut-off in time a family vanishes near the ends of a longer interval, so the
interior estimate bounds it by its defect on the same interval.  Hence a small multiple of one
order more in the defect is absorbed, with a smallness that does not depend on the length by which
the interval is shortened.  This treats systems whose coefficients vary slowly in time, as a
smooth multiplier costs its supremum in the top order alone.

## Main results

* `FarTopology.InstantonClosed.exists_integral_jetNorm_le_of_small`: the estimate.
* `FarTopology.InstantonClosed.exists_jetNorm_succ_smul_le`: the cost of a multiplier.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A cut-off in time for an interval and the one shorter by `δ` at both ends, with derivative at
most a constant over `δ`. -/
theorem exists_timeCutoff : ∃ c : ℝ, 0 ≤ c ∧ ∀ δ a b : ℝ, 0 < δ → a + 2 * δ ≤ b →
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, 0 ≤ ρ t) ∧ (∀ t, ρ t ≤ 1) ∧
      (∀ t ∈ Icc (a + δ) (b - δ), ρ t = 1 ∧ deriv ρ t = 0) ∧
      (∀ t, t ≤ a ∨ b ≤ t → ρ t = 0 ∧ deriv ρ t = 0) ∧ ∀ t, |deriv ρ t| ≤ c / δ := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hs.continuous_deriv (by simp)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hb : ∀ y, |deriv Real.smoothTransition y| ≤ B := fun y => by
    rcases lt_or_ge y 0 with h | h
    · rw [IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z => by
        rw [Real.smoothTransition.zero_of_nonpos h.le]; exact Real.smoothTransition.nonneg z),
        abs_zero]
      exact hB0
    rcases le_or_gt y 1 with h1 | h1
    · exact hB y ⟨h, h1⟩
    · rw [IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun z => by
        rw [Real.smoothTransition.one_of_one_le h1.le]; exact Real.smoothTransition.le_one z),
        abs_zero]
      exact hB0
  refine ⟨2 * B, by linarith, fun δ a b hδ hab => ?_⟩
  set ρ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - a) / δ) * Real.smoothTransition ((b - t) / δ)
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hρ1 : ∀ t, ρ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  refine ⟨ρ, (hs.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (hs.comp ((contDiff_const.sub contDiff_id).div_const δ)), hρ0, hρ1, fun t ht => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · have h : ρ t = 1 := by
      simp only [ρ]
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith [ht.1])),
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith [ht.2])), one_mul]
    exact ⟨h, IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun z => h.symm ▸ hρ1 z)⟩
  · have h : ρ t = 0 := by
      rcases ht with h | h
      · simp only [ρ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          hδ.le), zero_mul]
      · simp only [ρ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show b - t ≤ 0 by linarith) hδ.le), mul_zero]
    exact ⟨h, IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z => h.symm ▸ hρ0 z)⟩
  · have hd : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
      ((hs.differentiable (by simp)) y).hasDerivAt
    have h1 : HasDerivAt (fun s => Real.smoothTransition ((s - a) / δ))
        (deriv Real.smoothTransition ((t - a) / δ) * (1 / δ)) t :=
      (hd _).comp t (((hasDerivAt_id' t).sub_const a).div_const δ)
    have h2 : HasDerivAt (fun s => Real.smoothTransition ((b - s) / δ))
        (deriv Real.smoothTransition ((b - t) / δ) * (-1 / δ)) t :=
      (hd _).comp t (((hasDerivAt_id' t).const_sub b).div_const δ)
    rw [(h1.fun_mul h2).deriv]
    have h : ∀ {p q : ℝ}, |p| ≤ B → |q| ≤ 1 → |p * (1 / δ) * q| ≤ B / δ := fun {p q} hp hq => by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hδ)]
      calc |p| * (1 / δ) * |q| ≤ B * (1 / δ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hq (abs_nonneg _)
              (by positivity)
        _ = B / δ := by ring
    refine (abs_add_le _ _).trans ((add_le_add (h (hb _) ?_) ?_).trans_eq (by ring :
      B / δ + B / δ = 2 * B / δ))
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · rw [show Real.smoothTransition ((t - a) / δ) *
          (deriv Real.smoothTransition ((b - t) / δ) * (-1 / δ)) =
          -(deriv Real.smoothTransition ((b - t) / δ) * (1 / δ) *
            Real.smoothTransition ((t - a) / δ)) by ring, abs_neg]
      refine h (hb _) ?_
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P]

section Multiplier

variable [NormedSpace ℝ P]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The rule of Leibniz for a multiplier. -/
theorem frameDeriv_multiplier {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {g : M → P}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ g) (i : Fin 3) :
    Manifold.frameDeriv e.toFun i (fun x => f x • g x) =
      (fun x => Manifold.frameDeriv e.toFun i f x • g x) +
        fun x => f x • Manifold.frameDeriv e.toFun i g x := funext fun x => by
  rw [Manifold.frameDeriv_fun_smul _ i (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  exact add_comm _ _

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W} (hK : IsCompact K)
  {φ : W → M → ℝ}
  (hφ : ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : W × M => φ p.1 p.2)

include hK hφ

/-- A smooth multiplier is bounded in every order, uniformly on a compact set of parameters. -/
theorem exists_jetNorm_family_smul_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ g : M → P,
    ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ g →
      jetNorm e.toFun k (fun x => φ t x • g x) ≤ C * jetNorm e.toFun k g := by
  induction k generalizing φ with
  | zero =>
    obtain ⟨B, hB⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine ⟨|B|, abs_nonneg B, fun t ht g hg => meanNorm_le_mul e.isFrame hg.continuous
      (abs_nonneg B) fun x => ?_⟩
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hB (t, x) ⟨ht, trivial⟩).trans (le_abs_self B))
      (norm_nonneg _)
  | succ k ih =>
    obtain ⟨C₀, hC₀, h0⟩ := ih hφ
    choose C hC hC' using fun i => ih (φ := fun t => Manifold.frameDeriv e.toFun i (φ t))
      (SeibergWitten.contMDiff_frameDeriv_family e.isFrame i hφ)
    obtain ⟨B, hB⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    refine ⟨|B| + ∑ i, (C i + C₀),
      add_nonneg (abs_nonneg B) (Finset.sum_nonneg fun i _ => add_nonneg (hC i) hC₀),
      fun t ht g hg => ?_⟩
    have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (φ t) :=
      hφ.comp (contMDiff_const.prodMk contMDiff_id)
    have hg0 := meanNorm_le_jetNorm (e := e.toFun) (k + 1) g
    have hgk := jetNorm_mono (e := e.toFun) k.le_succ g
    simp only [jetNorm, frameDeriv_multiplier e hφt hg]
    refine (add_le_add (b := |B| * jetNorm e.toFun (k + 1) g) ?_ (Finset.sum_le_sum
      (g := fun i => (C i + C₀) * jetNorm e.toFun (k + 1) g) fun i _ => ?_)).trans_eq
        (by rw [add_mul, Finset.sum_mul]; rfl)
    · refine (meanNorm_le_mul e.isFrame hg.continuous (abs_nonneg B) fun x => ?_).trans
        (mul_le_mul_of_nonneg_left hg0 (abs_nonneg B))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hB (t, x) ⟨ht, trivial⟩).trans (le_abs_self B))
        (norm_nonneg _)
    · refine (jetNorm_add_le e.isFrame k ((contMDiff_frameDeriv' e.isFrame i hφt).smul hg)
        (hφt.smul (contMDiff_frameDeriv' e.isFrame i hg))).trans ?_
      rw [add_mul]
      exact add_le_add ((hC' i t ht g hg).trans (mul_le_mul_of_nonneg_left hgk (hC i)))
        ((h0 t ht _ (contMDiff_frameDeriv' e.isFrame i hg)).trans
          (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le k g i) hC₀))

/-- **A multiplier costs its supremum in the top order.** -/
theorem exists_jetNorm_succ_smul_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ ε : ℝ, 0 ≤ ε →
    (∀ x, |φ t x| ≤ ε) → ∀ g : M → P, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ g →
      jetNorm e.toFun (k + 1) (fun x => φ t x • g x) ≤
        ε * jetNorm e.toFun (k + 1) g + C * jetNorm e.toFun k g := by
  induction k with
  | zero =>
    choose C hC hC' using fun i =>
      exists_jetNorm_family_smul_le (P := P) e hK
        (φ := fun t => Manifold.frameDeriv e.toFun i (φ t))
        (SeibergWitten.contMDiff_frameDeriv_family e.isFrame i hφ) 0
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun t ht ε hε hb g hg => ?_⟩
    have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (φ t) :=
      hφ.comp (contMDiff_const.prodMk contMDiff_id)
    have hm : ∀ {f : M → P}, Continuous f →
        meanNorm e.toFun (fun x => φ t x • f x) ≤ ε * meanNorm e.toFun f := fun hf =>
      meanNorm_le_mul e.isFrame hf hε fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    have hd : ∀ i, jetNorm e.toFun 0 (Manifold.frameDeriv e.toFun i fun x => φ t x • g x) ≤
        ε * meanNorm e.toFun (Manifold.frameDeriv e.toFun i g) + C i * meanNorm e.toFun g :=
      fun i => by
      rw [frameDeriv_multiplier e hφt hg, add_comm (ε * _)]
      exact (jetNorm_add_le e.isFrame 0 ((contMDiff_frameDeriv' e.isFrame i hφt).smul hg)
        (hφt.smul (contMDiff_frameDeriv' e.isFrame i hg))).trans
        (add_le_add (hC' i t ht g hg) (hm (contMDiff_frameDeriv' e.isFrame i hg).continuous))
    refine (add_le_add (hm hg.continuous) (Finset.sum_le_sum fun i _ => hd i)).trans_eq ?_
    simp only [jetNorm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  | succ k ih =>
    obtain ⟨C₁, hC₁, h1⟩ := ih
    choose C hC hC' using fun i =>
      exists_jetNorm_family_smul_le (P := P) e hK
        (φ := fun t => Manifold.frameDeriv e.toFun i (φ t))
        (SeibergWitten.contMDiff_frameDeriv_family e.isFrame i hφ) (k + 1)
    refine ⟨∑ i, (C i + C₁), Finset.sum_nonneg fun i _ => add_nonneg (hC i) hC₁,
      fun t ht ε hε hb g hg => ?_⟩
    have hφt : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (φ t) :=
      hφ.comp (contMDiff_const.prodMk contMDiff_id)
    have hd : ∀ i, jetNorm e.toFun (k + 1) (Manifold.frameDeriv e.toFun i fun x => φ t x • g x) ≤
        ε * jetNorm e.toFun (k + 1) (Manifold.frameDeriv e.toFun i g) +
          (C i + C₁) * jetNorm e.toFun (k + 1) g := fun i => by
      rw [frameDeriv_multiplier e hφt hg]
      refine (jetNorm_add_le e.isFrame (k + 1) ((contMDiff_frameDeriv' e.isFrame i hφt).smul hg)
        (hφt.smul (contMDiff_frameDeriv' e.isFrame i hg))).trans ?_
      have h2 := h1 t ht ε hε hb _ (contMDiff_frameDeriv' e.isFrame i hg)
      have h3 := mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le (e := e.toFun) k g i) hC₁
      refine (add_le_add (hC' i t ht g hg) h2).trans ?_
      linarith
    have hmean : meanNorm e.toFun (fun x => φ t x • g x) ≤ ε * meanNorm e.toFun g :=
      meanNorm_le_mul e.isFrame hg.continuous hε fun x => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    refine (add_le_add hmean (Finset.sum_le_sum fun i _ => hd i)).trans_eq ?_
    rw [show jetNorm e.toFun (k + 1 + 1) g = meanNorm e.toFun g +
      ∑ i, jetNorm e.toFun (k + 1) (Manifold.frameDeriv e.toFun i g) from rfl,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring

end Multiplier

section Absorption

variable [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [T2Space M]
  {σ : Fin 3 → P →L[ℝ] P} {Y : M → P →L[ℝ] P}
  (hY : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Y)
  (hsymm : ∀ f g : M → P, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ g →
    ∫ x, ⟪systemApply σ Y e.toFun f x, g x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ x, ⟪f x, systemApply σ Y e.toFun g x⟫ ∂Manifold.frameVolume e.toFun)
  (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ P] in
/-- The system passes a number. -/
theorem systemApply_const_smul {u : M → P} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ u) (r : ℝ) :
    systemApply σ Y e.toFun (r • u) = r • systemApply σ Y e.toFun u := by
  funext x
  have h : ∀ i, Manifold.frameDeriv e.toFun i (r • u) x =
      r • Manifold.frameDeriv e.toFun i u x := fun i =>
    Manifold.frameDeriv_clm_apply e.toFun i (r • ContinuousLinearMap.id ℝ P)
      (hu.mdifferentiableAt (by simp))
  simp only [systemApply, Pi.smul_apply, h, map_smul, Finset.smul_sum, smul_add]

include hY hsymm hskew hcl

/-- **The interior estimate absorbs a small multiple of one order more in the defect.** -/
theorem exists_integral_jetNorm_le_of_small (k : ℕ) (L : ℝ) : ∃ ε > 0, ∀ δ > 0,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → M → P, IsSmoothFamily u → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      ∀ R : ℝ → ℝ, Continuous R → (∀ t, 0 ≤ R t) →
        (∀ t ∈ Icc a b, jetNorm e.toFun k (evolutionDefect e σ Y u t) ≤
          ε * jetNorm e.toFun (k + 1) (u t) + R t) →
        ∫ t in (a + δ)..(b - δ), (jetNorm e.toFun (k + 1) (u t) ^ 2 +
            jetNorm e.toFun k (timePartial u t) ^ 2) ≤
          C * ∫ t in a..b, (R t ^ 2 + jetNorm e.toFun k (u t) ^ 2) := by
  obtain ⟨C₀, hC₀, hint⟩ := exists_integral_jetNorm_le e hY hsymm hskew hcl k (L := L + 2)
    one_pos
  obtain ⟨c, hc0, hcut⟩ := exists_timeCutoff
  set ε : ℝ := 1 / (2 * (C₀ + 1))
  have hε : 0 < ε := by positivity
  have hεC : 2 * C₀ * ε ^ 2 ≤ 1 / 2 := by
    rw [show 2 * C₀ * ε ^ 2 = C₀ / (2 * (C₀ + 1) ^ 2) by
      simp only [ε]; field_simp, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨ε, hε, fun δ hδ => ⟨2 * (C₀ * (4 + 4 * (c / δ) ^ 2 + 1)), by positivity,
    fun u hu a b hab hbL R hR hR0 hdef => ?_⟩⟩
  obtain ⟨ρ, hρs, hρ0, hρ1, hρin, hρout, hρd⟩ := hcut δ a b hδ hab
  set w : ℝ → M → P := fun t => ρ t • u t
  have hw : IsSmoothFamily w :=
    show ContMDiff _ _ _ fun p : ℝ × M => ρ p.1 • u p.1 p.2 from
      (hρs.contMDiff.comp contMDiff_fst).smul hu
  have hd : IsSmoothFamily (timePartial u) := contMDiff_timeDeriv hu
  have hus : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ (u t) := contMDiff_slice hu
  have hwt : ∀ t, timePartial w t = ρ t • timePartial u t + deriv ρ t • u t := fun t =>
    funext fun x => (((hρs.differentiable (by simp)) t).hasDerivAt.smul
      (hasDerivAt_timePartial hu t x)).deriv
  have hwd : ∀ t, evolutionDefect e σ Y w t =
      ρ t • evolutionDefect e σ Y u t + deriv ρ t • u t := fun t => by
    simp only [evolutionDefect, hwt, w, systemApply_const_smul e (hus t), smul_sub]
    abel
  have hfs : IsSmoothFamily (evolutionDefect e σ Y u) :=
    hd.sub (isSmoothFamily_systemApply e hY hu)
  set q : ℝ → ℝ := fun t => jetNorm e.toFun (k + 1) (u t) ^ 2 +
    jetNorm e.toFun k (timePartial u t) ^ 2
  set G : ℝ → ℝ := fun t => jetNorm e.toFun (k + 1) (w t) ^ 2 +
    jetNorm e.toFun k (timePartial w t) ^ 2
  set F : ℝ → ℝ := fun t => jetNorm e.toFun k (evolutionDefect e σ Y w t) ^ 2 +
    jetNorm e.toFun k (w t) ^ 2
  set T : ℝ → ℝ := fun t => R t ^ 2 + jetNorm e.toFun k (u t) ^ 2
  have hj : ∀ {g : ℝ → M → P}, IsSmoothFamily g → ∀ m, Continuous fun t =>
      jetNorm e.toFun m (g t) ^ 2 := fun hg m => (continuous_jetNorm e hg m).pow 2
  have hwd' : IsSmoothFamily (timePartial w) := contMDiff_timeDeriv hw
  have hGc : Continuous G := (hj hw _).add (hj hwd' _)
  have hFc : Continuous F := (hj (hwd'.sub (isSmoothFamily_systemApply e hY hw)) _).add (hj hw _)
  have hTc : Continuous T := (hR.pow 2).add (hj hu _)
  -- the estimate on the longer interval
  have h1 := hint w hw (a - 1) (b + 1) (by linarith) (by linarith)
  rw [sub_add_cancel, add_sub_cancel_right] at h1
  have hzero : ∀ t, t ≤ a ∨ b ≤ t → F t = 0 := fun t ht => by
    obtain ⟨h, h'⟩ := hρout t ht
    have h0 : ∀ m, jetNorm e.toFun m ((0 : ℝ) • u t) = 0 := fun m => by
      rw [jetNorm_const_smul _ m (hus t) e.isFrame]; simp
    have hF : evolutionDefect e σ Y w t = (0 : ℝ) • u t := by
      rw [hwd, h, h', zero_smul ℝ (evolutionDefect e σ Y u t), zero_add]
    simp only [F, hF, w, h, h0]
    norm_num
  have hsplit : ∫ t in (a - 1)..(b + 1), F t = ∫ t in a..b, F t := by
    have hF : ∀ p q : ℝ, IntervalIntegrable F volume p q := fun p q => hFc.intervalIntegrable p q
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF (a - 1) a) (hF a (b + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hF a b) (hF b (b + 1)),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := a - 1) (b := a)
        fun t ht => hzero t (Or.inl (by rw [uIcc_of_le (by linarith)] at ht; exact ht.2)),
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := b) (b := b + 1)
        fun t ht => hzero t (Or.inr (by rw [uIcc_of_le (by linarith)] at ht; exact ht.1))]
    simp
  -- the defect of the multiple
  have hsm : ∀ (r : ℝ) {f : M → P}, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ (r • f) := fun r f hf =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hf
  have hpt : ∀ t ∈ Icc a b,
      C₀ * F t ≤ G t / 2 + C₀ * (4 + 4 * (c / δ) ^ 2 + 1) * T t := fun t ht => by
    have hJ : jetNorm e.toFun k (evolutionDefect e σ Y w t) ≤
        ε * jetNorm e.toFun (k + 1) (w t) + (R t + c / δ * jetNorm e.toFun k (u t)) := by
      rw [hwd]
      refine (jetNorm_add_le e.isFrame k (hsm _ (contMDiff_slice hfs t))
        (hsm _ (hus t))).trans ?_
      rw [jetNorm_const_smul _ k (contMDiff_slice hfs t) e.isFrame,
        jetNorm_const_smul _ k (hus t) e.isFrame,
        show w t = ρ t • u t from rfl, jetNorm_const_smul _ (k + 1) (hus t) e.isFrame,
        abs_of_nonneg (hρ0 t)]
      have h := mul_le_mul_of_nonneg_left (hdef t ht) (hρ0 t)
      have h' : ρ t * R t ≤ R t := mul_le_of_le_one_left (hR0 t) (hρ1 t)
      have h'' := mul_le_mul_of_nonneg_right (hρd t) (jetNorm_nonneg (e := e.toFun) k (u t))
      nlinarith
    have hw0 : jetNorm e.toFun k (w t) ≤ jetNorm e.toFun k (u t) := by
      rw [show w t = ρ t • u t from rfl, jetNorm_const_smul _ k (hus t) e.isFrame,
        abs_of_nonneg (hρ0 t)]
      exact mul_le_of_le_one_left (jetNorm_nonneg _ _) (hρ1 t)
    set x := jetNorm e.toFun (k + 1) (w t)
    set y := jetNorm e.toFun k (u t)
    have hy : 0 ≤ y := jetNorm_nonneg _ _
    have hF1 : F t ≤ (ε * x + (R t + c / δ * y)) ^ 2 + y ^ 2 :=
      add_le_add (pow_le_pow_left₀ (jetNorm_nonneg _ _) hJ 2)
        (pow_le_pow_left₀ (jetNorm_nonneg _ _) hw0 2)
    have hx : x ^ 2 ≤ G t := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : (ε * x + (R t + c / δ * y)) ^ 2 ≤
        2 * ε ^ 2 * x ^ 2 + (4 * R t ^ 2 + 4 * (c / δ) ^ 2 * y ^ 2) := by
      nlinarith [sq_nonneg (ε * x - (R t + c / δ * y)), sq_nonneg (R t - c / δ * y)]
    have h3 := mul_le_mul_of_nonneg_left (hF1.trans (add_le_add h2 le_rfl)) hC₀
    have h4 : 2 * C₀ * ε ^ 2 * x ^ 2 ≤ G t / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hεC (sq_nonneg x)]
    simp only [T]
    nlinarith [mul_nonneg (mul_nonneg hC₀ (sq_nonneg (c / δ))) (sq_nonneg (R t)),
      mul_nonneg hC₀ (sq_nonneg (R t)), mul_nonneg hC₀ (sq_nonneg y)]
  set N := C₀ * (4 + 4 * (c / δ) ^ 2 + 1)
  have hmain : ∫ t in a..b, G t ≤ 2 * N * ∫ t in a..b, T t := by
    have hG2 : IntervalIntegrable (fun t => G t / 2) volume a b :=
      (hGc.div_const 2).intervalIntegrable _ _
    have hT2 : IntervalIntegrable (fun t => N * T t) volume a b :=
      (continuous_const.mul hTc).intervalIntegrable _ _
    have hF2 : IntervalIntegrable (fun t => C₀ * F t) volume a b :=
      (continuous_const.mul hFc).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on (show a ≤ b by linarith) hF2 (hG2.add hT2) hpt
    rw [intervalIntegral.integral_add hG2 hT2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_const_mul, ← hsplit] at h
    linarith [mul_le_mul_of_nonneg_left h1 hC₀]
  refine le_trans ?_ hmain
  have hqG : ∫ t in (a + δ)..(b - δ), q t = ∫ t in (a + δ)..(b - δ), G t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    obtain ⟨h, h'⟩ := hρin t ht
    have hu' : timePartial w t = timePartial u t := by
      rw [hwt, h, h']; simp
    simp [q, G, w, h, hu']
  rw [hqG]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t => by positivity) (hGc.intervalIntegrable _ _)

end Absorption

end FarTopology.InstantonClosed
