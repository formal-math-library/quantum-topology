/-
The arcs of a regular level of a function on a periodic strip.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The arcs of a regular level on a periodic strip

A function on a strip which is periodic along it is doubled to a function of two periodic
variables, whose period lines are the edges of the strip. The orbit of the rotated gradient through
a point of a regular level on an edge where the function is monotone along the edge stays on the
level and returns to an edge: it is an arc of the level, embedded, disjoint from its translates.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsLevelArc`: an orbit crossing the strip between the edges.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isLevelArc`
* `Manifold3.SeifertIsotopy.Thin.IsLevelArc.ends_eq_of_eq`
-/

open Set Function Filter Topology LipschitzFlow
open scoped ContDiff NNReal Real

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The differential of a function of two variables turned by a right angle. -/
def rotGrad (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-fderiv ℝ G z (0, 1), fderiv ℝ G z (1, 0))

/-- A function of two variables with periods `2π` and `1`, doubled from a strip: it does not
depend to first order on the first variable along the edges. -/
structure IsDoubledStrip (G : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  period_fst : ∀ z, G (z + (2 * π, 0)) = G z
  period_snd : ∀ z, G (z + (0, 1)) = G z
  edge : ∀ z : ℝ × ℝ, (z.1 = 0 ∨ z.1 = π) → fderiv ℝ G z (1, 0) = 0

/-- An orbit of the turned gradient on a level, from one edge of the strip to an edge. -/
structure IsLevelArc (G : ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ → ℝ × ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  sol : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsSol (fun _ y => σ • rotGrad G y) z
  level : ∀ s, G (z s) = t
  regular : ∀ q, G q = t → fderiv ℝ G q ≠ 0
  start : (z 0).1 = 0 ∨ (z 0).1 = π
  finish : (z T).1 = 0 ∨ (z T).1 = π
  inside : ∀ s ∈ Ioo 0 T, (z s).1 ∈ Ioo 0 π
  injOn : InjOn z (Icc 0 T)
  disjoint : ∀ k : ℤ, k ≠ 0 → ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, z s ≠ z r + (0, (k : ℝ))

variable {G : ℝ × ℝ → ℝ}

namespace IsDoubledStrip

variable (hG : IsDoubledStrip G)
include hG

omit hG in
/-- The differential has the periods of the function. -/
theorem fderiv_add (a : ℝ × ℝ) (ha : ∀ z, G (z + a) = G z) (z : ℝ × ℝ) :
    fderiv ℝ G (z + a) = fderiv ℝ G z := by
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := z) a, funext ha]

/-- The function is invariant under integral translations along the strip. -/
theorem period_int (z : ℝ × ℝ) (k : ℤ) : G (z + (0, (k : ℝ))) = G z := by
  induction k using Int.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | succ i ih =>
    rw [show z + ((0 : ℝ), ((i + 1 : ℤ) : ℝ)) = z + (0, ((i : ℤ) : ℝ)) + (0, 1) by
      simp [add_assoc]]
    rw [hG.period_snd, ih]
  | pred i ih =>
    rw [← hG.period_snd, show z + ((0 : ℝ), ((-i - 1 : ℤ) : ℝ)) + (0, 1) =
      z + (0, ((-i : ℤ) : ℝ)) by simp [Prod.ext_iff]; ring]
    exact ih

/-- The turned gradient commutes with integral translations along the strip. -/
theorem rotGrad_add_int (z : ℝ × ℝ) (k : ℤ) : rotGrad G (z + (0, (k : ℝ))) = rotGrad G z := by
  simp only [rotGrad, IsDoubledStrip.fderiv_add _ (fun w => hG.period_int w k) z]

/-- The turned gradient has a global Lipschitz constant and bound. -/
theorem exists_bounds (σ : ℝ) : ∃ K C : ℝ≥0, LipschitzWith K (fun y => σ • rotGrad G y) ∧
    ∀ y, ‖σ • rotGrad G y‖ ≤ C := by
  set v : ℝ × ℝ → ℝ × ℝ := fun y => σ • rotGrad G y
  have h1 : ContDiff ℝ 1 v := by
    have h := (hG.smooth.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top))
    exact ((h.clm_apply contDiff_const).neg.prodMk (h.clm_apply contDiff_const)).const_smul σ
  have hper : ∀ a : ℝ × ℝ, (∀ z, G (z + a) = G z) → ∀ y, v (y + a) = v y := fun a ha y => by
    simp only [v, rotGrad, IsDoubledStrip.fderiv_add a ha y]
  have hred : ∀ y : ℝ × ℝ, ∃ w ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1,
      v y = v w ∧ fderiv ℝ v y = fderiv ℝ v w := by
    intro y
    set a : ℝ × ℝ := ((⌊y.1 / (2 * π)⌋ : ℝ) * (2 * π), (⌊y.2⌋ : ℝ))
    have hp : ∀ z, G (z + a) = G z := by
      intro z
      have hx : ∀ (j : ℤ) (z : ℝ × ℝ), G (z + ((j : ℝ) * (2 * π), 0)) = G z := by
        intro j
        have : Periodic G ((2 * π, 0) : ℝ × ℝ) := hG.period_fst
        intro z
        simpa [Prod.smul_mk] using this.zsmul j z
      rw [show z + a = z + (0, (⌊y.2⌋ : ℝ)) + ((⌊y.1 / (2 * π)⌋ : ℝ) * (2 * π), 0) by
        simp [a, Prod.ext_iff]]
      rw [hx, hG.period_int]
    refine ⟨y - a, ⟨?_, ?_⟩, ?_, ?_⟩
    · have := Int.floor_le (y.1 / (2 * π))
      have := Int.lt_floor_add_one (y.1 / (2 * π))
      rw [le_div_iff₀ (by positivity)] at *
      rw [div_lt_iff₀ (by positivity)] at *
      simp only [a, Prod.fst_sub, mem_Icc]
      constructor <;> linarith
    · simp only [a, Prod.snd_sub, mem_Icc]
      constructor <;> linarith [Int.floor_le y.2, Int.lt_floor_add_one y.2]
    · conv_lhs => rw [← sub_add_cancel y a, hper a hp]
    · conv_lhs => rw [← sub_add_cancel y a, ← fderiv_comp_add_right (𝕜 := ℝ) (f := v) a,
        funext (hper a hp)]
  have hbox : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.bddAbove_image h1.continuous.norm.continuousOn
  obtain ⟨K, hK⟩ := hbox.bddAbove_image (h1.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨K.toNNReal, C.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (h1.differentiable one_ne_zero)
    fun y => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, -, he⟩ := hred y
    rw [he, ← NNReal.coe_le_coe, coe_nnnorm]
    exact (hK ⟨w, hw, rfl⟩).trans (Real.le_coe_toNNReal K)
  · obtain ⟨w, hw, he, -⟩ := hred y
    show ‖v y‖ ≤ _
    rw [he]
    exact (hC ⟨w, hw, rfl⟩).trans (Real.le_coe_toNNReal C)

/-- The function is constant along the orbits. -/
theorem apply_sol {σ : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsSol (fun _ y => σ • rotGrad G y) z) (s : ℝ) :
    G (z s) = G (z 0) := by
  refine is_const_of_deriv_eq_zero (f := fun s => G (z s))
    (fun r => ((hG.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      (hz r)).differentiableAt) (fun r => ?_) s 0
  refine (((hG.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (hz r))).deriv.trans ?_
  have e : rotGrad G (z r) = (-fderiv ℝ G (z r) (0, 1)) • ((1, 0) : ℝ × ℝ) +
      fderiv ℝ G (z r) (1, 0) • ((0, 1) : ℝ × ℝ) := by
    simp [rotGrad]
  rw [map_smul, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- An orbit shifted along the strip by an integer is an orbit. -/
theorem isSol_add_int {σ : ℝ} {z : ℝ → ℝ × ℝ} (hz : IsSol (fun _ y => σ • rotGrad G y) z) (k : ℤ) :
    IsSol (fun _ y => σ • rotGrad G y) (fun s => z s + (0, (k : ℝ))) := fun s => by
  simpa [hG.rotGrad_add_int] using (hz s).add_const ((0 : ℝ), (k : ℝ))

end IsDoubledStrip

/-- A regular orbit with values in a bounded part of the strip, taken modulo translations along
it, closes up modulo a translation. -/
theorem IsDoubledStrip.exists_period (hG : IsDoubledStrip G) {σ : ℝ} (hσ : σ ≠ 0)
    {z : ℝ → ℝ × ℝ} (hz : IsSol (fun _ y => σ • rotGrad G y) z)
    (hbox : ∀ s, 0 < s → (z s).1 ∈ Icc 0 π)
    (hreg : ∀ q, G q = G (z 0) → fderiv ℝ G q ≠ 0) :
    ∃ (T : ℝ) (k : ℤ), 0 < T ∧ z T = z 0 + (0, (k : ℝ)) := by
  obtain ⟨K, C, hK, hC⟩ := hG.exists_bounds σ
  set w : ℕ → ℝ × ℝ := fun n => z (n + 1) + (0, ((-⌊(z (n + 1)).2⌋ : ℤ) : ℝ))
  have hw : ∀ n, w n ∈ Icc 0 π ×ˢ Icc (0 : ℝ) 1 := fun n => by
    refine ⟨by simpa [w] using hbox (n + 1) (by positivity), ?_⟩
    simp only [w, Prod.snd_add, mem_Icc, Int.cast_neg]
    constructor <;> linarith [Int.floor_le (z (n + 1)).2, Int.lt_floor_add_one (z (n + 1)).2]
  obtain ⟨q, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hw
  have hwG : ∀ n, G (w n) = G (z 0) := fun n => (hG.period_int _ _).trans (hG.apply_sol hz _)
  have hqG : G q = G (z 0) :=
    tendsto_nhds_unique ((hG.smooth.continuous.tendsto q).comp hlim)
      (tendsto_const_nhds.congr fun n => (hwG _).symm)
  set L := fderiv ℝ G q
  set vq : ℝ × ℝ := σ • rotGrad G q
  set c : ℝ × ℝ →L[ℝ] ℝ :=
    vq.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + vq.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hLne : ¬(L (1, 0) = 0 ∧ L (0, 1) = 0) := fun h => by
    refine hreg q hqG (ContinuousLinearMap.ext fun y => ?_)
    rw [show y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
      map_smul, h.1, h.2]
    simp
  have hcv : 0 < c vq := by
    show 0 < vq.1 * vq.1 + vq.2 * vq.2
    simp only [vq, rotGrad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hpos : 0 < L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
      by_contra hcon
      exact hLne ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (L (1, 0))]),
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (L (0, 1))])⟩
    nlinarith [mul_pos (mul_self_pos.2 hσ) hpos]
  set Γ : ℝ × ℝ → ℝ × ℝ := fun y => (c y, G y)
  have hΓd : HasStrictFDerivAt Γ (c.prod L) q :=
    c.hasStrictFDerivAt.prodMk (hG.smooth.contDiffAt.hasStrictFDerivAt (by simp))
  have hker : Injective (c.prod L) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hy
    obtain ⟨h1, h2⟩ := hy
    have h1' : vq.1 * y.1 + vq.2 * y.2 = 0 := h1
    rw [show y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul] at h2
    simp only [vq, rotGrad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1'
    have h3 : -y.1 * L (0, 1) + y.2 * L (1, 0) = 0 := by
      have : σ * (-y.1 * L (0, 1) + y.2 * L (1, 0)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hσ
    have hpos : 0 < L (1, 0) ^ 2 + L (0, 1) ^ 2 := by
      by_contra hcon
      exact hLne ⟨pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (L (1, 0))]),
        pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (L (0, 1))])⟩
    have e1 : y.1 * (L (1, 0) ^ 2 + L (0, 1) ^ 2) = 0 := by
      linear_combination L (1, 0) * h2 - L (0, 1) * h3
    have e2 : y.2 * (L (1, 0) ^ 2 + L (0, 1) ^ 2) = 0 := by
      linear_combination L (0, 1) * h2 + L (1, 0) * h3
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hpos.ne')
      ((mul_eq_zero.1 e2).resolve_right hpos.ne')
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (c.prod L).toLinearMap ⟨hker,
      LinearMap.surjective_of_injective hker⟩).toContinuousLinearEquiv
  have hΓe : HasStrictFDerivAt Γ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q := by
    have he : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = c.prod L := ContinuousLinearMap.ext fun _ => rfl
    rw [he]
    exact hΓd
  set P := hΓe.toOpenPartialHomeomorph Γ
  have hvc : Continuous fun y => c (σ • rotGrad G y) := by
    have h := hG.smooth.continuous_fderiv (by simp)
    exact c.continuous.comp (((h.clm_apply continuous_const).neg.prodMk
      (h.clm_apply continuous_const)).const_smul σ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hvc.continuousAt.eventually (lt_mem_nhds (show c vq / 2 < c (σ • rotGrad G q) by
      show c vq / 2 < c vq
      linarith))).and (P.open_source.mem_nhds hΓe.mem_toOpenPartialHomeomorph_source))
  set d : ℝ := min (ρ / (4 * ((C : ℝ) + 1))) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hev : ∀ᶠ n in atTop, dist (w (φ n)) q < ρ / 2 ∧ |c (w (φ n)) - c q| < c vq / 4 * d := by
    refine (hlim.eventually (Metric.ball_mem_nhds q (half_pos hρ))).and ?_
    exact ((c.continuous.tendsto q).comp hlim).eventually
      (Metric.ball_mem_nhds (c q) (by positivity : 0 < c vq / 4 * d)) |>.mono fun n h => by
        simpa [Real.dist_eq] using h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨hm, hmc⟩ := hN N le_rfl
  obtain ⟨hn, hnc⟩ := hN (N + 1) (Nat.le_succ N)
  set m := φ N
  set n := φ (N + 1)
  have hmn : m < n := hφ (Nat.lt_succ_self N)
  -- the orbit through the point of the earlier time
  set k : ℤ := -⌊(z (m + 1)).2⌋
  set y : ℝ → ℝ × ℝ := fun s => z (s + ((m : ℝ) + 1)) + (0, (k : ℝ))
  have hy : IsSol (fun _ x => σ • rotGrad G x) y :=
    hG.isSol_add_int (SmoothFlow.isSol_comp_add hz ((m : ℝ) + 1)) k
  have hy0 : y 0 = w m := by simp [y, w, k]
  have hyin : ∀ s ∈ Icc (-d) d, dist (y s) q < ρ := fun s hs => by
    have hlip : LipschitzWith C y := lipschitzWith_of_nnnorm_deriv_le
      (fun r => (hy r).differentiableAt) fun r => by
        rw [(hy r).deriv]
        exact_mod_cast hC _
    have h1 := hlip.dist_le_mul s 0
    rw [hy0, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : (C : ℝ) * |s| ≤ ρ / 4 := by
      have h3 : |s| ≤ ρ / (4 * ((C : ℝ) + 1)) := (abs_le.2 hs).trans (min_le_left _ _)
      calc (C : ℝ) * |s| ≤ ((C : ℝ) + 1) * (ρ / (4 * ((C : ℝ) + 1))) :=
            mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
        _ = ρ / 4 := by field_simp
    linarith [dist_triangle (y s) (w m) q]
  set f : ℝ → ℝ := fun s => c (y s)
  have hf : ∀ s, HasDerivAt f (c (σ • rotGrad G (y s))) s := fun s =>
    c.hasFDerivAt.comp_hasDerivAt s (hy s)
  have hgrow : ∀ a ∈ Icc (-d) d, ∀ b ∈ Icc (-d) d, a ≤ b → c vq / 2 * (b - a) ≤ f b - f a := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-d) d)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hf s).deriv]
    exact (hball (y s) (hyin s (interior_subset hs))).1.le
  have h0 : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have hlow := hgrow (-d) (left_mem_Icc.2 (by linarith)) 0 h0 (by linarith)
  have hhigh := hgrow 0 h0 d (right_mem_Icc.2 (by linarith)) hd.le
  have hf0 : f 0 = c (w m) := by simp only [f, hy0]
  rw [abs_lt] at hmc hnc
  obtain ⟨Δ, hΔ, hΔe⟩ := intermediate_value_Icc (by linarith : -d ≤ d)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (show c (w n) ∈ Icc (f (-d)) (f d) from ⟨by linarith, by linarith⟩)
  have heq : y Δ = w n := by
    refine P.injOn (hball _ (hyin Δ hΔ)).2 (hball _ (by linarith : dist (w n) q < ρ)).2 ?_
    show Γ (y Δ) = Γ (w n)
    refine Prod.ext hΔe ?_
    show G (y Δ) = G (w n)
    rw [hwG, show G (y Δ) = G (z (Δ + ((m : ℝ) + 1))) from hG.period_int _ _, hG.apply_sol hz]
  obtain ⟨_, hd2⟩ : -(1 : ℝ) / 2 ≤ Δ ∧ Δ ≤ 1 / 2 := by
    constructor <;> linarith [hΔ.1, hΔ.2, min_le_right (ρ / (4 * ((C : ℝ) + 1))) (1 / 2)]
  have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  set a : ℝ := Δ + ((m : ℝ) + 1)
  set b : ℝ := (n : ℝ) + 1
  set j : ℤ := k - (-⌊(z (n + 1)).2⌋)
  have hab : z b = z a + (0, (j : ℝ)) := by
    have he : z a + (0, (k : ℝ)) = z b + (0, ((-⌊(z (n + 1)).2⌋ : ℤ) : ℝ)) := heq
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at he ⊢
    simp only [j]
    push_cast at he ⊢
    exact ⟨he.1.symm, by linarith [he.2]⟩
  refine ⟨b - a, j, by simp only [a, b]; linarith, ?_⟩
  have hper : (fun s => z (s + (b - a))) = fun s => z s + (0, (j : ℝ)) :=
    (SmoothFlow.isSol_comp_add hz (b - a)).eq_of_eq (fun _ => hK) (hG.isSol_add_int hz j)
      (s := a) (by simp [hab])
  simpa using congrFun hper 0

/-- **Every crossing of an edge by a regular level starts an arc of the level.** -/
theorem exists_isLevelArc (hG : IsDoubledStrip G) {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = π)
    (hp' : fderiv ℝ G p (0, 1) ≠ 0) (hreg : ∀ q, G q = G p → fderiv ℝ G q ≠ 0) :
    ∃ (z : ℝ → ℝ × ℝ) (T : ℝ), IsLevelArc G (G p) z T ∧ z 0 = p := by
  -- the direction which enters the strip
  obtain ⟨σ, hσ, hdir⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < (if p.1 = 0 then (1 : ℝ) else -1) * (σ * -fderiv ℝ G p (0, 1)) := by
    have : (if p.1 = 0 then (1 : ℝ) else -1) * -fderiv ℝ G p (0, 1) ≠ 0 := by
      split_ifs <;> simp [hp']
    rcases this.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨K, C, hK, hC⟩ := hG.exists_bounds σ
  obtain ⟨Θ, hΘ0, hΘ⟩ := SmoothFlow.exists_flow hK hC
  set z : ℝ → ℝ × ℝ := fun s => Θ s p
  have hz : IsSol (fun _ y => σ • rotGrad G y) z := hΘ p
  have hz0 : z 0 = p := hΘ0 p
  have hu : HasDerivAt (fun s => (z s).1) (σ * -fderiv ℝ G p (0, 1)) 0 := by
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hz 0)
    simp only [hz0, rotGrad] at this
    simpa [Function.comp_def] using this
  have hzc : Continuous fun s => (z s).1 := hz.continuous.fst
  -- it enters
  obtain ⟨η, hη, henter⟩ : ∃ η > 0, ∀ s ∈ Ioo 0 η, (z s).1 ∈ Ioo 0 π := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z s).1 ∈ Ioo 0 π := by
      rcases hp with hp0 | hp0
      · rw [if_pos hp0, one_mul] at hdir
        have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (z s).1 := by
          filter_upwards [(hu.tendsto_slope_zero_right).eventually (lt_mem_nhds hdir),
            self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
          simp only [zero_add, hz0, hp0, sub_zero, smul_eq_mul] at hs
          exact pos_of_mul_pos_right hs (inv_pos.2 hs0).le
        filter_upwards [h1, (hzc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (gt_mem_nhds (show (z 0).1 < π by rw [hz0, hp0]; exact Real.pi_pos))] with s a b
        exact ⟨a, b⟩
      · rw [if_neg (by rw [hp0]; exact Real.pi_ne_zero), neg_one_mul, neg_pos] at hdir
        have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z s).1 < π := by
          filter_upwards [(hu.tendsto_slope_zero_right).eventually (gt_mem_nhds hdir),
            self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
          simp only [zero_add, hz0, hp0, smul_eq_mul] at hs
          rcases lt_or_ge (z s).1 π with h | h
          · exact h
          · exact absurd (mul_nonneg (inv_pos.2 hs0).le (sub_nonneg.2 h)) hs.not_ge
        filter_upwards [h1, (hzc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (lt_mem_nhds (show 0 < (z 0).1 by rw [hz0, hp0]; exact Real.pi_pos))] with s a b
        exact ⟨b, a⟩
    obtain ⟨η, hη, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    exact ⟨η, hη, h⟩
  -- the returns
  set R : Set ℝ := {s | 0 < s ∧ ((z s).1 = 0 ∨ (z s).1 = π)}
  have hRne : R.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hstay : ∀ s, 0 < s → (z s).1 ∈ Ioo 0 π := by
      intro s hs
      by_contra hout
      have hmid := henter (min (η / 2) s / 2)
        ⟨by positivity, by linarith [min_le_left (η / 2) s]⟩
      have hno : ∀ r, 0 < r → (z r).1 ≠ 0 ∧ (z r).1 ≠ π := fun r hr =>
        ⟨fun h => (hcon ▸ notMem_empty r) ⟨hr, Or.inl h⟩,
          fun h => (hcon ▸ notMem_empty r) ⟨hr, Or.inr h⟩⟩
      have hs2 : min (η / 2) s / 2 ≤ s := by linarith [min_le_right (η / 2) s]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hout
      rcases hout with h | h
      · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs2 hzc.continuousOn
          (show (0 : ℝ) ∈ Icc _ _ from ⟨h, hmid.1.le⟩)
        exact (hno r (lt_of_lt_of_le (by positivity) hr.1)).1 hr0
      · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs2 hzc.continuousOn
          (show π ∈ Icc _ _ from ⟨hmid.2.le, h⟩)
        exact (hno r (lt_of_lt_of_le (by positivity) hr.1)).2 hr0
    obtain ⟨T, k, hT, hTk⟩ := hG.exists_period (by rcases hσ with rfl | rfl <;> norm_num) hz
      (fun s hs => Ioo_subset_Icc_self (hstay s hs)) (by rw [hz0]; exact hreg)
    have h := hstay T hT
    rw [hTk, hz0, Prod.fst_add, add_zero] at h
    rcases hp with h' | h' <;> simp [h'] at h
  have hRη : ∀ s ∈ R, η ≤ s := fun s hs => not_lt.1 fun h => by
    have := henter s ⟨hs.1, h⟩
    rcases hs.2 with h' | h' <;> simp [h'] at this
  have hRc : IsClosed R := by
    have : R = Ici η ∩ {s | (z s).1 = 0 ∨ (z s).1 = π} :=
      Subset.antisymm (fun s hs => ⟨hRη s hs, hs.2⟩) fun s hs => ⟨hη.trans_le hs.1, hs.2⟩
    rw [this]
    exact isClosed_Ici.inter ((isClosed_eq hzc continuous_const).union
      (isClosed_eq hzc continuous_const))
  set T := sInf R
  have hTR : T ∈ R := hRc.csInf_mem hRne ⟨η, hRη⟩
  have hin : ∀ s ∈ Ioo 0 T, (z s).1 ∈ Ioo 0 π := by
    intro s hs
    by_contra hout
    have hsmall := henter (min (η / 2) s / 2)
      ⟨by have := hs.1; positivity, by linarith [min_le_left (η / 2) s]⟩
    have hno : ∀ r, 0 < r → r < T → ¬((z r).1 = 0 ∨ (z r).1 = π) := fun r hr hrT h =>
      absurd (csInf_le ⟨η, hRη⟩ ⟨hr, h⟩) hrT.not_ge
    have hs0 := hs.1
    have hs2 : min (η / 2) s / 2 ≤ s := by linarith [min_le_right (η / 2) s]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hout
    rcases hout with h | h
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs2 hzc.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h, hsmall.1.le⟩)
      exact hno r (lt_of_lt_of_le (by positivity) hr.1) (hr.2.trans_lt hs.2) (Or.inl hr0)
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs2 hzc.continuousOn
        (show π ∈ Icc _ _ from ⟨hsmall.2.le, h⟩)
      exact hno r (lt_of_lt_of_le (by positivity) hr.1) (hr.2.trans_lt hs.2) (Or.inr hr0)
  -- an orbit meeting a translate of itself on the arc meets it at the same time
  have hshift : ∀ (s r : ℝ) (k : ℤ), z r = z s + (0, (k : ℝ)) →
      z (r - s) = p + (0, (k : ℝ)) := fun s r k h => by
    have := congrFun ((SmoothFlow.isSol_comp_add hz (r - s)).eq_of_eq (fun _ => hK)
      (hG.isSol_add_int hz k) (s := s) (by simpa using h)) 0
    simpa [hz0] using this
  have hTend : ∀ k : ℤ, z T ≠ p + (0, (k : ℝ)) := by
    intro k h
    -- at `T` the orbit would enter with the velocity it has at `0`
    have hfun : ∀ s, z (s + T) = z s + (0, (k : ℝ)) := congrFun
      ((SmoothFlow.isSol_comp_add hz T).eq_of_eq (fun _ => hK) (hG.isSol_add_int hz k) (s := 0)
        (by simpa [hz0] using h))
    have hu' : HasDerivAt (fun s => (z s).1) (σ * -fderiv ℝ G p (0, 1)) T := by
      have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt T (hz T)
      simp only [h, rotGrad, IsDoubledStrip.fderiv_add _ (fun w => hG.period_int w k)] at this
      simpa [Function.comp_def] using this
    have hev : ∀ᶠ s in 𝓝[<] T, (z s).1 ∈ Ioo 0 π := by
      filter_upwards [Ioo_mem_nhdsLT hTR.1] with s hs using hin s hs
    have hTu : (z T).1 = p.1 := by simp [h]
    rcases hp with hp0 | hp0
    · rw [if_pos hp0, one_mul] at hdir
      obtain ⟨s, hs, hs', hsT⟩ := ((((hasDerivAt_iff_tendsto_slope.1 hu').mono_left
        (nhdsWithin_mono T (fun x (hx : x ∈ Iio T) => ne_of_lt hx))).eventually (lt_mem_nhds hdir)).and
          (hev.and self_mem_nhdsWithin)).exists
      rw [slope_def_field, hTu, hp0, sub_zero, div_pos_iff] at hs
      rcases hs with ⟨-, h2⟩ | ⟨h1, -⟩
      · linarith [show s < T from hsT]
      · linarith [hs'.1]
    · rw [if_neg (by rw [hp0]; exact Real.pi_ne_zero), neg_one_mul, neg_pos] at hdir
      obtain ⟨s, hs, hs', hsT⟩ := ((((hasDerivAt_iff_tendsto_slope.1 hu').mono_left
        (nhdsWithin_mono T (fun x (hx : x ∈ Iio T) => ne_of_lt hx))).eventually (gt_mem_nhds hdir)).and
          (hev.and self_mem_nhdsWithin)).exists
      rw [slope_def_field, hTu, hp0, div_neg_iff] at hs
      rcases hs with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith [hs'.2]
      · linarith [show s < T from hsT]
  have hno : ∀ r ∈ Ioc 0 T, ∀ k : ℤ, z r ≠ p + (0, (k : ℝ)) := fun r hr k h => by
    rcases hr.2.eq_or_lt with rfl | hrT
    · exact hTend k h
    · have := hin r ⟨hr.1, hrT⟩
      rw [h, Prod.fst_add, add_zero] at this
      rcases hp with h' | h' <;> simp [h'] at this
  have hmeet : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ k : ℤ, z r = z s + (0, (k : ℝ)) →
      r = s ∧ k = 0 := fun s hs r hr k h => by
    rcases lt_trichotomy s r with hlt | rfl | hlt
    · exact absurd (hshift s r k h) (hno _ ⟨sub_pos.2 hlt, by linarith [hs.1, hr.2]⟩ k)
    · exact ⟨rfl, by simpa [Prod.ext_iff] using h.symm⟩
    · have h' : z s = z r + (0, ((-k : ℤ) : ℝ)) := by
        simp only [h, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Int.cast_neg]
        constructor <;> ring
      exact absurd (hshift r s (-k) h') (hno _ ⟨sub_pos.2 hlt, by linarith [hr.1, hs.2]⟩ (-k))
  refine ⟨z, T, ⟨hTR.1, ⟨σ, hσ, hz⟩, fun s => by rw [hG.apply_sol hz s, hz0], hreg, hz0 ▸ hp, hTR.2, hin,
    fun s hs r hr h => ?_, fun k hk s hs r hr h => hk (hmeet r hr s hs k h).2⟩, hz0⟩
  exact (hmeet s hs r hr 0 (by simp [h])).1.symm

variable {t : ℝ} {z w : ℝ → ℝ × ℝ} {T S : ℝ}

/-- An arc moved along the strip by an integer is an arc. -/
theorem IsLevelArc.add_int (hG : IsDoubledStrip G) (h : IsLevelArc G t z T) (k : ℤ) :
    IsLevelArc G t (fun s => z s + (0, (k : ℝ))) T := by
  obtain ⟨σ, hσ, hz⟩ := h.sol
  refine ⟨h.pos, ⟨σ, hσ, hG.isSol_add_int hz k⟩, fun s => (hG.period_int _ k).trans (h.level s),
    h.regular, by simpa using h.start, by simpa using h.finish,
    fun s hs => by simpa using h.inside s hs,
    fun s hs r hr he => h.injOn hs hr (add_right_cancel he), fun j hj s hs r hr he => ?_⟩
  exact h.disjoint j hj s hs r hr (add_right_cancel (he.trans (add_right_comm _ _ _)))

/-- An orbit on a regular level does not touch an edge from inside the strip. -/
theorem IsLevelArc.not_touches (hG : IsDoubledStrip G) (h : IsLevelArc G t z T) {e : ℝ}
    (he : (z e).1 = 0 ∨ (z e).1 = π) : ¬∀ᶠ x in 𝓝 e, (z x).1 ∈ Icc 0 π := by
  intro hev
  obtain ⟨σ, hσ, hz⟩ := h.sol
  have hu : HasDerivAt (fun x => (z x).1) (σ * -fderiv ℝ G (z e) (0, 1)) e := by
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt e (hz e)
    simpa [Function.comp_def, rotGrad] using this
  have h0 : σ * -fderiv ℝ G (z e) (0, 1) = 0 := by
    rcases he with he | he
    · exact (show IsLocalMin (fun x => (z x).1) e from hev.mono fun x hx => by
        simp only [he]; exact hx.1).hasDerivAt_eq_zero hu
    · exact (show IsLocalMax (fun x => (z x).1) e from hev.mono fun x hx => by
        simp only [he]; exact hx.2).hasDerivAt_eq_zero hu
  have h2 : fderiv ℝ G (z e) (0, 1) = 0 :=
    neg_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by rcases hσ with rfl | rfl <;> norm_num))
  refine h.regular _ (h.level e) (ContinuousLinearMap.ext fun y => ?_)
  rw [show y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
    map_smul, hG.edge _ he, h2]
  simp

/-- A piece of the orbit between edges which meets the arc is the arc. -/
theorem IsLevelArc.eq_of_piece (hG : IsDoubledStrip G) (h : IsLevelArc G t z T) {a b s : ℝ}
    (hs : s ∈ Icc 0 T) (hs' : s ∈ Icc a b) (hab : a < b) (ha : (z a).1 = 0 ∨ (z a).1 = π)
    (hb : (z b).1 = 0 ∨ (z b).1 = π) (hin : ∀ x ∈ Ioo a b, (z x).1 ∈ Ioo 0 π) :
    a = 0 ∧ b = T := by
  have hno : ∀ {x : ℝ}, ((z x).1 = 0 ∨ (z x).1 = π) → (z x).1 ∉ Ioo 0 π := fun hx hm => by
    rcases hx with hx | hx <;> simp [hx] at hm
  have touch : ∀ {u v e : ℝ}, u < e → e < v → ((z e).1 = 0 ∨ (z e).1 = π) →
      (∀ x ∈ Ioo u e, (z x).1 ∈ Ioo 0 π) → (∀ x ∈ Ioo e v, (z x).1 ∈ Ioo 0 π) → False :=
    fun {u v e} hu hv he hl hr => h.not_touches hG he <| by
      filter_upwards [Ioo_mem_nhds hu hv] with x hx
      rcases lt_trichotomy x e with h' | rfl | h'
      · exact Ioo_subset_Icc_self (hl x ⟨hx.1, h'⟩)
      · rcases he with he | he <;> simp [he, Real.pi_pos.le]
      · exact Ioo_subset_Icc_self (hr x ⟨h', hx.2⟩)
  constructor
  · rcases lt_trichotomy a 0 with h' | h' | h'
    · rcases eq_or_lt_of_le (hs.1.trans hs'.2) with rfl | h''
      · exact (touch h' h.pos h.start hin h.inside).elim
      · exact absurd (hin 0 ⟨h', h''⟩) (hno h.start)
    · exact h'
    · rcases eq_or_lt_of_le (hs'.1.trans hs.2) with rfl | h''
      · exact (touch h.pos hab h.finish h.inside hin).elim
      · exact absurd (h.inside a ⟨h', h''⟩) (hno ha)
  · rcases lt_trichotomy b T with h' | h' | h'
    · rcases eq_or_lt_of_le (hs.1.trans hs'.2) with h'' | h''
      · subst h''
        exact (touch hab h.pos h.start hin h.inside).elim
      · exact absurd (h.inside b ⟨h'', h'⟩) (hno hb)
    · exact h'
    · rcases eq_or_lt_of_le (hs'.1.trans hs.2) with h'' | h''
      · subst h''
        exact (touch h.pos h' h.finish h.inside hin).elim
      · exact absurd (hin T ⟨h'', h'⟩) (hno h.finish)

/-- **Two arcs which meet have the same ends.** -/
theorem IsLevelArc.ends_eq_of_eq (hG : IsDoubledStrip G) (hz : IsLevelArc G t z T)
    (hw : IsLevelArc G t w S) {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 S) (h : z s = w r) :
    (w 0 = z 0 ∧ w S = z T) ∨ (w 0 = z T ∧ w S = z 0) := by
  obtain ⟨σ, hσ, hzs⟩ := hz.sol
  obtain ⟨τ, hτ, hws⟩ := hw.sol
  obtain ⟨K, C, hK, -⟩ := hG.exists_bounds τ
  -- the second arc is the first with the parameter shifted and perhaps turned
  set ε : ℝ := σ * τ
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp [ε]
  have he : ε * σ = τ := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp [ε]
  have hc : ∀ x, w x = z (ε * x + (s - ε * r)) := congrFun (hws.eq_of_eq (fun _ => hK)
    (g := fun x => z (ε * x + (s - ε * r))) (fun x => by
      have := (hzs (ε * x + (s - ε * r))).scomp x
        (((hasDerivAt_id x).const_mul ε).add_const (s - ε * r))
      simpa [smul_smul, Function.comp_def, he] using this) (s := r) (by simp [h]))
  have hS := hw.pos
  rcases hε with h1 | h1 <;> rw [h1] at hc
  · obtain ⟨ha, hb⟩ := hz.eq_of_piece hG hs (a := s - r) (b := S + (s - r))
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by linarith)
      (by simpa [hc] using hw.start) (by simpa [hc] using hw.finish)
      fun x hx => by simpa [hc] using hw.inside (x - (s - r)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact Or.inl ⟨by simp [hc, ha], by simp [hc, hb]⟩
  · obtain ⟨ha, hb⟩ := hz.eq_of_piece hG hs (a := s + r - S) (b := s + r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ (by linarith)
      (by have := hw.finish; rw [hc] at this; ring_nf at this ⊢; exact this)
      (by have := hw.start; rw [hc] at this; ring_nf at this ⊢; exact this)
      fun x hx => by
        have := hw.inside (s + r - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rw [hc] at this; ring_nf at this; exact this
    refine Or.inr ⟨?_, ?_⟩ <;> rw [hc] <;> congr 1 <;> linarith

end Manifold3.SeifertIsotopy.Thin
