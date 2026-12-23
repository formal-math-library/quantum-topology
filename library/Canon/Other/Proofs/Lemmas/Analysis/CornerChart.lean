import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coordinates along a rounded corner

In coordinates `(x + iy, z)` let `h` vanish to first order at the edge `z = 0` and `s` at the
sheet `x = 0`. The level sets of the rounded corner `s² h` of small level lie in a thin slab over
`x < 0` and run up along the sheet, and on each of them `w h - s S` changes its sign once, near the
corner, where the weight `w` is positive. This gives a chart in which the level is the last
coordinate, the change of sign is at `re = 0`, and what is away from the corner keeps its place up
to a margin.

## Main results

* `Canon.exists_roundedCornerChart`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon

/-- The direction across the sheet. -/
private abbrev eX : ℂ × ℝ := (1, 0)

/-- The direction across the edge. -/
private abbrev eZ : ℂ × ℝ := (0, 1)

/-- The point with coordinates `x`, `y`, `z`. -/
private def pt (x y z : ℝ) : ℂ × ℝ := (⟨x, y⟩, z)

/-- The slab over `a ≤ x ≤ b`, `|y| ≤ 1` up to the height `d`. -/
private def slab (a b d : ℝ) : Set (ℂ × ℝ) :=
  {p | p.1.re ∈ Icc a b ∧ p.1.im ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc 0 d}

private theorem convex_slab (a b d : ℝ) : Convex ℝ (slab a b d) := fun p hp q hq s t hs ht hst =>
  ⟨by simpa using convex_Icc a b hp.1 hq.1 hs ht hst,
    by simpa using convex_Icc (-1 : ℝ) 1 hp.2.1 hq.2.1 hs ht hst,
    by simpa using convex_Icc 0 d hp.2.2 hq.2.2 hs ht hst⟩

private theorem isCompact_slab (a b d : ℝ) : IsCompact (slab a b d) := by
  have : slab a b d = (fun w : ℝ × ℝ × ℝ => pt w.1 w.2.1 w.2.2) ''
      (Icc a b ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc 0 d) := Set.ext fun p =>
    ⟨fun hp => ⟨(p.1.re, p.1.im, p.2), ⟨hp.1, hp.2.1, hp.2.2⟩, rfl⟩,
      by rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨h1, h2, h3⟩⟩
  rw [this]
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image ?_
  show Continuous fun w : ℝ × ℝ × ℝ => (Complex.equivRealProdCLM.symm (w.1, w.2.1), w.2.2)
  fun_prop

/-- A function positive where `π = 0` is bounded below where `π` is small. -/
private theorem exists_pos_le_near {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {π f : E → ℝ} (hπ : Continuous π) (hπ0 : ∀ p ∈ K, 0 ≤ π p) (hf : ContinuousOn f K)
    (h : ∀ p ∈ K, π p = 0 → 0 < f p) :
    ∃ d > (0 : ℝ), ∃ m > (0 : ℝ), ∀ p ∈ K, π p ≤ d → m ≤ f p := by
  obtain ⟨m, hm, hmle⟩ := (hK.inter_right (isClosed_eq hπ continuous_const)).exists_forall_le'
    (hf.mono inter_subset_left) fun p hp => h p hp.1 hp.2
  obtain ⟨L, hL, hLeq⟩ := continuousOn_iff_isClosed.1 hf _ (isClosed_Iic (a := m / 2))
  obtain ⟨d, hd, hdle⟩ := (hK.inter_left hL).exists_forall_le' hπ.continuousOn
    (a := 0) fun p hp => (hπ0 p hp.2).lt_of_ne' fun h0 => by
      have h1 : f p ≤ m / 2 := (hLeq.ge hp).1
      have := hmle p ⟨hp.2, h0⟩
      linarith
  refine ⟨d / 2, half_pos hd, m / 2, half_pos hm, fun p hp hpd => le_of_not_gt fun hlt => ?_⟩
  have h2 : d ≤ π p := hdle p (hLeq.le ⟨hlt.le, hp⟩)
  linarith

/-- Finitely many continuous functions on a compact set have one bound. -/
private theorem exists_bound {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) :
    ∀ L : List (E → ℝ), (∀ f ∈ L, ContinuousOn f K) →
      ∃ C ≥ (1 : ℝ), ∀ f ∈ L, ∀ p ∈ K, |f p| ≤ C := fun L hL => by
  induction L with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons g L ih =>
    obtain ⟨C, hC, hCL⟩ := ih fun f hf => hL f (List.mem_cons_of_mem _ hf)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hL g List.mem_cons_self)
    refine ⟨max C M, le_max_of_le_left hC, fun f hf p hp => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (hM p hp).trans (le_max_right _ _)
    · exact (hCL f hf p hp).trans (le_max_left _ _)

/-- The mean value theorem along a line in a convex subset of an open set. -/
private theorem exists_eq_mul_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U B : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : DifferentiableOn ℝ f U) (hB : Convex ℝ B)
    (hBU : B ⊆ U) {p q v : E} {a : ℝ} (hp : p ∈ B) (hq : q ∈ B) (hv : q - p = a • v) :
    ∃ ξ ∈ segment ℝ p q, ξ ∈ B ∧ f q - f p = a * fderiv ℝ f ξ v := by
  obtain ⟨ξ, hξ, he⟩ := domain_mvt (f' := fderiv ℝ f) (fun x hx =>
    ((hf x (hBU hx)).differentiableAt (hU.mem_nhds (hBU hx))).hasFDerivAt.hasFDerivWithinAt)
    hB hp hq
  exact ⟨ξ, hξ, hB.segment_subset hp hq hξ, by rw [he, hv, map_smul, smul_eq_mul]⟩

private theorem hasDerivAt_pt_left (y z x : ℝ) : HasDerivAt (fun t => pt t y z) eX x := by
  have : (fun t => pt t y z) = fun t : ℝ => ((t : ℂ) + y * Complex.I, z) := funext fun t =>
    Prod.ext (Complex.ext (by simp [pt]) (by simp [pt])) rfl
  rw [this]
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) + y * Complex.I) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ) * Complex.I)
  exact HasDerivAt.prodMk h (hasDerivAt_const x z)

private theorem hasDerivAt_pt_right (x y z : ℝ) : HasDerivAt (fun t => pt x y t) eZ z :=
  HasDerivAt.prodMk (hasDerivAt_const z (⟨x, y⟩ : ℂ)) (hasDerivAt_id' z)

variable {U : Set (ℂ × ℝ)}

private theorem hasDerivAt_line {f : ℂ × ℝ → ℝ} (hU : IsOpen U) (hf : DifferentiableOn ℝ f U)
    {g : ℝ → ℂ × ℝ} {v p : ℂ × ℝ} {t : ℝ} (hg : HasDerivAt g v t) (hp : p = g t) (hpU : p ∈ U) :
    HasDerivAt (fun s => f (g s)) (fderiv ℝ f p v) t :=
  ((hf p hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt.comp_hasDerivAt_of_eq t hg hp

/-- Two values of a nowhere zero function on a preconnected set have the same sign. -/
private theorem mul_pos_of_ne_zero {E : Type*} [TopologicalSpace E] {B : Set E}
    (hB : IsPreconnected B) {f : E → ℝ} (hf : ContinuousOn f B) (h0 : ∀ p ∈ B, f p ≠ 0)
    {p q : E} (hp : p ∈ B) (hq : q ∈ B) : 0 < f p * f q := by
  by_contra hle
  rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hr0⟩ := hB.intermediate_value hq hp hf ⟨h2, h1⟩
    exact h0 r hr hr0
  · obtain ⟨r, hr, hr0⟩ := hB.intermediate_value hp hq hf ⟨h1, h2⟩
    exact h0 r hr hr0

variable {h s w S : ℂ × ℝ → ℝ}

/-- The slopes of the corner and of its sign. -/
private theorem fderiv_corner (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hs : ContDiffOn ℝ ∞ s U)
    (hw : ContDiffOn ℝ ∞ w U) (hS : ContDiffOn ℝ ∞ S U) {p : ℂ × ℝ} (hp : p ∈ U) (v : ℂ × ℝ) :
    fderiv ℝ (fun r => s r ^ 2 * h r) p v =
        2 * s p * fderiv ℝ s p v * h p + s p ^ 2 * fderiv ℝ h p v ∧
      fderiv ℝ (fun r => w r * h r - s r * S r) p v = fderiv ℝ w p v * h p +
        w p * fderiv ℝ h p v - (fderiv ℝ s p v * S p + s p * fderiv ℝ S p v) := by
  have hd : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f U → HasFDerivAt f (fderiv ℝ f p) p := fun hf =>
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h1 := ((hd hs).pow 2).mul (hd hh)
  have h2 := ((hd hw).mul (hd hh)).sub ((hd hs).mul (hd hS))
  constructor
  · rw [show (fun r => s r ^ 2 * h r) = (fun x => s x ^ 2) * h from rfl, h1.fderiv]
    simp
    ring
  · rw [show (fun r => w r * h r - s r * S r) = w * h - s * S from rfl, h2.fderiv]
    simp
    ring

/-- What a box needs at the edge and at the sheet for a rounded corner. -/
private structure IsCornerBox (U : Set (ℂ × ℝ)) (h s w S : ℂ × ℝ → ℝ) (η : ℝ) : Prop where
  isOpen : IsOpen U
  smooth_h : ContDiffOn ℝ ∞ h U
  smooth_s : ContDiffOn ℝ ∞ s U
  smooth_w : ContDiffOn ℝ ∞ w U
  smooth_S : ContDiffOn ℝ ∞ S U
  pos : 0 < η
  subset : slab (-2) 0 η ⊆ U
  w_pos : ∀ p ∈ slab (-2) 0 η, p.2 = 0 → p.1.re = 0 → 0 < w p
  h_zero : ∀ p ∈ slab (-2) 0 η, p.2 = 0 → h p = 0
  h_slope : ∀ p ∈ slab (-2) 0 η, p.2 = 0 → 0 < fderiv ℝ h p eZ
  favourable : ∀ p ∈ slab (-2) 0 η, p.2 = 0 → p.1.re < 0 → 0 < S p * s p
  edge : ∀ p ∈ slab (-2) 0 η, p.2 = 0 → p.1.re = 0 → S p ≠ 0 ∧ fderiv ℝ s p eX ≠ 0
  s_zero : ∀ p ∈ slab (-2) 0 η, p.1.re = 0 → s p = 0

/-- `|h|`, `|∂ₓ h|` are of the order of `z`, and `|s|`, `|∂z s|` of the order of `x`. -/
private theorem IsCornerBox.exists_first_order {η : ℝ} (hB : IsCornerBox U h s w S η) :
    ∃ C ≥ (1 : ℝ), ∀ p ∈ slab (-2) 0 η, |h p| ≤ C * p.2 ∧ |fderiv ℝ h p eX| ≤ C * p.2 ∧
      |s p| ≤ C * |p.1.re| ∧ |fderiv ℝ s p eZ| ≤ C * |p.1.re| ∧
      (p.2 = 0 → fderiv ℝ h p eX = 0) ∧ (p.1.re = 0 → fderiv ℝ s p eZ = 0) := by
  set B := slab (-2) 0 η
  have hD : ∀ {f : ℂ × ℝ → ℝ} (v : ℂ × ℝ), ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) U := fun v hf =>
    (hf.fderiv_of_isOpen hB.isOpen (by simp)).clm_apply contDiffOn_const
  obtain ⟨C, hC, hCb⟩ := exists_bound (isCompact_slab (-2) 0 η)
    [fun p => fderiv ℝ h p eZ, fun p => fderiv ℝ s p eX,
      fun p => fderiv ℝ (fun r => fderiv ℝ h r eX) p eZ,
      fun p => fderiv ℝ (fun r => fderiv ℝ s r eZ) p eX] fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      refine (ContDiffOn.continuousOn (𝕜 := ℝ) (n := ∞) ?_ : ContinuousOn f U).mono hB.subset
      rcases hf with rfl | rfl | rfl | rfl
      exacts [hD _ hB.smooth_h, hD _ hB.smooth_s, hD _ (hD _ hB.smooth_h),
        hD _ (hD _ hB.smooth_s)]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hCb
  obtain ⟨bhZ, bsX, bhXZ, bsZX⟩ := hCb
  have hd : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f U → DifferentiableOn ℝ f U := fun hf =>
    hf.differentiableOn (by simp)
  have along : ∀ {f : ℂ × ℝ → ℝ} {p₀ p v : ℂ × ℝ} {a : ℝ}, ContDiffOn ℝ ∞ f U → p₀ ∈ B → p ∈ B →
      p - p₀ = a • v → f p₀ = 0 → (∀ ξ ∈ B, |fderiv ℝ f ξ v| ≤ C) → |f p| ≤ C * |a| :=
    fun hf hp₀ hp he h0 hb => by
      obtain ⟨ξ, -, hξ, heq⟩ := exists_eq_mul_fderiv hB.isOpen (hd hf) (convex_slab _ _ _)
        hB.subset hp₀ hp he
      rw [h0, sub_zero] at heq
      rw [heq, abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb ξ hξ) (abs_nonneg _)
  have hfootZ : ∀ p ∈ B, pt p.1.re p.1.im 0 ∈ B := fun p hp =>
    ⟨hp.1, hp.2.1, le_rfl, hB.pos.le⟩
  have hfootX : ∀ p ∈ B, pt 0 p.1.im p.2 ∈ B := fun p hp => ⟨⟨by norm_num [pt], le_rfl⟩, hp.2⟩
  have hsubZ : ∀ p : ℂ × ℝ, p - pt p.1.re p.1.im 0 = p.2 • eZ := fun p =>
    Prod.ext (Complex.ext (by simp [pt]) (by simp [pt])) (by simp [pt])
  have hsubX : ∀ p : ℂ × ℝ, p - pt 0 p.1.im p.2 = p.1.re • eX := fun p =>
    Prod.ext (Complex.ext (by simp [pt]) (by simp [pt])) (by simp [pt])
  have hhX : ∀ p ∈ B, p.2 = 0 → fderiv ℝ h p eX = 0 := fun p hp h0 =>
    (uniqueDiffOn_Icc (show (-2 : ℝ) < 0 by norm_num) _ hp.1).eq_deriv _
      (hasDerivAt_line (p := p) hB.isOpen (hd hB.smooth_h) (hasDerivAt_pt_left p.1.im 0 p.1.re)
        (Prod.ext rfl h0) (hB.subset hp)).hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ (0 : ℝ)).congr
        (fun t ht => hB.h_zero (pt t p.1.im 0) ⟨ht, hp.2.1, le_rfl, hB.pos.le⟩ rfl)
        (hB.h_zero (pt p.1.re p.1.im 0) (hfootZ p hp) rfl))
  have hsZ : ∀ p ∈ B, p.1.re = 0 → fderiv ℝ s p eZ = 0 := fun p hp h0 =>
    (uniqueDiffOn_Icc hB.pos _ hp.2.2).eq_deriv _
      (hasDerivAt_line (p := p) hB.isOpen (hd hB.smooth_s) (hasDerivAt_pt_right 0 p.1.im p.2)
        (Prod.ext (Complex.ext h0 rfl) rfl) (hB.subset hp)).hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ (0 : ℝ)).congr
        (fun t ht => hB.s_zero (pt 0 p.1.im t) ⟨⟨by norm_num [pt], le_rfl⟩, hp.2.1, ht⟩ rfl)
        (hB.s_zero _ (hfootX p hp) rfl))
  refine ⟨C, hC, fun p hp => ⟨?_, ?_, ?_, ?_, hhX p hp, hsZ p hp⟩⟩
  · have := along hB.smooth_h (hfootZ p hp) hp (hsubZ p) (hB.h_zero _ (hfootZ p hp) rfl) bhZ
    rwa [abs_of_nonneg hp.2.2.1] at this
  · have := along (f := fun r => fderiv ℝ h r eX) (hD eX hB.smooth_h) (hfootZ p hp) hp
      (hsubZ p) (hhX _ (hfootZ p hp) rfl) bhXZ
    rwa [abs_of_nonneg hp.2.2.1] at this
  · exact along hB.smooth_s (hfootX p hp) hp (hsubX p) (hB.s_zero _ (hfootX p hp) rfl) bsX
  · exact along (f := fun r => fderiv ℝ s r eZ) (hD eZ hB.smooth_s) (hfootX p hp) hp
      (hsubX p) (hsZ _ (hfootX p hp) rfl) bsZX

/-- At the corner `s` falls on the side on which `S` is positive. -/
private theorem IsCornerBox.edge_neg {η : ℝ} (hB : IsCornerBox U h s w S η) {p : ℂ × ℝ}
    (hp : p ∈ slab (-2) 0 η) (hx : p.1.re = 0) (hz : p.2 = 0) : fderiv ℝ s p eX * S p < 0 := by
  obtain ⟨hS0, hsx⟩ := hB.edge p hp hz hx
  refine lt_of_le_of_ne ?_ (mul_ne_zero hsx hS0)
  have he : pt 0 p.1.im 0 = p := Prod.ext (Complex.ext hx.symm rfl) hz.symm
  have hd : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f U →
      HasDerivAt (fun t => f (pt t p.1.im 0)) (fderiv ℝ f p eX) 0 := fun hf =>
    hasDerivAt_line hB.isOpen (hf.differentiableOn (by simp)) (hasDerivAt_pt_left p.1.im 0 0)
      he.symm (hB.subset hp)
  have h1 : HasDerivAt (fun t => s (pt t p.1.im 0) * S (pt t p.1.im 0))
      (fderiv ℝ s p eX * S p) 0 :=
    ((hd hB.smooth_s).mul (hd hB.smooth_S)).congr_deriv
      (by rw [he, hB.s_zero p hp hx, zero_mul, add_zero])
  by_contra hpos
  obtain ⟨t, ht, ht'⟩ := ((h1.tendsto_slope_zero_left.eventually
    (eventually_gt_nhds (not_le.1 hpos))).and
      (Ioo_mem_nhdsLT (show (-2 : ℝ) < 0 by norm_num))).exists
  rw [zero_add, smul_eq_mul, he, hB.s_zero p hp hx, zero_mul, sub_zero] at ht
  have := hB.favourable (pt t p.1.im 0) ⟨⟨ht'.1.le, ht'.2.le⟩, hp.2.1, le_rfl, hB.pos.le⟩ rfl ht'.2
  nlinarith [mul_neg_of_neg_of_pos (inv_lt_zero.2 ht'.2) this]

/-- Near the corner `|∂ₓ s|` and both slopes of the sign of the corner are positive. -/
private theorem IsCornerBox.exists_near {η : ℝ} (hB : IsCornerBox U h s w S η) :
    ∃ d > (0 : ℝ), ∃ m > (0 : ℝ), ∀ p ∈ slab (-2) 0 η, -p.1.re + p.2 ≤ d →
      m ≤ |fderiv ℝ s p eX| ∧ 0 < fderiv ℝ (fun r => w r * h r - s r * S r) p eX ∧
        0 < fderiv ℝ (fun r => w r * h r - s r * S r) p eZ ∧ 0 < w p := by
  set T := fun r => w r * h r - s r * S r
  have hT : ContDiffOn ℝ ∞ T U :=
    (hB.smooth_w.mul hB.smooth_h).sub (hB.smooth_s.mul hB.smooth_S)
  have hD : ∀ {f : ℂ × ℝ → ℝ} (v : ℂ × ℝ), ContDiffOn ℝ ∞ f U →
      ContinuousOn (fun p => fderiv ℝ f p v) (slab (-2) 0 η) := fun v hf =>
    (((hf.fderiv_of_isOpen hB.isOpen (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn
      ).clm_apply continuousOn_const).mono hB.subset
  obtain ⟨C, -, hfo⟩ := hB.exists_first_order
  have hcorner : ∀ p ∈ slab (-2) 0 η, -p.1.re + p.2 = 0 → p.1.re = 0 ∧ p.2 = 0 := fun p hp h0 =>
    ⟨by linarith [hp.1.2, hp.2.2.1], by linarith [hp.1.2, hp.2.2.1]⟩
  have key : ∀ {f : ℂ × ℝ → ℝ}, ContinuousOn f (slab (-2) 0 η) →
      (∀ p ∈ slab (-2) 0 η, p.1.re = 0 → p.2 = 0 → 0 < f p) →
      ∃ d > (0 : ℝ), ∃ m > (0 : ℝ), ∀ p ∈ slab (-2) 0 η, -p.1.re + p.2 ≤ d → m ≤ f p :=
    fun hf hpos => exists_pos_le_near (isCompact_slab (-2) 0 η) (π := fun p => -p.1.re + p.2)
      (by fun_prop) (fun p hp => by linarith [hp.1.2, hp.2.2.1]) hf
      fun p hp h0 => hpos p hp (hcorner p hp h0).1 (hcorner p hp h0).2
  obtain ⟨d₁, hd₁, m, hm, hm'⟩ := key (hD eX hB.smooth_s).abs
    fun p hp hx hz => abs_pos.2 (hB.edge p hp hz hx).2
  obtain ⟨d₂, hd₂, m₂, hm₂, hm₂'⟩ := key (hD eX hT) fun p hp hx hz => by
    rw [(fderiv_corner hB.isOpen hB.smooth_h hB.smooth_s hB.smooth_w hB.smooth_S
      (hB.subset hp) eX).2, (hfo p hp).2.2.2.2.1 hz, hB.s_zero p hp hx, hB.h_zero p hp hz]
    linarith [hB.edge_neg hp hx hz]
  obtain ⟨d₃, hd₃, m₃, hm₃, hm₃'⟩ := key (hD eZ hT) fun p hp hx hz => by
    rw [(fderiv_corner hB.isOpen hB.smooth_h hB.smooth_s hB.smooth_w hB.smooth_S
      (hB.subset hp) eZ).2, (hfo p hp).2.2.2.2.2 hx, hB.s_zero p hp hx, hB.h_zero p hp hz]
    simpa using mul_pos (hB.w_pos p hp hz hx) (hB.h_slope p hp hz)
  obtain ⟨d₄, hd₄, m₄, hm₄, hm₄'⟩ := key (hB.smooth_w.continuousOn.mono hB.subset)
    fun p hp hx hz => hB.w_pos p hp hz hx
  refine ⟨min (min d₁ d₄) (min d₂ d₃), by positivity, m, hm, fun p hp hd => ?_⟩
  simp only [le_min_iff] at hd
  exact ⟨hm' p hp hd.1.1, hm₂.trans_le (hm₂' p hp hd.2.1), hm₃.trans_le (hm₃' p hp hd.2.2),
    hm₄.trans_le (hm₄' p hp hd.1.2)⟩

/-- The shape of the corner `V` and of its sign `T` in a thin slab. -/
private structure IsRounded (U : Set (ℂ × ℝ)) (V T : ℂ × ℝ → ℝ) (δ δ₁ δ₂ m M : ℝ) : Prop where
  subset : slab (-2) 0 δ ⊆ U
  zero : ∀ p ∈ slab (-2) 0 δ, p.2 = 0 ∨ p.1.re = 0 → V p = 0
  vertical : ∀ p ∈ slab (-2) 0 δ, p.1.re < 0 → 0 < fderiv ℝ V p eZ
  far : ∀ p ∈ slab (-2) 0 δ, p.1.re ≤ -δ₁ → m ≤ fderiv ℝ V p eZ
  backward : ∀ p ∈ slab (-δ₁) 0 δ, p.1.re < 0 → 0 < p.2 → fderiv ℝ V p eX < 0
  turn : ∀ p ∈ slab (-δ₁) 0 δ, 0 < fderiv ℝ T p eX ∧ 0 < fderiv ℝ T p eZ
  neg : ∀ p ∈ slab (-2) 0 δ, p.1.re ≤ -(δ₁ / 2) → T p < 0
  bound : ∀ p ∈ slab (-2) 0 δ,
    |T p| ≤ M ∧ |fderiv ℝ T p eX| ≤ M ∧ |fderiv ℝ T p eZ| ≤ M ∧ |fderiv ℝ V p eX| ≤ M
  top : ∀ p ∈ slab (-2) 0 δ, -δ₂ ≤ p.1.re → p.2 = δ / 2 → m ≤ T p
  level : ∀ p ∈ slab (-2) 0 δ, p.1.re ≤ -δ₂ → δ / 2 ≤ p.2 → m ≤ V p

/-- The vertical slope of the corner at a point, from the bounds there. -/
private theorem vertical_slope_le {x sv sz hv hz C δ mh c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hmh : 0 < mh) (hhz : mh ≤ hz) (hsv : c * |x| ≤ |sv|) (bs : |sv| ≤ C * |x|)
    (bsz : |sz| ≤ C * |x|) (bh : |hv| ≤ C * δ) (hδ : δ * (2 * C ^ 3) ≤ mh * c ^ 2 / 2) :
    mh * c ^ 2 / 2 * x ^ 2 ≤ 2 * sv * sz * hv + sv ^ 2 * hz := by
  have e1 : c ^ 2 * x ^ 2 ≤ sv ^ 2 := by
    rw [← mul_pow, sq_le_sq, abs_mul, abs_of_pos hc]
    exact hsv
  have a1 : c ^ 2 * x ^ 2 * mh ≤ sv ^ 2 * hz := mul_le_mul e1 hhz hmh.le (sq_nonneg _)
  have a2 : |2 * sv * sz * hv| ≤ 2 * (C * |x|) * (C * |x|) * (C * δ) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left bs two_pos.le) bsz (abs_nonneg _)
      (by positivity)) bh (abs_nonneg _) (by positivity)
  rw [show 2 * (C * |x|) * (C * |x|) * (C * δ) = δ * (2 * C ^ 3) * x ^ 2 by
    rw [← sq_abs x]; ring] at a2
  have := mul_le_mul_of_nonneg_right hδ (sq_nonneg x)
  linarith [(abs_le.1 a2).1]

/-- The slope of the corner along the edge at a point, from the bounds there. -/
private theorem backward_slope_neg {x z sv A A' hv hx C δ₁ mh m : ℝ} (hC : 0 < C)
    (hmh : 0 < mh) (hm : 0 < m) (hx0 : x < 0) (hxd : |x| ≤ δ₁) (hz : 0 < z)
    (hs : sv = x * A') (hAA : m ^ 2 ≤ A' * A) (hA : |A'| ≤ C) (bs : |sv| ≤ C * |x|)
    (bhx : |hx| ≤ C * z) (hhv : mh * z ≤ hv) (hδ₁ : δ₁ * C ^ 3 < mh * m ^ 2) :
    2 * sv * A * hv + sv ^ 2 * hx < 0 := by
  have hδ0 : 0 ≤ δ₁ := (abs_nonneg x).trans hxd
  have hR : |A' * (sv * hx)| ≤ C * ((C * δ₁) * (C * z)) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hA (mul_le_mul (bs.trans (mul_le_mul_of_nonneg_left hxd hC.le)) bhx
      (abs_nonneg _) (by positivity)) (by positivity) hC.le
  have h1 := mul_le_mul hhv hAA (sq_nonneg _) ((by positivity : 0 ≤ mh * z).trans hhv)
  have h2 := mul_lt_mul_of_pos_right hδ₁ hz
  have h3 : 0 ≤ mh * z * m ^ 2 := by positivity
  have hbr : 0 < 2 * hv * (A' * A) + A' * (sv * hx) := by linarith [(abs_le.1 hR).1]
  calc 2 * sv * A * hv + sv ^ 2 * hx = x * (2 * hv * (A' * A) + A' * (sv * hx)) := by rw [hs]; ring
    _ < 0 := mul_neg_of_neg_of_pos hx0 hbr

/-- In a thin slab the corner has the expected shape. -/
private theorem IsCornerBox.exists_isRounded {η : ℝ} (hB : IsCornerBox U h s w S η) :
    ∃ δ δ₁ δ₂ m M : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧ 0 < δ₂ ∧ δ₂ ≤ δ₁ / 2 ∧ 0 < m ∧
      0 < M ∧ IsRounded U (fun r => s r ^ 2 * h r) (fun r => w r * h r - s r * S r)
        δ δ₁ δ₂ m M := by
  set B := slab (-2) 0 η
  set V := fun r => s r ^ 2 * h r with hVdef
  set T := fun r => w r * h r - s r * S r with hTdef
  have hV : ContDiffOn ℝ ∞ V U := (hB.smooth_s.pow 2).mul hB.smooth_h
  have hT : ContDiffOn ℝ ∞ T U :=
    (hB.smooth_w.mul hB.smooth_h).sub (hB.smooth_s.mul hB.smooth_S)
  have hcont : ∀ {f : ℂ × ℝ → ℝ}, ContDiffOn ℝ ∞ f U → ContinuousOn f B := fun hf =>
    hf.continuousOn.mono hB.subset
  have hD : ∀ {f : ℂ × ℝ → ℝ} (v : ℂ × ℝ), ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) U := fun v hf =>
    (hf.fderiv_of_isOpen hB.isOpen (by simp)).clm_apply contDiffOn_const
  obtain ⟨C₀, hC₀, hfo⟩ := hB.exists_first_order
  obtain ⟨d₁, hd₁, m₁, hm₁, hnear⟩ := hB.exists_near
  obtain ⟨C', hC', hCb⟩ := exists_bound (isCompact_slab (-2) 0 η)
    [fun p => fderiv ℝ s p eX, T,
      fun p => fderiv ℝ T p eX, fun p => fderiv ℝ T p eZ, fun p => fderiv ℝ V p eX] fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      refine hcont (f := f) ?_
      rcases hf with rfl | rfl | rfl | rfl | rfl
      exacts [hD _ hB.smooth_s, hT, hD _ hT,
        hD _ hT, hD _ hV]
  set C := max C₀ C'
  have hC : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hCb
  obtain ⟨bsX, bT, bTX, bTZ, bVX⟩ := hCb
  have up : ∀ {a : ℝ}, a ≤ C' → a ≤ C := fun h => h.trans (le_max_right _ _)
  have up₀ : ∀ {a b : ℝ}, 0 ≤ b → a ≤ C₀ * b → a ≤ C * b := fun hb h =>
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
  obtain ⟨d₂, hd₂, mh, hmh, hmh'⟩ := exists_pos_le_near (isCompact_slab (-2) 0 η) continuous_snd
    (fun p hp => hp.2.2.1) (hcont (hD eZ hB.smooth_h)) hB.h_slope
  have hfootX : ∀ p ∈ B, pt 0 p.1.im p.2 ∈ B := fun p hp => ⟨⟨by norm_num [pt], le_rfl⟩, hp.2⟩
  have hsubX : ∀ p : ℂ × ℝ, p - pt 0 p.1.im p.2 = p.1.re • eX := fun p =>
    Prod.ext (Complex.ext (by simp [pt]) (by simp [pt])) (by simp [pt])
  have hhge : ∀ p ∈ B, p.2 ≤ d₂ → mh * p.2 ≤ h p := fun p hp hpd => by
    have hp₀ : pt p.1.re p.1.im 0 ∈ B := ⟨hp.1, hp.2.1, le_rfl, hB.pos.le⟩
    obtain ⟨ξ, hξs, hξ, he⟩ := exists_eq_mul_fderiv hB.isOpen
      (hB.smooth_h.differentiableOn (by simp)) (convex_slab _ _ _) hB.subset hp₀ hp (v := eZ)
      (a := p.2) (Prod.ext (Complex.ext (by simp [pt]) (by simp [pt])) (by simp [pt]))
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hξs
    rw [hB.h_zero _ hp₀ rfl, sub_zero] at he
    rw [he, mul_comm mh]
    refine mul_le_mul_of_nonneg_left (hmh' _ hξ ?_) hp.2.2.1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, pt, mul_zero, zero_add]
    nlinarith [hp.2.2.1]
  obtain ⟨δ₁, hδ₁, hδ₁d, hδ₁4, hδ₁b⟩ : ∃ δ₁ > (0 : ℝ),
      2 * δ₁ ≤ d₁ ∧ δ₁ ≤ 1 / 4 ∧ δ₁ * C ^ 3 < mh * m₁ ^ 2 := by
    refine ⟨min (min (d₁ / 2) (1 / 4)) (mh * m₁ ^ 2 / (2 * C ^ 3)), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (min (d₁ / 2) (1 / 4)) (mh * m₁ ^ 2 / (2 * C ^ 3)),
        min_le_left (d₁ / 2) (1 / 4 : ℝ)]
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [show 0 < mh * m₁ ^ 2 * C ^ 3 by positivity]
  have hfarB : slab (-2) (-(δ₁ / 2)) η ⊆ B := fun p hp =>
    ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  obtain ⟨d₃, hd₃, ms, hms, hms'⟩ := exists_pos_le_near (isCompact_slab (-2) (-(δ₁ / 2)) η)
    continuous_snd (fun p hp => hp.2.2.1) ((hcont hB.smooth_s).mono hfarB).abs fun p hp h0 =>
      abs_pos.2 fun h => (hB.favourable p (hfarB hp) h0 (by linarith [hp.1.2])).ne'
        (by rw [h, mul_zero])
  obtain ⟨d₄, hd₄, mT, hmT, hmT'⟩ := exists_pos_le_near (isCompact_slab (-2) (-(δ₁ / 2)) η)
    continuous_snd (fun p hp => hp.2.2.1) ((hcont hT).mono hfarB).neg fun p hp h0 => by
      have hT0 : T p = -(s p * S p) := by
        simp only [hTdef, hB.h_zero p (hfarB hp) h0, mul_zero, zero_sub]
      rw [Pi.neg_apply, hT0]
      nlinarith [hB.favourable p (hfarB hp) h0 (by linarith [hp.1.2])]
  set c := min m₁ (ms / 2)
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hδle, hδb⟩ : ∃ δ > (0 : ℝ), δ ≤ min (min δ₁ η) (min d₂ (min d₃ d₄)) ∧
      δ * (2 * C ^ 3) < mh * c ^ 2 / 2 := by
    refine ⟨min (min (min δ₁ η) (min d₂ (min d₃ d₄))) (mh * c ^ 2 / (8 * C ^ 3)),
      by have := hB.pos; positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < mh * c ^ 2 * C ^ 3 by positivity]
  simp only [le_min_iff] at hδle
  obtain ⟨⟨hδ₁', hδη⟩, hδd₂, hδd₃, hδd₄⟩ := hδle
  have hsub : slab (-2) 0 δ ⊆ B := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hδη⟩
  have hN : ∀ p ∈ slab (-δ₁) 0 δ, p ∈ slab (-2) 0 δ ∧ -p.1.re + p.2 ≤ d₁ := fun p hp =>
    ⟨⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩, by linarith [hp.1.1, hp.2.2.2]⟩
  have hslope : ∀ p ∈ slab (-δ₁) 0 δ, ∃ ξ ∈ slab (-δ₁) 0 δ,
      s p = p.1.re * fderiv ℝ s ξ eX := fun p hp => by
    obtain ⟨ξ, -, hξ, he⟩ := exists_eq_mul_fderiv hB.isOpen
      (hB.smooth_s.differentiableOn (by simp)) (convex_slab (-δ₁) 0 δ)
      ((fun r hr => hB.subset (hsub (hN r hr).1))) (p := pt 0 p.1.im p.2)
      ⟨⟨by show -δ₁ ≤ (0 : ℝ); linarith, le_rfl⟩, hp.2⟩ hp (hsubX p)
    rw [hB.s_zero _ (hfootX p (hsub (hN p hp).1)) rfl, sub_zero] at he
    exact ⟨ξ, hξ, he⟩
  have hsge : ∀ p ∈ slab (-2) 0 δ, c * |p.1.re| ≤ |s p| := fun p hp => by
    rcases le_total (-δ₁) p.1.re with hx | hx
    · obtain ⟨ξ, hξ, he⟩ := hslope p ⟨⟨hx, hp.1.2⟩, hp.2⟩
      rw [he, abs_mul, mul_comm c]
      exact mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (hnear ξ (hsub (hN ξ hξ).1) (hN ξ hξ).2).1) (abs_nonneg _)
    · have h1 := hms' p ⟨⟨hp.1.1, by linarith⟩, (hsub hp).2⟩ (hp.2.2.2.trans hδd₃)
      have h2 : |p.1.re| ≤ 2 := abs_le.2 ⟨hp.1.1, by linarith [hp.1.2]⟩
      nlinarith [min_le_right m₁ (ms / 2), abs_nonneg p.1.re]
  have hVz : ∀ p ∈ slab (-2) 0 δ,
      mh * c ^ 2 / 2 * p.1.re ^ 2 ≤ fderiv ℝ V p eZ := fun p hp => by
    have hpB := hsub hp
    obtain ⟨b1, -, b3, b4, -⟩ := hfo p hpB
    rw [(fderiv_corner hB.isOpen hB.smooth_h hB.smooth_s hB.smooth_w hB.smooth_S
      (hB.subset hpB) eZ).1]
    exact vertical_slope_le hC0 hc hmh (hmh' p hpB (hp.2.2.2.trans hδd₂))
      (hsge p hp) (up₀ (abs_nonneg _) b3) (up₀ (abs_nonneg _) b4)
      ((up₀ hp.2.2.1 b1).trans (mul_le_mul_of_nonneg_left hp.2.2.2 hC0.le)) hδb.le
  have hm' : ∀ {δ₂ : ℝ}, 0 < δ₂ → 0 < (c * δ₂) ^ 2 * (mh * (δ / 2)) := fun h2 => by positivity
  obtain ⟨δ₂, hδ₂, mE, hmE, hmE'⟩ := exists_pos_le_near
    ((isCompact_slab (-(δ₁ / 2)) 0 δ).inter_right
      (isClosed_eq continuous_snd (continuous_const (y := δ / 2))))
    (π := fun p => -p.1.re) (by fun_prop) (fun p hp => by linarith [hp.1.1.2])
    ((hcont hT).mono fun p hp => hsub ⟨⟨by linarith [hp.1.1.1], hp.1.1.2⟩, hp.1.2⟩)
    fun p hp h0 => by
      have hpB : p ∈ B := hsub ⟨⟨by linarith [hp.1.1.1], hp.1.1.2⟩, hp.1.2⟩
      have hT0 : T p = w p * h p := by simp [hTdef, hB.s_zero p hpB (by linarith)]
      rw [hT0]
      have := hhge p hpB (hp.1.2.2.2.trans hδd₂)
      refine mul_pos (hnear p hpB (by linarith [hp.1.1.1, hp.1.2.2.2])).2.2.2 ?_
      nlinarith [show p.2 = δ / 2 from hp.2]
  set δ₂' := min δ₂ (δ₁ / 2)
  have hδ₂' : 0 < δ₂' := by positivity
  refine ⟨δ, δ₁, δ₂', min (mh * c ^ 2 / 2 * δ₁ ^ 2)
    (min mE ((c * δ₂') ^ 2 * (mh * (δ / 2)))), C, hδ, hδη, hδ₁, hδ₁4, hδ₂',
    min_le_right _ _, lt_min (by positivity) (lt_min hmE (hm' hδ₂')), hC0, ?_⟩
  refine ⟨hsub.trans hB.subset, fun p hp hzero => ?_,
    fun p hp hx => lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_ne_zero hx.ne)) (hVz p hp),
    fun p hp hx => ((min_le_left _ _).trans ?_).trans (hVz p hp), fun p hp hx hz => ?_,
    fun p hp => ⟨(hnear p (hsub (hN p hp).1) (hN p hp).2).2.1,
      (hnear p (hsub (hN p hp).1) (hN p hp).2).2.2.1⟩, fun p hp hx => ?_,
    fun p hp => ⟨up (bT p (hsub hp)), up (bTX p (hsub hp)), up (bTZ p (hsub hp)),
      up (bVX p (hsub hp))⟩, fun p hp hx hz => ?_, fun p hp hx hz => ?_⟩
  · rcases hzero with h0 | h0
    · simp [hVdef, hB.h_zero p (hsub hp) h0]
    · simp [hVdef, hB.s_zero p (hsub hp) h0]
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · obtain ⟨ξ, hξ, he⟩ := hslope p hp
    have hpB := hsub (hN p hp).1
    obtain ⟨b1, b2, b3, -⟩ := hfo p hpB
    rw [(fderiv_corner hB.isOpen hB.smooth_h hB.smooth_s hB.smooth_w hB.smooth_S
      (hB.subset hpB) eX).1]
    have hne : ∀ r ∈ slab (-δ₁) 0 δ, fderiv ℝ s r eX ≠ 0 := fun r hr h0 => by
      have := (hnear r (hsub (hN r hr).1) (hN r hr).2).1
      rw [h0, abs_zero] at this
      linarith
    have hsame : m₁ ^ 2 ≤ fderiv ℝ s ξ eX * fderiv ℝ s p eX := by
      rw [← abs_of_pos (mul_pos_of_ne_zero (convex_slab _ _ _).isPreconnected
        ((hcont (hD eX hB.smooth_s)).mono fun r hr => hsub (hN r hr).1) hne hξ hp), abs_mul, sq]
      exact mul_le_mul (hnear ξ (hsub (hN ξ hξ).1) (hN ξ hξ).2).1 (hnear p hpB (hN p hp).2).1
        hm₁.le (abs_nonneg _)
    exact backward_slope_neg hC0 hmh hm₁ hx (abs_le.2 ⟨hp.1.1, by linarith⟩) hz he hsame
      (up (bsX ξ (hsub (hN ξ hξ).1))) (up₀ (abs_nonneg _) b3)
      (up₀ hz.le b2) (hhge p hpB (hp.2.2.2.trans hδd₂)) hδ₁b
  · have := hmT' p ⟨⟨hp.1.1, hx⟩, (hsub hp).2⟩ (hp.2.2.2.trans hδd₄)
    rw [Pi.neg_apply] at this
    linarith
  · refine ((min_le_right _ _).trans (min_le_left _ _)).trans (hmE' p ⟨⟨⟨?_, hp.1.2⟩, hp.2⟩, hz⟩ ?_)
    · linarith [min_le_right δ₂ (δ₁ / 2)]
    · show -p.1.re ≤ δ₂
      linarith [min_le_left δ₂ (δ₁ / 2)]
  · refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    have hpB := hsub hp
    have h1 : (c * δ₂') ^ 2 ≤ s p ^ 2 := by
      rw [sq_le_sq, abs_of_pos (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hsge p hp)
      rw [abs_of_neg (by linarith)]
      linarith
    exact mul_le_mul h1
      ((mul_le_mul_of_nonneg_left hz hmh.le).trans (hhge p hpB (hp.2.2.2.trans hδd₂)))
      (by positivity) (sq_nonneg _)

/-- The open slab. -/
private def openSlab (δ : ℝ) : Set (ℂ × ℝ) :=
  {p | p.1.re ∈ Ioo (-2 : ℝ) 0 ∧ p.1.im ∈ Ioo (-1 : ℝ) 1 ∧ p.2 ∈ Ioo 0 δ}

private theorem isOpen_openSlab (δ : ℝ) : IsOpen (openSlab δ) :=
  (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_Ioo.preimage continuous_snd))

private theorem openSlab_subset (δ : ℝ) : openSlab δ ⊆ slab (-2) 0 δ := fun _ hp =>
  ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩

variable {V T : ℂ × ℝ → ℝ} {δ δ₁ δ₂ m M : ℝ}

/-- The new first coordinate of a rounded corner. -/
private theorem IsRounded.exists_coordinate (hU : IsOpen U) (hR : IsRounded U V T δ δ₁ δ₂ m M)
    (hT : ContDiffOn ℝ ∞ T U) (hδ₁ : 0 < δ₁) (hδ₂ : δ₂ ≤ δ₁ / 2) (hm : 0 < m) (hM : 0 < M)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ X : ℂ × ℝ → ℝ, ∃ b > (0 : ℝ), ContDiffOn ℝ ∞ X U ∧
      (∀ p ∈ openSlab δ,
        0 < fderiv ℝ X p eX * fderiv ℝ V p eZ - fderiv ℝ X p eZ * fderiv ℝ V p eX) ∧
      (∀ p ∈ openSlab δ, p.1.re - ζ ≤ X p ∧ (p.1.re ≤ -δ₁ → X p < p.1.re) ∧
        (X p = 0 ↔ T p = 0)) ∧
      ∀ p ∈ slab (-2) 0 δ, -δ₂ ≤ p.1.re → p.2 = δ / 2 → b ≤ X p := by
  obtain ⟨κ, hκ, hκζ, hκb⟩ : ∃ κ > (0 : ℝ), κ * M ≤ ζ ∧ κ * (M * m + M * M) < m := by
    refine ⟨min (ζ / M) (m / (2 * (M * m + M * M))), by positivity, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le).trans
        (div_mul_cancel₀ _ hM.ne').le
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [show 0 < m * (M * m + M * M) by positivity]
  set mf := fun x : ℝ => x * Real.smoothTransition ((-x - δ₁ / 2) / (δ₁ / 2))
  have hmf : ContDiff ℝ ∞ mf := contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_neg.sub contDiff_const).div_const _))
  have hmfd : Differentiable ℝ mf := hmf.differentiable (by simp)
  have hmf0 : ∀ x, -(δ₁ / 2) ≤ x → mf x = 0 := fun x hx => by
    simp only [mf]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), mul_zero]
  have hmfid : ∀ x, x ≤ -δ₁ → mf x = x := fun x hx => by
    simp only [mf]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith)),
      mul_one]
  have hmfle : ∀ x ≤ 0, x ≤ mf x ∧ mf x ≤ 0 := fun x hx => by
    have h1 := Real.smoothTransition.le_one ((-x - δ₁ / 2) / (δ₁ / 2))
    have h2 := Real.smoothTransition.nonneg ((-x - δ₁ / 2) / (δ₁ / 2))
    constructor <;> simp only [mf] <;> nlinarith
  have hmf' : ∀ x < 0, 0 ≤ deriv mf x := fun x hx => by
    have hmono : MonotoneOn mf (Iic 0) := fun a ha b hb hab => by
      simp only [mf]
      calc _ ≤ a * Real.smoothTransition ((-b - δ₁ / 2) / (δ₁ / 2)) :=
            mul_le_mul_of_nonpos_left (Real.smoothTransition.monotone (by gcongr)) ha
        _ ≤ _ := mul_le_mul_of_nonneg_right hab (Real.smoothTransition.nonneg _)
    rw [← (hmfd x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx.le)]
    exact hmono.derivWithin_nonneg
  have hmf1 : ∀ x < -δ₁, deriv mf x = 1 := fun x hx => by
    rw [(eventuallyEq_of_mem (Iio_mem_nhds hx) fun t ht => hmfid t (le_of_lt ht) :
      mf =ᶠ[𝓝 x] id).deriv_eq, deriv_id]
  set X := fun p : ℂ × ℝ => mf p.1.re + κ * T p with hXdef
  have hX : ContDiffOn ℝ ∞ X U :=
    (hmf.comp (Complex.reCLM.contDiff.comp contDiff_fst)).contDiffOn.add
      (contDiffOn_const.mul hT)
  have hX' : ∀ p ∈ U, ∀ v : ℂ × ℝ,
      fderiv ℝ X p v = deriv mf p.1.re * v.1.re + κ * fderiv ℝ T p v := fun p hp v => by
    have h1 := ((hmfd p.1.re).hasDerivAt.comp_hasFDerivAt p
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt).add
      ((((hT.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt).const_mul κ)
    rw [show fderiv ℝ X p = _ from h1.fderiv]
    simp
  refine ⟨X, κ * m, mul_pos hκ hm, hX, fun p hp => ?_, fun p hp => ⟨?_, fun hx => ?_, ?_⟩,
    fun p hp hx hz => ?_⟩
  · have hpS := openSlab_subset δ hp
    have hpU := hR.subset hpS
    rw [hX' p hpU, hX' p hpU]
    simp only [Complex.one_re, Complex.zero_re, mul_one, mul_zero, zero_add]
    have hVz := hR.vertical p hpS hp.1.2
    rcases le_or_gt (-δ₁) p.1.re with hx | hx
    · have hpN : p ∈ slab (-δ₁) 0 δ := ⟨⟨hx, hp.1.2.le⟩, hpS.2⟩
      obtain ⟨hTx, hTz⟩ := hR.turn p hpN
      nlinarith [mul_pos (mul_pos hκ hTx) hVz, mul_nonneg (hmf' _ hp.1.2) hVz.le,
        mul_pos (mul_pos hκ hTz) (neg_pos.2 (hR.backward p hpN hp.1.2 hp.2.2.1))]
    · rw [hmf1 _ hx]
      obtain ⟨-, b1, b2, b3⟩ := hR.bound p hpS
      have hz := hR.far p hpS hx.le
      have e2 : |κ * fderiv ℝ T p eZ * fderiv ℝ V p eX| ≤ κ * (M * M) := by
        rw [abs_mul, abs_mul, abs_of_pos hκ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul b2 b3 (abs_nonneg _) hM.le) hκ.le
      have hκM : κ * M < 1 := by nlinarith [mul_pos hκ (mul_pos hM hM)]
      nlinarith [abs_le.1 e2, mul_le_mul_of_nonneg_left hz (sub_nonneg.2 hκM.le),
        mul_nonneg (mul_nonneg hκ.le (show (0 : ℝ) ≤ fderiv ℝ T p eX + M by
          linarith [(abs_le.1 b1).1])) hVz.le]
  · have := (abs_le.1 (hR.bound p (openSlab_subset δ hp)).1).1
    simp only [hXdef]
    nlinarith [(hmfle _ hp.1.2.le).1]
  · simp only [hXdef, hmfid _ hx]
    nlinarith [hR.neg p (openSlab_subset δ hp) (by linarith)]
  · simp only [hXdef]
    rcases le_or_gt p.1.re (-(δ₁ / 2)) with hx | hx
    · have h1 := hR.neg p (openSlab_subset δ hp) hx
      have h2 := (hmfle _ hp.1.2.le).2
      exact ⟨fun h => by nlinarith, fun h => absurd h h1.ne⟩
    · rw [hmf0 _ hx.le, zero_add, mul_eq_zero, or_iff_right hκ.ne']
  · simp only [hXdef, hmf0 _ (by linarith : -(δ₁ / 2) ≤ p.1.re), zero_add]
    exact mul_le_mul_of_nonneg_left (hR.top p hp hx hz) hκ.le

/-- The levels are graphs over `x`, along which the new coordinate rises. -/
private theorem IsRounded.levels (hU : IsOpen U) (hR : IsRounded U V T δ δ₁ δ₂ m M)
    (hV : ContDiffOn ℝ ∞ V U) {X : ℂ × ℝ → ℝ} (hX : ContDiffOn ℝ ∞ X U) (hδ : 0 < δ)
    (hδ₁' : δ₁ < 2) (hδ₂ : δ₂ ≤ δ₁)
    (hdet : ∀ p ∈ openSlab δ,
      0 < fderiv ℝ X p eX * fderiv ℝ V p eZ - fderiv ℝ X p eZ * fderiv ℝ V p eX) :
    (∀ p ∈ openSlab δ, ∀ r ∈ openSlab δ, p.1.im = r.1.im → V p = V r → V r < m →
      X p = X r → p = r) ∧
    ∀ r ∈ openSlab δ, V r < m → ∀ x₀ ∈ Ioc (-2 : ℝ) r.1.re, ∃ p₀ ∈ openSlab δ,
      p₀.1 = ⟨x₀, r.1.im⟩ ∧ V p₀ = V r ∧ ∀ t ∈ Icc (X p₀) (X r),
        ∃ p ∈ openSlab δ, p.1.im = r.1.im ∧ V p = V r ∧ X p = t := by
  have hVd := hV.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  set D := openSlab δ
  have hline : ∀ x ∈ Ioo (-2 : ℝ) 0, ∀ y ∈ Icc (-1 : ℝ) 1,
      StrictMonoOn (fun z => V (pt x y z)) (Icc 0 δ) := fun x hx y hy => by
    have hm' : ∀ z ∈ Icc 0 δ, pt x y z ∈ slab (-2) 0 δ := fun z hz =>
      ⟨Ioo_subset_Icc_self hx, hy, hz⟩
    have hd : ∀ z ∈ Icc 0 δ, HasDerivAt (fun z => V (pt x y z))
        (fderiv ℝ V (pt x y z) eZ) z := fun z hz =>
      hasDerivAt_line hU hVd (hasDerivAt_pt_right x y z) rfl (hR.subset (hm' z hz))
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [(hd z (Ioo_subset_Icc_self hz)).deriv]
    exact hR.vertical _ (hm' z (Ioo_subset_Icc_self hz)) hx.2
  set Φ := fun p : ℂ × ℝ => (p.1, V p)
  have hΦinj : InjOn Φ D := fun p hp r hr hpr => by
    obtain ⟨h1, h2⟩ : p.1 = r.1 ∧ V p = V r := Prod.ext_iff.1 hpr
    refine Prod.ext h1 ((hline _ hp.1 _ (Ioo_subset_Icc_self hp.2.1)).injOn
      (Ioo_subset_Icc_self hp.2.2) (Ioo_subset_Icc_self hr.2.2) ?_)
    show V p = V (p.1, r.2)
    rw [h2, h1]
  obtain ⟨Θ, hΘs, hΘt, hΘ, hΘsymm⟩ := exists_smoothChart_of_injOn (isOpen_openSlab δ)
    (contDiff_fst.contDiffOn.prodMk (hV.mono ((openSlab_subset δ).trans hR.subset))) hΦinj
    fun p hp => by
      have hpU := hR.subset (openSlab_subset δ hp)
      have h1 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ V p)) p :=
        hasFDerivAt_fst.prodMk ((hVd p hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
      rw [h1.fderiv]
      set L := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ V p)
      have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
        obtain ⟨h1, h2⟩ : v.1 = 0 ∧ fderiv ℝ V p v = 0 := Prod.ext_iff.1 hv
        have hv' : v = v.2 • eZ := Prod.ext (by simp [h1]) (by simp)
        rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at h2
        rw [hv', h2.resolve_right (hR.vertical p (openSlab_subset δ hp) hp.1.2).ne', zero_smul]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := L.toLinearMap)).1 hinj⟩
  set G := fun w => X (Θ.symm w)
  have hGval : ∀ p ∈ D, G (pt p.1.re p.1.im (V p)) = X p := fun p hp => by
    show X (Θ.symm (Φ p)) = X p
    rw [show Φ p = Θ p from (hΘ p).symm, Θ.left_inv (hΘs.ge hp)]
  have hG : ContDiffOn ℝ ∞ G Θ.target := hX.comp hΘsymm fun w hw =>
    hR.subset (openSlab_subset δ (hΘs.le (Θ.map_target hw)))
  have hGd : ∀ w ∈ Θ.target, 0 < fderiv ℝ G w eX := fun w hw => by
    have hp : Θ.symm w ∈ D := hΘs.le (Θ.map_target hw)
    set p := Θ.symm w
    have hpU := hR.subset (openSlab_subset δ hp)
    have hΦp : w = Φ p := ((hΘ p).symm.trans (Θ.right_inv hw)).symm
    have hcomp : HasFDerivAt (G ∘ Φ)
        ((fderiv ℝ G w).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ V p))) p :=
      (show HasFDerivAt G (fderiv ℝ G w) (Φ p) by
        rw [← hΦp]
        exact ((hG.contDiffAt (Θ.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      ).comp p (hasFDerivAt_fst.prodMk ((hVd p hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt)
    have heq : G ∘ Φ =ᶠ[𝓝 p] X := eventually_of_mem ((isOpen_openSlab δ).mem_nhds hp)
      fun r hr => hGval r hr
    have hfd := (hcomp.congr_of_eventuallyEq heq.symm).fderiv
    set t := -fderiv ℝ V p eX / fderiv ℝ V p eZ with ht
    have hVp := hR.vertical p (openSlab_subset δ hp) hp.1.2
    have hv : ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (fderiv ℝ V p)) (eX + t • eZ) = eX := by
      refine Prod.ext (by simp) ?_
      show fderiv ℝ V p (eX + t • eZ) = 0
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hVp.ne', add_neg_cancel]
    have h1 := DFunLike.congr_fun hfd (eX + t • eZ)
    rw [ContinuousLinearMap.comp_apply, hv, map_add, map_smul, smul_eq_mul] at h1
    rw [← h1]
    refine (div_pos (hdet p hp) hVp).trans_le (le_of_eq ?_)
    rw [ht]
    field_simp
    ring
  -- the levels reach to the left
  have hfib : ∀ r ∈ D, V r < m → ∀ x ∈ Ioc (-2 : ℝ) r.1.re,
      pt x r.1.im (V r) ∈ Θ.target := by
    intro r hr hrm x hx
    have hy := Ioo_subset_Icc_self hr.2.1
    have hxI : x ∈ Ioo (-2 : ℝ) 0 := ⟨hx.1, hx.2.trans_lt hr.1.2⟩
    have hmem : ∀ w ∈ Icc (-2 : ℝ) 0, pt w r.1.im δ ∈ slab (-2) 0 δ := fun w hw =>
      ⟨hw, hy, hδ.le, le_rfl⟩
    have hrtop : V r < V (pt r.1.re r.1.im δ) :=
      hline _ hr.1 _ hy (Ioo_subset_Icc_self hr.2.2) (right_mem_Icc.2 hδ.le) hr.2.2.2
    have htop : V r < V (pt x r.1.im δ) := by
      rcases lt_or_ge x (-δ₁) with hx' | hx'
      · exact hrm.trans_le (hR.level _ (hmem x (Ioo_subset_Icc_self hxI))
          (show x ≤ -δ₂ by linarith) (show δ / 2 ≤ δ by linarith))
      · refine hrtop.trans_le ((StrictAntiOn.antitoneOn (f := fun w => V (pt w r.1.im δ))
          (s := Ico (-δ₁) 0) ?_) ⟨hx', hxI.2⟩
          ⟨hx'.trans hx.2, hr.1.2⟩ hx.2)
        have hd : ∀ w ∈ Icc (-δ₁) 0, HasDerivAt (fun w => V (pt w r.1.im δ))
            (fderiv ℝ V (pt w r.1.im δ) eX) w := fun w hw =>
          hasDerivAt_line hU hVd (hasDerivAt_pt_left r.1.im δ w) rfl
            (hR.subset (hmem w ⟨by linarith [hw.1], hw.2⟩))
        refine strictAntiOn_of_deriv_neg (f := fun w => V (pt w r.1.im δ)) (convex_Ico (-δ₁) 0)
          (fun w hw => (hd w (Ico_subset_Icc_self hw)).continuousAt.continuousWithinAt)
          fun w hw => ?_
        rw [interior_Ico] at hw
        rw [(hd w (Ioo_subset_Icc_self hw)).deriv]
        exact hR.backward _ ⟨⟨hw.1.le, hw.2.le⟩, hy, hδ.le, le_rfl⟩ hw.2 hδ
    have h0 : V (pt x r.1.im 0) = 0 :=
      hR.zero _ ⟨Ioo_subset_Icc_self hxI, hy, le_rfl, hδ.le⟩ (.inl rfl)
    have hpos : 0 < V r := by
      have := hline _ hr.1 _ hy (left_mem_Icc.2 hδ.le) (Ioo_subset_Icc_self hr.2.2) hr.2.2.1
      have h0' : V (pt r.1.re r.1.im 0) = 0 :=
        hR.zero _ ⟨Ioo_subset_Icc_self hr.1, hy, le_rfl, hδ.le⟩ (.inl rfl)
      exact h0' ▸ this
    obtain ⟨z, hz, hza⟩ := intermediate_value_Ioo hδ.le (f := fun z => V (pt x r.1.im z))
      (fun z hz => (hasDerivAt_line hU hVd (hasDerivAt_pt_right x r.1.im z) rfl
        (hR.subset ⟨Ioo_subset_Icc_self hxI, hy, hz⟩)).continuousAt.continuousWithinAt)
      (show V r ∈ Ioo (V (pt x r.1.im 0)) (V (pt x r.1.im δ)) from
        ⟨by rw [h0]; exact hpos, htop⟩)
    rw [hΘt]
    exact ⟨pt x r.1.im z, ⟨hxI, hr.2.1, hz⟩, Prod.ext rfl hza⟩
  have hGline : ∀ {y a x : ℝ}, pt x y a ∈ Θ.target →
      HasDerivAt (fun x => G (pt x y a)) (fderiv ℝ G (pt x y a) eX) x := fun hx =>
    hasDerivAt_line Θ.open_target (hG.differentiableOn (by simp)) (hasDerivAt_pt_left _ _ _) rfl hx
  have key : ∀ p ∈ D, ∀ r ∈ D, p.1.im = r.1.im → V p = V r → V r < m → p.1.re < r.1.re →
      X p < X r := fun p hp r hr hy hVpr hrm hlt => by
    have hmI : ∀ x ∈ Icc p.1.re r.1.re, pt x r.1.im (V r) ∈ Θ.target := fun x hx =>
      hfib r hr hrm x ⟨hp.1.1.trans_le hx.1, hx.2⟩
    have hmono : StrictMonoOn (fun x => G (pt x r.1.im (V r))) (Icc p.1.re r.1.re) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx => (hGline (hmI x hx)).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hGline (hmI x (Ioo_subset_Icc_self hx))).deriv]
      exact hGd _ (hmI x (Ioo_subset_Icc_self hx))
    have := hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    simp only at this
    rwa [hGval r hr, ← hy, ← hVpr, hGval p hp] at this
  refine ⟨fun p hp r hr hy hVpr hrm hXpr => ?_, fun r hr hrm x₀ hx₀ => ?_⟩
  · rcases lt_trichotomy p.1.re r.1.re with hlt | heq | hgt
    · exact absurd hXpr (key p hp r hr hy hVpr hrm hlt).ne
    · exact hΦinj hp hr (Prod.ext (Complex.ext heq hy) hVpr)
    · exact absurd hXpr (key r hr p hp hy.symm hVpr.symm (hVpr ▸ hrm) hgt).ne'
  · have hpre : ∀ x ∈ Ioc (-2 : ℝ) r.1.re, ∃ p ∈ D, p.1 = ⟨x, r.1.im⟩ ∧ V p = V r ∧
        G (pt x r.1.im (V r)) = X p := fun x hx => by
      obtain ⟨p, hp, hpe⟩ := hΘt.le (hfib r hr hrm x hx)
      obtain ⟨hp1, hp2⟩ : p.1 = ⟨x, r.1.im⟩ ∧ V p = V r := Prod.ext_iff.1 hpe
      refine ⟨p, hp, hp1, hp2, ?_⟩
      rw [← hGval p hp, hp1, hp2]
    obtain ⟨p₀, hp₀, hp₀1, hp₀2, hp₀X⟩ := hpre x₀ hx₀
    refine ⟨p₀, hp₀, hp₀1, hp₀2, fun t ht => ?_⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hx₀.2 (f := fun x => G (pt x r.1.im (V r)))
      (fun x hx => (hGline (hfib r hr hrm x ⟨hx₀.1.trans_le hx.1, hx.2⟩)
        ).continuousAt.continuousWithinAt)
      (show t ∈ Icc (G (pt x₀ r.1.im (V r))) (G (pt r.1.re r.1.im (V r))) from
        ⟨hp₀X ▸ ht.1, hGval r hr ▸ ht.2⟩)
    obtain ⟨p, hp, hp1, hp2, hpX⟩ := hpre x ⟨hx₀.1.trans_le hx.1, hx.2⟩
    exact ⟨p, hp, by rw [hp1], hp2, hpX.symm.trans hxe⟩

/-- The last coordinate change: a stretch of the part right of `0`. -/
private theorem exists_stretch {b : ℝ} (hb : 0 < b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ t ≤ 0, θ t = t) ∧
      (∀ t, t ≤ θ t) ∧ ∀ t, b ≤ t → 3 < θ t := by
  refine ⟨fun t => t + 3 * Real.smoothTransition (t / b), ?_, fun t => ?_, fun t ht => ?_,
    fun t => le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)),
    fun t ht => ?_⟩
  · exact contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_id.div_const _)))
  · have hm : Monotone fun t : ℝ => 3 * Real.smoothTransition (t / b) :=
      fun a c hac => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by gcongr))
        (by norm_num)
    have hd' : DifferentiableAt ℝ (fun t : ℝ => 3 * Real.smoothTransition (t / b)) t :=
      ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_id.div_const b))).differentiable (n := ∞) (by simp)) t
    rw [show deriv (fun t => t + 3 * Real.smoothTransition (t / b)) t = _ from
      ((hasDerivAt_id' t).add hd'.hasDerivAt).deriv]
    linarith [hm.deriv_nonneg (x := t)]
  · show t + _ = t
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hb.le), mul_zero,
      add_zero]
  · show 3 < t + _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hb).2 ht)]
    linarith

/-- The coordinates `(θ (l X), l y, (V - ε) / (ε / 2))` of a rounded corner. -/
private theorem bijective_fderiv_corner {Ψ : ℂ × ℝ → ℂ × ℝ} {θ : ℝ → ℝ} {X : ℂ × ℝ → ℝ}
    {l ε : ℝ} (hl : l ≠ 0) (hε : ε ≠ 0) {p : ℂ × ℝ} (hθ : DifferentiableAt ℝ θ (l * X p))
    (hθ' : deriv θ (l * X p) ≠ 0) (hXd : DifferentiableAt ℝ X p) (hVd : DifferentiableAt ℝ V p)
    (hdet : fderiv ℝ X p eX * fderiv ℝ V p eZ - fderiv ℝ X p eZ * fderiv ℝ V p eX ≠ 0)
    (hΨ : Ψ = fun r => (Complex.equivRealProdCLM.symm (θ (l * X r), l * r.1.im),
      (V r - ε) / (ε / 2))) : Bijective (fderiv ℝ Ψ p) := by
  subst hΨ
  have h1 := (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
    ((hθ.hasDerivAt.comp_hasFDerivAt p (hXd.hasFDerivAt.const_mul l)).prodMk
      ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.const_mul l))).prodMk
    ((hVd.hasFDerivAt.sub_const ε).mul_const (ε / 2)⁻¹)
  simp only [div_eq_mul_inv _ (ε / 2)] at h1 ⊢
  rw [show fderiv ℝ (fun r : ℂ × ℝ => (Complex.equivRealProdCLM.symm (θ (l * X r), l * r.1.im),
    (V r - ε) * (ε / 2)⁻¹)) p = _ from h1.fderiv]
  refine ⟨?inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 ?inj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hv12, hv3⟩ := Prod.ext_iff.1 hv
  obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1
    (Complex.equivRealProdCLM.symm.injective (hv12.trans (map_zero _).symm))
  simp [hθ', hl, hε] at hv1 hv2 hv3
  have hv' : v = v.1.re • eX + v.2 • eZ :=
    Prod.ext (Complex.ext (by simp) (by simp [hv2])) (by simp)
  rw [hv', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv1 hv3
  have e1 : v.1.re = 0 := (mul_eq_zero.1 (show v.1.re *
    (fderiv ℝ X p eX * fderiv ℝ V p eZ - fderiv ℝ X p eZ * fderiv ℝ V p eX) = 0 by
      linear_combination fderiv ℝ V p eZ * hv1 - fderiv ℝ X p eZ * hv3)).resolve_right hdet
  have e2 : v.2 = 0 := (mul_eq_zero.1 (show v.2 *
    (fderiv ℝ X p eX * fderiv ℝ V p eZ - fderiv ℝ X p eZ * fderiv ℝ V p eX) = 0 by
      linear_combination fderiv ℝ X p eX * hv3 - fderiv ℝ V p eX * hv1)).resolve_right hdet
  rw [hv', e1, e2, zero_smul, zero_smul, add_zero]

/-- **A chart along a rounded corner.** For small `ε` the part of the slab near the level `ε` of
`s² h` is the image of a box: the level is affine in the last coordinate, `w h - s S` vanishes
at `re = 0`, `im` is scaled by `l` and `re` moves by at most `ζ` to the left of the corner. -/
theorem exists_roundedCornerChart (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (hs : ContDiffOn ℝ ∞ s U) (hw : ContDiffOn ℝ ∞ w U) (hS : ContDiffOn ℝ ∞ S U)
    {η : ℝ} (hη : 0 < η)
    (hbox : ∀ p : ℂ × ℝ,
      p.1.re ∈ Icc (-2 : ℝ) 0 → p.1.im ∈ Icc (-1 : ℝ) 1 → p.2 ∈ Icc 0 η → p ∈ U ∧
        (p.2 = 0 → h p = 0 ∧ 0 < fderiv ℝ h p (0, 1) ∧ (p.1.re < 0 → 0 < S p * s p) ∧
          (p.1.re = 0 → 0 < w p ∧ S p ≠ 0 ∧ fderiv ℝ s p (1, 0) ≠ 0)) ∧
        (p.1.re = 0 → s p = 0))
    {l ζ : ℝ} (hl : 1 < l) (hl' : l ≤ 5 / 4) (hζ : 0 < ζ) (hζ' : ζ ≤ 1 / 10) :
    ∃ δ > 0, δ ≤ η ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ),
      ψ.source = {p | |p.1.re| < 1 + l ∧ |p.1.im| < (1 + l) / 2 ∧ |p.2| < 5 / 4} ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ p ∈ ψ.source, (ψ p).1.re ∈ Ioo (-2 : ℝ) 0 ∧ |(ψ p).1.im| < 1 ∧
        (ψ p).2 ∈ Ioo 0 δ ∧ p.1.im = l * (ψ p).1.im ∧
        s (ψ p) ^ 2 * h (ψ p) = ε + p.2 * (ε / 2) ∧
        (w (ψ p) * h (ψ p) - s (ψ p) * S (ψ p) = 0 ↔ p.1.re = 0) ∧
        ((ψ p).1.re < -(1 / 2) → p.1.re < -(1 / 2)) ∧ min (l * (ψ p).1.re - ζ) 0 ≤ p.1.re) ∧
      ∀ r : ℂ × ℝ, r.1.re ∈ Ioo (-(3 / 2) : ℝ) (-(1 / 2)) → |r.1.im| < 1 / 2 → r.2 ∈ Ioo 0 δ →
        s r ^ 2 * h r = ε → r ∈ ψ '' ψ.source := by
  have hB : IsCornerBox U h s w S η :=
    ⟨hU, hh, hs, hw, hS, hη, fun p hp => (hbox p hp.1 hp.2.1 hp.2.2).1,
      fun p hp h0 hx => (((hbox p hp.1 hp.2.1 hp.2.2).2.1 h0).2.2.2 hx).1,
      fun p hp h0 => ((hbox p hp.1 hp.2.1 hp.2.2).2.1 h0).1,
      fun p hp h0 => ((hbox p hp.1 hp.2.1 hp.2.2).2.1 h0).2.1,
      fun p hp h0 => ((hbox p hp.1 hp.2.1 hp.2.2).2.1 h0).2.2.1,
      fun p hp h0 hx => (((hbox p hp.1 hp.2.1 hp.2.2).2.1 h0).2.2.2 hx).2,
      fun p hp => (hbox p hp.1 hp.2.1 hp.2.2).2.2⟩
  obtain ⟨δ, δ₁, δ₂, m, M, hδ, hδη, hδ₁, hδ₁4, hδ₂, hδ₂₁, hm, hM, hR⟩ := hB.exists_isRounded
  set V := fun r => s r ^ 2 * h r
  have hV : ContDiffOn ℝ ∞ V U := (hs.pow 2).mul hh
  obtain ⟨X, b, hb, hX, hdet, hXv, hXtop⟩ := hR.exists_coordinate hU
    ((hw.mul hh).sub (hs.mul hS)) hδ₁ hδ₂₁ hm hM (ζ := ζ / l) (by positivity)
  obtain ⟨hinjlev, hsurlev⟩ :=
    hR.levels hU hV hX hδ (by linarith) (by linarith) hdet
  obtain ⟨θ, hθ, hθd, hθ0, hθle, hθtop⟩ := exists_stretch hb
  have hθmono : StrictMono θ := strictMono_of_deriv_pos hθd
  have hDU : openSlab δ ⊆ U := (openSlab_subset δ).trans hR.subset
  refine ⟨δ, hδ, hδη, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hm)] with ε hε
  set Ω := openSlab δ ∩ V ⁻¹' Ioo (ε / 4) (2 * ε)
  have hΩ : IsOpen Ω :=
    (hV.continuousOn.mono hDU).isOpen_inter_preimage (isOpen_openSlab δ) isOpen_Ioo
  have hΩm : ∀ p ∈ Ω, V p < m := fun p hp => by
    have : V p < 2 * ε := hp.2.2
    linarith [hε.2]
  set Ψ := fun p : ℂ × ℝ =>
    (Complex.equivRealProdCLM.symm (θ (l * X p), l * p.1.im), (V p - ε) / (ε / 2)) with hΨdef
  have hΨ : ContDiffOn ℝ ∞ Ψ Ω :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      ((hθ.comp_contDiffOn (contDiffOn_const.mul hX)).prodMk
        (contDiffOn_const.mul (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn))).prodMk
      ((hV.sub contDiffOn_const).div_const _)).mono fun p hp => hDU hp.1
  have hre : ∀ p, (Ψ p).1.re = θ (l * X p) := fun p => by simp [hΨdef]
  have him : ∀ p, (Ψ p).1.im = l * p.1.im := fun p => by simp [hΨdef]
  have hlev : ∀ p, V p = ε + (Ψ p).2 * (ε / 2) := fun p => by
    simp only [hΨdef]
    rw [div_mul_cancel₀ _ (by linarith [hε.1] : ε / 2 ≠ 0)]
    ring
  have hinj : InjOn Ψ Ω := fun p hp r hr hpr => by
    have hy : l * p.1.im = l * r.1.im := by rw [← him, ← him, hpr]
    have hx : θ (l * X p) = θ (l * X r) := by rw [← hre, ← hre, hpr]
    exact hinjlev p hp.1 r hr.1 (mul_left_cancel₀ (by positivity : l ≠ 0) hy)
      (by rw [hlev, hlev r, hpr]) (hΩm r hr)
      (mul_left_cancel₀ (by positivity : l ≠ 0) (hθmono.injective hx))
  obtain ⟨e, hes, het, he, hesymm⟩ := exists_smoothChart_of_injOn hΩ hΨ hinj fun p hp =>
    bijective_fderiv_corner (by positivity) hε.1.ne' ((hθ.differentiable (by simp)) _)
      (hθd _).ne' ((hX.contDiffAt (hU.mem_nhds (hDU hp.1))).differentiableAt (by simp))
      ((hV.contDiffAt (hU.mem_nhds (hDU hp.1))).differentiableAt (by simp))
      (hdet p hp.1).ne' hΨdef
  set B' := {p : ℂ × ℝ | |p.1.re| < 1 + l ∧ |p.1.im| < (1 + l) / 2 ∧ |p.2| < 5 / 4}
  have hB' : IsOpen B' :=
    (isOpen_lt (Complex.continuous_re.comp continuous_fst).abs continuous_const).inter
      ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))
  have hsub : B' ⊆ e.target := fun v hw => by
    rw [het]
    set y := v.1.im / l
    set a := ε + v.2 * (ε / 2) with hadef
    have hy : y ∈ Ioo (-1 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hw.2.1
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
    have ha : a ∈ Ioo (ε / 4) (2 * ε) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hw.2.2
      constructor <;> rw [hadef] <;> nlinarith [hε.1]
    have hmid : ∀ x ∈ Icc (-δ₂) 0, pt x y (δ / 2) ∈ slab (-2) 0 δ := fun x hx =>
      ⟨⟨by show -2 ≤ x; linarith [hx.1], hx.2⟩, Ioo_subset_Icc_self hy,
        (by linarith : (0 : ℝ) ≤ δ / 2), (by linarith : δ / 2 ≤ δ)⟩
    obtain ⟨x₁, hx₁, hx₁a⟩ := intermediate_value_Ioo' (show -δ₂ ≤ (0 : ℝ) by linarith)
      (f := fun x => V (pt x y (δ / 2)))
      (fun x hx => (hasDerivAt_line hU (hV.differentiableOn (by simp))
        (hasDerivAt_pt_left y (δ / 2) x) rfl
        (hR.subset (hmid x hx))).continuousAt.continuousWithinAt)
      (show a ∈ Ioo (V (pt 0 y (δ / 2))) (V (pt (-δ₂) y (δ / 2))) from
        ⟨by
          rw [hR.zero _ (hmid 0 ⟨by linarith, le_rfl⟩) (.inr rfl)]
          linarith [ha.1, hε.1], by
          have := hR.level _ (hmid (-δ₂) ⟨le_rfl, by linarith⟩) le_rfl le_rfl
          linarith [hε.2, ha.2]⟩)
    set r := pt x₁ y (δ / 2)
    have hr : r ∈ openSlab δ := ⟨⟨by show -2 < x₁; linarith [hx₁.1], hx₁.2⟩, hy,
      (by linarith : (0 : ℝ) < δ / 2), (by linarith : δ / 2 < δ)⟩
    have hra : V r = a := hx₁a
    set x₀ := -(1 + l) / l with hx₀def
    have hx₀ : x₀ ∈ Ioo (-2 : ℝ) (-1) := by
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ (by positivity)]; linarith
      · rw [div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨p₀, hp₀, hp₀1, -, hivt⟩ := hsurlev r hr (by rw [hra]; linarith [ha.2, hε.2]) x₀
      ⟨hx₀.1, by show x₀ ≤ x₁; linarith [hx₀.2, hx₁.1]⟩
    obtain ⟨hw1, hw2⟩ := abs_lt.1 hw.1
    have hlo : θ (l * X p₀) < v.1.re := by
      have hpre : p₀.1.re = x₀ := by rw [hp₀1]
      have h1 := (hXv p₀ hp₀).2.1 (by linarith [hx₀.2])
      have h2 : l * x₀ = -(1 + l) := by rw [hx₀def, mul_div_cancel₀ _ (by positivity : l ≠ 0)]
      rw [hθ0 _ (by nlinarith [hx₀.2])]
      nlinarith
    have hhi : v.1.re < θ (l * X r) := by
      have h1 := hXtop r (openSlab_subset δ hr) hx₁.1.le rfl
      linarith [hθtop (l * X r) (h1.trans (le_mul_of_one_le_left (hb.le.trans h1) hl.le))]
    obtain ⟨t, ht, htw⟩ := intermediate_value_Icc
      (show X p₀ ≤ X r from le_of_lt (lt_of_mul_lt_mul_left
        (hθmono.lt_iff_lt.1 (hlo.trans hhi)) (by positivity)))
      (f := fun t => θ (l * t)) ((hθ.continuous.comp (continuous_const.mul continuous_id)
        ).continuousOn) ⟨hlo.le, hhi.le⟩
    obtain ⟨p, hp, hpy, hpa, hpX⟩ := hivt t ht
    refine ⟨p, ⟨hp, by rw [mem_preimage, hpa, hra]; exact ha⟩,
      Prod.ext (Complex.ext ?_ ?_) ?_⟩
    · rw [hre, hpX]; exact htw
    · rw [him, hpy]
      show l * y = _
      rw [mul_div_cancel₀ _ (by positivity : l ≠ 0)]
    · have h1 := hlev p
      rw [hpa, hra, hadef] at h1
      exact mul_right_cancel₀ (by linarith [hε.1] : ε / 2 ≠ 0) (by linarith)
  refine ⟨e.symm.restrOpen B' hB', inter_eq_right.2 hsub, hesymm.mono fun v hw => hw.1,
    (hΨ.congr fun p _ => he p).mono fun p hp => hes ▸ hp.1, fun v hw => ?_, ?_⟩
  · obtain ⟨hwt, hwB⟩ : v ∈ e.target ∧ v ∈ B' := hw
    set p := e.symm v
    have hp : p ∈ Ω := hes ▸ e.map_target hwt
    have hpw : Ψ p = v := (he p).symm.trans (e.right_inv hwt)
    obtain ⟨hlow, hleft, hzero⟩ := hXv p hp.1
    show p.1.re ∈ Ioo (-2 : ℝ) 0 ∧ |p.1.im| < 1 ∧ p.2 ∈ Ioo 0 δ ∧ v.1.im = l * p.1.im ∧
      V p = ε + v.2 * (ε / 2) ∧ (w p * h p - s p * S p = 0 ↔ v.1.re = 0) ∧
      (p.1.re < -(1 / 2) → v.1.re < -(1 / 2)) ∧ min (l * p.1.re - ζ) 0 ≤ v.1.re
    refine ⟨hp.1.1, abs_lt.2 hp.1.2.1, hp.1.2.2, by rw [← hpw, him], by rw [← hpw]; exact hlev p,
      ?_, fun hx => ?_, ?_⟩
    · rw [← hpw, hre, ← hzero]
      rw [show θ (l * X p) = 0 ↔ θ (l * X p) = θ 0 by rw [hθ0 0 le_rfl], hθmono.injective.eq_iff,
        mul_eq_zero, or_iff_right (by positivity : l ≠ 0)]
    · have h1 := hleft (by linarith)
      rw [← hpw, hre, hθ0 _ (by nlinarith)]
      nlinarith
    · rw [← hpw, hre]
      refine (min_le_left _ _).trans (le_trans ?_ (hθle _))
      have := mul_le_mul_of_nonneg_left hlow (zero_le_one.trans hl.le)
      rw [mul_sub, mul_div_cancel₀ _ (by positivity : l ≠ 0)] at this
      linarith
  · intro r hr hry hrz hrV
    have hrD : r ∈ openSlab δ := ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      abs_lt.1 (hry.trans (by norm_num)), hrz⟩
    have hrΩ : r ∈ Ω := ⟨hrD, by
      show V r ∈ Ioo (ε / 4) (2 * ε)
      rw [show V r = ε from hrV]
      exact ⟨by linarith [hε.1], by linarith [hε.1]⟩⟩
    obtain ⟨hlow, hleft, -⟩ := hXv r hrD
    have h1 := hleft (by linarith [hr.2])
    refine ⟨e r, ⟨e.map_source (hes ▸ hrΩ), ?_⟩, e.left_inv (hes ▸ hrΩ)⟩
    rw [he]
    have hz : (Ψ r).2 = 0 := by simp [hΨdef, show V r = ε from hrV]
    refine ⟨?_, ?_, by rw [hz]; norm_num⟩
    · rw [hre, hθ0 _ (by nlinarith [hr.2]), abs_lt]
      have := mul_le_mul_of_nonneg_left hlow (zero_le_one.trans hl.le)
      rw [mul_sub, mul_div_cancel₀ _ (by positivity : l ≠ 0)] at this
      constructor <;> nlinarith [hr.1, hr.2]
    · rw [him, abs_mul, abs_of_pos (zero_lt_one.trans hl)]
      nlinarith [abs_nonneg r.1.im]

end Canon

end
