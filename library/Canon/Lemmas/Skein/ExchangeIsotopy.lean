/-
The exchange arc of the thickened half-plane is isotopic to the standard trivial arc.
-/
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.ReturnArc

/-!
# The exchange arc is a trivial arc

The exchange arc of the thickened half-plane (`Skein.exchangeArc`) and the standard trivial arc
(`Skein.returnTangle`) have the same ends, at the heights `1` and `0` over the boundary points
`(0, -1)` and `(0, 1)`.  The first reaches out to the point `(4, 0)` of the half-plane, the
second to the point `(1/4, 0)`.  Shrinking the one onto the other, through vertical ribbons over
arches with the same end points and the same heights of the ends, is an isotopy of stated
tangles.

## Main statements

* `Skein.contMDiffOn_verticalBand_scaledArch`: a family of vertical ribbons over scaled arches
  is smooth when its scale, its coordinate and its height are.
* `Skein.isotopic_exchangeArc_returnTangle`: the exchange arc is isotopic to the standard
  trivial arc with the same labels.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- A family of vertical ribbons over scaled arches, with scale `s u ≥ 0`, second coordinate
`G (u, t)` and height `H (u, t)`, is smooth in the parameter `u` and the point of the
rectangle. -/
theorem contMDiffOn_verticalBand_scaledArch {s : ℝ → ℝ} {G H : ℝ × ℝ → ℝ}
    (hs : ContDiff ℝ ∞ s) (hs0 : ∀ u, 0 ≤ s u) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (r : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ × ℝ =>
        verticalBand (scaledArch (s p.1) fun t => G (p.1, t)) (fun t => H (p.1, t)) r p.2)
      (univ ×ˢ bandRect) := by
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ × ℝ => scaledArch (s p.1) (fun t => G (p.1, t)) p.2.1)
      (univ ×ˢ bandRect) := by
    apply Manifold.contMDiffOn_of_model_comp
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (!₂[s p.1 * (p.2.1 * (1 - p.2.1)), G (p.1, p.2.1)] : EuclideanSpace ℝ (Fin 2))) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => s p.1) := hs.comp contDiff_fst
        simp
        fun_prop
      · have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => G (p.1, p.2.1)) :=
          hG.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
        simpa using h1
    refine h.contDiffOn.congr fun p hp => ?_
    have ht : p.2.1 ∈ Icc (0 : ℝ) 1 := hp.2.1
    simp [scaledArch, max_eq_left (scaledArch_nonneg (hs0 p.1) ht)]
  have hsnd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => H (p.1, p.2.1) + r * p.2.2) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => H (p.1, p.2.1)) :=
      hH.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    fun_prop
  exact hfst.prodMk hsnd.contMDiff.contMDiffOn

/-- The scaled arch of scale `1` is the arch. -/
theorem scaledArch_one (g : ℝ → ℝ) : scaledArch 1 g = arch g := by
  funext t
  refine halfPlane_ext ?_ ?_
  · rw [scaledArch_val_zero, arch_val_zero, one_mul]
  · rw [scaledArch_val_one, arch_val_one]

variable {L : Type*}

/-- **The exchange arc is a trivial arc.**  The exchange arc of the thickened half-plane is
isotopic to the standard trivial arc with the same labels: the arches
`t ↦ (s t (1 - t), (1 - u) * exchangeCoord t + u * (2 t - 1))`, with the scale `s` going from
`16` to `1`, carry ribbons whose ends stay at the heights `1` and `0` over the boundary points
`(0, -1)` and `(0, 1)`. -/
theorem isotopic_exchangeArc_returnTangle (μ ν : L) :
    (exchangeArc μ ν).IsotopicB (returnTangle μ ν) := by
  obtain ⟨sc, hsc⟩ : ∃ sc : ℝ → ℝ, sc = fun u => 1 + 15 * (1 - u) ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ,
      G = fun p => (1 - p.1) * exchangeCoord p.2 + p.1 * (2 * p.2 - 1) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ,
      H = fun p => (1 - p.1) * exchangeHeight p.2 + p.1 * (1 + (0 - 1) * p.2) := ⟨_, rfl⟩
  have hsc_pos : ∀ u, 0 < sc u := fun u => by
    rw [hsc]
    positivity
  have hscC : ContDiff ℝ ∞ sc := by
    rw [hsc]
    fun_prop
  have hGC : ContDiff ℝ ∞ G := by
    rw [hG]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => exchangeCoord p.2) :=
      contDiff_exchangeCoord.comp contDiff_snd
    fun_prop
  have hHC : ContDiff ℝ ∞ H := by
    rw [hH]
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => exchangeHeight p.2) :=
      contDiff_exchangeHeight.comp contDiff_snd
    fun_prop
  have hGu : ∀ u, ContDiff ℝ ∞ (fun t => G (u, t)) := fun u =>
    hGC.comp (contDiff_const.prodMk contDiff_id)
  have hHu : ∀ u, ContDiff ℝ ∞ (fun t => H (u, t)) := fun u =>
    hHC.comp (contDiff_const.prodMk contDiff_id)
  -- the sign of the second coordinate
  have hsign : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G (u, t) = 0 → t = 1 / 2 := by
    intro u hu t h0
    rw [hG] at h0
    simp only at h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : exchangeCoord t < 0 := capCoord_neg_of_neg (by linarith)
      have h2 : (1 - u) * exchangeCoord t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2]) h1.le
      have h3 : u * (2 * t - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.1 (by linarith)
      rcases hu.1.eq_or_lt with rfl | hpos
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
        linarith
      · have h4 : u * (2 * t - 1) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
        linarith
    · have h1 : 0 < exchangeCoord t := capCoord_pos (by linarith)
      have h2 : 0 ≤ (1 - u) * exchangeCoord t := mul_nonneg (by linarith [hu.2]) h1.le
      have h3 : 0 ≤ u * (2 * t - 1) := mul_nonneg hu.1 (by linarith)
      rcases hu.1.eq_or_lt with rfl | hpos
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
        linarith
      · have h4 : 0 < u * (2 * t - 1) := mul_pos hpos (by linarith)
        linarith
  have hodd : ∀ u t, G (u, 1 - t) = -G (u, t) := by
    intro u t
    rw [hG]
    simp only
    have e : exchangeCoord (1 - t) = -exchangeCoord t := by
      rw [exchangeCoord, exchangeCoord, ← capCoord_neg]
      congr 1
      ring
    rw [e]
    ring
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun t => G (u, t)) (1 / 2) ≠ 0 := by
    intro u hu
    have h1 : HasDerivAt exchangeCoord 8 (1 / 2) := by
      have := ((contDiff_exchangeCoord.differentiable (by simp)) (1 / 2)).hasDerivAt
      rwa [deriv_exchangeCoord_half] at this
    have h2 : HasDerivAt (fun t : ℝ => 2 * t - 1) (2 * 1) (1 / 2) :=
      ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1
    have h3 : HasDerivAt (fun t => G (u, t)) ((1 - u) * 8 + u * (2 * 1)) (1 / 2) := by
      rw [hG]
      exact (h1.const_mul (1 - u)).add (h2.const_mul u)
    rw [h3.deriv]
    have := hu.1
    have := hu.2
    intro h
    linarith
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 =>
        verticalBand (scaledArch (sc u) fun t => G (u, t)) (fun t => H (u, t)) (1 / 4)) := by
    intro u hu
    refine isTangleParam_verticalArc _ (contMDiffOn_scaledArch (hsc_pos u).le (hGu u))
      (fun t ht => mfderivWithin_scaledArch_ne_zero (hsc_pos u) (hGu u) ht ?_)
      (hHu u).contDiffOn (by norm_num) ?_
      (fun t ht => scaledArch_mem_boundary_iff (hsc_pos u) _ ht)
      ((scaledArch_mem_boundary_iff (hsc_pos u) _ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
      ((scaledArch_mem_boundary_iff (hsc_pos u) _ (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
      ?_
    · by_cases e : t = 1 / 2
      · right
        rw [e]
        exact hderiv u hu
      · exact Or.inl e
    · intro t ht t' ht' e
      have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
      have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
      simp only [scaledArch_val_zero_of_mem (hsc_pos u).le _ ht,
        scaledArch_val_zero_of_mem (hsc_pos u).le _ ht', scaledArch_val_one] at e0 e1
      have e0' := mul_left_cancel₀ (hsc_pos u).ne' e0
      have h1 : (t - t') * (1 - t - t') = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · have h2 : t' = 1 - t := by linarith
        rw [h2, hodd] at e1
        have h3 : t = 1 / 2 := hsign u hu t (by linarith)
        linarith
    · intro _
      have a0 : H (u, 0) = 1 := by
        rw [hH]
        simp only [exchangeHeight_zero]
        ring
      have a1 : H (u, 1) = 0 := by
        rw [hH]
        simp only [exchangeHeight_one]
        ring
      rw [a0, a1]
      norm_num
  have e0 : (fun _ : Fin 1 =>
      verticalBand (scaledArch (sc 0) fun t => G (0, t)) (fun t => H (0, t)) (1 / 4)) =
      fun _ : Fin 1 => verticalBand (scaledArch 16 exchangeCoord) exchangeHeight (1 / 4) := by
    have a : sc 0 = 16 := by
      rw [hsc]
      norm_num
    have b : (fun t => G (0, t)) = exchangeCoord := by
      rw [hG]
      funext t
      simp
    have c : (fun t => H (0, t)) = exchangeHeight := by
      rw [hH]
      funext t
      simp
    rw [a, b, c]
  have e1 : (fun _ : Fin 1 =>
      verticalBand (scaledArch (sc 1) fun t => G (1, t)) (fun t => H (1, t)) (1 / 4)) =
      fun _ : Fin 1 =>
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4) := by
    have a : sc 1 = 1 := by
      rw [hsc]
      norm_num
    have b : (fun t => G (1, t)) = fun t => 2 * t - 1 := by
      rw [hG]
      funext t
      simp
    have c : (fun t => H (1, t)) = fun t => 1 + (0 - 1) * t := by
      rw [hH]
      funext t
      simp
    rw [a, b, c, scaledArch_one]
  refine ⟨0, 1, fun _ i => i.elim0,
    fun u _ => verticalBand (scaledArch (sc u) fun t => G (u, t)) (fun t => H (u, t)) (1 / 4),
    fun _ b => bif b then ν else μ,
    ⟨fun i => i.elim0, fun _ =>
      contMDiffOn_verticalBand_scaledArch hscC (fun u => (hsc_pos u).le) hGC hHC _⟩,
    hfam, ?_, ?_⟩
  · beta_reduce
    rw [e0]
    rfl
  · beta_reduce
    rw [e1]
    rfl

end Skein
