/-
No chart expression of a product collar of the warped cylinder: the real-variable core.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The warped cylinder has no product collar: the planar core

The warped metric `(1 + t)² g + dt²` on a cylinder over the circle has no product collar at the
end `t = 0`. Read in coordinates `(θ, t)` of a quarter domain `[a, b] × [0, δ)`, a collar would be
a pair of functions `(α, H)`, the coordinate of the circle and the height, with `α (θ, 0) = θ`,
`H (θ, 0) = 0`, `H ≥ 0`, that pulls `(1 + H)² dα² + dH²` back to `dθ² + dt²`. This file proves
that there is none (`Manifold.FlatTorus.not_exists_warped_chart`): at the end the laws give
`∂H/∂t = 1` and `∂α/∂t = 0`, so `H ≥ t / 2` nearby and `|∂α/∂θ| ≤ 1 / (1 + t / 2)`, while
`α (b, t) - α (a, t)` stays `b - a` to first order in `t`
(`Manifold.FlatTorus.not_exists_angle_of_deriv_le`).
-/

open Set Filter Topology

namespace Manifold.FlatTorus

/-- A function on `[0, ∞)` that vanishes at `0` and has a positive right derivative there is
positive at some point of every interval `(0, δ)`. -/
theorem exists_pos_of_hasDerivWithinAt_pos {g : ℝ → ℝ} {g' δ : ℝ} (hδ : 0 < δ)
    (hg : HasDerivWithinAt g g' (Ici 0) 0) (hg' : 0 < g') (h0 : g 0 = 0) :
    ∃ t ∈ Ioo 0 δ, 0 < g t := by
  have h1 : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 g') := by
    have h := hasDerivWithinAt_iff_tendsto_slope.1 hg
    have e : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext t
      simp [lt_iff_le_and_ne, eq_comm]
    rwa [e] at h
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t := h1.eventually (lt_mem_nhds hg')
  obtain ⟨t, hpos, ht⟩ := (h2.and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨t, ht, ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero] at hpos
  exact (div_pos_iff_of_pos_right ht.1).1 hpos

/-- No angle function spreads as slowly as a warped collar asks: a function `α θ t` of
`θ ∈ [a, b]`, `a < b`, and `t ∈ [0, δ)` with `α a 0 = a`, `α b 0 = b`, whose derivative in `θ` is
at most `1 / (1 + t / 2)` in absolute value, cannot have right derivative `0` at `t = 0` along
both `θ = a` and `θ = b`. -/
theorem not_exists_angle_of_deriv_le {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {α α' : ℝ → ℝ → ℝ}
    (ha0 : α a 0 = a) (hb0 : α b 0 = b)
    (hθ : ∀ t ∈ Ico 0 δ, ∀ θ ∈ Icc a b,
      HasDerivWithinAt (fun θ => α θ t) (α' θ t) (Icc a b) θ ∧ |α' θ t| ≤ 1 / (1 + t / 2))
    (ha : HasDerivWithinAt (fun t => α a t) 0 (Ici 0) 0)
    (hb : HasDerivWithinAt (fun t => α b t) 0 (Ici 0) 0) : False := by
  have hle : ∀ t ∈ Ico 0 δ, α b t - α a t ≤ (b - a) / (1 + t / 2) := by
    intro t ht
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun θ => α θ t) (f' := fun θ => α' θ t) (C := 1 / (1 + t / 2))
      (fun θ hθ' => (hθ t ht θ hθ').1) (fun θ hθ' => (hθ t ht θ hθ').2)
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)] at h
    calc α b t - α a t ≤ |α b t - α a t| := le_abs_self _
      _ ≤ 1 / (1 + t / 2) * (b - a) := h
      _ = (b - a) / (1 + t / 2) := by ring
  have hd : HasDerivWithinAt (fun t : ℝ => (b - a) / (1 + t / 2)) (-((b - a) / 2)) (Ici 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (b - a) / (1 + t / 2))
        (-((b - a) * (1 / 2)) / (1 + (0 : ℝ) / 2) ^ 2) 0 :=
      (hasDerivAt_const (0 : ℝ) (b - a)).div h1 (by norm_num) |>.congr_deriv (by ring)
    have e : -((b - a) * (1 / 2)) / (1 + (0 : ℝ) / 2) ^ 2 = -((b - a) / 2) := by
      norm_num
      ring
    rw [e] at h2
    exact h2.hasDerivWithinAt
  have hg : HasDerivWithinAt (fun t => α b t - α a t - (b - a) / (1 + t / 2))
      (0 - 0 - -((b - a) / 2)) (Ici 0) 0 := (hb.sub ha).sub hd
  obtain ⟨t, ht, hpos⟩ := exists_pos_of_hasDerivWithinAt_pos hδ hg
    (by linarith [sub_pos.2 hab]) (by rw [ha0, hb0]; norm_num)
  linarith [hle t ⟨ht.1.le, ht.2⟩]

/-- No chart expression of a warped collar. Let `α` and `H` be functions of `(θ, t)` on
`[a, b] × [0, δ)`, `a < b`, differentiable within the quarter domain with `∂H/∂t` continuous,
with `α (θ, 0) = θ`, `H (θ, 0) = 0` and `H ≥ 0`. Then `(α, H)` does not pull the warped metric
`(1 + H)² dα² + dH²` back to `dθ² + dt²`. -/
theorem not_exists_warped_chart {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) {α H : ℝ × ℝ → ℝ}
    {α' H' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hα : ∀ p ∈ Icc a b ×ˢ Ico 0 δ, HasFDerivWithinAt α (α' p) (Icc a b ×ˢ Ici 0) p)
    (hH : ∀ p ∈ Icc a b ×ˢ Ico 0 δ, HasFDerivWithinAt H (H' p) (Icc a b ×ˢ Ici 0) p)
    (hHt : ContinuousOn (fun p => H' p (0, 1)) (Icc a b ×ˢ Ico 0 δ))
    (hα0 : ∀ θ ∈ Icc a b, α (θ, 0) = θ) (hH0 : ∀ θ ∈ Icc a b, H (θ, 0) = 0)
    (hHnn : ∀ p ∈ Icc a b ×ˢ Ico 0 δ, 0 ≤ H p)
    (hee : ∀ p ∈ Icc a b ×ˢ Ico 0 δ, (1 + H p) ^ 2 * α' p (1, 0) ^ 2 + H' p (1, 0) ^ 2 = 1)
    (hef : ∀ p ∈ Icc a b ×ˢ Ico 0 δ,
      (1 + H p) ^ 2 * (α' p (1, 0) * α' p (0, 1)) + H' p (1, 0) * H' p (0, 1) = 0)
    (hff : ∀ p ∈ Icc a b ×ˢ Ico 0 δ, (1 + H p) ^ 2 * α' p (0, 1) ^ 2 + H' p (0, 1) ^ 2 = 1) :
    False := by
  have hmem : ∀ {θ t : ℝ}, θ ∈ Icc a b → t ∈ Ico 0 δ → (θ, t) ∈ Icc a b ×ˢ Ico 0 δ :=
    fun hθ ht => ⟨hθ, ht⟩
  have h0mem : (0 : ℝ) ∈ Ico 0 δ := ⟨le_rfl, hδ⟩
  -- the derivatives along the two coordinate lines
  have line_θ : ∀ {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {θ t : ℝ}, θ ∈ Icc a b → t ∈ Ico 0 δ →
      HasFDerivWithinAt F F' (Icc a b ×ˢ Ici 0) (θ, t) →
      HasDerivWithinAt (fun θ' => F (θ', t)) (F' (1, 0)) (Icc a b) θ := by
    intro F F' θ t _ ht hF
    have hc : HasDerivWithinAt (fun θ' : ℝ => (θ', t)) ((1 : ℝ), (0 : ℝ)) (Icc a b) θ :=
      (HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ t)).hasDerivWithinAt
    exact hF.comp_hasDerivWithinAt θ hc fun θ' hθ' => mk_mem_prod hθ' ht.1
  have line_t : ∀ {F : ℝ × ℝ → ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ} {θ t : ℝ}, θ ∈ Icc a b → t ∈ Ico 0 δ →
      HasFDerivWithinAt F F' (Icc a b ×ˢ Ici 0) (θ, t) →
      HasDerivWithinAt (fun t' => F (θ, t')) (F' (0, 1)) (Ici 0) t := by
    intro F F' θ t hθ _ hF
    have hc : HasDerivWithinAt (fun t' : ℝ => (θ, t')) ((0 : ℝ), (1 : ℝ)) (Ici 0) t :=
      (HasDerivAt.prodMk (hasDerivAt_const t θ) (hasDerivAt_id t)).hasDerivWithinAt
    exact hF.comp_hasDerivWithinAt t hc fun t' ht' => mk_mem_prod hθ ht'
  -- the derivatives at the end `t = 0`
  have αθ0 : ∀ θ ∈ Icc a b, α' (θ, 0) (1, 0) = 1 := by
    intro θ hθ
    have h1 := line_θ hθ h0mem (hα _ (hmem hθ h0mem))
    have h2 : HasDerivWithinAt (fun θ' => α (θ', 0)) 1 (Icc a b) θ :=
      (hasDerivWithinAt_id θ (Icc a b)).congr (fun θ' hθ' => hα0 θ' hθ') (hα0 θ hθ)
    exact (uniqueDiffOn_Icc hab θ hθ).eq_deriv _ h1 h2
  have Hθ0 : ∀ θ ∈ Icc a b, H' (θ, 0) (1, 0) = 0 := by
    intro θ hθ
    have h1 := line_θ hθ h0mem (hH _ (hmem hθ h0mem))
    have h2 : HasDerivWithinAt (fun θ' => H (θ', 0)) 0 (Icc a b) θ :=
      (hasDerivWithinAt_const θ (Icc a b) (0 : ℝ)).congr (fun θ' hθ' => hH0 θ' hθ') (hH0 θ hθ)
    exact (uniqueDiffOn_Icc hab θ hθ).eq_deriv _ h1 h2
  have αt0 : ∀ θ ∈ Icc a b, α' (θ, 0) (0, 1) = 0 := by
    intro θ hθ
    have h := hef _ (hmem hθ h0mem)
    rw [αθ0 θ hθ, Hθ0 θ hθ, hH0 θ hθ] at h
    linarith
  have Ht0 : ∀ θ ∈ Icc a b, H' (θ, 0) (0, 1) = 1 := by
    intro θ hθ
    have h := hff _ (hmem hθ h0mem)
    rw [αt0 θ hθ, hH0 θ hθ] at h
    have hsq : H' (θ, 0) (0, 1) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 hsq with h1 | h1
    · exact h1
    · exfalso
      have hd : HasDerivWithinAt (fun t' => -H (θ, t')) (-(H' (θ, 0) (0, 1))) (Ici 0) 0 :=
        (line_t hθ h0mem (hH _ (hmem hθ h0mem))).neg
      rw [h1, neg_neg] at hd
      obtain ⟨t, ht, hpos⟩ := exists_pos_of_hasDerivWithinAt_pos hδ hd one_pos
        (by rw [hH0 θ hθ, neg_zero])
      linarith [hHnn _ (hmem hθ ⟨ht.1.le, ht.2⟩)]
  -- `∂H/∂t ≥ 1 / 2` near the end, uniformly
  obtain ⟨δ', hδ', hδ'δ, hhalf⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ∀ θ ∈ Icc a b, ∀ t ∈ Ico 0 δ', 1 / 2 ≤ H' (θ, t) (0, 1) := by
    have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) (δ / 2)) := isCompact_Icc.prod isCompact_Icc
    have hsub : Icc a b ×ˢ Icc (0 : ℝ) (δ / 2) ⊆ Icc a b ×ˢ Ico 0 δ :=
      prod_mono_right fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (hHt.mono hsub)) (1 / 2) (by norm_num)
    refine ⟨min η (δ / 2), lt_min hη (by linarith), (min_le_right _ _).trans (by linarith), ?_⟩
    intro θ hθ t ht
    have htη : t < η := ht.2.trans_le (min_le_left _ _)
    have htδ : t < δ / 2 := ht.2.trans_le (min_le_right _ _)
    have hd : dist ((θ, t) : ℝ × ℝ) (θ, 0) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact max_lt hη htη
    have h := huc (θ, t) ⟨hθ, ht.1, htδ.le⟩ (θ, 0) ⟨hθ, le_rfl, by linarith⟩ hd
    rw [Real.dist_eq, Ht0 θ hθ] at h
    linarith [(abs_lt.1 h).1]
  -- so `H ≥ t / 2` near the end
  have hHge : ∀ θ ∈ Icc a b, ∀ t ∈ Ico 0 δ', t / 2 ≤ H (θ, t) := by
    intro θ hθ t ht
    have hder : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun t' => H (θ, t')) (H' (θ, s) (0, 1)) (Ici 0) s := fun s hs =>
      line_t hθ ⟨hs.1, hs.2.trans_lt (ht.2.trans_le hδ'δ)⟩
        (hH _ (hmem hθ ⟨hs.1, hs.2.trans_lt (ht.2.trans_le hδ'δ)⟩))
    have hcont : ContinuousOn (fun t' => H (θ, t')) (Icc 0 t) := fun s hs =>
      ((hder s hs).continuousWithinAt).mono Icc_subset_Ici_self
    have hint : ∀ s ∈ interior (Icc (0 : ℝ) t), HasDerivAt (fun t' => H (θ, t'))
        (H' (θ, s) (0, 1)) s := by
      intro s hs
      rw [interior_Icc] at hs
      exact (hder s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Ici_mem_nhds hs.1)
    have h := (convex_Icc (0 : ℝ) t).mul_sub_le_image_sub_of_le_deriv hcont
      (fun s hs => (hint s hs).differentiableAt.differentiableWithinAt) (C := 1 / 2)
      (fun s hs => by
        rw [(hint s hs).deriv]
        have hs' := hs
        rw [interior_Icc] at hs'
        exact hhalf θ hθ s ⟨hs'.1.le, hs'.2.trans ht.2⟩)
      0 (left_mem_Icc.2 ht.1) t (right_mem_Icc.2 ht.1) ht.1
    rw [hH0 θ hθ] at h
    linarith
  -- the bound on `∂α/∂θ` and the real-variable lemma
  refine not_exists_angle_of_deriv_le hab hδ' (α := fun θ t => α (θ, t))
    (α' := fun θ t => α' (θ, t) (1, 0)) (hα0 a (left_mem_Icc.2 hab.le))
    (hα0 b (right_mem_Icc.2 hab.le)) ?_ ?_ ?_
  · intro t ht θ hθ
    have ht' : t ∈ Ico 0 δ := ⟨ht.1, ht.2.trans_le hδ'δ⟩
    refine ⟨line_θ hθ ht' (hα _ (hmem hθ ht')), ?_⟩
    have hge := hHge θ hθ t ht
    have hpos : 0 < 1 + t / 2 := by linarith [ht.1]
    have h1 : ((1 + H (θ, t)) * |α' (θ, t) (1, 0)|) ^ 2 ≤ 1 := by
      have h := hee _ (hmem hθ ht')
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (H' (θ, t) (1, 0))]
    have h2 : (1 + H (θ, t)) * |α' (θ, t) (1, 0)| ≤ 1 := by
      have h3 : abs ((1 + H (θ, t)) * |α' (θ, t) (1, 0)|) ≤ 1 :=
        abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h1)
      exact (le_abs_self _).trans h3
    rw [le_div_iff₀ hpos]
    calc |α' (θ, t) (1, 0)| * (1 + t / 2) ≤ |α' (θ, t) (1, 0)| * (1 + H (θ, t)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (1 + H (θ, t)) * |α' (θ, t) (1, 0)| := mul_comm _ _
      _ ≤ 1 := h2
  · have h := line_t (left_mem_Icc.2 hab.le) h0mem (hα _ (hmem (left_mem_Icc.2 hab.le) h0mem))
    rwa [αt0 a (left_mem_Icc.2 hab.le)] at h
  · have h := line_t (right_mem_Icc.2 hab.le) h0mem (hα _ (hmem (right_mem_Icc.2 hab.le) h0mem))
    rwa [αt0 b (right_mem_Icc.2 hab.le)] at h

end Manifold.FlatTorus
