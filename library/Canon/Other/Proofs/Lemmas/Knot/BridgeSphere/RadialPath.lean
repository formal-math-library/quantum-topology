import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Descent
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereLevels
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths across the spheres about the origin

A descent to the origin off a closed set is replaced by a smooth one that also misses a knot, a
path in space of dimension three missing a curve after a small push, and such a path is carried
from a straight segment by an isotopy that moves each sphere about the origin in itself.

## Main statements

* `Canon.BridgeSphere.exists_smooth_radialPath`;
* `Canon.BridgeSphere.exists_straighten_radialPath`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A descent along the direction `n`, free from `b` to `m`, and onwards to the origin off the
closed set `X` gives a smooth one that is straight from `m` on and misses a curve `γ` as well. -/
theorem exists_smooth_radialPath {X : Set E} (hX : IsClosed X) {γ : ℝ → E}
    (hγ : ContDiff ℝ ∞ γ) (hγc : IsCompact (range γ)) (hγ0 : ∀ t, γ t ≠ 0) {n : E} (hn : ‖n‖ = 1)
    {b m : ℝ} (hb : 0 < b) (hbm : b < m) (hfree : ∀ r ∈ Icc b m, r • n ∉ X ∪ range γ)
    (hd : Descends X (b • n) 0) :
    ∃ d : ℝ → E, ContDiff ℝ ∞ d ∧ (∀ r, ‖d r‖ = 1) ∧ (∀ r, m ≤ r → d r = n) ∧
      ∀ r ∈ Icc 0 m, r • d r ∉ X ∪ range γ := by
  obtain ⟨-, c, hc, hc0, hcb, hcr⟩ := id hd
  have hbn : ‖b • n‖ = b := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hb]
  rw [norm_zero, hbn] at hc hcr
  rw [hbn] at hcb
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (hX.isOpen_compl.mem_nhds hd.notMem_right)
  set ρ' := min (ρ / 2) b with hρ'def
  have hρ' : 0 < ρ' := lt_min (half_pos hρ) hb
  have hρb : ρ' ≤ b := min_le_right _ _
  -- a continuous direction for all radii
  set cl : ℝ → ℝ := fun r => max ρ' (min r b) with hcldef
  have hcl : ∀ r, cl r ∈ Icc ρ' b := fun r =>
    ⟨le_max_left _ _, max_le hρb (min_le_right _ _)⟩
  have hcl0 : ∀ r, 0 < cl r := fun r => hρ'.trans_le (hcl r).1
  have hclm : ∀ r, cl r ∈ Icc 0 b := fun r => ⟨(hcl0 r).le, (hcl r).2⟩
  set d₀ : ℝ → E := fun r => (cl r)⁻¹ • c (cl r) with hd₀def
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hd₀ : Continuous d₀ := (hclc.inv₀ fun r => (hcl0 r).ne').smul
    (hc.comp_continuous hclc hclm)
  have hd₀1 : ∀ r, ‖d₀ r‖ = 1 := fun r => by
    rw [hd₀def, norm_smul, (hcr _ (hclm r)).1, norm_inv, Real.norm_eq_abs, abs_of_pos (hcl0 r),
      inv_mul_cancel₀ (hcl0 r).ne']
  have hd₀n : ∀ r, b ≤ r → d₀ r = n := fun r hr => by
    have : cl r = b := by simp [cl, min_eq_right hr, hρb]
    simp [d₀, this, hcb, smul_smul, hb.ne']
  have hoff : ∀ r ∈ Icc 0 m, r • d₀ r ∉ X := fun r hr => by
    rcases lt_or_ge r ρ' with h | h
    · refine hball ?_
      rw [mem_ball_zero_iff, norm_smul, hd₀1, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact h.trans_le ((min_le_left _ _).trans (by linarith))
    rcases le_or_gt r b with h' | h'
    · have : cl r = r := by simp [cl, min_eq_left h', h]
      simp only [d₀, this, smul_smul, mul_inv_cancel₀ (hρ'.trans_le h).ne', one_smul]
      exact (hcr r ⟨hr.1, h'⟩).2
    · rw [hd₀n r h'.le]
      exact fun hm => hfree r ⟨h'.le, hr.2⟩ (.inl hm)
  -- room round it
  set m' := (b + m) / 2 with hm'def
  obtain ⟨δ₁, hδ₁, hsub₁⟩ :=
    (isCompact_Icc.image (continuous_id.smul hd₀) : IsCompact ((fun r => r • d₀ r) '' Icc 0 m)
      ).exists_cthickening_subset_open hX.isOpen_compl (image_subset_iff.2 hoff)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ :=
    (isCompact_Icc.image (continuous_id.smul continuous_const) :
      IsCompact ((fun r : ℝ => r • n) '' Icc m' m)).exists_cthickening_subset_open
      hγc.isClosed.isOpen_compl (image_subset_iff.2 fun r hr h =>
        hfree r ⟨by linarith [hr.1], hr.2⟩ (.inr h))
  set ε := min (1 / 8) (min δ₁ δ₂ / (4 * (m + 1))) with hεdef
  have hm0 : 0 < m := hb.trans hbm
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (lt_min hδ₁ hδ₂) (by linarith))
  have hεδ : 4 * ε * (m + 1) ≤ min δ₁ δ₂ := by
    have := (le_div_iff₀ (by linarith)).1 (min_le_right (1 / 8 : ℝ) (min δ₁ δ₂ / (4 * (m + 1))))
    rw [← hεdef] at this
    linarith
  -- smooth, and straight near `m`
  obtain ⟨g, hg, hgd, hgn, -⟩ := hd₀.exists_contDiff_approx_and_eqOn ⊤ (ε := fun _ => ε)
    continuous_const (fun _ => hε) (S := Ici m') (U := Ioi b) isClosed_Ici
    ((isOpen_Ioi.mem_nhdsSet).2 (Ici_subset_Ioi.2 (by linarith)))
    ((contDiffOn_const (c := n)).congr fun r hr => hd₀n r (le_of_lt hr))
  set F : ℝ × ℝ → E := fun p => p.2 • γ p.1 - g ‖γ p.1‖
  have hF : ContDiff ℝ 1 F :=
    ((contDiff_snd.smul (hγ.comp contDiff_fst)).sub (hg.comp (contDiff_iff_contDiffAt.2 fun p =>
      (contDiffAt_norm ℝ (hγ0 p.1)).comp p (hγ.comp contDiff_fst).contDiffAt))).of_le (by simp)
  obtain ⟨v, hv, hvε⟩ := Metric.dense_iff.1
    (hF.dense_compl_range_of_finrank_lt_finrank (by simp)) 0 ε hε
  rw [mem_ball_zero_iff] at hv
  set β : ℝ → ℝ := fun r => smoothTransition ((m - r) / (m - m')) with hβdef
  have hβ : ContDiff ℝ ∞ β := smoothTransition.contDiff.comp (by fun_prop)
  have hβ1 : ∀ r, r ≤ m' → β r = 1 := fun r hr =>
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hβ0 : ∀ r, m ≤ r → β r = 0 := fun r hr =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  set w : ℝ → E := fun r => g r + β r • v
  have hw : ∀ r, ‖w r - d₀ r‖ < 2 * ε := fun r => by
    have h₁ : ‖g r - d₀ r‖ < ε := (dist_eq_norm (g r) (d₀ r)).symm ▸ hgd r
    have h₂ : ‖β r • v‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg v) (smoothTransition.le_one _)).trans hv.le
    calc ‖w r - d₀ r‖ = ‖(g r - d₀ r) + β r • v‖ := by simp [w]; abel_nf
      _ ≤ ‖g r - d₀ r‖ + ‖β r • v‖ := norm_add_le _ _
      _ < 2 * ε := by linarith
  have hwn : ∀ r, |1 - ‖w r‖| < 2 * ε := fun r => by
    have := abs_norm_sub_norm_le (d₀ r) (w r)
    rw [hd₀1, norm_sub_rev] at this
    exact this.trans_lt (hw r)
  have hw0 : ∀ r, w r ≠ 0 := fun r h => by
    have := hwn r
    simp [h] at this
    linarith [min_le_left (1 / 8 : ℝ) (min δ₁ δ₂ / (4 * (m + 1))), hεdef]
  set d : ℝ → E := fun r => ‖w r‖⁻¹ • w r
  have hclose : ∀ r, ‖d r - d₀ r‖ < 4 * ε := fun r => by
    have h₁ : ‖d r - w r‖ = |1 - ‖w r‖| := by
      rw [show d r - w r = (‖w r‖⁻¹ - 1) • w r by simp [d, sub_smul], norm_smul,
        Real.norm_eq_abs, ← abs_norm (w r), ← abs_mul, abs_norm, sub_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 r)), one_mul]
    calc ‖d r - d₀ r‖ ≤ ‖d r - w r‖ + ‖w r - d₀ r‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 4 * ε := by linarith [hwn r, hw r]
  have hwsm : ContDiff ℝ ∞ w := (hg.add (hβ.smul contDiff_const))
  refine ⟨d, ((hwsm.norm ℝ hw0).inv fun r => norm_ne_zero_iff.2 (hw0 r)).smul hwsm,
    fun r => norm_smul_inv_norm (𝕜 := ℝ) (hw0 r), fun r hr => ?_, fun r hr => ?_⟩
  · have : w r = n := by
      simp [w, hβ0 r hr, hgn (show r ∈ Ici m' by simp; linarith), hd₀n r (by linarith)]
    simp [d, this, hn]
  · have hdist : ∀ e : E, e = d₀ r → dist (r • d r) (r • e) ≤ min δ₁ δ₂ := fun e he => by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, he]
      calc r * ‖d r - d₀ r‖ ≤ (m + 1) * (4 * ε) :=
            mul_le_mul (by linarith [hr.2]) (hclose r).le (norm_nonneg _) (by linarith)
        _ ≤ min δ₁ δ₂ := by linarith
    rintro (hX' | hγ')
    · exact hsub₁ (Metric.mem_cthickening_of_dist_le _ (r • d₀ r) _ _ ⟨r, hr, rfl⟩
        ((hdist _ rfl).trans (min_le_left _ _))) hX'
    rcases lt_or_ge r m' with h | h
    · obtain ⟨t, ht⟩ := hγ'
      have hrt : ‖γ t‖ = r := by
        rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
        simp [d, norm_smul, hw0 r]
      refine hvε ⟨(t, ‖w r‖ / r), ?_⟩
      have hr0 : r ≠ 0 := fun h0 => hγ0 t (norm_eq_zero.1 (h0 ▸ hrt))
      simp only [F, hrt]
      rw [ht]
      simp only [d, smul_smul]
      rw [show ‖w r‖ / r * (r * ‖w r‖⁻¹) = 1 by
        field_simp [norm_ne_zero_iff.2 (hw0 r)], one_smul]
      simp [w, hβ1 r h.le]
    · exact hsub₂ (Metric.mem_cthickening_of_dist_le _ (r • n) _ _ ⟨r, ⟨h, hr.2⟩, rfl⟩
        ((hdist _ (hd₀n r (by linarith)).symm).trans (min_le_right _ _))) hγ'

/-- An isotopy moving each sphere about the origin in itself, and no sphere of radius at least
`A`, carries the segment along `n` onto a smooth path parametrised by the radius that is straight
near `A`. -/
theorem exists_straighten_radialPath {d : ℝ → E} (hd : ContDiff ℝ ∞ d) (hd1 : ∀ r, ‖d r‖ = 1)
    {n : E} {ρ m A : ℝ} (hρ : 0 < ρ) (hρm : ρ ≤ m) (hmA : m < A) (hn : ∀ r, m ≤ r → d r = n) :
    ∃ ψ : AmbientIsotopy, (∀ t x, ‖ψ.toFun t x‖ = ‖x‖) ∧
      (∀ t (x : E), A ≤ ‖x‖ → ψ.toFun t x = x) ∧
      ∀ r ∈ Icc ρ A, ψ.toFun 1 (r • n) = r • d r := by
  set c : ℝ → E := fun u => d (A - u) with hcdef
  have hc : ContDiff ℝ ∞ c := hd.comp (contDiff_const.sub contDiff_id)
  have hA : 0 < A := by linarith
  obtain ⟨w, hw, hws, hwp, -, hwc⟩ := exists_sphereStrandField (ι := Unit) (c := fun _ => c)
    (fun _ => hc) (fun _ u => hd1 _) hA.le one_pos (fun u _ => injective_of_subsingleton _)
  set θ : ℝ → ℝ := fun r => (A - r) * smoothTransition ((A - r) / (A - m)) *
    smoothTransition ((r - ρ / 2) / (ρ / 2))
  have hθ : ContDiff ℝ ∞ θ :=
    ((contDiff_const.sub contDiff_id).mul (smoothTransition.contDiff.comp (by fun_prop))).mul
      (smoothTransition.contDiff.comp (by fun_prop))
  have hθA : ∀ r, A ≤ r → θ r = 0 := fun r hr => by
    simp [θ, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : A - r ≤ 0) (by linarith : 0 ≤ A - m))]
  obtain ⟨ψ, hψn, hψfix, hψ⟩ := exists_sphereFlow hw hws hwp hθ (a := 0) (half_pos hρ)
    fun r hr => by
      simp [θ, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : r - ρ / 2 ≤ 0) (half_pos hρ).le)]
  refine ⟨ψ, hψn, fun t x hx => hψfix t x (hθA _ hx), fun r hr => ?_⟩
  have hr0 : 0 < r := hρ.trans_le hr.1
  have hn1 : ‖n‖ = 1 := hn m le_rfl ▸ hd1 m
  have hnorm : ‖r • n‖ = r := by rw [norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  obtain ⟨γ, hγ, -, hγ0, hγ1⟩ := hψ (r • n) (norm_pos_iff.1 (by rw [hnorm]; exact hr0))
  rw [hnorm] at hγ0 hγ1
  have hc0 : c 0 = n := by rw [hcdef]; simpa using hn A hmA.le
  have hθr : θ r = (A - r) * smoothTransition ((A - r) / (A - m)) := by
    simp [θ, smoothTransition.one_of_one_le
      ((one_le_div (half_pos hρ)).2 (by linarith [hr.1] : ρ / 2 ≤ r - ρ / 2))]
  have hθI : θ r ∈ Icc 0 A := by
    rw [hθr]
    exact ⟨mul_nonneg (by linarith [hr.2]) (smoothTransition.nonneg _),
      (mul_le_of_le_one_right (by linarith [hr.2]) (smoothTransition.le_one _)).trans
        (by linarith)⟩
  rw [hγ1, eq_of_hasDerivAt_sphereField hw hws hγ hc (fun u hu => hwc () u (Ico_subset_Icc_self hu))
    (by rw [hγ0, hc0]; simp [smul_smul, hr0.ne']) hθI]
  rcases le_or_gt r m with hle | hlt
  · simp [hcdef, hθr, smoothTransition.one_of_one_le
      ((one_le_div (by linarith : 0 < A - m)).2 (by linarith : A - m ≤ A - r))]
  · rw [hn r hlt.le, hcdef]
    simp only
    rw [hn _ ?_]
    rw [hθr]
    nlinarith [mul_le_of_le_one_right (by linarith [hr.2] : 0 ≤ A - r)
      (smoothTransition.le_one ((A - r) / (A - m)))]

end Canon.BridgeSphere
