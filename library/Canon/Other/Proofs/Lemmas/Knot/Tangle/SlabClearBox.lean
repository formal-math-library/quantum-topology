import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabShrinking
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Clearing the box of a local model

A local model in a chart of the slab is carried by isotopies of the slab into a straight box with
no other point of the band seen over its square, in the same way for all models with one tail and
one set of framed points outside.

## Main results

* `Canon.IsSlabBand.exists_front_avoiding`, `Canon.IsSlabChart.exists_clearBox`
-/

noncomputable section

open scoped ContDiff
open Set Filter Function Metric Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Skein (modelBox)
open Skein.SpaceBracket (HasTail)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- The front projection of a band leaves points free as near to a given point as wished. -/
theorem IsSlabBand.exists_front_avoiding (hb : IsSlabBand e γ W) (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℝ × ℝ, ‖u‖ < r ∧ ∃ d > (0 : ℝ), ∀ x ∈ slabFramedPoints γ W,
      d ≤ |x.1 0 - (c.1 + u.1)| ∨ d ≤ |x.1 2 - (c.2 + u.2)| := by
  set g : Fin a ⊕ Fin l → ℝ → ℝ × ℝ := fun j t => (γ j t 0, γ j t 2)
  set Z : Set (ℝ × ℝ) := ⋃ j, g j '' Icc (0 : ℝ) 1
  have hg : ∀ j, ContDiffOn ℝ ∞ (g j) (Icc (0 : ℝ) 1) := fun j =>
    ((contDiff_euclidean.1 contDiff_id (0 : Fin 3)).prodMk
      (contDiff_euclidean.1 contDiff_id (2 : Fin 3))).comp_contDiffOn
      ((hb.smooth j).mono (Icc_subset_slabTimes j))
  have hmem : ∀ x ∈ slabFramedPoints γ W, (x.1 0, x.1 2) ∈ Z := by
    intro x hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨j, ?_⟩
    rcases j with i | i
    · exact ⟨t, ht, rfl⟩
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      have := (hb.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      simp only [g, Int.fract, this]
  have hdim : dimH Z < Module.finrank ℝ (ℝ × ℝ) := by
    refine (dimH_iUnion _).trans_lt (lt_of_le_of_lt (iSup_le fun j =>
      (((hg j).of_le (by simp)).dimH_image_le (convex_Icc 0 1) subset_rfl).trans
        ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le)) ?_)
    norm_num
  obtain ⟨w, hw, hwZ⟩ := Metric.dense_iff.1 (dense_compl_of_dimH_lt_finrank hdim) c r hr
  have hcl : IsClosed Z :=
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hg j).continuousOn).isClosed
  obtain ⟨d, hd, hdZ⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl w hwZ
  refine ⟨w - c, by rwa [← dist_eq_norm], d, hd, fun x hx => ?_⟩
  by_contra! hlt
  refine hdZ (?_ : (x.1 0, x.1 2) ∈ ball w d) (hmem x hx)
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel] at hlt
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt hlt.1 hlt.2

/-- A horizontal translation of the half ball, supported in the box of the models. -/
lemma exists_box_translation : ∃ r > (0 : ℝ), ∀ v : E, ‖v‖ < r → v 2 = 0 →
    ∃ H : E → E, IsSupportedDiffeotopic H ∧ Injective H ∧
      (∀ q ∉ modelBox, H q = q) ∧ (∀ q ∈ closedBall (0 : E) (1 / 2), H q = q + v) ∧
      ∀ q, ‖H q - q‖ ≤ ‖v‖ ∧ H q 2 = q 2 := by
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp)
    ).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨1 / (2 * (M + 1)), by positivity, fun v hv hv2 => ?_⟩
  have hX : ContDiff ℝ ∞ fun q => χ q • v := χ.contDiff.smul contDiff_const
  have hsmall : ∀ q, ‖fderiv ℝ (fun q => χ q • v) q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm,
      fderiv_smul_const ((χ.contDiff (n := ⊤)).differentiable (by simp) q),
      ContinuousLinearMap.norm_smulRight_apply]
    push_cast
    rw [lt_div_iff₀ (by positivity)] at hv
    nlinarith [mul_le_mul_of_nonneg_right (hM q) (norm_nonneg v), norm_nonneg v]
  obtain ⟨g, C, hC, hg, hgC, hg0, hg1, hgi, hgd⟩ :=
    isSupportedDiffeotopic_add hX hsmall χ.hasCompactSupport.smul_right
  refine ⟨fun q => q + χ q • v, ⟨g, C, hC, hg, hgC, hg0, hg1, hgi, hgd⟩, hg1 ▸ hgi 1,
    fun q hq => ?_, fun q hq => by simp [χ.one_of_mem_closedBall hq],
    fun q => ⟨?_, by simp [hv2]⟩⟩
  · have : 3 / 4 ≤ dist q 0 := by
      rw [dist_zero_right]
      simp only [modelBox, mem_ofPred_eq, not_forall, not_lt] at hq
      obtain ⟨i, hi⟩ := hq
      linarith [PiLp.norm_apply_le q i, Real.norm_eq_abs (q i)]
    simp [χ.zero_of_le_dist this]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

/-- A model in a chart is carried to the model in a straight box over which no other point is seen,
with the centre and scale of the box and the framed points outside depending only on the chart,
the tail and the framed points outside the chart. The points seen over the square of twice the
size are in the plane of the box. -/
theorem IsSlabChart.exists_clearBox {φ : E → E} (hφ : IsSlabChart φ) {K : Set (E × E)}
    {S₀ : Set E} (hb : IsSlabBand e γ W) (hm : IsSlabModel φ S₀ K γ W) (T : Set E) :
    ∃ (p : E) (ε : ℝ) (K' : Set (E × E)),
      0 < ε ∧ ε < p 2 ∧ p 2 + ε < 1 ∧ IsClearBox p ε K' ∧
      (∀ x ∈ K', |x.1 0 - p 0| < 2 * ε → |x.1 2 - p 2| < 2 * ε → x.1 1 = p 1) ∧
      ∀ {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
        {S : Set E}, HasTail S T → IsSlabBand e γ W → IsSlabModel φ S K γ W →
        ∃ γ' W', IsSlabBand e γ' W' ∧ SlabHomotopic e (γ, W) (γ', W') ∧
          IsSlabModel (slabBoxPoint p ε) S K' γ' W' := by
  -- the chart becomes a straight box
  obtain ⟨δ, G, hδ, hG, hbox⟩ := hφ.exists_straight
  set p := φ 0
  set χ := φ ∘ G with hχdef
  have hχ : IsSlabChart χ := hφ.comp_supported hG
  have hψ : extendById φ G ∘ φ = χ :=
    funext fun q => extendById_apply hφ.isOpenEmbedding.injective _ q
  obtain ⟨γ₁, W₁, hb₁, -, hm₁⟩ :=
    hm.exists_comp (hφ.contDiff.differentiable (by simp)) hφ hG hb
  rw [hψ] at hm₁
  -- the model is shrunk to a quarter
  obtain ⟨R, hR, hshrink⟩ := hχ.exists_shrunk (ε := 1 / 4) (by norm_num) (by norm_num) T
  -- the small box is moved to a point seen nowhere on the band
  obtain ⟨r, hr, htrans⟩ := exists_box_translation
  obtain ⟨u, hu, d, hd, havoid⟩ := hb₁.exists_front_avoiding (p 0, p 2)
    (r := δ * (min r (1 / 4) / 2)) (by positivity)
  set v : E := !₂[u.1 / δ, u.2 / δ, 0]
  have hv : ‖v‖ < min r (1 / 4) := by
    have h1 : |u.1| < δ * (min r (1 / 4) / 2) := (norm_fst_le u).trans_lt hu
    have h2 : |u.2| < δ * (min r (1 / 4) / 2) := (norm_snd_le u).trans_lt hu
    rw [← div_lt_iff₀' hδ, ← abs_of_pos hδ, ← abs_div] at h1 h2
    have := Skein.FrameParity.sq_norm_eq v
    simp [v] at this
    nlinarith [norm_nonneg v, abs_nonneg (u.1 / δ), abs_nonneg (u.2 / δ),
      sq_abs (u.1 / δ), sq_abs (u.2 / δ), this]
  obtain ⟨H, hH, hHinj, hHout, hHin, hHv⟩ :=
    htrans v (hv.trans_le (min_le_left _ _)) (by simp [v])
  set ξ : E → E := fun q => (χ ∘ H) ((1 / 4 : ℝ) • q)
  have hξ : IsSlabChart ξ := (hχ.comp_supported hH).comp_smul (by norm_num)
  have hψ' : extendById χ H ∘ (fun q => χ ((1 / 4 : ℝ) • q)) = ξ :=
    funext fun q => extendById_apply hχ.isOpenEmbedding.injective _ _
  set p' : E := slabBoxPoint p δ v
  have hξbox : ∀ q ∈ modelBox, ξ q = slabBoxPoint p' (δ / 4) q := fun q hq => by
    have hq' := mem_closedBall_zero_iff.1 (modelBox_subset_closedBall hq)
    have h4 : (1 / 4 : ℝ) • q ∈ closedBall (0 : E) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith
    show χ (H _) = _
    rw [hHin _ h4, hbox]
    · simp only [p', slabBoxPoint_eq, map_add, map_smul, smul_add, smul_smul]
      module
    · rw [mem_closedBall_zero_iff]
      linarith [norm_add_le ((1 / 4 : ℝ) • q) v, mem_closedBall_zero_iff.1 h4,
        hv.trans_le (min_le_right _ _)]
  -- the final scale
  have hp' : p' 2 ∈ Ioo (0 : ℝ) 1 := by
    have h0 : (0 : E) ∈ modelBox := fun i => by simp
    simpa [slabBoxPoint_eq, hξbox 0 h0] using hξ.mem_slab 0
  set ε := min (min (δ / 8) (d / 2)) (min (p' 2) (1 - p' 2) / 2) with hεdef
  have hε : 0 < ε :=
    lt_min (lt_min (by linarith) (half_pos hd)) (half_pos (lt_min hp'.1 (by linarith [hp'.2])))
  have hεδ : ε ≤ δ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hεd : 2 * ε ≤ d := by
    linarith [(min_le_left _ (min (p' 2) (1 - p' 2) / 2)).trans (min_le_right (δ / 8) (d / 2))]
  have hεp : ε < p' 2 ∧ p' 2 + ε < 1 := by
    constructor <;> linarith [min_le_right (min (δ / 8) (d / 2)) (min (p' 2) (1 - p' 2) / 2),
      min_le_left (p' 2) (1 - p' 2), min_le_right (p' 2) (1 - p' 2), hp'.1, hp'.2]
  have hc0 : 0 < 4 * ε / δ := by positivity
  obtain ⟨R', hR', hshrink'⟩ := hξ.exists_shrunk hc0
    (by rw [div_le_iff₀ hδ]; linarith) T
  set K₂ := pushFramedPoint (extendById φ G) '' K ∪ R
  have haway : ∀ x ∈ pushFramedPoint (extendById χ H) '' K₂,
      2 * ε ≤ |x.1 0 - p' 0| ∨ 2 * ε ≤ |x.1 2 - p' 2| := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · -- points outside the large box stay
      have hout : y.1 ∉ χ '' modelBox :=
        disjoint_left.1 hm₁.disjoint (mem_image_of_mem Prod.fst hy)
      have hfix : (pushFramedPoint (extendById χ H) y).1 = y.1 :=
        extendById_of_notMem hχ.isOpenEmbedding (g := fun _ => H) (C := modelBox)
          (fun _ => hHout) (s := 0) hout
      rw [hfix, slabBoxPoint_zero, slabBoxPoint_two]
      have := havoid y (hm₁.framedPoints_eq ▸ Or.inl hy)
      simp only [v] at this ⊢
      simp [mul_div_cancel₀ _ hδ.ne'] at this ⊢
      exact this.imp hεd.trans hεd.trans
    · -- the rays of the first shrinking stay in the plane of the box
      obtain ⟨q, hq, hq2, hqnot, hqy⟩ := hR y hy
      have hqb := mem_closedBall_zero_iff.1 (modelBox_subset_closedBall hq)
      have hHq : H q ∈ closedBall (0 : E) 2 := by
        rw [mem_closedBall_zero_iff]
        linarith [norm_le_norm_add_norm_sub' (H q) q, (hHv q).1, hv.trans_le (min_le_right r _)]
      show 2 * ε ≤ |extendById χ H y.1 0 - _| ∨ 2 * ε ≤ |extendById χ H y.1 2 - _|
      rw [← hqy, extendById_apply hχ.isOpenEmbedding.injective, hbox hHq]
      simp only [p', slabBoxPoint_zero, slabBoxPoint_two]
      by_contra! hlt
      set z := H q - v with hz
      have hz2 : z 2 = 0 := by simp [hz, (hHv q).2, hq2, v]
      have hzb : ∀ i, |z i| < 1 / 4 := by
        intro i
        fin_cases i
        · have := hlt.1
          rw [show p 0 + δ * H q 0 - (p 0 + δ * v 0) = δ * z 0 by simp [hz]; ring, abs_mul,
            abs_of_pos hδ] at this
          show |z 0| < _
          nlinarith
        · have := hlt.2
          rw [show p 2 + δ * H q 1 - (p 2 + δ * v 1) = δ * z 1 by simp [hz]; ring, abs_mul,
            abs_of_pos hδ] at this
          show |z 1| < _
          nlinarith
        · show |z 2| < _
          simp [hz2]
      have hzn : z ∈ closedBall (0 : E) (1 / 2) := by
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg z, Skein.FrameParity.sq_norm_eq z, sq_abs (z 0), sq_abs (z 1),
          hzb 0, hzb 1, abs_nonneg (z 0), abs_nonneg (z 1), hz2]
      refine hqnot ⟨(4 : ℝ) • z, fun i => ?_, ?_⟩
      · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        linarith [hzb i]
      · have : H z = H q := by rw [hHin z hzn, hz, sub_add_cancel]
        simp [smul_smul, hHinj this]
  refine ⟨p', ε, pushFramedPoint (extendById χ H) '' K₂ ∪ R', hε, hεp.1, hεp.2, ?_, ?_,
    fun {n m a l e γ W S} hS hb hm => ?_⟩
  · rintro x (hx | hx)
    · exact (haway x hx).imp (fun h => by linarith) fun h => by linarith
    · obtain ⟨q, hq, hq2, hqnot, hqx⟩ := hR' x hx
      rw [← hqx, hξbox q hq, slabBoxPoint_zero, slabBoxPoint_two, add_sub_cancel_left,
        add_sub_cancel_left]
      by_contra! hlt
      refine hqnot ⟨(4 * ε / δ)⁻¹ • q, fun i => ?_, smul_inv_smul₀ hc0.ne' q⟩
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc0),
        inv_mul_lt_iff₀ hc0, mul_one, lt_div_iff₀ hδ]
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < δ / 4 by linarith)] at hlt
      fin_cases i
      · show |q 0| * δ < _
        linarith [hlt.1]
      · show |q 1| * δ < _
        linarith [hlt.2]
      · show |q 2| * δ < _
        simp [hq2, hε]
  · rintro x (hx | hx) h0 h2
    · rcases haway x hx with h | h
      exacts [absurd h h0.not_ge, absurd h h2.not_ge]
    · obtain ⟨q, hq, hq2, -, hqx⟩ := hR' x hx
      rw [← hqx, hξbox q hq, slabBoxPoint_one, hq2, mul_zero, sub_zero]
  · obtain ⟨γa, Wa, hba, hha, hma⟩ :=
      hm.exists_comp (hφ.contDiff.differentiable (by simp)) hφ hG hb
    rw [hψ] at hma
    obtain ⟨γb, Wb, hbb, hhb, hmb⟩ := hshrink hS hba hma
    obtain ⟨γc, Wc, hbc, hhc, hmc⟩ :=
      hmb.exists_comp ((hχ.comp_smul (by norm_num)).contDiff.differentiable (by simp)) hχ hH hbb
    rw [hψ'] at hmc
    obtain ⟨γd, Wd, hbd, hhd, hmd⟩ := hshrink' hS hbc hmc
    refine ⟨γd, Wd, hbd, ((hha.trans hhb).trans hhc).trans hhd,
      hmd.congr fun q hq => ?_⟩
    show ξ _ = _
    rw [hξbox _ fun i => ?_]
    · ext j
      fin_cases j <;> simp [slabBoxPoint] <;> field_simp
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
      have : 4 * ε / δ ≤ 1 := by rw [div_le_one hδ]; linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) this).trans_lt (hq i)

end Canon
