import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Ends
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Interpolation

/-!
# The change of charts along a branch

Between linear charts at the ends of a branch the change of charts is determined along the rays
by its values on a slice at the common point.

## Main results

* `LinearZeroFlow.IsBranchCharts.exists_sliceData`: the slice and the formula along the rays.
-/

noncomputable section

open Set Filter Metric Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

namespace LinearZeroFlow.IsBranchCharts

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q : M.carrier}
  {e f : OpenPartialHomeomorph M.carrier Space}

/-- The slice at the common point, and the change of charts along the rays through it. -/
theorem exists_sliceData (hc : IsBranchCharts H p q e f) :
    ∃ g k B W, IsSliceData g k B W ∧ ∀ y : Space, y 0 ∈ Icc (1 / 3 : ℝ) 3 →
      (y 0)⁻¹ • perp y ∈ W → perp (k ((y 0)⁻¹ • perp y)) = k ((y 0)⁻¹ • perp y) ∧
        e.symm y ∈ f.source ∧ f (e.symm y) =
          EuclideanSpace.single 0 (g ((y 0)⁻¹ • perp y) / y 0) +
            y 0 • k ((y 0)⁻¹ • perp y) := by
  obtain ⟨he, hf, hebox, hfbox, hcommon⟩ := hc
  have he1 : (EuclideanSpace.single 0 (1 : ℝ) : Space) ∈ e.target :=
    hebox (single_mem_coordBox (by norm_num))
  set y₀ := e.symm (EuclideanSpace.single 0 1)
  have hy₀f : y₀ ∈ f.source := by
    rw [hcommon]; exact f.map_target (hfbox (single_mem_coordBox (by norm_num)))
  have hfy₀ : f y₀ = EuclideanSpace.single 0 1 := by
    rw [hcommon, f.right_inv (hfbox (single_mem_coordBox (by norm_num)))]
  -- the slice
  set T : Space → Space := f ∘ e.symm
  set O : Set Space := (e.symm.trans f).source
  have hTc : ContDiffOn ℝ ∞ T O :=
    contMDiffOn_iff_contDiffOn.1 (((contMDiffOn_of_mem_maximalAtlas hf.mem_atlas).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he.mem_atlas).mono fun y hy => hy.1)
      fun y hy => hy.2))
  have h1O : (EuclideanSpace.single 0 (1 : ℝ) : Space) ∈ O := ⟨he1, hy₀f⟩
  set G : Space → Space := fun u => T (EuclideanSpace.single 0 1 + u)
  set g : Space → ℝ := fun u => G u 0
  set k : Space → Space := fun u => perp (G u)
  set W₀ : Set Space := (fun u => EuclideanSpace.single 0 1 + u) ⁻¹' O
  have hW₀ : IsOpen W₀ := (e.symm.trans f).open_source.preimage (by fun_prop)
  have hGc : ContDiffOn ℝ ∞ G W₀ :=
    hTc.comp (contDiff_const.add contDiff_id).contDiffOn fun u hu => hu
  set W : Set Space := W₀ ∩ G ⁻¹' {z | |z 0| < 5 / 4 ∧ ‖perp z‖ < 1} ∩ ball 0 1
  have hWo : IsOpen W := by
    refine ((hGc.continuousOn.isOpen_inter_preimage hW₀ ?_)).inter isOpen_ball
    exact (isOpen_lt (by fun_prop : Continuous fun z : Space => |z 0|) continuous_const).inter
      (isOpen_lt continuous_perp.norm continuous_const)
  have hG0 : G 0 = EuclideanSpace.single 0 1 := by
    change f (e.symm (EuclideanSpace.single 0 1 + 0)) = _
    rw [add_zero]
    exact hfy₀
  have h0W : (0 : Space) ∈ W := by
    refine ⟨⟨by simpa [W₀] using h1O, ?_⟩, mem_ball_self one_pos⟩
    simp only [mem_preimage, hG0, mem_ofPred_eq]
    constructor <;> simp <;> norm_num
  -- along each ray the change of charts is given by the slice
  have hkey : ∀ y : Space, y 0 ∈ Icc (1 / 3 : ℝ) 3 → (y 0)⁻¹ • perp y ∈ W →
      e.symm y ∈ f.source ∧ T y = EuclideanSpace.single 0 (g ((y 0)⁻¹ • perp y) / y 0) +
        y 0 • k ((y 0)⁻¹ • perp y) := by
    intro y hy hu
    set z := y 0
    set u := z⁻¹ • perp y
    have hz : 0 < z := by linarith [hy.1]
    obtain ⟨⟨hu0, hu1, hu2⟩, hu3⟩ := hu
    rw [mem_ball_zero_iff] at hu3
    set b : Space := EuclideanSpace.single 0 1 + u
    have hbu : linFlow 0 (log z) b = y := by
      rw [show linFlow 0 (log z) b = z • b by
        ext l; simp [linFlow_apply, morseSign, exp_log hz]]
      simp [b, u, smul_smul, hz.ne', z, smul_single_add_perp]
    have hperpu : perp u = u := by simp [u, perp_smul]
    have hu00 : u 0 = 0 := by rw [← hperpu]; exact perp_apply_zero u
    have hul : ∀ l, |u l| ≤ 1 := fun l => (PiLp.norm_apply_le u l).trans hu3.le
    have hbbox : b ∈ coordBox 4 := fun l => by
      fin_cases l <;> simp [b, hu00] <;>
        linarith [hul 1, hul 2]
    have hybox : y ∈ coordBox 4 := fun l => by
      have hyl : y = z • b := by rw [← hbu]; ext m; simp [linFlow_apply, morseSign, exp_log hz]
      rw [hyl, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hz]
      have : |b l| ≤ 1 := by
        fin_cases l <;> simp [b, hu00] <;> linarith [hul 1, hul 2]
      nlinarith [hy.2, abs_nonneg (b l)]
    have hmem : linFlow 1 (log z) (T b) ∈ coordBox 4 := fun l => by
      rw [linFlow_one_eq, exp_neg, exp_log hz]
      by_cases hl : l = 0
      · rw [hl, single_add_apply_zero, abs_mul, abs_inv, abs_of_pos hz]
        have : z⁻¹ ≤ 3 := by rw [inv_le_comm₀ hz (by norm_num)]; linarith [hy.1]
        nlinarith [show |T b 0| < 5 / 4 from hu1, abs_nonneg (T b 0), inv_pos.2 hz]
      · have hl' : |perp (T b) l| ≤ 1 := (PiLp.norm_apply_le _ l).trans hu2.le
        simp [hl, abs_mul, abs_of_pos hz]
        nlinarith [hy.2, abs_nonneg (perp (T b) l)]
    have hbsrc : e.symm b ∈ f.source := hu0.2
    have hbox : T b ∈ coordBox 4 := fun l => by
      by_cases hl : l = 0
      · rw [hl]; linarith [show |T b 0| < 5 / 4 from hu1]
      · have : T b l = perp (T b) l := by simp [perp, hl]
        rw [this]
        exact ((PiLp.norm_apply_le _ l).trans hu2.le).trans (by norm_num)
    have h1 := he.flow_symm H.isFlow H.contMDiff_field hebox hbbox (hbu.symm ▸ hybox :
      linFlow 0 (log z) b ∈ coordBox 4)
    have h2 := hf.flow_eq H.isFlow H.contMDiff_field hfbox hbsrc hbox hmem
    rw [h1, hbu] at h2
    refine ⟨h2.symm ▸ f.map_target (hfbox hmem), ?_⟩
    change f (e.symm y) = _
    rw [h2, f.right_inv (hfbox (show linFlow 1 (log z) (f (e.symm b)) ∈ coordBox 4 from hmem)),
      linFlow_one_eq, exp_neg, exp_log hz, ← div_eq_inv_mul]
    rfl
  set B : Space →L[ℝ] Space := perpMap.comp (fderiv ℝ G 0)
  have hGd : HasFDerivAt G (fderiv ℝ G 0) 0 :=
    ((hGc.contDiffAt (hW₀.mem_nhds (h0W.1.1))).differentiableAt (by simp)).hasFDerivAt
  have hTd : HasFDerivAt T (fderiv ℝ G 0) (EuclideanSpace.single 0 1) := by
    have h := HasFDerivAt.comp (g := G) (EuclideanSpace.single 0 1 : Space)
      (by rw [id, sub_self]; exact hGd)
      ((hasFDerivAt_id (EuclideanSpace.single 0 (1 : ℝ) : Space)).sub_const
        (EuclideanSpace.single 0 (1 : ℝ) : Space))
    simpa [G, Function.comp_def] using h
  have hBinj : ∀ v, perp v = v → perp (B v) = 0 → v = 0 := by
    intro v hv hBv
    set D := fderiv ℝ G 0
    have hDbij : Function.Bijective D := by
      have h := OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
        (e := e.symm.trans f) (x := (EuclideanSpace.single 0 (1 : ℝ) : Space))
        (he.mdifferentiable.symm.trans hf.mdifferentiable) h1O
      rwa [mfderiv_eq_fderiv, show (⇑(e.symm.trans f) : Space → Space) = T from rfl,
        hTd.fderiv] at h
    have hDe : D (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := by
      have h1 := hTd.comp_hasDerivAt_of_eq (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
        (by simp)
      have hev : (T ∘ fun s : ℝ => id s • EuclideanSpace.single 0 1) =ᶠ[𝓝 1]
          fun s : ℝ => s⁻¹ • EuclideanSpace.single 0 1 := by
        filter_upwards [Icc_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)]
          with s hs
        have := (hkey (EuclideanSpace.single 0 s) (by simpa using hs) (by simpa using h0W)).2
        simpa [g, k, hG0, smul_single_one] using this
      have h2 := ((hasDerivAt_inv (one_ne_zero (α := ℝ))).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).congr_of_eventuallyEq hev
      simpa using h1.unique h2
    have hz : D v = D v 0 • EuclideanSpace.single 0 1 := by
      have h0 : perp (D v) = 0 := by simpa [B] using hBv
      simpa [h0] using (smul_single_add_perp (D v)).symm
    have hv' : v = -(D v 0) • EuclideanSpace.single 0 1 :=
      hDbij.1 (by rw [map_smul, hDe, neg_smul, smul_neg, neg_neg]; exact hz)
    rw [← hv, hv', perp_smul, perp_single, smul_zero]
  have hS : IsSliceData g k B W :=
    { isOpen := hWo
      zero_mem := h0W
      contDiffOn_axial := (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
        (n := ∞)).comp_contDiffOn hGc).mono (inter_subset_left.trans inter_subset_left)
      contDiffOn_transversal := (perpMap.contDiff.comp_contDiffOn hGc).mono
        (inter_subset_left.trans inter_subset_left)
      axial_zero := by simp [g, hG0]
      transversal_zero := by simp [k, hG0]
      hasFDerivAt_transversal := perpMap.hasFDerivAt.comp (0 : Space) hGd
      injective_of_perp := hBinj }
  exact ⟨g, k, B, W, hS, fun y hy hu => ⟨perp_perp _, hkey y hy hu⟩⟩

end LinearZeroFlow.IsBranchCharts

end Canon
