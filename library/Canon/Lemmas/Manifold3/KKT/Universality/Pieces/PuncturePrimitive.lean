/-
Closed one-forms near a puncture of a three-manifold are exact.
-/
import Canon.Lemmas.Manifold.Propagator.Retraction
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Closed one-forms at a puncture

A ball of `ℝ³` without its centre is the union of its two parts off the halves of the vertical
axis.  Both are star-shaped and they meet in a connected set, so closed one-forms on it are exact.

## Main results

* `Manifold.exists_primitive_near_puncture`: the primitive, cut off outside a neighbourhood.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M]

/-- A closed one-form on a set with star-shaped coordinates is exact there. -/
theorem exists_primitive_of_starConvex {a : M} {S : Set 𝔼} (hSo : IsOpen S)
    (hS : S ⊆ (extChartAt (𝓡 3) a).target) {c : 𝔼} (hc : StarConvex ℝ c S)
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn (𝓡 3) ((extChartAt (𝓡 3) a).symm '' S) ν)
    (hd : ∀ x ∈ (extChartAt (𝓡 3) a).symm '' S, extDeriv (𝓡 3) ν x = 0) :
    ∃ g : M → ℝ, (∀ y ∈ (extChartAt (𝓡 3) a).symm '' S, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      ∀ y ∈ (extChartAt (𝓡 3) a).symm '' S, extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y = ν y := by
  set φ := extChartAt (𝓡 3) a
  set O := φ.symm '' S
  have hO : O = φ.source ∩ φ ⁻¹' S :=
    φ.symm_image_eq_source_inter_preimage hS
  have hOo : IsOpen O := hO ▸
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) hSo
  let G : M × ℝ → M := fun p => φ.symm (c + Real.smoothTransition p.2 • (φ p.1 - c))
  have hkey : ∀ x ∈ O, ∀ t : ℝ, c + Real.smoothTransition t • (φ x - c) ∈ S := by
    intro x hx t
    rw [hO] at hx
    exact hc.add_smul_sub_mem hx.2 (Real.smoothTransition.nonneg t)
      (Real.smoothTransition.le_one t)
  have hG : ∀ x ∈ O, ∀ t : ℝ, G (x, t) ∈ O ∧
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ G (x, t) := fun x hx t => by
    refine ⟨mem_image_of_mem _ (hkey x hx t), ?_⟩
    have hsrc : x ∈ φ.source := (hO ▸ hx).1
    have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, 𝔼) ∞ φ x :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 3)]; exact hsrc)
    have h1 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Real.smoothTransition p.2) (x, t) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt.comp _
        contMDiffAt_snd
    have h2 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, 𝔼) ∞
        (fun p : M × ℝ => c + Real.smoothTransition p.2 • (φ p.1 - c)) (x, t) :=
      contMDiffAt_const.add (h1.smul ((hφ.comp _ contMDiffAt_fst).sub contMDiffAt_const))
    exact ((contMDiffOn_extChartAt_symm a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds (hS (hkey x hx t)))).comp (f := fun p : M × ℝ => c + Real.smoothTransition p.2 • (φ p.1 - c)) (x, t) h2
  have h1 : ∀ x ∈ O, G (x, 1) = x := fun x hx => by
    simp only [G, Real.smoothTransition.one, one_smul, add_sub_cancel]
    exact φ.left_inv (hO ▸ hx).1
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_of_const hOo hG h1 (a := φ.symm c)
    (fun x _ => by simp [G]) hν hd
  refine ⟨fun y => ζ y ![], fun y hy => hζ.contMDiffAt_apply hOo hy, fun y hy => ?_⟩
  exact (congrArg (fun z => extDeriv (𝓡 3) z y) (eq_constOfIsEmpty_apply ζ).symm).trans (hζd y hy)

/-- The ball without the ray from its centre in the direction `d` is star-shaped about a point of
the opposite ray. -/
theorem starConvex_ball_sdiff_ray {z d : 𝔼} {ρ s₀ : ℝ} (hd : d ≠ 0) (hs : s₀ < 0)
    (hsρ : z + s₀ • d ∈ ball z ρ) :
    StarConvex ℝ (z + s₀ • d) (ball z ρ \ {y | ∃ r : ℝ, 0 ≤ r ∧ y = z + r • d}) := by
  intro y hy α β hα hβ hαβ
  refine ⟨(convex_ball z ρ) hsρ hy.1 hα hβ hαβ, ?_⟩
  rintro ⟨r, hr, he⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ0
  · rw [add_zero] at hαβ
    subst hαβ
    rw [zero_smul, add_zero, one_smul, add_right_inj] at he
    have := smul_left_injective ℝ hd he
    linarith
  · refine hy.2 ⟨(r - α * s₀) / β, div_nonneg ?_ hβ, ?_⟩
    · nlinarith
    · have h2 : β • (y - z) = (r - α * s₀) • d := by
        have hz : (α • z + β • z : 𝔼) = z := by rw [← add_smul, hαβ, one_smul]
        rw [smul_sub, sub_smul, mul_smul, eq_sub_iff_add_eq]
        calc β • y - β • z + α • s₀ • d
            = α • (z + s₀ • d) + β • y - (α • z + β • z) := by rw [smul_add]; abel
          _ = r • d := by rw [he, hz, add_sub_cancel_left]
      have h3 : y - z = ((r - α * s₀) / β) • d := by
        rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hβ0.ne', one_smul]
      rw [← h3, add_sub_cancel]

/-- A ball without a diameter is connected. -/
theorem isPreconnected_ball_sdiff_line (z d : 𝔼) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (ball z ρ \ {y | ∃ r : ℝ, y = z + r • d}) := by
  have hcodim : 1 < Module.rank ℝ (𝔼 ⧸ (ℝ ∙ d)) := by
    rw [← finrank_eq_rank, ← Nat.cast_one, Nat.cast_lt]
    have h1 := Submodule.finrank_quotient_add_finrank (ℝ ∙ d)
    have h2 : finrank ℝ (ℝ ∙ d) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({d} : Set 𝔼)
      simpa using this
    rw [finrank_euclideanSpace_fin] at h1
    omega
  have hc := (isPathConnected_compl_of_one_lt_codim hcodim).isConnected.isPreconnected
  set g : 𝔼 → 𝔼 := fun y => z + (ρ / √(1 + ‖y‖ ^ 2)) • y with hg
  have hcont : Continuous g :=
    continuous_const.add ((continuous_const.div
      (show Continuous fun y : 𝔼 => √(1 + ‖y‖ ^ 2) by fun_prop) fun y => (by positivity)).smul
      continuous_id)
  convert hc.image g hcont.continuousOn
  ext w
  constructor
  · rintro ⟨hw, hwl⟩
    rw [mem_ball, dist_eq_norm] at hw
    have hpos : 0 < ρ ^ 2 - ‖w - z‖ ^ 2 := by nlinarith [norm_nonneg (w - z)]
    refine ⟨(√(ρ ^ 2 - ‖w - z‖ ^ 2))⁻¹ • (w - z), fun hm => hwl ?_, ?_⟩
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hm
      refine ⟨√(ρ ^ 2 - ‖w - z‖ ^ 2) * r, ?_⟩
      rw [mul_smul, hr, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_smul,
        add_sub_cancel]
    · have hn : 1 + ‖(√(ρ ^ 2 - ‖w - z‖ ^ 2))⁻¹ • (w - z)‖ ^ 2 =
          ρ ^ 2 / (ρ ^ 2 - ‖w - z‖ ^ 2) := by
        rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
        field_simp
        ring
      simp only [hg, hn, Real.sqrt_div' _ hpos.le, Real.sqrt_sq hρ.le, smul_smul]
      rw [div_div_eq_mul_div, mul_div_assoc, mul_assoc, mul_comm (√_ / ρ), ← mul_assoc,
        show ρ * (√(ρ ^ 2 - ‖w - z‖ ^ 2))⁻¹ * (√(ρ ^ 2 - ‖w - z‖ ^ 2) / ρ) = 1 by
          field_simp, one_smul, add_sub_cancel]
  · rintro ⟨y, hy, rfl⟩
    have hs : 0 < √(1 + ‖y‖ ^ 2) := by positivity
    refine ⟨?_, ?_⟩
    · have hlt : ‖y‖ < √(1 + ‖y‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
      rw [mem_ball, dist_eq_norm, hg, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hs]
      gcongr
    · rintro ⟨r, hr⟩
      refine hy (Submodule.mem_span_singleton.2 ⟨(√(1 + ‖y‖ ^ 2) / ρ) * r, ?_⟩)
      rw [mul_smul, ← add_left_cancel hr, smul_smul,
        show √(1 + ‖y‖ ^ 2) / ρ * (ρ / √(1 + ‖y‖ ^ 2)) = 1 by field_simp, one_smul]

open Classical in
/-- A closed one-form near a puncture is, closer to it, the differential of a function which is
smooth off the puncture and vanishes outside the neighbourhood. -/
theorem exists_primitive_near_puncture [T2Space M] {a : M} {W : Set M} (hW : IsOpen W)
    (haW : a ∈ W) {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn (𝓡 3) (W \ {a}) ν) (hd : ∀ x ∈ W \ {a}, extDeriv (𝓡 3) ν x = 0) :
    ∃ f : M → ℝ, (∀ y ≠ a, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) ∧
      (∃ C ⊆ W, IsClosed C ∧ ∀ y ∉ C, f y = 0) ∧
      ∀ᶠ y in 𝓝 a, y ≠ a → extDeriv (𝓡 3) (zeroForm (𝓡 3) f) y = ν y := by
  set φ := extChartAt (𝓡 3) a
  set z := φ a with hz
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1
    ((continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) hW) z
    ⟨mem_extChartAt_target a, by simpa [φ, hz] using haW⟩
  set d : 𝔼 := (ρ / 2) • EuclideanSpace.single 2 1 with hdd
  have hd0 : d ≠ 0 := by simp [hdd, hρ.ne']
  have hdn : ‖d‖ < ρ := by
    simp [hdd, norm_smul, abs_of_pos hρ]; linarith
  let S : 𝔼 → Set 𝔼 := fun e => ball z ρ \ {y | ∃ r : ℝ, 0 ≤ r ∧ y = z + r • e}
  have hray : ∀ e : 𝔼, e ≠ 0 → IsClosed {y : 𝔼 | ∃ r : ℝ, 0 ≤ r ∧ y = z + r • e} := by
    intro e he
    have h : Topology.IsClosedEmbedding fun r : ℝ => z + r • e :=
      (Homeomorph.addLeft z).isClosedEmbedding.comp (isClosedEmbedding_smul_left he)
    convert h.isClosedMap _ (isClosed_Ici (a := (0 : ℝ))) using 1
    ext y
    simp [eq_comm]
  have hSo : ∀ e : 𝔼, e ≠ 0 → IsOpen (S e) := fun e he => isOpen_ball.sdiff (hray e he)
  have hsub : ∀ e, e ≠ 0 → φ.symm '' S e ⊆ W \ {a} := by
    rintro e he _ ⟨y, hy, rfl⟩
    refine ⟨(hρt hy.1).2, fun h => hy.2 ⟨0, le_rfl, ?_⟩⟩
    rw [zero_smul, add_zero, hz, ← show φ.symm y = a from h, φ.right_inv (hρt hy.1).1]
  have hcentre : ∀ e : 𝔼, ‖e‖ < ρ → z + (-1 : ℝ) • e ∈ ball z ρ := fun e he => by
    simpa [mem_ball, dist_eq_norm] using he
  have hex : ∀ e : 𝔼, e ≠ 0 → ‖e‖ < ρ → ∃ g : M → ℝ,
      (∀ y ∈ φ.symm '' S e, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
        ∀ y ∈ φ.symm '' S e, extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y = ν y := fun e he hen =>
    exists_primitive_of_starConvex (hSo e he) (fun y hy => (hρt hy.1).1)
      (starConvex_ball_sdiff_ray he (by norm_num) (hcentre e hen))
      (hν.mono (hsub e he)) fun x hx => hd x (hsub e he hx)
  obtain ⟨g, hg, hgd⟩ := hex d hd0 hdn
  obtain ⟨h, hh, hhd⟩ := hex (-d) (neg_ne_zero.2 hd0) (by rwa [norm_neg])
  set A := φ.symm '' S d
  set B := φ.symm '' S (-d)
  have himo : ∀ e : 𝔼, e ≠ 0 → IsOpen (φ.symm '' S e) := fun e he => by
    rw [φ.symm_image_eq_source_inter_preimage fun y hy => (hρt hy.1).1]
    exact (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) (hSo e he)
  have hAB : A ∩ B = φ.symm '' (ball z ρ \ {y | ∃ r : ℝ, y = z + r • d}) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, y', hy', he⟩
      obtain rfl : y' = y := by
        have := congrArg φ he
        rwa [φ.right_inv (hρt hy.1).1, φ.right_inv (hρt hy'.1).1] at this
      refine ⟨y', ⟨hy.1, ?_⟩, rfl⟩
      rintro ⟨r, hr⟩
      rcases le_total 0 r with h0 | h0
      · exact hy.2 ⟨r, h0, hr⟩
      · exact hy'.2 ⟨-r, neg_nonneg.2 h0, by rw [hr]; simp⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨⟨y, ⟨hy, fun ⟨r, _, h⟩ => hy' ⟨r, h⟩⟩, rfl⟩,
        ⟨y, ⟨hy, fun ⟨r, _, h⟩ => hy' ⟨-r, by rw [h]; simp⟩⟩, rfl⟩⟩
  have hABp : IsPreconnected (A ∩ B) := by
    rw [hAB]
    exact (isPreconnected_ball_sdiff_line z d hρ).image _
      ((continuousOn_extChartAt_symm a).mono fun y hy => (hρt hy.1).1)
  have hAo : IsOpen A := himo d hd0
  have hBo : IsOpen B := himo (-d) (neg_ne_zero.2 hd0)
  have hgh : IsSmoothFormOn (𝓡 3) (A ∩ B) (zeroForm (𝓡 3) g - zeroForm (𝓡 3) h) :=
    ((isSmoothFormOn_zeroForm hg).mono inter_subset_left).sub
      ((isSmoothFormOn_zeroForm hh).mono inter_subset_right)
  have hgh0 : ∀ x ∈ A ∩ B,
      extDeriv (𝓡 3) (zeroForm (𝓡 3) g - zeroForm (𝓡 3) h) x = 0 := fun x hx => by
    rw [((isSmoothFormOn_zeroForm hg).mono inter_subset_left).extDeriv_sub
      ((isSmoothFormOn_zeroForm hh).mono inter_subset_right) hx, hgd x hx.1, hhd x hx.2, sub_self]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ A ∩ B, g x = h x + C := by
    rcases (A ∩ B).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => by simp [he] at hx⟩
    · refine ⟨g x₀ - h x₀, fun x hx => ?_⟩
      have he := hgh.eq_of_isPreconnected (hAo.inter hBo) hABp hgh0 hx hx₀
      simp [zeroForm] at he
      linarith
  let k : M → ℝ := fun x => if x ∈ A then g x else h x + C
  have hkB : ∀ x ∈ B, k x = h x + C := fun x hx => by
    by_cases hA : x ∈ A
    · simp only [k, if_pos hA]; exact hC x ⟨hA, hx⟩
    · simp only [k, if_neg hA]
  have hk : ∀ x ∈ A ∪ B, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ k x ∧
      extDeriv (𝓡 3) (zeroForm (𝓡 3) k) x = ν x := by
    rintro x (hx | hx)
    · have he : k =ᶠ[𝓝 x] g := eventually_of_mem (hAo.mem_nhds hx) fun y hy => if_pos hy
      refine ⟨(hg x hx).congr_of_eventuallyEq he, ?_⟩
      rw [extDeriv_congr_of_eventuallyEq (he.mono fun y hy => show zeroForm (𝓡 3) k y =
        zeroForm (𝓡 3) g y by simp only [zeroForm, hy]), hgd x hx]
    · have he : k =ᶠ[𝓝 x] fun y => h y + C := eventually_of_mem (hBo.mem_nhds hx) hkB
      refine ⟨((hh x hx).add contMDiffAt_const).congr_of_eventuallyEq he, ?_⟩
      have hev : ∀ᶠ y in 𝓝 x,
          zeroForm (𝓡 3) k y =
          (zeroForm (𝓡 3) h + zeroForm (𝓡 3) (fun _ : M => C) :
            (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ) y :=
        he.mono fun y hy => by
          rw [Pi.add_apply]
          refine ContinuousAlternatingMap.ext fun v => ?_
          rw [ContinuousAlternatingMap.add_apply]
          exact hy
      rw [extDeriv_congr_of_eventuallyEq hev, (isSmoothFormOn_zeroForm hh).extDeriv_add
        (isSmoothFormOn_zeroForm fun _ _ => contMDiffAt_const) hx, hhd x hx]
      show ν x + extDeriv (𝓡 3) (zeroForm (𝓡 3) fun _ : M => C) x = ν x
      rw [show extDeriv (𝓡 3) (zeroForm (𝓡 3) fun _ : M => C) = 0 from
        extDeriv_constOfIsEmpty_const C, Pi.zero_apply, add_zero]
  have hcover : φ.symm '' ball z ρ ⊆ A ∪ B ∪ {a} := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hA : ∃ r : ℝ, 0 ≤ r ∧ y = z + r • d
    · by_cases hB : ∃ r : ℝ, 0 ≤ r ∧ y = z + r • -d
      · obtain ⟨r, hr, rfl⟩ := hA
        obtain ⟨r', hr', he⟩ := hB
        rw [add_right_inj, smul_neg, ← neg_smul] at he
        obtain rfl : r = 0 := by linarith [smul_left_injective ℝ hd0 he]
        right
        simp [φ, hz]
      · exact Or.inl (Or.inr ⟨y, ⟨hy, hB⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨y, ⟨hy, hA⟩, rfl⟩)
  have hBall : φ.symm '' ball z ρ ∈ 𝓝 a := by
    rw [φ.symm_image_eq_source_inter_preimage fun y hy => (hρt hy).1]
    exact ((continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source a, mem_ball_self hρ⟩
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) a).mem_iff.1 hBall
  refine ⟨fun x => χ x * k x, fun y hy => ?_, ⟨tsupport χ, ?_, isClosed_tsupport _,
    fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]⟩, ?_⟩
  · by_cases hyt : y ∈ tsupport χ
    · exact χ.contMDiffAt.smul (hk y ((hcover (hχ hyt)).resolve_right hy)).1
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hyt] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := hχ hy
    exact (hρt hw).2
  · filter_upwards [χ.eventuallyEq_one.eventuallyEq_nhds, hBall] with y hy hyb hya
    have he : ∀ᶠ x in 𝓝 y, zeroForm (𝓡 3) (fun x => χ x * k x) x = zeroForm (𝓡 3) k x :=
      hy.mono fun x hx => by simp [zeroForm, hx]
    rw [extDeriv_congr_of_eventuallyEq he, (hk y ((hcover hyb).resolve_right hya)).2]

end Manifold

end
