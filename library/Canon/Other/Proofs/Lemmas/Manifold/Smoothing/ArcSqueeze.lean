import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Squeeze
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Straightening a 1-handle by a bounded homeomorphism

Let `h` be an open embedding of space that is regular at the end of the 1-handle and `g` a
homeomorphism of space that moves points a bounded distance, is the identity at the ends of a slab
and makes `h ∘ g` regular along the core. Squeezing `g` into a very wide cylinder about the core
makes its support compact; on a given ball the squeeze is then so close to the identity that a
diffeomorphism of compact support undoes it, so that `h` is straightened.

## Main results

* `Canon.Smoothing.exists_diffeomorph_eq_expand`: on a given ball the expansion of a wide enough
  cylinder is a diffeomorphism of compact support.
* `Canon.Smoothing.exists_straightened_of_bounded`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The length of a point is at most the sum of those of its height and its side. -/
theorem norm_le_abs_add_norm_planeProj (x : E3) : ‖x‖ ≤ |x 0| + ‖Cone.planeProj x‖ := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 + ‖Cone.planeProj x‖ ^ 2 := by
    simp [Cone.planeProj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (Cone.planeProj x), abs_nonneg (x 0)]

/-- The points of the core of the 1-handle lie over the origin. -/
theorem planeProj_eq_zero_of_mem_handleCore {x : E3} (hx : x ∈ handleCore 1) :
    Cone.planeProj x = 0 := by
  ext i
  fin_cases i <;> simp [Cone.planeProj_apply, hx 1 (by simp), hx 2 (by simp)]

/-- On a given ball the expansion of a wide enough cylinder is a diffeomorphism of compact
support, the identity on the axis. -/
theorem exists_diffeomorph_eq_expand {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Q : E3 →L[ℝ] W) (R : ℝ) :
    ∃ (ε : ℝ) (B : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (M : ℝ), 0 < ε ∧
      closedBall 0 R ⊆ slab (ε • Q) ∧ (∀ x, ‖x‖ ≤ R → B x = expand (ε • Q) x) ∧
      (∀ x, M ≤ ‖x‖ → B x = x) ∧ ∀ x, Q x = 0 → B x = x := by
  let χ : ContDiffBump (0 : E3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let f : ℝ × E3 → E3 := fun q => χ q.2 • ((√(1 - q.1 * ‖Q q.2‖ ^ 2))⁻¹ - 1) • q.2
  let Ω : Set (ℝ × E3) := {q | q.1 * ‖Q q.2‖ ^ 2 < 1}
  have hΩ : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
  have hq : ContDiff ℝ ∞ fun q : ℝ × E3 => 1 - q.1 * ‖Q q.2‖ ^ 2 :=
    contDiff_const.sub (contDiff_fst.mul ((Q.contDiff.norm_sq ℝ).comp contDiff_snd))
  have hf : ContDiffOn ℝ ∞ f Ω := fun q hq' => by
    have hpos : 0 < 1 - q.1 * ‖Q q.2‖ ^ 2 := sub_pos.2 hq'
    exact (((χ.contDiff.comp contDiff_snd).contDiffAt).smul
      ((((hq.contDiffAt.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').sub contDiffAt_const).smul
        contDiffAt_snd)).contDiffWithinAt
  set K := closedBall (0 : E3) (|R| + 2) with hK
  have hnear : ∀ x ∈ K, ∀ᶠ q in 𝓝 ((0 : ℝ), x),
      q ∈ Ω ∧ ‖(fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E3)‖ < 1 / 2 := by
    intro x _
    have hx : ((0 : ℝ), x) ∈ Ω := by simp [Ω]
    have h0 : (fderiv ℝ f (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3) = 0 := by
      have h1 := ((hf.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E3 => f (0, y))
          ((fderiv ℝ f (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) x :=
        h1.comp x (hasFDerivAt_prodMk_right 0 x)
      exact h2.unique ((hasFDerivAt_const (0 : E3) x).congr_of_eventuallyEq
        (.of_forall fun y => by simp [f]))
    have hc : ContinuousAt
        (fun q => ‖(fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E3)‖) (0, x) :=
      (((hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).continuousAt
        (hΩ.mem_nhds hx)).clm_comp continuousAt_const).norm
    exact (Filter.eventually_mem_set.2 (hΩ.mem_nhds hx)).and
      (hc.eventually_lt_const
        (show ‖(fderiv ℝ f (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3)‖ < 1 / 2 by
        rw [h0, norm_zero]; norm_num))
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_closedBall (0 : E3) (|R| + 2)).eventually_forall_of_forall_eventually
      (P := fun s y => (s, y) ∈ Ω ∧
        ‖(fderiv ℝ f (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3)‖ < 1 / 2)
      (x₀ := (0 : ℝ)) hnear)
  set ε := √(δ / 2) with hε
  have hs : ∀ y ∈ K, (ε ^ 2, y) ∈ Ω ∧
      ‖(fderiv ℝ f (ε ^ 2, y)).comp (ContinuousLinearMap.inr ℝ ℝ E3)‖ < 1 / 2 :=
    hδK (by rw [hε, Real.sq_sqrt (by positivity), Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hδ)]; linarith)
  let X : E3 → E3 := fun y => f (ε ^ 2, y)
  have hX0 : ∀ y, |R| + 2 ≤ ‖y‖ → X y = 0 := fun y hy => by
    show χ y • _ = 0
    rw [χ.zero_of_le_dist (by simpa [χ] using hy), zero_smul]
  have hloc : ∀ y ∉ K, X =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
    eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hy) fun z hz =>
      hX0 z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  have hXd : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ K
    · exact (hf.contDiffAt (hΩ.mem_nhds (hs y hy).1)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc y hy)
  have hsmall : ∀ y, ‖fderiv ℝ X y‖₊ ≤ 1 / 2 := fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    by_cases hy : y ∈ K
    · have h1 := ((hf.differentiableOn (by simp)).differentiableAt
        (hΩ.mem_nhds (hs y hy).1)).hasFDerivAt
      rw [show fderiv ℝ X y = _ from (h1.comp y (hasFDerivAt_prodMk_right (ε ^ 2) y)).fderiv]
      exact (hs y hy).2.le
    · simp [(hloc y hy).fderiv_eq]
  obtain ⟨T, V, hT, hV, hVT, hTV, -, hT1, -⟩ := exists_displacement_isotopy hXd hsmall
  let B : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    ⟨⟨T 1, V 1, hVT 1, hTV 1⟩, (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (hV.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩
  have hB : ∀ y, B y = y + X y := hT1
  have hQ : ∀ y : E3, ‖(ε • Q) y‖ ^ 2 = ε ^ 2 * ‖Q y‖ ^ 2 := fun y => by
    rw [smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨ε, B, |R| + 2, Real.sqrt_pos.2 (half_pos hδ), fun y hy => ?_, fun y hy => ?_,
    fun y hy => by rw [hB, hX0 y hy, add_zero], fun y hy => ?_⟩
  · have hyK : y ∈ K := closedBall_subset_closedBall (by linarith [le_abs_self R]) hy
    have h := (hs y hyK).1
    simp only [Ω, mem_ofPred_eq, ← hQ] at h
    show ‖(ε • Q) y‖ < 1
    nlinarith [norm_nonneg ((ε • Q) y)]
  · rw [hB, show X y = χ y • _ from rfl, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (by simp [χ]; linarith [le_abs_self R])), one_smul, expand, hQ, sub_smul, one_smul,
      add_sub_cancel]
  · rw [hB, show X y = χ y • _ from rfl, hy]
    simp

/-- An open embedding of space that is regular at the end of the 1-handle is straightened by a
homeomorphism that moves points a bounded distance, is the identity at the ends of a slab and
makes it regular along the core. -/
theorem exists_straightened_of_bounded {h : E3 → E3} (hh : IsOpenEmbedding h)
    (hreg : handleEnd 1 ⊆ regularSet h) (g : E3 ≃ₜ E3) {C L : ℝ} (hL : 1 ≤ L)
    (hC : ∀ x, ‖g x - x‖ ≤ C) (hend : ∀ x, L ≤ |x 0| → g x = x)
    (hg : handleCore 1 ⊆ regularSet (h ∘ g)) :
    ∃ h' : E3 → E3, IsOpenEmbedding h' ∧ range h' = range h ∧
      (∃ K : Set E3, IsCompact K ∧ EqOn h' h Kᶜ) ∧ handleCore 1 ⊆ regularSet h' := by
  obtain ⟨ε, B, M, hε, hball, hBexp, hBM, hBax⟩ :=
    exists_diffeomorph_eq_expand Cone.planeProj (C + L + 1)
  set P : E3 →L[ℝ] E2 := ε • Cone.planeProj with hP
  have hR : ∀ x, g x ≠ x → ‖x‖ ≤ (L + ε⁻¹) * shrinkFactor P x := fun x hx => by
    have h0 : |x 0| < L := not_le.1 fun h => hx (hend x h)
    have h1 : ‖Cone.planeProj x‖ = ε⁻¹ * ‖P x‖ := by
      rw [hP, smul_apply, norm_smul, Real.norm_of_nonneg hε.le, inv_mul_cancel_left₀ hε.ne']
    rw [add_mul]
    refine (norm_le_abs_add_norm_planeProj x).trans (add_le_add ?_ ?_)
    · exact h0.le.trans (le_mul_of_one_le_right (by linarith) (one_le_shrinkFactor P x))
    · exact h1.trans_le
        (mul_le_mul_of_nonneg_left (norm_map_le_shrinkFactor P x) (inv_nonneg.2 hε.le))
  set G := squeeze P g hC hR with hG
  refine ⟨h ∘ B ∘ G, hh.comp (B.toHomeomorph.isOpenEmbedding.comp G.isOpenEmbedding), ?_,
    ⟨closedBall 0 (max (L + ε⁻¹) M), isCompact_closedBall _ _, fun x hx => ?_⟩, fun z hz => ?_⟩
  · rw [range_comp, range_comp, G.surjective.range_eq, image_univ,
      show range B = univ from B.toEquiv.surjective.range_eq, image_univ]
  · rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, max_lt_iff] at hx
    show h (B (G x)) = h x
    rw [squeeze_of_lt_norm P g hC hR hx.1, hBM x hx.2.le]
  have hz0 := planeProj_eq_zero_of_mem_handleCore hz
  have hPz : P z = 0 := by rw [hP, smul_apply, hz0, smul_zero]
  have hzslab : z ∈ slab P := by simp [slab, hPz]
  have hexp : expand P z = z := by simp [expand, hPz]
  rcases lt_or_ge L |z 0| with ht | ht
  · -- at the ends the squeeze fixes the core
    have hev : (h ∘ B ∘ G) =ᶠ[𝓝 z] h ∘ B := by
      filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs).mem_nhds
          (show L < |z 0| from ht), (isOpen_slab P).mem_nhds hzslab] with x hx hxs
      have hfix : g (expand P x) = expand P x := by
        refine hend _ (le_trans (le_of_lt hx) ?_)
        show |x 0| ≤ |((√(1 - ‖P x‖ ^ 2))⁻¹ • x) 0|
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
        refine le_mul_of_one_le_left (abs_nonneg _) ?_
        have hlt : ‖P x‖ < 1 := hxs
        have hr : 0 < 1 - ‖P x‖ ^ 2 := by nlinarith [norm_nonneg (P x)]
        rw [abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hr))]
        exact (one_le_inv₀ (Real.sqrt_pos.2 hr)).2 (Real.sqrt_le_one.2 (by nlinarith))
      show h (B (squeezeFun P g x)) = h (B x)
      rw [squeezeFun_of_fixed P hfix]
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ hev
    refine (B.isLocalDiffeomorph _).comp (g := h) (K := 𝓡 3) (P := E3) ?_
    rw [hBax z hz0]
    exact hreg ⟨0, by simp, by linarith⟩
  · -- elsewhere the straightened map reads as `h ∘ g` after the expansion
    have hGz : G z = shrink P (g z) := by
      conv_lhs => rw [← shrink_expand P hzslab, hexp]
      exact squeeze_shrink P g hC hR _
    have hsmall : ‖G z‖ < C + L + 1 := by
      rw [hGz, shrink, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (shrinkFactor_pos P _).le)]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (inv_le_one_of_one_le₀ (one_le_shrinkFactor P _))) ?_
      have h1 : ‖g z‖ ≤ ‖g z - z‖ + ‖z‖ := by
        simpa using norm_add_le (g z - z) z
      linarith [hC z, norm_le_abs_add_norm_planeProj z, norm_eq_zero.2 hz0]
    have hev : (h ∘ B ∘ G) =ᶠ[𝓝 z] (h ∘ g) ∘ expand P := by
      filter_upwards [G.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hsmall),
        (isOpen_slab P).mem_nhds hzslab] with x hx hxs
      show h (B (G x)) = h (g (expand P x))
      rw [hBexp _ (le_of_lt hx)]
      conv_lhs => rw [← shrink_expand P hxs, hG, squeeze_shrink, expand_shrink]
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ hev
    refine (isLocalDiffeomorphAt_expand P hzslab).comp (g := h ∘ g) (K := 𝓡 3) (P := E3) ?_
    rw [hexp]
    exact hg hz

end Canon.Smoothing

end
