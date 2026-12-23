/-
Squashed forms pulled back to one side of a seam.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Squashed forms on one side of a seam

The squashings keep the sides of a seam.  So a form which on one side is near the seam the
pull-back of a form on the seam by the retraction, and has that value on the seam, has the same
pull-back to that side after a squashing of small width.

## Main results

* `Manifold.BoundaryKernel.pullback_congr_of_eventuallyEq`: pull-backs depend on the germ of the
  map.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_pullback_seamSquash_eq`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] {i : ℕ}

/-- A pull-back at a point depends on the germ of the map there. -/
theorem pullback_congr_of_eventuallyEq {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g)
    (α : (y : Y) → TangentSpace I' y [⋀^Fin i]→L[ℝ] ℝ) :
    pullback I I' f α x = pullback I I' g α x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply, h.mfderiv_eq]
  exact congrArg (fun y : Y => (show E' [⋀^Fin i]→L[ℝ] ℝ from α y)
    fun j => mfderiv I I' g x (v j)) h.self_of_nhds

end Manifold.BoundaryKernel

namespace QuantisationTheory.BVBFV.SeamRegularisation

open Manifold Manifold.BoundaryKernel

/-- The squashed height has the sign of the height. -/
theorem signedSquash_mul_nonneg {ε : ℝ} (hε : 0 < ε) (a : ℝ) : 0 ≤ signedSquash ε a * a := by
  rcases le_total 0 a with ha | ha
  · rw [signedSquash_of_nonneg hε ha]
    exact mul_nonneg (squashHeight_nonneg hε.le _ _) ha
  · rw [signedSquash_of_nonpos hε ha]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (squashHeight_nonneg hε.le _ _)) ha

variable {k q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

include h in
/-- **The squashings keep the sides**: a point of an open set which is closed off the seam stays
in it or goes to the seam. -/
theorem IsSeamCollar.seamSquash_mem_side {U C : Set M} (hU : IsOpen U) (hC : IsClosed C)
    (hUC : U ⊆ C) (hCU : C \ range seam ⊆ U) (hε : ε ∈ Ioo 0 (δ / 8)) {y : M} (hy : y ∈ V)
    (hyU : y ∈ U ∪ range seam) : seamSquash V B p t ε y ∈ U ∪ range seam := by
  have hz : seamSquash V B p t ε y = B (p y, signedSquash ε (t y)) := if_pos hy
  rw [hz]
  set σ := signedSquash ε (t y)
  by_cases hσ : σ = 0
  · exact Or.inr ⟨p y, by rw [hσ, h.param_zero]⟩
  have hσa : 0 < σ * t y := (signedSquash_mul_nonneg hε.1 _).lt_of_ne' <| mul_ne_zero hσ fun ha =>
    hσ (by simp [σ, ha, signedSquash])
  have hsmall : |σ| < δ :=
    abs_signedSquash_lt hε.1 (by linarith [hε.2]) (h.param_inverse y hy).1
  have hI : uIcc (t y) σ ⊆ Ioo (-δ) δ :=
    ordConnected_Ioo.uIcc_subset (abs_lt.1 (h.param_inverse y hy).1) (abs_lt.1 hsmall)
  set T := (fun a => B (p y, a)) '' uIcc (t y) σ
  have hT : IsPreconnected T := isPreconnected_uIcc.image _
    (h.contMDiffOn_param.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun a ha => ⟨trivial, hI ha⟩)
  have hoff : T ⊆ (range seam)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨s, hs⟩
    have h0 := (h.param_mem (s, 0) ⟨trivial, by linarith [h.pos], h.pos⟩).2.2
    rw [h.param_zero, hs, (h.param_mem (p y, a) ⟨trivial, hI ha⟩).2.2] at h0
    subst h0
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hσa with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd ((lt_min h2 h1).trans_le ha.1) (lt_irrefl _)
    · exact absurd (ha.2.trans_lt (max_lt h2 h1)) (lt_irrefl _)
  have hyT : y ∈ T := ⟨t y, left_mem_uIcc, (h.param_inverse y hy).2⟩
  refine Or.inl (hT.subset_left_of_subset_union hU hC.isOpen_compl
    (disjoint_compl_right.mono_left hUC) (fun z hz => ?_)
    ⟨y, hyT, hyU.resolve_right (hoff hyT)⟩ ⟨σ, right_mem_uIcc, rfl⟩)
  by_cases hzC : z ∈ C
  · exact Or.inl (hCU ⟨hzC, hoff hz⟩)
  · exact Or.inr hzC

variable [CompactSpace S] [T2Space M]
  {A : Type*} [TopologicalSpace A] [CompactSpace A]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) A] {f : A → M} {j : S → A}
  {K : (y : M) → TangentSpace (𝓡∂ (k + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
  {θ : (x : A) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {β : (s : S) → TangentSpace (𝓡 k) s [⋀^Fin q]→L[ℝ] ℝ}

include h in
/-- **A squashed form on one side.**  A form which pulls back to `θ` off the seam, where `θ` is
near the seam the pull-back of `β` by the retraction, and has that value on the seam, pulls back
to `θ` everywhere after a squashing of small width. -/
theorem IsSeamCollar.exists_pullback_seamSquash_eq
    (hf : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ f)
    (hd : ∀ x, Surjective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f x))
    (hfj : ∀ s, f (j s) = seam s) (hoff : ∀ x ∉ range j, f x ∉ range seam)
    (hopen : IsOpen (f '' (range j)ᶜ))
    (hK : ∀ x ∉ range j, pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f K x = θ x)
    (hθ : ∀ s, ∀ᶠ x in 𝓝 (j s), θ x = pullback (𝓡∂ (k + 1)) (𝓡 k) (p ∘ f) β x)
    (hseam : ∀ s, K (seam s) = pullback (𝓡∂ (k + 1)) (𝓡 k) p β (seam s)) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f
      (pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) K) = θ := by
  set N := interior {x | θ x = pullback (𝓡∂ (k + 1)) (𝓡 k) (p ∘ f) β x}
  have hjN : ∀ s, j s ∈ N := fun s => mem_interior_iff_mem_nhds.2 (hθ s)
  have hfN : IsClosed (f '' Nᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image hf.continuous).isClosed
  have hsN : ∀ s, seam s ∈ (f '' Nᶜ)ᶜ := fun s ⟨x, hx, hxs⟩ =>
    hoff x (fun ⟨s', hs'⟩ => hx (hs' ▸ hjN s')) ⟨s, hxs.symm⟩
  obtain ⟨A', C, -, hC, hA, hC0, hAC⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (h.contMDiffOn_param.continuousOn.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo)
      hfN.isOpen_compl)
    (fun z hz => ⟨⟨trivial, by simp [show z.2 = 0 from hz.2, h.pos]⟩, by
      rw [mem_preimage, show z = (z.1, 0) from Prod.ext rfl hz.2, h.param_zero]
      exact hsN _⟩ :
      (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ univ ×ˢ Ioo (-δ) δ ∩ B ⁻¹' (f '' Nᶜ)ᶜ)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hC 0 (hC0 rfl)
  have hmid : ∀ y ∈ V, |t y| < η → ∀ x, f x = y → x ∈ N := fun y hy hty x hx => by
    by_contra hxN
    refine (hAC (show (p y, t y) ∈ A' ×ˢ C from
      ⟨hA (mem_univ _), hball (by simpa [Real.dist_eq] using hty)⟩)).2 ⟨x, hxN, ?_⟩
    rw [hx, (h.param_inverse y hy).2]
  refine ⟨min η δ / 8, by have := h.pos; positivity, fun ε hε => funext fun x => ?_⟩
  have hεη : 8 * ε < η := by linarith [hε.2, min_le_left η δ]
  have hεδ : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.2, min_le_right η δ]⟩
  set y := f x with hy
  by_cases hin : y ∈ V ∧ |t y| < η
  swap
  · have hev : seamSquash V B p t ε =ᶠ[𝓝 y] id := by
      by_cases hyV : y ∈ V
      · have hlt : ε < |t y| := by linarith [not_lt.1 fun hl => hin ⟨hyV, hl⟩, hε.1]
        filter_upwards [(continuous_abs.comp h.contMDiff_height.continuous).continuousAt.eventually
          (eventually_gt_nhds hlt)] with z hz
        exact seamSquash_of_le_abs h.param_inverse hε.1 hz.le
      · obtain ⟨hm, hmV, -, hfix⟩ := h.middle_properties
        filter_upwards [hm.isOpen_compl.mem_nhds fun hm' => hyV (hmV hm')] with z hz
        exact hfix ε hεδ z hz
    have hxj : x ∉ range j := by
      rintro ⟨s, rfl⟩
      refine hin ⟨?_, ?_⟩
      · rw [hy, hfj]; exact h.range_subset (mem_range_self s)
      · rw [hy, hfj, ← h.param_zero, (h.param_mem (s, 0) ⟨trivial, by linarith [h.pos], h.pos⟩).2.2,
          abs_zero]
        exact hη
    refine (pullback_congr_apply ((pullback_congr_of_eventuallyEq hev K).trans ?_)).trans
      (hK x hxj)
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, mfderiv_id]
    rfl
  obtain ⟨hyV, hty⟩ := hin
  obtain ⟨hzV, -, hzt⟩ := h.seamSquash_coordinates hεδ hyV
  obtain ⟨z, hz⟩ : ∃ z, seamSquash V B p t ε y = z := ⟨_, rfl⟩
  rw [hz] at hzV hzt
  have hyside : y ∈ f '' (range j)ᶜ ∪ range seam := by
    by_cases hxj : x ∈ range j
    · obtain ⟨s, rfl⟩ := hxj
      exact Or.inr ⟨s, (hfj s).symm⟩
    · exact Or.inl ⟨x, hxj, rfl⟩
  have hside := h.seamSquash_mem_side hopen (isCompact_range hf.continuous).isClosed
    (image_subset_range _ _)
    (by
      rintro _ ⟨⟨x', rfl⟩, hx'⟩
      exact ⟨x', fun ⟨s, hs⟩ => hx' ⟨s, (hfj s).symm.trans (congrArg f hs)⟩, rfl⟩)
    hεδ hyV hyside
  rw [hz] at hside
  have hpd : ∀ w ∈ V, MDifferentiableAt (𝓡∂ (k + 1)) (𝓡 k) p w := fun w hw =>
    (h.contMDiffOn_retraction.contMDiffAt (h.isOpen.mem_nhds hw)).mdifferentiableAt (by simp)
  have hfd := fun x => hf.mdifferentiableAt (x := x) (by simp)
  have hKz : K z = pullback (𝓡∂ (k + 1)) (𝓡 k) p β z := by
    rcases hside with ⟨x', hx', he⟩ | ⟨s, hs⟩
    swap
    · rw [← hs]
      exact hseam s
    have hx'N : x' ∈ N := hmid z hzV (by rw [hzt]; exact abs_signedSquash_lt hε.1 hεη hty) x' he
    rw [← he] at hzV ⊢
    refine ContinuousAlternatingMap.ext fun v => ?_
    choose u hu using fun i => hd x' (v i)
    have key : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f K x' =
        pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) f (pullback (𝓡∂ (k + 1)) (𝓡 k) p β) x' :=
      ((hK x' hx').trans (interior_subset
        (s := {x | θ x = pullback (𝓡∂ (k + 1)) (𝓡 k) (p ∘ f) β x}) hx'N)).trans
        (pullback_comp_apply (hpd _ hzV) (hfd x') β)
    rw [← funext hu]
    exact (pullback_apply _ _ _ _).symm.trans
      ((DFunLike.congr_fun key u).trans (pullback_apply _ _ _ _))
  have hsd : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) y :=
    ((contMDiffOn_seamSquash h.param_inverse h.isOpen h.contMDiffOn_param h.param_mem
      h.contMDiffOn_retraction h.contMDiff_height).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (ε, y) ∈ Ioo 0 (δ / 8) ×ˢ univ from
          ⟨hεδ, trivial⟩))).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
      |>.mdifferentiableAt (by simp)
  have hsq : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) K y =
      pullback (𝓡∂ (k + 1)) (𝓡 k) p β y := by
    rw [pullback_congr_apply (f := seamSquash V B p t ε) (hz.symm ▸ hKz),
      ← pullback_comp_apply (f := seamSquash V B p t ε) (g := p) (hz.symm ▸ hpd z hzV) hsd]
    exact pullback_congr_of_eventuallyEq (eventually_of_mem (h.isOpen.mem_nhds hyV)
      fun w hw => (h.seamSquash_coordinates hεδ hw).2.1) β
  rw [pullback_congr_apply (f := f) hsq, ← pullback_comp_apply (hpd y hyV) (hfd x)]
  exact (interior_subset (s := {x | θ x = pullback (𝓡∂ (k + 1)) (𝓡 k) (p ∘ f) β x})
    (hmid y hyV hty x rfl)).symm

end QuantisationTheory.BVBFV.SeamRegularisation

end
