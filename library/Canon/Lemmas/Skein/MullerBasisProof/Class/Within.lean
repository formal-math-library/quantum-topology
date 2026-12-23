/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Class.Fans
import Canon.Lemmas.Skein.MullerBasisProof.UTurn.Components

/-!
# Closings moved within the surface

Let a curve system `U` of a closure close curves and arcs of the surface, and let it be moved to
a curve system `U'` by homotopies within the surface relative to the fans, as the U-turn moves
do.  The times of `U` and `U'` in the surface and in the fans agree, so `U'` closes the curves
and arcs which it cuts out of the surface, by the same strands in the fans.  These curves and
arcs are smooth, as a curve of the surface which is smooth in the closure is smooth.

## Main statements

* `Surface.IdealRealization.contMDiffWithinAt_of_map_comp`: lifting smooth curves along the maps
  of glued spaces.
* `Surface.ClosurePattern.IsClosing.exists_isClosing_of_loopHomotopicWithin`: the moved closing.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Surface

/-- An affine map of the plane with linear part of positive determinant has a smooth left
inverse. -/
theorem IsPosAffine.exists_contDiff_leftInverse
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsPosAffine φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ ψ ∧ ∀ u, ψ (φ u) = u := by
  obtain ⟨A, b, hA, hφu⟩ := hφ
  refine ⟨fun v => (Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap (v - b),
    (ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const), fun u => ?_⟩
  change Matrix.toEuclideanLin A⁻¹ (φ u - b) = u
  rw [hφu, add_sub_cancel_right]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA.ne'), Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- **Lifting smooth curves along a map of glued spaces.**  A continuous curve whose image under
a map induced by an injective map of faces is smooth within `D` at a time of `D` is smooth
there. -/
theorem IdealRealization.contMDiffWithinAt_of_map_comp {F₁ E₁ F E : Type*}
    {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E} [Fact (SideLeTwo side₁)]
    [Fact (SideLeTwo side)] (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) {α : ℝ → IdealRealization side₁} {D : Set ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) (hcont : ContinuousWithinAt α D t₀)
    (hs : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
      (fun t => IdealRealization.map (side₁ := side₁) (side := side) φ hφ ψ h (α t)) D t₀) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α D t₀ := by
  set f := IdealRealization.map (side₁ := side₁) (side := side) φ hφ ψ h
  set z := α t₀ with hz
  obtain ⟨Φ, hΦ, hev⟩ :=
    IdealRealization.exists_isPosAffine_writtenInExtChartAt_map φ hφ ψ h z
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_contDiff_leftInverse
  have hsrc : ∀ᶠ t in 𝓝[D] t₀, α t ∈ (extChartAt (𝓡∂ 2) z).source :=
    hcont.eventually_mem (extChartAt_source_mem_nhds (I := 𝓡∂ 2) z)
  have hlim : Filter.Tendsto (fun t => extChartAt (𝓡∂ 2) z (α t)) (𝓝[D] t₀)
      (𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) z z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt z).tendsto.comp hcont, ?_⟩
    filter_upwards [hsrc] with t ht
    exact extChartAt_target_subset_range z ((extChartAt (𝓡∂ 2) z).map_source ht)
  have he : (fun t => extChartAt (𝓡∂ 2) z (α t)) =ᶠ[𝓝[D] t₀]
      fun t => Ψ (extChartAt (𝓡∂ 2) (f z) (f (α t))) := by
    filter_upwards [hsrc, hlim.eventually hev] with t ht ht'
    have h1 : extChartAt (𝓡∂ 2) (f z) (f (α t)) = Φ (extChartAt (𝓡∂ 2) z (α t)) := by
      rw [← ht']
      simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt (𝓡∂ 2) z).left_inv ht]
      rfl
    rw [h1, hΨΦ]
  rw [contMDiffWithinAt_iff_target] at hs ⊢
  exact ⟨hcont, (hΨ.contMDiff.contMDiffAt.comp_contMDiffWithinAt t₀ hs.2).congr_of_eventuallyEq
    he (he.self_of_nhdsWithin ht₀)⟩

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {n m N : ℕ} {e : Fin m × Bool ≃ P.End}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {U U' : Fin N → ℝ → IdealRealization P.side} {β : P.StrandArc → ℝ → ModelTriangle.{u}}

omit [Finite F] in
/-- A curve of the surface, smooth in the closure within a set of times `D`, is smooth within
`D`, and it is regular within `D` if it is regular in the closure. -/
theorem contMDiffWithinAt_of_incl_comp {α : ℝ → IdealRealization side₀}
    {g : ℝ → IdealRealization P.side} {D : Set ℝ} {x : ℝ} (hx : x ∈ D)
    (hD : UniqueDiffWithinAt ℝ D x) (hcont : ContinuousWithinAt α D x)
    (hg : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g D x) (he : EqOn (fun t => P.incl (α t)) g D)
    (hd : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g D x ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α D x ∧ mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) α D x ≠ 0 := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α D x :=
    IdealRealization.contMDiffWithinAt_of_map_comp _ Sum.inl_injective Label.old (fun _ _ => rfl)
      hx hcont (hg.congr he (he hx))
  refine ⟨h1, fun h0 => hd ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D x := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hD
  have he' : EqOn g (P.incl ∘ α) D := fun t ht => (he ht).symm
  rw [mfderivWithin_congr he' (he' hx), mfderiv_comp_mfderivWithin x
    (P.contMDiff_incl.mdifferentiableAt (by simp)) (h1.mdifferentiableWithinAt (by simp)) hu, h0]
  exact ContinuousLinearMap.comp_zero _

/-- **A closing moved within the surface is a closing.**  Let `U` close `c` and `γ` by the
strands `β`, and let every curve of `U` be homotopic to the curve of the curve system `U'` within
the surface relative to the fans.  Then `U'` closes curves and arcs of the surface by the same
strands; every arc is a part of a curve of `U'` run through with constant speed and is homotopic
in the surface to the old arc with fixed ends. -/
theorem IsClosing.exists_isClosing_of_loopHomotopicWithin (hC : P.IsClosing e c γ U β)
    (hsurj : ∀ e, ∃ f k, side₀ f k = e) (hU' : IsCurveSystem U')
    (hH : ∀ i, LoopHomotopicWithin (P.oldFaces hsurj) (P.fanFaces hsurj) (U i) (U' i)) :
    ∃ (c' : Fin n → ℝ → IdealRealization side₀) (γ' : Fin m → ℝ → IdealRealization side₀),
      P.IsClosing e c' γ' U' β ∧
        (∀ k b, γ' k (endParam b) = γ k (endParam b)) ∧ ∀ k,
          (∃ (i : Fin N) (s₀ d : ℝ), d ≠ 0 ∧
            ∀ x ∈ Icc (0 : ℝ) 1, P.incl (γ' k x) = U' i (s₀ + x * d)) ∧
          ∃ G : ℝ × ℝ → IdealRealization side₀, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) = γ' k x) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1 := by
  have : T2Space (IdealRealization P.side) := (P.triangulation hsurj).t2Space
  have hemb := P.isClosedEmbedding_incl hsurj
  have hS := hC.isLoopArcSystem
  have hU := hC.isCurveSystem
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the times in the surface and in the fans
  have hold : ∀ i s, U i s ∈ range P.incl → U' i s ∈ range P.incl := fun i s hs => by
    rw [← P.oldFaces_eq hsurj] at hs ⊢
    exact (hH i).mem_of_mem hs
  have hold' : ∀ i s, U' i s ∈ range P.incl → U i s ∈ range P.incl := fun i s hs => by
    rw [← P.oldFaces_eq hsurj] at hs ⊢
    rcases P.mem_oldFaces_or_mem_fanFaces hsurj (U i s) with h | h
    · exact h
    · rwa [← (hH i).eq_of_mem h]
  have hfan' : ∀ i s, U' i s ∈ P.fanFaces hsurj → U i s ∈ P.fanFaces hsurj ∧ U' i s = U i s := by
    intro i s hs
    obtain ⟨H, -, -, h1, -, hL, -, hL'⟩ := hH i
    exact ⟨hL' s hs, by rw [← h1 s, hL 1 s (hL' s hs)]⟩
  have hmem : ∀ w ∈ (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1, P.incl w ∈ ⋃ i, range (U i) :=
    fun w hw => by
      have h1 : w ∈ P.incl ⁻¹' (⋃ i, range (U i)) := by
        rw [hC.preimage_incl]
        exact hw
      exact h1
  -- the curves and the arcs in `U`
  choose iA θA hθA hUA using fun k => hU.exists_lift_Icc (f := fun x => P.incl (γ k x))
    (hemb.continuous.comp_continuousOn (hS.contMDiffOn k).continuousOn)
    fun x hx => hmem _ (Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩))
  choose iC θC εC hθC hεC hstepC hUC hrangeC using fun j => hU.exists_lift_loop
    (f := fun x => P.incl (c j x))
    (hemb.continuous.comp (hS.isCurveSystem.contMDiff j).continuous)
    (fun x => congrArg P.incl (hS.isCurveSystem.periodic j x))
    (fun t t' e => (hS.isCurveSystem.eq_imp j j t t' (P.incl_injective e)).2)
    fun x => hmem _ (Or.inl (mem_iUnion.2 ⟨j, x, rfl⟩))
  have hθinj : ∀ k, InjOn (θA k) (Icc 0 1) := fun k x hx x' hx' e => by
    refine (hS.eq_imp k k x hx x' hx' (P.incl_injective ?_)).2
    rw [← hUA k x hx, ← hUA k x' hx', e]
  have hθne : ∀ k, θA k 1 - θA k 0 ≠ 0 := fun k h =>
    one_ne_zero (hθinj k hI1 hI0 (sub_eq_zero.1 h))
  -- the affine time of an arc is a time of it
  set lin : Fin m → ℝ → ℝ := fun k x => θA k 0 + x * (θA k 1 - θA k 0)
  have hlin : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, ∃ x' ∈ Icc (0 : ℝ) 1, θA k x' = lin k x := by
    intro k x hx
    have h1 : lin k x ∈ uIcc (θA k 0) (θA k 1) := by
      rcases le_total (θA k 0) (θA k 1) with h | h
      · rw [uIcc_of_le h]
        simp only [lin, mem_Icc]
        constructor <;> nlinarith [hx.1, hx.2]
      · rw [uIcc_of_ge h]
        simp only [lin, mem_Icc]
        constructor <;> nlinarith [hx.1, hx.2]
    obtain ⟨x', hx', he⟩ := intermediate_value_uIcc (hθA k).continuousOn h1
    rw [uIcc_of_le zero_le_one] at hx'
    exact ⟨x', hx', he⟩
  have hlin' : ∀ k, ∀ x' ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, lin k x = θA k x' := by
    intro k x' hx'
    have h2 : lin k ((θA k x' - θA k 0) / (θA k 1 - θA k 0)) = θA k x' := by
      simp only [lin, div_mul_cancel₀ _ (hθne k)]
      ring
    refine ⟨_, ?_, h2⟩
    rcases (hθA k).continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one (hθinj k) with h | h
    · have h3 := h.monotoneOn hI0 hx' hx'.1
      have h4 := h.monotoneOn hx' hI1 hx'.2
      have h5 := h hI0 hI1 zero_lt_one
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · have h3 := h.antitoneOn hI0 hx' hx'.1
      have h4 := h.antitoneOn hx' hI1 hx'.2
      have h5 := h hI0 hI1 zero_lt_one
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
  have hliniff : ∀ k, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ x, θA k x' = lin k x →
      ((x' = 0 ∨ x' = 1) ↔ (x = 0 ∨ x = 1)) := by
    intro k x' hx' x he
    have e0 : lin k 0 = θA k 0 := by simp [lin]
    have e1 : lin k 1 = θA k 1 := by simp [lin]
    have hinj : ∀ a b, lin k a = lin k b → a = b := fun a b h =>
      mul_right_cancel₀ (hθne k) (add_left_cancel h)
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (hinj _ _ (he.symm.trans e0.symm))
      · exact Or.inr (hinj _ _ (he.symm.trans e1.symm))
    · rintro (rfl | rfl)
      · exact Or.inl (hθinj k hx' hI0 (he.trans e0))
      · exact Or.inr (hθinj k hx' hI1 (he.trans e1))
  -- the times of the closed curves
  have hrC : ∀ j s, ∃ x, U (iC j) s = P.incl (c j x) := fun j s => by
    obtain ⟨x, hx⟩ := (hrangeC j).symm.subset (mem_range_self s)
    exact ⟨x, hx.symm⟩
  have hexA : ∀ k x, ∃ z : IdealRealization side₀,
      x ∈ Icc (0 : ℝ) 1 → P.incl z = U' (iA k) (lin k x) := by
    intro k x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · obtain ⟨x', hx', he⟩ := hlin k x hx
      obtain ⟨z, hz⟩ := hold (iA k) (θA k x') ⟨_, (hUA k x' hx').symm⟩
      exact ⟨z, fun _ => he ▸ hz⟩
    · exact ⟨γ k 0, fun h => absurd h hx⟩
  choose γ' hγ' using hexA
  have hexC : ∀ j s, ∃ z : IdealRealization side₀, P.incl z = U' (iC j) s := fun j s => by
    obtain ⟨x, hx⟩ := hrC j s
    exact hold (iC j) s ⟨_, hx.symm⟩
  choose c' hc' using hexC
  -- the arcs
  have hA : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ' k) (Icc 0 1) x ∧
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ' k) (Icc 0 1) x ≠ 0 := by
    intro k x hx
    have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (lin k) :=
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
    have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (U' (iA k) ∘ lin k) := (hU'.contMDiff _).comp hl
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x := uniqueDiffOn_Icc zero_lt_one x hx
    refine contMDiffWithinAt_of_incl_comp hx hu
      ((hemb.isEmbedding.isInducing.continuousOn_iff.2
        (hgs.continuous.continuousOn.congr fun y hy => hγ' k y hy)) x hx)
      hgs.contMDiffAt.contMDiffWithinAt (fun y hy => hγ' k y hy) ?_
    rw [mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      (hgs.mdifferentiableAt (by simp)),
      mfderiv_comp x ((hU'.contMDiff _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))]
    intro h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (U' (iA k)) (lin k x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (lin k) x (1 : ℝ)) = 0 := DFunLike.congr_fun h0 (1 : ℝ)
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (lin k) x (1 : ℝ) = θA k 1 - θA k 0 := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (lin k) x 1 = _
      rw [fderiv_apply_one_eq_deriv]
      simp [lin]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (U' (iA k)) (lin k x)
    have h2 : L (θA k 1 - θA k 0) = 0 := by
      rw [← hd]
      exact h1
    have h3 : L ((θA k 1 - θA k 0) • (1 : ℝ)) = 0 := by rwa [smul_eq_mul, mul_one]
    rw [map_smul] at h3
    exact hU'.mfderiv_ne_zero (iA k) (lin k x)
      (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 h3).resolve_left (hθne k)))
  -- the curves
  have hcs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c' j) ∧
      ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c' j) s ≠ 0 := by
    intro j
    have hc : Continuous (c' j) := hemb.isEmbedding.isInducing.continuous_iff.2
      ((hU'.contMDiff (iC j)).continuous.congr fun s => (hc' j s).symm)
    have h1 := fun s => contMDiffWithinAt_of_incl_comp (α := c' j) (D := univ) (mem_univ s)
      uniqueDiffWithinAt_univ hc.continuousWithinAt
      (hU'.contMDiff (iC j)).contMDiffAt.contMDiffWithinAt (fun y _ => hc' j y)
      (by rw [mfderivWithin_univ]; exact hU'.mfderiv_ne_zero (iC j) s)
    exact ⟨fun s => contMDiffWithinAt_univ.1 (h1 s).1, fun s => by
      simpa only [mfderivWithin_univ] using (h1 s).2⟩
  -- the boundary of the surface is the part in the fans
  have hbC : ∀ j s, (𝓡∂ 2).IsInteriorPoint (c' j s) := by
    intro j s
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have h1 : U' (iC j) s ∈ P.fanFaces hsurj := by
      rw [← hc' j s]
      exact (P.incl_mem_fanFaces_iff hsurj _).2 hb
    obtain ⟨x, hx⟩ := hrC j s
    have h2 := (hfan' _ _ h1).1
    rw [hx, P.incl_mem_fanFaces_iff hsurj] at h2
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hS.isCurveSystem.isInteriorPoint j x) h2
  have hbA : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
      (γ' k x ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ x = 0 ∨ x = 1) := by
    intro k x hx
    obtain ⟨x', hx', he⟩ := hlin k x hx
    rw [← P.incl_mem_fanFaces_iff hsurj, hγ' k x hx, ← hliniff k x' hx' x he,
      ← hS.mem_boundary_iff k x' hx', ← P.incl_mem_fanFaces_iff hsurj, ← hUA k x' hx', he]
    exact ⟨fun h => (hfan' _ _ h).1, fun h => by rwa [(hH (iA k)).eq_of_mem h]⟩
  have hUA' : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ z : ℤ, iA k = iA k' →
      lin k' x' = lin k x + z → k = k' ∧ x = x' := by
    intro k k' x hx x' hx' z hi hl
    obtain ⟨y, hy, hye⟩ := hlin k x hx
    obtain ⟨y', hy', hye'⟩ := hlin k' x' hx'
    obtain ⟨rfl, rfl⟩ := hS.eq_imp k k' y hy y' hy' (P.incl_injective (by
      rw [← hUA k y hy, ← hUA k' y' hy', hye, hye', ← hi, hl]
      exact ((hU.periodic (iA k)).int_mul z _).symm.trans (by rw [mul_one])))
    refine ⟨rfl, ?_⟩
    have h1 : lin k x = lin k x' := hye.symm.trans hye'
    exact mul_right_cancel₀ (hθne k) (add_left_cancel h1)
  have hper : ∀ i (s : ℝ) (z : ℤ), U' i (s + z) = U' i s := fun i s z => by
    simpa using (hU'.periodic i).int_mul z s
  refine ⟨c', γ', ⟨⟨⟨fun j => (hcs j).1, fun j s => P.incl_injective ?_, fun j => (hcs j).2,
    fun j j' s s' he => ?_, hbC⟩, fun k x hx => (hA k x hx).1, fun k x hx => (hA k x hx).2, hbA,
    fun k k' x hx x' hx' he => ?_, fun k j s x hx he => ?_⟩, hU', hC.isLoopArcSystem_ear,
    ?_, fun y => ?_, ?_, hC.mem_edgeSet, ?_, hC.glue_spine, hC.glue_final⟩, ?_,
    fun k => ⟨⟨iA k, θA k 0, θA k 1 - θA k 0, hθne k, hγ' k⟩, ?_⟩⟩
  · rw [hc', hc']
    exact hU'.periodic (iC j) s
  · obtain ⟨hi, z, hz⟩ := hU'.eq_imp _ _ _ _
      ((hc' j s).symm.trans ((congrArg P.incl he).trans (hc' j' s')))
    refine ⟨?_, z, hz⟩
    obtain ⟨x, hx⟩ := hrC j s
    obtain ⟨x', hx'⟩ := hrC j' s
    exact (hS.isCurveSystem.eq_imp j j' x x' (P.incl_injective (by rw [← hx, ← hx', hi]))).1
  · obtain ⟨hi, z, hz⟩ := hU'.eq_imp _ _ _ _
      ((hγ' k x hx).symm.trans ((congrArg P.incl he).trans (hγ' k' x' hx')))
    exact hUA' k k' x hx x' hx' z hi hz
  · obtain ⟨hi, -⟩ := hU'.eq_imp _ _ _ _
      ((hγ' k x hx).symm.trans ((congrArg P.incl he).trans (hc' j s)))
    obtain ⟨y, hy⟩ := hrC j (θA k 0)
    rw [← hi, hUA k 0 hI0] at hy
    exact hS.ne_curve k j y 0 hI0 (P.incl_injective hy)
  · refine Subset.antisymm (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hw
      obtain ⟨v, hv⟩ := hold' i s ⟨w, hs.symm⟩
      have hv' : v ∈ (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1 := by
        rw [← hC.preimage_incl]
        exact mem_iUnion.2 ⟨i, s, hv.symm⟩
      rcases hv' with hv' | hv'
      · obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hv'
        obtain ⟨hi, z, hz⟩ := hU.eq_imp (iC j) i (θC j x) s ((hUC j x).trans hv)
        subst hi hz
        rw [hper, ← hc'] at hs
        rw [← P.incl_injective hs]
        exact Or.inl (mem_iUnion.2 ⟨j, _, rfl⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hv'
        obtain ⟨x, hx, rfl⟩ := hk
        obtain ⟨hi, z, hz⟩ := hU.eq_imp (iA k) i (θA k x) s ((hUA k x hx).trans hv)
        subst hi hz
        obtain ⟨x', hx', hxe⟩ := hlin' k x hx
        rw [hper, ← hxe, ← hγ' k x' hx'] at hs
        rw [← P.incl_injective hs]
        exact Or.inr (mem_iUnion.2 ⟨k, x', hx', rfl⟩)
    · rcases hw with hw | hw
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hw
        exact mem_iUnion.2 ⟨iC j, s, (hc' j s).symm⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
        obtain ⟨x, hx, rfl⟩ := hk
        exact mem_iUnion.2 ⟨iA k, lin k x, (hγ' k x hx).symm⟩
  · rw [← hC.preimage_ear y]
    have hf : ∀ p, P.proj (P.earMap y p) ∈ P.fanFaces hsurj := fun p => by
      obtain ⟨f, X, rfl⟩ := exists_rep p
      simp only [fanFaces, mem_iUnion₂]
      exact ⟨Sum.inr y, by simp, X, rfl⟩
    ext p
    simp only [mem_preimage, Function.comp_apply, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, by rw [← (hfan' i s (hs ▸ hf p)).2, hs]⟩
    · rintro ⟨i, s, hs⟩
      exact ⟨i, s, by rw [(hH i).eq_of_mem (hs ▸ hf p), hs]⟩
  rotate_right
  · -- the homotopy of the arc
    have hlinI : ∀ u x : ℝ, u ∈ Icc (0 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 →
        ∃ x' ∈ Icc (0 : ℝ) 1, θA k x' = (1 - u) * θA k x + u * lin k x := by
      intro u x hu hx
      obtain ⟨x', hx', he⟩ := hlin k x hx
      have hm := intermediate_value_uIcc (hθA k).continuousOn
        (show (1 - u) * θA k x + u * lin k x ∈ uIcc (θA k x) (θA k x') by
          rw [← he]
          exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hu.2) hu.1 (by ring))
      obtain ⟨x'', hx'', he'⟩ := hm
      exact ⟨x'', uIcc_subset_Icc hx hx' hx'', he'⟩
    obtain ⟨H, hH0, h0, h1, -, hL, hK, -⟩ := hH (iA k)
    have hin : ∀ q : ℝ × ℝ, ∃ z : IdealRealization side₀, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
        P.incl z = H (q.1, (1 - q.1) * θA k q.2 + q.1 * lin k q.2) := fun q => by
      by_cases hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      · obtain ⟨x', hx', he⟩ := hlinI q.1 q.2 hq.1 hq.2
        obtain ⟨z, hz⟩ : H (q.1, θA k x') ∈ range P.incl := by
          rw [← P.oldFaces_eq hsurj]
          refine hK _ _ ?_
          rw [P.oldFaces_eq hsurj]
          exact ⟨_, (hUA k x' hx').symm⟩
        exact ⟨z, fun _ => he ▸ hz⟩
      · exact ⟨γ k 0, fun h => absurd h hq⟩
    choose G hG using hin
    refine ⟨G, (hemb.isEmbedding.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ hG)), ?_, ?_,
      fun u hu => ?_⟩
    · exact (hH0.comp (continuous_fst.prodMk (((continuous_const.sub continuous_fst).mul
        ((hθA k).comp continuous_snd)).add (continuous_fst.mul
        (continuous_const.add (continuous_snd.mul continuous_const)))))).continuousOn
    · intro x hx
      refine P.incl_injective ?_
      rw [hG (0, x) ⟨hI0, hx⟩, sub_zero, one_mul, zero_mul, add_zero, h0, hUA k x hx]
    · intro x hx
      refine P.incl_injective ?_
      rw [hG (1, x) ⟨hI1, hx⟩, sub_self, zero_mul, one_mul, zero_add, h1, hγ' k x hx]
    · have hfix : ∀ x ∈ Icc (0 : ℝ) 1, (x = 0 ∨ x = 1) → G (u, x) = γ k x := by
        intro x hx hx01
        refine P.incl_injective ?_
        have e : lin k x = θA k x := by rcases hx01 with rfl | rfl <;> simp [lin]
        rw [hG (u, x) ⟨hu, hx⟩, e, ← add_mul, sub_add_cancel, one_mul, hL u, hUA k x hx]
        rw [hUA k x hx, P.incl_mem_fanFaces_iff hsurj]
        exact (hS.mem_boundary_iff k x hx).2 hx01
      exact ⟨hfix 0 hI0 (Or.inl rfl), hfix 1 hI1 (Or.inr rfl)⟩
  all_goals
    have hend : ∀ k b, γ' k (endParam b) = γ k (endParam b) := by
      intro k b
      have hb : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
      have hl : lin k (endParam b) = θA k (endParam b) := by cases b <;> simp [lin, endParam]
      refine P.incl_injective ?_
      rw [hγ' k _ hb, hl, ← hUA k _ hb]
      refine (hH (iA k)).eq_of_mem ?_
      rw [hUA k _ hb, P.incl_mem_fanFaces_iff hsurj, hS.mem_boundary_iff k _ hb]
      cases b <;> simp [endParam]
  · intro q
    rw [hend]
    exact hC.mem_sideSet q
  · intro z
    rw [hend]
    exact hC.glue_base z
  · exact hend

end ClosurePattern

end Surface
