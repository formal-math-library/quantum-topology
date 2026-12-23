import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RetractionCoordinates
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Collars of the boundary that preserve a surface

The boundary of a compact smooth 3-manifold is the zero set of a non-negative smooth function
that is regular there. With a smooth retraction onto the boundary that keeps the function cutting
out a surface this gives a smooth collar along which the surface is a product.

## Main results

* `exists_boundaryFunction`: a smooth function cutting out the boundary.
* `IsSmoothTwoSidedSurface.exists_boundaryCollar`: the collar.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

/-- A function on an open part of the half-space with its least value at a point increases in
the inward direction there. -/
theorem hasFDerivWithinAt_single_nonneg {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ W ∩ upperHalf) (hmin : ∀ q ∈ W ∩ upperHalf, g p ≤ g q)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hD : HasFDerivWithinAt g D (W ∩ upperHalf) p) :
    0 ≤ D (EuclideanSpace.single 0 1) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW p hp.1
  set d : EuclideanSpace ℝ (Fin 3) := (δ / 2) • EuclideanSpace.single 0 1 with hd
  have hseg : segment ℝ p (p + d) ⊆ W ∩ upperHalf := by
    rw [segment_eq_image']
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show p + t • (p + d - p) - p = t • d by module, hd,
        norm_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos (half_pos hδ)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (half_pos hδ).le ht1) (half_lt_self hδ)
    · have : 0 ≤ p 0 := hp.2
      simp only [upperHalf, mem_ofPred_eq, hd]
      simp
      positivity
  have h0 := IsLocalMinOn.hasFDerivWithinAt_nonneg
    (show IsMinOn g (W ∩ upperHalf) p from hmin).localize hD
    (mem_posTangentConeAt_of_segment_subset hseg)
  rw [hd, map_smul, smul_eq_mul] at h0
  exact (mul_nonneg_iff_of_pos_left (half_pos hδ)).1 h0

/-- A function that is constant on the hyperplane has differential zero along it. -/
theorem hasFDerivWithinAt_comp_coordProj {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ W) (hp0 : p 0 = 0) (hg : ∀ q ∈ W ∩ upperHalf, q 0 = 0 → g q = g p)
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hD : HasFDerivWithinAt g D (W ∩ upperHalf) p) :
    D.comp (coordProj 0) = 0 := by
  set W' := W ∩ coordProj 0 ⁻¹' W
  have hp' : coordProj 0 p = p := coordProj_eq_self_iff.2 hp0
  have hW' : IsOpen W' := hW.inter (hW.preimage (coordProj 0).continuous)
  have hpW' : p ∈ W' ∩ upperHalf :=
    ⟨⟨hp, show coordProj 0 p ∈ W by rwa [hp']⟩, hp0.ge⟩
  have hmaps : MapsTo (coordProj 0) (W' ∩ upperHalf) (W ∩ upperHalf) := fun q hq =>
    ⟨hq.1.2, (coordProj_self 0 q).ge⟩
  have h1 : HasFDerivWithinAt (g ∘ coordProj 0) (D.comp (coordProj 0)) (W' ∩ upperHalf) p :=
    HasFDerivWithinAt.comp p (by rwa [hp']) (coordProj 0).hasFDerivWithinAt hmaps
  refine (uniqueDiffOn_inter_upperHalf hW' p hpW').eq h1 ?_
  exact (hasFDerivWithinAt_const (g p) p _).congr
    (fun q hq => hg _ (hmaps hq) (coordProj_self 0 q)) (by rw [Function.comp_apply, hp'])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- On a compact manifold some smooth non-negative function vanishes exactly on the boundary and
has, in every chart, a differential that vanishes only along the boundary. -/
theorem exists_boundaryFunction [T2Space M] [CompactSpace M] :
    ∃ τ : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ x, 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ manifoldBoundary 3 M)) ∧
      ∀ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, ∀ x ∈ e.source, x ∈ manifoldBoundary 3 M →
        ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
          HasFDerivWithinAt (τ ∘ e.symm ∘ (𝓡∂ 3).symm) L
            ((𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf) (e x).val ∧
          ∀ v, L v = 0 → coordProj 0 v = v := by
  have hbd : ∀ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {z : M}, z ∈ e.source →
      (z ∈ manifoldBoundary 3 M ↔ (e z).val 0 = 0) := fun e z hz => by
    rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero e hz]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (EuclideanHalfSpace 3) x).source)
    (fun x => (chartAt (EuclideanHalfSpace 3) x).open_source)
    fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) (s := (univ : Set M))
    isClosed_univ (fun i : t => (chartAt (EuclideanHalfSpace 3) i.val).source)
    (fun i => (chartAt _ i.val).open_source) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  set g : t → M → ℝ := fun i x => (chartAt (EuclideanHalfSpace 3) i.val x).val 0
  set τ : M → ℝ := fun x => ∑ᶠ i, w i x • g i x
  have hg : ∀ i : t,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (g i) (chartAt (EuclideanHalfSpace 3) i.val).source := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.comp_contMDiffOn
      ((𝓡∂ 3).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas i.val)))
  have hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ :=
    hw.contMDiff_finsum_smul (fun i => (chartAt _ i.val).open_source) hg
  have hsum : ∀ x, τ x = ∑ i, w i x * g i x := fun x => finsum_eq_sum_of_fintype _
  have hterm : ∀ i x, 0 ≤ w i x * g i x := fun i x =>
    mul_nonneg (w.nonneg i x) (chartAt (EuclideanHalfSpace 3) i.val x).2
  have hsrc : ∀ i x, w i x ≠ 0 → x ∈ (chartAt (EuclideanHalfSpace 3) i.val).source :=
    fun i x hx => hw i (subset_tsupport _ hx)
  have hzero : ∀ x, τ x = 0 ↔ x ∈ manifoldBoundary 3 M := fun x => by
    rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i x]
    refine ⟨fun h => ?_, fun h i _ => ?_⟩
    · obtain ⟨i, hi⟩ := w.exists_pos_of_mem (mem_univ x)
      exact (hbd _ (hsrc i x hi.ne')).2
        ((mul_eq_zero.1 (h i (Finset.mem_univ i))).resolve_left hi.ne')
    · by_cases hi : w i x = 0
      · rw [hi, zero_mul]
      · rw [show g i x = 0 from (hbd _ (hsrc i x hi)).1 h, mul_zero]
  have hnonneg : ∀ x, 0 ≤ τ x := fun x => hsum x ▸ Finset.sum_nonneg fun i _ => hterm i x
  refine ⟨τ, hτ, fun x => ⟨hnonneg x, hzero x⟩, fun e he x hxe hx => ?_⟩
  have hp0 : (e x).val 0 = 0 := (hbd e hxe).1 hx
  have hsym : (𝓡∂ 3).symm (e x).val = e x := (𝓡∂ 3).left_inv _
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' e.target
  have hW : IsOpen W := e.open_target.preimage (𝓡∂ 3).continuous_symm
  set back : EuclideanSpace ℝ (Fin 3) → M := e.symm ∘ (𝓡∂ 3).symm
  have hpW : (e x).val ∈ W := by
    show (𝓡∂ 3).symm (e x).val ∈ e.target
    rw [hsym]; exact e.map_source hxe
  have hback : back (e x).val = x := by
    show e.symm ((𝓡∂ 3).symm (e x).val) = x
    rw [hsym, e.left_inv hxe]
  have hline : ∀ q ∈ W ∩ upperHalf, q 0 = 0 → back q ∈ manifoldBoundary 3 M := fun q hq hq0 =>
    (hbd e (e.map_target hq.1)).2 (by
      show (e (e.symm ((𝓡∂ 3).symm q))).val 0 = 0
      rw [chart_symm_model_symm hq.2 hq.1, hq0])
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivWithinAt (τ ∘ back) L (W ∩ upperHalf) (e x).val :=
    ⟨_, (((hτ.comp_contMDiffOn (contMDiffOn_chart_symm_model he)).contDiffOn).differentiableOn
      (by simp) _ ⟨hpW, (e x).2⟩).hasFDerivWithinAt⟩
  have hLP : L.comp (coordProj 0) = 0 :=
    hasFDerivWithinAt_comp_coordProj hW hpW hp0 (fun q hq hq0 => by
      rw [Function.comp_apply, Function.comp_apply, hback, (hzero x).2 hx,
        (hzero _).2 (hline q hq hq0)]) hL
  refine ⟨L, hL, fun v hv => ?_⟩
  suffices hpos : L (EuclideanSpace.single 0 1) ≠ 0 by
    have hvs : v = coordProj 0 v + v 0 • EuclideanSpace.single 0 1 := by
      ext k; fin_cases k <;> simp [coordProj_apply]
    have h := congrArg L hvs
    rw [map_add, map_smul, hv, show L (coordProj 0 v) = 0 from DFunLike.congr_fun hLP v,
      zero_add, smul_eq_mul, eq_comm, mul_eq_zero, or_iff_left hpos] at h
    exact coordProj_eq_self_iff.2 h
  -- compare with one term of the sum
  obtain ⟨i, hi⟩ := w.exists_pos_of_mem (mem_univ x)
  set c := chartAt (EuclideanHalfSpace 3) i.val
  have hxc : x ∈ c.source := hsrc i x hi.ne'
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas _
  set V : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (e.target ∩ e.symm ⁻¹' c.source)
  have hV : IsOpen V :=
    (e.isOpen_inter_preimage_symm c.open_source).preimage (𝓡∂ 3).continuous_symm
  have hpV : (e x).val ∈ V ∩ upperHalf :=
    ⟨⟨hpW, show back (e x).val ∈ c.source by rw [hback]; exact hxc⟩, (e x).2⟩
  have hVW : V ∩ upperHalf ⊆ W ∩ upperHalf := fun q hq => ⟨hq.1.1, hq.2⟩
  set H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => (c (back q)).val
  have hH : ContDiffOn ℝ ∞ H (V ∩ upperHalf) :=
    (((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)).comp
      ((contMDiffOn_chart_symm_model he).mono hVW) fun q hq => hq.1.2).contDiffOn
  obtain ⟨DH, hDH⟩ : ∃ DH, HasFDerivWithinAt H DH (V ∩ upperHalf) (e x).val :=
    ⟨_, (hH.differentiableOn (by simp) _ hpV).hasFDerivWithinAt⟩
  have hwb : ContDiffOn ℝ ∞ (w i ∘ back) (V ∩ upperHalf) :=
    ((w i).contMDiff.comp_contMDiffOn ((contMDiffOn_chart_symm_model he).mono hVW)).contDiffOn
  obtain ⟨Dw, hDw⟩ : ∃ Dw, HasFDerivWithinAt (w i ∘ back) Dw (V ∩ upperHalf) (e x).val :=
    ⟨_, (hwb.differentiableOn (by simp) _ hpV).hasFDerivWithinAt⟩
  set D₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0).comp DH
  have hg1 : HasFDerivWithinAt (g i ∘ back) D₁ (V ∩ upperHalf) (e x).val :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasFDerivWithinAt _ hDH :)
  have hgx : g i x = 0 := (hbd c hxc).1 hx
  have hD₁P : D₁.comp (coordProj 0) = 0 :=
    hasFDerivWithinAt_comp_coordProj hV hpV.1 hp0 (fun q hq hq0 => by
      rw [Function.comp_apply, Function.comp_apply, hback, hgx]
      exact (hbd c hq.1.2).1 (hline q (hVW hq) hq0)) hg1
  have hD₁pos : 0 < D₁ (EuclideanSpace.single 0 1) := by
    refine lt_of_le_of_ne (hasFDerivWithinAt_single_nonneg hV hpV (fun q hq => ?_) hg1) ?_
    · rw [Function.comp_apply, hback, hgx]; exact (c (back q)).2
    intro h0
    have hD₁ : D₁ = 0 := ContinuousLinearMap.ext fun v => by
      rw [show v = coordProj 0 v + v 0 • EuclideanSpace.single 0 1 by
        ext k; fin_cases k <;> simp [coordProj_apply], map_add, map_smul, ← h0, smul_zero,
        show D₁ (coordProj 0 v) = 0 from DFunLike.congr_fun hD₁P v, add_zero,
        _root_.zero_apply]
    -- the change of coordinates has a right inverse
    set back' : EuclideanSpace ℝ (Fin 3) → M := c.symm ∘ (𝓡∂ 3).symm
    set V' : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (c.target ∩ c.symm ⁻¹' e.source)
    have hV' : IsOpen V' :=
      (c.isOpen_inter_preimage_symm e.open_source).preimage (𝓡∂ 3).continuous_symm
    have hsymc : (𝓡∂ 3).symm (c x).val = c x := (𝓡∂ 3).left_inv _
    have hback' : back' (c x).val = x := by
      show c.symm ((𝓡∂ 3).symm (c x).val) = x
      rw [hsymc, c.left_inv hxc]
    have hxV' : (c x).val ∈ V' ∩ upperHalf :=
      ⟨⟨by rw [hsymc]; exact c.map_source hxc,
        show back' (c x).val ∈ e.source by rw [hback']; exact hxe⟩, (c x).2⟩
    set K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => (e (back' q)).val
    have hK : ContDiffOn ℝ ∞ K (V' ∩ upperHalf) :=
      (((𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).comp
        ((contMDiffOn_chart_symm_model hc).mono fun q hq => ⟨hq.1.1, hq.2⟩)
        fun q hq => hq.1.2).contDiffOn
    have hKeq : ∀ q ∈ V' ∩ upperHalf, back (K q) = back' q := fun q hq => by
      show e.symm ((𝓡∂ 3).symm (e (back' q)).val) = back' q
      rw [show (𝓡∂ 3).symm (e (back' q)).val = e (back' q) from (𝓡∂ 3).left_inv _]
      exact e.left_inv hq.1.2
    have hKx : K (c x).val = (e x).val := by
      show (e (back' (c x).val)).val = (e x).val
      rw [hback']
    have hmaps : MapsTo K (V' ∩ upperHalf) (V ∩ upperHalf) := fun q hq => by
      refine ⟨⟨?_, show back (K q) ∈ c.source by rw [hKeq q hq]; exact c.map_target hq.1.1⟩,
        (e (back' q)).2⟩
      show (𝓡∂ 3).symm (e (back' q)).val ∈ e.target
      rw [show (𝓡∂ 3).symm (e (back' q)).val = e (back' q) from (𝓡∂ 3).left_inv _]
      exact e.map_source hq.1.2
    have hcomp : ∀ q ∈ V' ∩ upperHalf, H (K q) = q := fun q hq => by
      show (c (back (K q))).val = q
      rw [hKeq q hq]
      exact chart_symm_model_symm hq.2 hq.1.1
    have h1 := HasFDerivWithinAt.comp (c x).val (hKx.symm ▸ hDH)
      (hK.differentiableOn (by simp) _ hxV').hasFDerivWithinAt hmaps
    have h2 := (uniqueDiffOn_inter_upperHalf hV' _ hxV').eq h1
      ((hasFDerivWithinAt_id _ _).congr hcomp (hcomp _ hxV'))
    have h3 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      (DFunLike.congr_fun h2 (EuclideanSpace.single 0 1))
    rw [ContinuousLinearMap.comp_apply, show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      (DH _) = D₁ _ from rfl, hD₁] at h3
    simp at h3
  have hdiff := hasFDerivWithinAt_single_nonneg (g := fun q =>
      τ (back q) - w i (back q) * g i (back q)) hV hpV (fun q _ => by
      show τ (back (e x).val) - _ ≤ _
      rw [hback, (hzero x).2 hx, hgx, mul_zero, sub_zero, hsum, sub_nonneg]
      exact Finset.single_le_sum (fun j _ => hterm j _) (Finset.mem_univ i))
    ((hL.mono hVW).sub (hDw.mul hg1))
  simp only [Function.comp_apply, hback, hgx, zero_smul, add_zero, sub_apply,
    smul_apply, smul_eq_mul, sub_nonneg] at hdiff
  exact (lt_of_lt_of_le (mul_pos hi hD₁pos) hdiff).ne'

/-- The boundary of a compact manifold has a collar along which a smooth two-sided surface is a
product: the collar projection keeps the function cutting out the surface near the boundary of
the surface. -/
theorem IsSmoothTwoSidedSurface.exists_boundaryCollar [T2Space M] [CompactSpace M] {S U : Set M}
    {f : M → ℝ} (hS : IsClosed S) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hSf : S = {x ∈ U | f x = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) :
    ∃ (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (ρ : M → M) (τ : M → ℝ) (W : Set M),
      IsSurfaceCollar S c ρ τ ∧ manifoldBoundary 3 M ⊆ range c ∧ IsOpen W ∧
      S ∩ manifoldBoundary 3 M ⊆ W ∧ W ⊆ U ∧ ∀ z ∈ range c ∩ W, f (ρ z) = f z := by
  subst hSf
  have hbd : ∀ (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) {z : M}, z ∈ e.source →
      (z ∈ manifoldBoundary 3 M ↔ (e z).val 0 = 0) := fun e z hz => by
    rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero e hz]
  obtain ⟨τ, hτs, hτ0, hτd⟩ := exists_boundaryFunction (M := M)
  have hTcl : IsClosed (manifoldBoundary 3 M) := by
    rw [show manifoldBoundary 3 M = τ ⁻¹' {0} from ext fun x => ((hτ0 x).2).symm]
    exact isClosed_singleton.preimage hτs.continuous
  -- a neighbourhood of the surface covered by level charts
  set U' : Set M := ⋃ (e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    (_ : e.source ⊆ U ∧ ∀ y ∈ e.source, (e y).val 2 = f y), e.source
  have hU' : IsOpen U' := isOpen_iUnion fun e => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    e.open_source
  obtain ⟨L, hL, hSL, hLU'⟩ := exists_compact_between hS.isCompact hU' fun x hx => by
    obtain ⟨e, he, hxe, hsub, heq⟩ := exists_levelChart hU hf hx.1 (hreg x hx)
    exact mem_iUnion₂.2 ⟨e, he, mem_iUnion.2 ⟨⟨hsub, heq⟩, hxe⟩⟩
  set W := interior L
  have hW : IsOpen W := isOpen_interior
  have hWU : W ⊆ U := fun y hy => by
    obtain ⟨e, he, hy'⟩ := mem_iUnion₂.1 (hLU' (interior_subset hy))
    obtain ⟨h, hye⟩ := mem_iUnion.1 hy'
    exact h.1 hye
  have hfix : ∀ q : EuclideanSpace ℝ (Fin 3), coordProj 0 q = q ↔ q 0 = 0 := fun q =>
    ⟨fun h => h ▸ coordProj_self 0 q, coordProj_eq_self_iff.2⟩
  obtain ⟨ρ, N, h, hTN⟩ : ∃ (ρ : M → M) (N : Set M),
      IsRetractionOn (manifoldBoundary 3 M) (fun z w => z ∈ W → f w = f z) ρ N ∧
        manifoldBoundary 3 M ⊆ N := by
    refine exists_smooth_retraction hTcl fun x _ => ?_
    have hPP : ∀ q, coordProj 0 (coordProj 0 q) = coordProj 0 q := fun q =>
      coordProj_eq_self_iff.2 (coordProj_self 0 q)
    have hPH : ∀ q ∈ upperHalf, coordProj 0 q ∈ upperHalf := fun q _ =>
      (coordProj_self 0 q).ge
    by_cases hxL : x ∈ L
    · obtain ⟨e, he, hx'⟩ := mem_iUnion₂.1 (hLU' hxL)
      obtain ⟨⟨-, heq⟩, hxe⟩ := mem_iUnion.1 hx'
      refine ⟨⟨e, coordProj 0, he, hPP, hPH, fun z hz => (hbd e hz).trans (hfix _).symm,
        fun z hz => ?_⟩, hxe⟩
      by_cases hzW : z ∈ W
      · refine ⟨{b | b 2 = f z}, convex_hyperplane (EuclideanSpace.proj 2).isLinear _,
          show coordProj 0 (e z).val 2 = f z by simp [coordProj_apply, heq z hz],
          fun w hw => ?_⟩
        show (z ∈ W → f w = f z) ↔ (e w).val 2 = f z
        rw [heq w hw]
        exact forall_prop_of_true hzW
      · exact ⟨univ, convex_univ, trivial, fun w _ =>
          iff_of_true (fun h' => absurd h' hzW) trivial⟩
    · set e := (chartAt (EuclideanHalfSpace 3) x).restr Lᶜ
      have hsrc : e.source = (chartAt (EuclideanHalfSpace 3) x).source ∩ Lᶜ :=
        OpenPartialHomeomorph.restr_source' _ _ hL.isClosed.isOpen_compl
      refine ⟨⟨e, coordProj 0, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 3))
          (IsManifold.chart_mem_maximalAtlas x) hL.isClosed.isOpen_compl, hPP, hPH,
        fun z hz => (hbd e hz).trans (hfix _).symm, fun z hz => ?_⟩,
        show x ∈ e.source by rw [hsrc]; exact ⟨mem_chart_source _ x, hxL⟩⟩
      exact ⟨univ, convex_univ, trivial, fun w _ =>
        iff_of_true (fun h' => absurd (interior_subset h') (hsrc ▸ hz).2) trivial⟩
  -- charts of the retraction and the height
  have hchart : ∀ x ∈ manifoldBoundary 3 M, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M,
      ∃ C ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ C.source ∧ C.source ⊆ N ∧
        MapsTo ρ C.source e.source ∧
        ∀ y ∈ C.source, (C y).val =
          coordProj 0 (e (ρ y)).val + τ y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    intro x hx
    set e := chartAt (EuclideanHalfSpace 3) x
    have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas x
    have hxe : x ∈ e.source := mem_chart_source _ x
    obtain ⟨L', hL', hker⟩ := hτd e he x hxe hx
    have hsign : ∀ y ∈ e.source ∩ univ ∩ N, ρ y ∈ e.source →
        0 ≤ (coordProj 0 (e (ρ y)).val +
          τ y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 ∧
        ((coordProj 0 (e (ρ y)).val + τ y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 ↔
          (e y).val 0 = 0) := fun y hy _ => by
      rw [show (coordProj 0 (e (ρ y)).val +
        τ y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = τ y by simp [coordProj_self],
        (hτ0 y).2, hbd e hy.1.1]
      exact ⟨(hτ0 y).1, Iff.rfl⟩
    obtain ⟨C, hC, hxC, hCsub, hρC, hcoord⟩ := h.exists_chart he (coordProj 0)
      (fun q => coordProj_eq_self_iff.2 (coordProj_self 0 q))
      (fun q _ => (coordProj_self 0 q).ge) (fun z hz => (hbd e hz).trans (hfix _).symm)
      (EuclideanSpace.single 0 1) (EuclideanSpace.proj 0) (coordProj_self 0) (by simp)
      isOpen_univ hτs.contMDiffOn hxe hx (hTN hx) (mem_univ x)
      (hL'.mono fun q hq => ⟨hq.1.1, hq.2⟩) hker hsign
    exact ⟨e, he, C, hC, hxC, fun y hy => (hCsub hy).2, hρC, hcoord⟩
  choose e he C hC hxC hCN hρC hcoord using hchart
  -- the part where membership of the surface does not change
  set S := {x ∈ U | f x = 0}
  set O₁ : Set M := (N ∩ (W ∩ ρ ⁻¹' W) ∪ N ∩ (Sᶜ ∩ ρ ⁻¹' Sᶜ)) ∩
    ⋃ (x : manifoldBoundary 3 M), (C x x.2).source
  have hρ : ContinuousOn ρ N := h.smooth.continuousOn
  have hO₁ : IsOpen O₁ := by
    refine (IsOpen.union ?_ ?_).inter (isOpen_iUnion fun x => (C x x.2).open_source)
    · rw [inter_left_comm]
      exact hW.inter (hρ.isOpen_inter_preimage h.isOpen hW)
    · rw [inter_left_comm]
      exact hS.isOpen_compl.inter (hρ.isOpen_inter_preimage h.isOpen hS.isOpen_compl)
  have hTO : manifoldBoundary 3 M ⊆ O₁ := fun x hx => by
    have hρx : ρ x = x := h.eq_self x ⟨hTN hx, hx⟩
    refine ⟨?_, mem_iUnion.2 ⟨⟨x, hx⟩, hxC x hx⟩⟩
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hTN hx, hSL hxS, show ρ x ∈ W by rw [hρx]; exact hSL hxS⟩
    · exact Or.inr ⟨hTN hx, hxS, show ρ x ∈ Sᶜ by rw [hρx]; exact hxS⟩
  have hO₁N : O₁ ⊆ N := fun y hy => hy.1.elim And.left And.left
  obtain ⟨O, hOsub, hO, hTO', hΨ⟩ := exists_isOpenEmbedding_of_charts hTcl.isCompact hO₁ hTO
    (J := Ici (0 : ℝ)) (hρ.mono hO₁N) hτs.continuous.continuousOn
    (fun y hy => h.mem y (hO₁N hy)) (fun y _ => (hτ0 y).1)
    (fun x hx => h.eq_self x ⟨hTN hx, hx⟩) (coordProj 0)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.proj 0) (coordProj_self 0)
    (by simp)
    (fun q _ t ht => show (0 : ℝ) ≤
        (coordProj 0 q + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 by
      simpa [coordProj_self] using ht.out)
    fun x hx => ⟨e x hx, (C x hx).restr O₁,
      by rw [OpenPartialHomeomorph.restr_source' _ _ hO₁]; exact ⟨hxC x hx, hTO hx⟩,
      by rw [OpenPartialHomeomorph.restr_source' _ _ hO₁]; exact inter_subset_right,
      fun y hy => hρC x hx (by rw [OpenPartialHomeomorph.restr_source' _ _ hO₁] at hy; exact hy.1),
      fun z hz hzT => (hfix _).2 ((hbd _ hz).1 hzT),
      fun y hy => hcoord x hx y
        (by rw [OpenPartialHomeomorph.restr_source' _ _ hO₁] at hy; exact hy.1)⟩
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.1 hTcl.isCompact
  have hmidΨ : ∀ x : manifoldBoundary 3 M,
      ((⟨ρ x, h.mem _ (hTN x.2)⟩ : manifoldBoundary 3 M), (⟨τ x, (hτ0 x).1⟩ : Ici (0 : ℝ))) =
        (x, ⟨0, self_mem_Ici⟩) := fun x =>
    Prod.ext (Subtype.ext (h.eq_self _ ⟨hTN x.2, x.2⟩)) (Subtype.ext ((hτ0 _).2.2 x.2))
  obtain ⟨ε, hε, d, hd, hdΨ⟩ := exists_band_of_isOpenEmbedding (K := Ico (0 : ℝ) 1)
    (self_mem_Ici (a := (0 : ℝ))) (fun r hr t => mul_nonneg_iff_of_pos_left hr)
    (by ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]; grind) hΨ
    fun x => ⟨⟨x, hTO' x.2⟩, hmidΨ x⟩
  have hmid : ∀ a : manifoldBoundary 3 M, (d (a, ⟨0, by simp⟩)).val = a := fun a => by
    have := hΨ.injective (a₁ := d (a, ⟨0, by simp⟩)) (a₂ := ⟨a, hTO' a.2⟩) <| by
      refine (Prod.ext (hdΨ _).1 (Subtype.ext ((hdΨ _).2.trans ?_))).trans (hmidΨ a).symm
      exact mul_zero ε
    rw [this]
  have hρd : ∀ p, ρ (d p).val = p.1 := fun p => congrArg Subtype.val (hdΨ p).1
  have hd₁ : ∀ p, (d p).val ∈ O₁ := fun p => hOsub (d p).2
  have hcond : ∀ z ∈ O₁ ∩ W, f (ρ z) = f z := fun z hz => h.cond z (hO₁N hz.1) hz.2
  refine ⟨fun p => (d p).val, ρ, _, W, IsSurfaceCollar.of_scaled hε
    (hO.isOpenEmbedding_subtypeVal.comp hd) (h.smooth.mono ?_) (hτs.contMDiffOn) hρd
    (fun p => (hdΨ p).2) hmid (fun p => ?_) ?_, fun x hx => ⟨_, hmid ⟨x, hx⟩⟩, hW,
    fun x hx => hSL hx.1, hWU, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hO₁N (hd₁ p)
  · rw [← hρd p]
    rcases (hd₁ p).1 with ⟨-, hz, hz'⟩ | ⟨-, hz, hz'⟩
    · show _ ∧ _ ↔ _ ∧ _
      rw [hcond _ ⟨hd₁ p, hz⟩]
      exact and_congr_left fun _ => iff_of_true (hWU hz) (hWU hz')
    · exact iff_of_false hz hz'
  · rintro _ ⟨p, rfl⟩ v hv1 hv2
    obtain ⟨x, hz⟩ := mem_iUnion.1 (hd₁ p).2
    set z := (d p).val
    have hCd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (C x x.2) z :=
      ((contMDiffOn_of_mem_maximalAtlas (hC x x.2)).contMDiffAt
        ((C x x.2).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hinj : Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (C x x.2) z) :=
      OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
        ⟨(contMDiffOn_of_mem_maximalAtlas (hC x x.2)).mdifferentiableOn (by simp),
          (contMDiffOn_symm_of_mem_maximalAtlas (hC x x.2)).mdifferentiableOn (by simp)⟩ hz
    have hed : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (e x x.2) (ρ z) :=
      ((contMDiffOn_of_mem_maximalAtlas (he x x.2)).contMDiffAt
        ((e x x.2).open_source.mem_nhds (hρC x x.2 hz))).mdifferentiableAt (by simp)
    have hρd' : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ρ z :=
      (h.smooth.contMDiffAt (h.isOpen.mem_nhds (hO₁N (hd₁ p)))).mdifferentiableAt (by simp)
    have h1 := (𝓡∂ 3).hasMFDerivAt.comp z hCd.hasMFDerivAt
    have h2 := ((coordProj 0).hasMFDerivAt.comp z ((𝓡∂ 3).hasMFDerivAt.comp z
      (hed.hasMFDerivAt.comp z hρd'.hasMFDerivAt))).add
      (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasMFDerivAt.comp z
          ((hτs.mdifferentiableAt (by simp)).hasMFDerivAt (x := z)))
    have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((C x x.2).open_source.mem_nhds hz)
        fun y hy => hcoord x x.2 y hy))
    refine hinj (Eq.trans ?_ (map_zero _).symm)
    refine (DFunLike.congr_fun h3 v :).trans ?_
    show coordProj 0 (mfderiv (𝓡∂ 3) (𝓡∂ 3) (e x x.2) (ρ z) (mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z v)) +
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = 0
    rw [hv1, hv2, map_zero, zero_smul, add_zero]
    exact map_zero (coordProj 0)
  · rintro z ⟨⟨p, rfl⟩, hzW⟩
    exact hcond _ ⟨hd₁ p, hzW⟩

end

end Canon
