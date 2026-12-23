/-
A compact set of a surface which is near each point a regular arc carries a vertical framed link.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.CurveLink
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Sets of regular arcs of a surface as framed links

A compact subset of a manifold without boundary which near each of its points is a regular
embedded arc is a union of smooth closed curves
(`BranchedCover.exists_link_of_immersion`, read on a neighbourhood of the subset immersed in a
Euclidean space); so its vertical band is a framed link of the thickened manifold.

## Main definitions and results

* `Skein.IsLocalArc I C y`: near `y` the set `C` is a regular embedded arc.
* `Skein.isLocalArc_of_union`: a regular arc in a set, the rest of which is closed and avoids it.
* `Skein.exists_framedLink_of_isLocalArc`: the framed link over a compact set of local arcs.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

variable (I) in
/-- Near `y` the set `C` is a regular embedded arc: the trace of `C` in some neighbourhood of
`y` is the image of the interval `(-1, 1)` under a smooth curve which is immersed there and
injective on `[-1, 1]`. -/
def IsLocalArc (C : Set X) (y : X) : Prop :=
  ∃ (U : Set X) (γ : ℝ → X), IsOpen U ∧ y ∈ U ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
      γ '' Ioo (-1) 1 = C ∩ U

/-- A curve immersed at `φ t`, followed along `φ` with nonzero derivative at `t`, is immersed
at `t`. -/
theorem mfderiv_comp_ne_zero_of_hasDerivAt {γ : ℝ → X} {φ : ℝ → ℝ} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : HasDerivAt φ d t) (hd : d ≠ 0)
    (h : mfderiv 𝓘(ℝ, ℝ) I γ (φ t) ≠ 0) : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t ≠ 0 := by
  intro h0
  rw [(hγ.hasMFDerivAt.comp t hφ.hasFDerivAt.hasMFDerivAt).mfderiv] at h0
  refine h ?_
  set A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ (φ t) with hA
  have h1 : A.comp (ContinuousLinearMap.toSpanSingleton ℝ d) = 0 := h0
  have h2 : A d = 0 := by simpa using DFunLike.congr_fun h1 (1 : ℝ)
  have h3 : A 1 = 0 := by
    have : d • A 1 = 0 := by rw [← A.map_smul, smul_eq_mul, mul_one, h2]
    exact (smul_eq_zero.1 this).resolve_left hd
  exact ContinuousLinearMap.ext_ring h3

/-- A compact subset of a finite-dimensional manifold has an open neighbourhood with a smooth
map of the manifold into a Euclidean space which is an immersion there. -/
theorem exists_immersion_nhds_of_isCompact [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    [T2Space X] {C : Set X} (hC : IsCompact C) :
    ∃ (W : TopologicalSpace.Opens X) (n : ℕ) (ρ : X → EuclideanSpace ℝ (Fin n)), C ⊆ W ∧
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ρ ∧
      ∀ z ∈ W, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ρ z) := by
  let f : ∀ x : X, SmoothBumpFunction I x := fun x => Classical.choice inferInstance
  have hO : ∀ x, IsOpen {z | ⇑(f x) =ᶠ[𝓝 z] 1} := fun x => isOpen_setOfPred_eventually_nhds
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => {z | ⇑(f x) =ᶠ[𝓝 z] 1})
    fun x _ => (hO x).mem_nhds (f x).eventuallyEq_one
  let W : TopologicalSpace.Opens X :=
    ⟨⋃ x ∈ s, {z | ⇑(f (x : X)) =ᶠ[𝓝 z] 1}, isOpen_iUnion fun x => isOpen_iUnion fun _ => hO x⟩
  let Λ : ({x // x ∈ s} → E) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ ({x // x ∈ s} → E))) := toEuclidean
  let ρ : X → ({x // x ∈ s} → E) := fun z i =>
    f ((i : {x // x ∈ C}) : X) z • extChartAt I ((i : {x // x ∈ C}) : X) z
  have hρ : ContMDiff I 𝓘(ℝ, {x // x ∈ s} → E) ∞ ρ := contMDiff_pi_space.2 fun i =>
    (f ((i : {x // x ∈ C}) : X)).contMDiff_smul contMDiffOn_extChartAt
  refine ⟨W, _, Λ ∘ ρ, fun z hz => ?_, Λ.contDiff.contMDiff.comp hρ, fun z hz => ?_⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hs hz)
    exact mem_iUnion₂.2 ⟨x, hx, hzx⟩
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    have hsrc : z ∈ (chartAt H (x : X)).source := (f (x : X)).support_subset_source
      (show f (x : X) z ≠ 0 by rw [hzx.eq_of_nhds]; exact one_ne_zero)
    have hρz := hρ.mdifferentiable (by simp) z
    let pr : ({x // x ∈ s} → E) →L[ℝ] E := ContinuousLinearMap.proj ⟨x, hx⟩
    have hev : pr ∘ ρ =ᶠ[𝓝 z] extChartAt I (x : X) := by
      filter_upwards [hzx] with w hw
      simp [pr, ρ, hw]
    have h1 : Function.Injective (mfderiv I 𝓘(ℝ, E) (pr ∘ ρ) z) := by
      rw [hev.mfderiv_eq]
      exact (isInvertible_mfderiv_extChartAt (by rwa [extChartAt_source])).injective
    rw [mfderiv_comp z pr.differentiableAt.mdifferentiableAt hρz, mfderiv_eq_fderiv, pr.fderiv]
      at h1
    rw [mfderiv_comp z Λ.differentiableAt.mdifferentiableAt hρz, mfderiv_eq_fderiv, Λ.fderiv]
    intro u v huv
    exact h1 (congrArg pr (Λ.injective huv))

/-- A regular arc in a set, the rest of which is closed and avoids the open arc, is a local arc
of the set at its middle point. -/
theorem isLocalArc_of_union [T2Space X] {C R : Set X} {t a : ℝ} (ha : 0 < a) {c : ℝ → X}
    (hcc : ContinuousOn c (Icc (t - a) (t + a)))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Ioo (t - a) (t + a)))
    (hreg : ∀ s ∈ Ioo (t - a) (t + a), mfderiv 𝓘(ℝ, ℝ) I c s ≠ 0)
    (hinj : InjOn c (Icc (t - a) (t + a))) (hR : IsClosed R)
    (hd : Disjoint (c '' Ioo (t - a) (t + a)) R)
    (hC : C = c '' Icc (t - a) (t + a) ∪ R) : IsLocalArc I C (c t) := by
  -- the parameter is squeezed into the interval by `u ↦ t + (a / 2) sin u`
  let φ : ℝ → ℝ := fun u => t + a / 2 * Real.sin u
  have hφd : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
  have hφm : ∀ u, φ u ∈ Ioo (t - a) (t + a) := fun u => by
    have h1 := Real.abs_sin_le_one u
    rw [abs_le] at h1
    constructor <;> simp only [φ] <;> nlinarith
  have hmono : StrictMonoOn φ (Icc (-1) 1) := fun u hu w hw huw => by
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have := Real.strictMonoOn_sin (a := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (b := w)
      ⟨by linarith [hw.1], by linarith [hw.2]⟩ huw
    simp only [φ]
    nlinarith
  set J := Ioo (φ (-1)) (φ 1)
  have hJimg : φ '' Ioo (-1) 1 = J := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo (by norm_num) hφd.continuous.continuousOn)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hu) hu.1,
      hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (by norm_num)) hu.2⟩
  have hJ : J ⊆ Ioo (t - a) (t + a) := Ioo_subset_Ioo (hφm _).1.le (hφm _).2.le
  have hT : IsCompact (c '' (Icc (t - a) (t + a) \ J)) :=
    (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hcc.mono sdiff_subset)
  have ht : t ∈ J := by
    have : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    constructor <;> simp only [φ, Real.sin_neg] <;> nlinarith
  refine ⟨(R ∪ c '' (Icc (t - a) (t + a) \ J))ᶜ, c ∘ φ, (hR.union hT.isClosed).isOpen_compl,
    ?_, hc.comp_contMDiff hφd.contMDiff hφm, fun u hu h => ?_, ?_, ?_⟩
  · rintro (h | ⟨s, hs, hst⟩)
    · exact Set.disjoint_left.1 hd (mem_image_of_mem c (hJ ht)) h
    · exact hs.2 (hinj hs.1 (Ioo_subset_Icc_self (hJ ht)) hst ▸ ht)
  · exact mfderiv_comp_ne_zero_of_hasDerivAt
      ((hc.contMDiffAt (isOpen_Ioo.mem_nhds (hφm u))).mdifferentiableAt (by simp))
      (((Real.hasDerivAt_sin u).const_mul (a / 2)).const_add t)
      (mul_pos (half_pos ha) (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩)).ne'
      (hreg _ (hφm u)) h
  · exact (hinj.mono Ioo_subset_Icc_self).comp hmono.injOn fun u _ => hφm u
  · rw [image_comp, hJimg, hC]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Or.inl (mem_image_of_mem c (Ioo_subset_Icc_self (hJ hs))), ?_⟩
      rintro (h | ⟨w, hw, hws⟩)
      · exact Set.disjoint_left.1 hd (mem_image_of_mem c (hJ hs)) h
      · exact hw.2 (hinj hw.1 (Ioo_subset_Icc_self (hJ hs)) hws ▸ hs)
    · rintro ⟨(⟨s, hs, rfl⟩ | hz), hzU⟩
      · exact mem_image_of_mem c (not_not.1 fun hsJ =>
          hzU (Or.inr (mem_image_of_mem c ⟨hs, hsJ⟩)))
      · exact absurd (Or.inl hz) hzU

/-- **The framed link over a compact set of local arcs.**  In a manifold without boundary, a
compact set which near each of its points is a regular embedded arc stands under a vertical
framed link of height from `-1` to `1`. -/
theorem exists_framedLink_of_isLocalArc [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X]
    [BoundarylessManifold I X] {C : Set X} (hC : IsCompact C)
    (harc : ∀ y ∈ C, IsLocalArc I C y) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (X × ℝ), (L : Set (X × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨W, N, ρ₀, hCW, hρ₀, himm₀⟩ := exists_immersion_nhds_of_isCompact (I := I) hC
  have himm : ∀ z : W, Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (ρ₀ ∘ Subtype.val) z) := fun z => by
    rw [mfderiv_comp z (hρ₀.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact himm₀ z z.2
  have hval : (Subtype.val : W → X) '' (Subtype.val ⁻¹' C) = C :=
    Subset.antisymm (image_preimage_subset _ _) fun z hz => ⟨⟨z, hCW hz⟩, hz, rfl⟩
  have hcur : BranchedCover.IsSmoothCurves I (Subtype.val ⁻¹' C : Set W) := by
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      exact hval.symm ▸ hC
    obtain ⟨U, γ, hU, hyU, hγ, hreg, hinj, himg⟩ := harc y hy
    -- squeeze the arc into the neighbourhood
    obtain ⟨t, ht, hty⟩ : (y : X) ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hy, hyU⟩
    obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (isOpen_Ioo.mem_nhds ht) (hγ.continuous.continuousAt.preimage_mem_nhds
        (W.2.mem_nhds (show γ t ∈ (W : Set X) from hty ▸ y.2))))
    let ψ : ℝ → ℝ := fun u => t + b / 2 * Real.sin u
    have hψd : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
    have hψm : ∀ u, ψ u ∈ Metric.ball t b := fun u => by
      have h1 := Real.abs_sin_le_one u
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [ψ, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hb)]
      nlinarith [abs_nonneg (Real.sin u)]
    have hmono : StrictMonoOn ψ (Icc (-1) 1) := fun u hu w hw huw => by
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      have := Real.strictMonoOn_sin (a := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (b := w)
        ⟨by linarith [hw.1], by linarith [hw.2]⟩ huw
      simp only [ψ]
      nlinarith
    have hJimg : ψ '' Ioo (-1) 1 = Ioo (ψ (-1)) (ψ 1) := by
      refine Subset.antisymm ?_
        (intermediate_value_Ioo (by norm_num) hψd.continuous.continuousOn)
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hu) hu.1,
        hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (by norm_num)) hu.2⟩
    let δ : ℝ → W := fun u => ⟨γ (ψ u), (hball (hψm u)).2⟩
    classical
    let g : X → W := fun z => if h : z ∈ W then ⟨z, h⟩ else y
    have hg : (fun z : W => g z) = id := funext fun z => dif_pos z.2
    have hδg : δ = g ∘ (γ ∘ ψ) := funext fun u => (congrFun hg (δ u)).symm
    have hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ := fun u => by
      rw [hδg]
      exact ((contMDiffAt_subtype_iff (x := δ u)).1 (hg ▸ contMDiffAt_id)).comp u
        ((hγ.comp hψd.contMDiff) u)
    set T := Icc (-1 : ℝ) 1 \ Ioo (ψ (-1)) (ψ 1)
    have hT : IsClosed (γ '' T) :=
      ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed
    have hsub : Ioo (ψ (-1)) (ψ 1) ⊆ Ioo (-1) 1 := by
      rw [← hJimg]
      rintro _ ⟨u, -, rfl⟩
      exact (hball (hψm u)).1
    refine ⟨Subtype.val ⁻¹' (U \ γ '' T), δ, (hU.sdiff hT).preimage continuous_subtype_val,
      ⟨hyU, ?_⟩, hδ, fun u hu h => ?_, ?_, ?_⟩
    · rintro ⟨w, hw, hwy⟩
      refine hw.2 ?_
      rw [hinj hw.1 (Ioo_subset_Icc_self ht) (hwy.trans hty.symm)]
      have : 0 < Real.sin 1 :=
        Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
      constructor <;> simp only [ψ, Real.sin_neg] <;> nlinarith
    · have h1 := mfderiv_comp_ne_zero_of_hasDerivAt (hγ.mdifferentiable (by simp) (ψ u))
        (((Real.hasDerivAt_sin u).const_mul (b / 2)).const_add t)
        (mul_pos (half_pos hb) (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩)).ne'
        (hreg _ (hball (hψm u)).1)
      refine h1 ?_
      rw [show γ ∘ ψ = Subtype.val ∘ δ from rfl,
        mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (hδ.mdifferentiable (by simp) u), h]
      exact ContinuousLinearMap.comp_zero _
    · intro u hu w hw huw
      exact hmono.injOn hu hw (hinj (Ioo_subset_Icc_self (hball (hψm u)).1)
        (Ioo_subset_Icc_self (hball (hψm w)).1) (congrArg Subtype.val huw))
    · ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : γ (ψ u) ∈ C ∩ U := himg ▸ mem_image_of_mem γ (hball (hψm u)).1
        refine ⟨h1.1, h1.2, ?_⟩
        rintro ⟨w, hw, hwu⟩
        exact hw.2 (hinj hw.1 (Ioo_subset_Icc_self (hball (hψm u)).1) hwu ▸
          hJimg ▸ mem_image_of_mem ψ hu)
      · rintro ⟨hzC, hzU, hzT⟩
        obtain ⟨w, hw, hwz⟩ : (z : X) ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hzC, hzU⟩
        have hwJ : w ∈ Ioo (ψ (-1)) (ψ 1) := by
          by_contra hn
          exact hzT ⟨w, ⟨Ioo_subset_Icc_self hw, hn⟩, hwz⟩
        obtain ⟨u, hu, rfl⟩ : w ∈ ψ '' Ioo (-1) 1 := hJimg.symm ▸ hwJ
        exact ⟨u, hu, Subtype.ext hwz⟩
  obtain ⟨m, K, hK⟩ := BranchedCover.exists_link_of_immersion hcur
    (hρ₀.comp contMDiff_subtype_val) himm
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => ((K i t : W) : X) := fun i =>
    contMDiff_subtype_val.comp (K.contMDiff i)
  let K' : Knot.Link I X m :=
    { toFun := fun i t => (K i t : X)
      contMDiff' := hsm
      periodic' := fun i t => congrArg Subtype.val (K.periodic i t)
      mfderiv_ne_zero' := fun i t h => by
        rw [show (fun t => ((K i t : W) : X)) = Subtype.val ∘ K i from rfl,
          mfderiv_comp t (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
            ((K.contMDiff i).mdifferentiable (by simp) t),
          Manifold.mfderiv_opens_subtype_val] at h
        exact K.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
      injective' := fun i j u w h => K.injective (Subtype.ext h) }
  have hK' : K'.carrier = C := by
    have : K'.carrier = Subtype.val '' K.carrier := by
      simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
      rfl
    rw [this, hK]
    exact hval
  rw [← hK']
  exact exists_framedLink_carrier_prod_Icc K' (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (by norm_num)

end Skein
