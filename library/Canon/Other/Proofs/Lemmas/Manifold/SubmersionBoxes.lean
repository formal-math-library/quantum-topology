import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Boxes about a regular point of a map to a vector space

About a point where a smooth map to a vector space is submersive there are arbitrarily small open
sets on which it is the projection of a product with convex factors: the preimage of every convex
set in such a box is preconnected, and its closure holds each point of the box at which the value
lies in the closure of the convex set.

## Main results

* `Canon.exists_submersion_box`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- About a point where `G` is submersive there are small open sets which read, by `G` and further
coordinates, as products of convex sets. -/
theorem exists_submersion_box {G : M → V} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ G) {x : M}
    (hx : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x)) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ IsOpen (G '' W) ∧ Convex ℝ (G '' W) ∧
      ∀ C : Set V, Convex ℝ C →
        IsPreconnected (W ∩ G ⁻¹' C) ∧
          ∀ y ∈ W, G y ∈ closure C → y ∈ closure (W ∩ G ⁻¹' C) := by
  let L : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x
  set c := chartAt E x
  obtain ⟨π₀, hπ₀⟩ := L.ker.subtype.exists_leftInverse_of_injective L.ker.ker_subtype
  let π : E →L[ℝ] L.ker := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ w : L.ker, π w = w := fun w => LinearMap.congr_fun hπ₀ w
  have hmd := mdifferentiable_chart (I := 𝓘(ℝ, E)) x
  have hxc : x ∈ c.source := mem_chart_source E x
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x
  have hD : Bijective D := hmd.mfderiv_bijective hxc
  let De : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective D.toLinearMap hD
  let Di : E →L[ℝ] E := LinearMap.toContinuousLinearMap De.symm.toLinearMap
  let H : M → V × L.ker := fun y => (G y, π (Di (c y)))
  have hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V × L.ker) ∞ H c.source :=
    hG.contMDiffOn.prodMk_space
      ((π.comp Di).contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)))
  have hG' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x L :=
    ((hG x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, L.ker) (fun y => π (Di (c y))) x ((π.comp Di).comp D) :=
    (π.comp Di).hasFDerivAt.hasMFDerivAt.comp x (hmd.mdifferentiableAt hxc).hasMFDerivAt
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V × L.ker) H x) := by
    have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V × L.ker) H x (L.prod ((π.comp Di).comp D)) :=
      ⟨hG'.1.prodMk hc'.1, hG'.2.prodMk hc'.2⟩
    rw [hd.mfderiv]
    have hDi : ∀ v, Di (D v) = v := fun v => De.symm_apply_apply v
    let A : E →L[ℝ] V × L.ker := L.prod ((π.comp Di).comp D)
    show Bijective A
    refine ⟨(injective_iff_map_eq_zero A).2 fun v hv => ?_, fun w => ?_⟩
    · simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hDi,
        Prod.mk_eq_zero] at hv
      exact (congrArg Subtype.val ((hπ ⟨v, hv.1⟩).symm.trans hv.2) :)
    · obtain ⟨v, hv⟩ : ∃ v : E, L v = w.1 := hx w.1
      refine ⟨v + (((w.2 - π v : L.ker)) : E), ?_⟩
      have hk : L ((w.2 - π v : L.ker) : E) = 0 := (w.2 - π v).2
      simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hDi, map_add,
        hk, hπ, Prod.mk_add_mk, add_zero, add_sub_cancel]
      exact Prod.ext hv rfl
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv c.open_source hH hxc hbij
  set e := Φ.toOpenPartialHomeomorph
  have hnh : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (H x) := by
    have h1 : Φ x = H x := (hΦ hxΦ).symm
    rw [← h1]
    refine inter_mem (e.open_target.mem_nhds (e.map_source hxΦ))
      ((e.continuousAt_symm (e.map_source hxΦ)).preimage_mem_nhds ?_)
    rwa [e.left_inv hxΦ]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnh
  have hHe : ∀ w ∈ ball (H x) r, G (e.symm w) = w.1 := fun w hw => by
    have h1 := hΦ (e.map_target (hball hw).1)
    exact (congrArg Prod.fst h1).trans (congrArg Prod.fst (e.right_inv (hball hw).1))
  have himg : G '' (e.symm '' ball (H x) r) = ball (G x) r := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hHe w hw]
      rw [← ball_prod_same] at hw
      exact hw.1
    · intro hv
      have hw : (v, π (Di (c x))) ∈ ball (H x) r := by
        rw [← ball_prod_same]
        exact ⟨hv, mem_ball_self hr⟩
      exact ⟨_, ⟨_, hw, rfl⟩, hHe _ hw⟩
  have hpre : ∀ C : Set V, e.symm '' ball (H x) r ∩ G ⁻¹' C =
      e.symm '' ((ball (G x) r ∩ C) ×ˢ ball (π (Di (c x))) r) := by
    intro C
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hC⟩
      refine ⟨w, ?_, rfl⟩
      rw [mem_preimage, hHe w hw] at hC
      rw [← ball_prod_same] at hw
      exact ⟨⟨hw.1, hC⟩, hw.2⟩
    · rintro ⟨w, ⟨⟨hw₁, hwC⟩, hw₂⟩, rfl⟩
      have hw : w ∈ ball (H x) r := by
        rw [← ball_prod_same]
        exact ⟨hw₁, hw₂⟩
      exact ⟨⟨w, hw, rfl⟩, by rwa [mem_preimage, hHe w hw]⟩
  have hex : e.symm (H x) = x := by
    rw [show H x = e x from hΦ hxΦ, e.left_inv hxΦ]
  refine ⟨e.symm '' ball (H x) r, e.isOpen_image_symm_of_subset_target isOpen_ball
    fun w hw => (hball hw).1, ⟨H x, mem_ball_self hr, hex⟩,
    image_subset_iff.2 fun w hw => (hball hw).2, himg ▸ isOpen_ball, himg ▸ convex_ball _ _,
    fun C hC => ⟨?_, ?_⟩⟩
  · rw [hpre]
    refine (((convex_ball _ _).inter hC).prod (convex_ball _ _)).isPreconnected.image _
      (e.continuousOn_symm.mono fun w hw => (hball ?_).1)
    rw [← ball_prod_same]
    exact ⟨hw.1.1, hw.2⟩
  · rintro _ ⟨w, hw, rfl⟩ hGw
    rw [hHe w hw] at hGw
    rw [hpre]
    have hw' := hw
    rw [← ball_prod_same] at hw'
    have h1 : w ∈ closure ((ball (G x) r ∩ C) ×ˢ ball (π (Di (c x))) r) := by
      rw [closure_prod_eq]
      exact ⟨isOpen_ball.inter_closure ⟨hw'.1, hGw⟩, subset_closure hw'.2⟩
    exact (e.continuousAt_symm (hball hw).1).continuousWithinAt.mem_closure_image h1

end Canon
