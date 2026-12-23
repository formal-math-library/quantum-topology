/-
Properly embedded submanifolds of a product with the unit interval cross the ends transversally.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.IccCurve
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Transversality to the ends of a product

Mathlib's immersions are linear in charts, so the height is not critical at the boundary points of a
properly embedded submanifold of `N × [0, 1]`.

## Main results

* `Manifold.IsProperlyEmbedded.not_isCriticalPoint_height`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E E₀ H H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E₀ H₀} [BoundarylessManifold J H₀]
  {A N : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  [TopologicalSpace N] [ChartedSpace H₀ N] [IsManifold J ∞ N] [BoundarylessManifold J N]

/-- **A properly embedded submanifold of `N × [0, 1]` is transverse to the two ends.**  The height
is not critical at a boundary point of the submanifold, if the boundary points are not a
neighbourhood of it. -/
theorem IsProperlyEmbedded.not_isCriticalPoint_height {f : A → N × unitInterval}
    (hf : IsProperlyEmbedded I (J.prod (𝓡∂ 1)) f) {x : A} (hx : I.IsBoundaryPoint x)
    (hd : I.boundary A ∉ 𝓝 x) : ¬ IsCriticalPoint I (fun y => ((f y).2 : ℝ)) x := by
  rintro ⟨-, hcrit⟩
  obtain ⟨F, _, _, h⟩ := hf.isSmoothEmbedding.isImmersion.isImmersionAt x
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  have hfd : MDifferentiableAt I (J.prod (𝓡∂ 1)) f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hψb : ∀ q ∈ ψ.source, (J.prod (𝓡∂ 1)).IsBoundaryPoint q ↔ (ψ q).2.1 0 = 0 := fun q hq => by
    have h1 : IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ ψ q :=
      ⟨{ toPartialEquiv := ψ.toPartialEquiv
         open_source := ψ.open_source
         open_target := ψ.open_target
         contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
         contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas },
        hq, fun _ _ => rfl⟩
    rw [h1.isBoundaryPoint_iff (by simp)]
    have h2 := Set.ext_iff.1 (ModelWithCorners.boundary_of_boundaryless_left (I := J) (J := 𝓡∂ 1)
      (M := H₀) (N := EuclideanHalfSpace 1)) (ψ q)
    exact h2.trans ((and_iff_right (mem_univ _)).trans (mem_boundary_euclideanHalfSpace_iff _))
  have hb : ∀ y, (J.prod (𝓡∂ 1)).IsBoundaryPoint (f y) ↔ I.IsBoundaryPoint y := fun y =>
    Set.ext_iff.1 hf.preimage_boundary y
  let pr : E₀ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ E₀ (EuclideanSpace ℝ (Fin 1)))
  let ι : E →L[ℝ] ℝ := pr.comp ((h.equiv : (E × F) →L[ℝ] E₀ × EuclideanSpace ℝ (Fin 1)).comp
    (ContinuousLinearMap.inl ℝ E F))
  have hι : ∀ y ∈ φ.source, (ψ (f y)).2.1 0 = ι (φ.extend I y) := fun y hy => by
    have h1 := h.writtenInCharts ((φ.extend I).map_source (by rwa [φ.extend_source]))
    have h2 : h.domChart.symm (φ y) = y := φ.left_inv hy
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
      ModelWithCorners.left_inv, h2] at h1
    exact congrArg pr h1
  have hφd : φ.MDifferentiable I I :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) h.domChart_mem_maximalAtlas) hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) h.domChart_mem_maximalAtlas) hy).mdifferentiableWithinAt⟩
  have hψs : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun q => (ψ q).2.1 0) (f x) :=
    pr.contMDiff.contMDiffAt.comp (f x)
      ((ψ.contMDiffOn_extend h.codChart_mem_maximalAtlas).contMDiffAt
        (ψ.open_source.mem_nhds h.mem_codChart_source))
  have hz : ∀ z, ι z = 0 := fun z => by
    obtain ⟨v, rfl⟩ := hφd.mfderiv_surjective hxφ z
    have h1 : mfderiv I 𝓘(ℝ, ℝ) ((fun q => (ψ q).2.1 0) ∘ f) x v = 0 := by
      set w : E₀ × EuclideanSpace ℝ (Fin 1) := mfderiv I (J.prod (𝓡∂ 1)) f x v with hw
      -- the vector has no vertical part
      have h2 : w.2 = 0 := by
        have e1 := (contMDiff_subtypeVal_Icc (n := ∞) (x := (0 : ℝ)) (y := 1)).mdifferentiableAt
          (by simp) (x := (f x).2)
        have e2 := (e1.hasMFDerivAt.comp x
          ((hasMFDerivAt_snd (f x)).comp x hfd.hasMFDerivAt)).mfderiv
        have e3 := DFunLike.congr_fun (e2.symm.trans hcrit) v
        exact injective_mfderiv_subtypeVal_Icc (f x).2 (e3.trans (map_zero _).symm)
      -- the chart maps the level of the point to the boundary
      have h3 : HasMFDerivAt J (J.prod (𝓡∂ 1)) (fun n : N => (n, (f x).2)) (f x).1
          (ContinuousLinearMap.inl ℝ E₀ (EuclideanSpace ℝ (Fin 1))) :=
        (hasMFDerivAt_id (I := J) (f x).1).prodMk
          (hasMFDerivAt_const (I := J) (I' := 𝓡∂ 1) (f x).2 _)
      have h4 := (hψs.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f x).1 h3
      have h5 : (fun q => (ψ q).2.1 0) ∘ (fun n : N => (n, (f x).2)) =ᶠ[𝓝 (f x).1]
          fun _ => (0 : ℝ) := by
        have e1 : ∀ q : N × unitInterval, (J.prod (𝓡∂ 1)).IsBoundaryPoint q ↔
            (𝓡∂ 1).IsBoundaryPoint q.2 := fun q =>
          (Set.ext_iff.1 (ModelWithCorners.boundary_of_boundaryless_left (I := J) (J := 𝓡∂ 1)
            (M := N) (N := unitInterval)) q).trans (and_iff_right (mem_univ _))
        have e2 : ∀ᶠ n in 𝓝 (f x).1, (n, (f x).2) ∈ ψ.source :=
          (Continuous.prodMk_left (f x).2).continuousAt.eventually
            (ψ.open_source.mem_nhds h.mem_codChart_source)
        filter_upwards [e2] with n hn
        exact (hψb _ hn).1 ((e1 (n, (f x).2)).2 ((e1 (f x)).1 ((hb x).2 hx)))
      have h6 := DFunLike.congr_fun (h4.mfderiv.symm.trans (h5.mfderiv_eq.trans mfderiv_const)) w.1
      have h7 : w = (w.1, 0) := Prod.ext rfl h2
      rw [mfderiv_comp x (hψs.mdifferentiableAt (by simp)) hfd]
      show mfderiv (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (fun q => (ψ q).2.1 0) (f x) w = 0
      rw [h7]
      exact h6
    have h2 : ((fun q => (ψ q).2.1 0) ∘ f) =ᶠ[𝓝 x] ι ∘ (I ∘ φ) := by
      filter_upwards [φ.open_source.mem_nhds hxφ] with y hy using hι y hy
    have h3 := ι.hasFDerivAt.hasMFDerivAt.comp x
      (I.hasMFDerivAt.comp x (hφd.mdifferentiableAt hxφ).hasMFDerivAt)
    exact (DFunLike.congr_fun (h2.mfderiv_eq.trans h3.mfderiv) v).symm.trans h1
  refine hd (mem_of_superset (φ.open_source.mem_nhds hxφ) fun y hy => (hb y).1 ?_)
  rw [hψb _ (h.source_subset_preimage_source hy), hι y hy, hz]

end Manifold
