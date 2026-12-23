/-
Local retractions onto families of immersed surfaces and local transition maps between them.
-/
import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Local retractions onto families of immersed surfaces

Near an interior point of a smooth family of immersions of a surface there is a smooth map of the
ambient space that reads the coordinates of the surface off the image.  So two families of the same
surface differ near the point by a smooth map of the ambient spaces that keeps the parameter.

## Main results

* `StableMappingClass.Classifying.exists_local_retraction`
-/

open Set Filter Topology Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The chart at an interior point turns smooth families into smooth maps of normed spaces. -/
theorem contDiffAt_comp_extChartAt_symm {G : S × W → V}
    (hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, W)) 𝓘(ℝ, V) ∞ G) (p : S)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ interior (extChartAt (𝓡∂ 2) p).target) (w : W) :
    ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) × W =>
      G ((extChartAt (𝓡∂ 2) p).symm z.1, z.2)) (u, w) := by
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞
      (extChartAt (𝓡∂ 2) p).symm u :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (mem_interior_iff_mem_nhds.1 hu)
  have hf : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × W) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      Prod.fst (u, w) := contDiffAt_fst.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × W) 𝓘(ℝ, W) ∞ Prod.snd (u, w) :=
    contDiffAt_snd.contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 ((hG _).comp (u, w) ((hsymm.comp (u, w) hf).prodMk hs))

/-- **Local retraction.** Near an interior point of a smooth family of immersions a smooth map of
the ambient space recovers the coordinates of the surface. -/
theorem exists_local_retraction {G : S × W → V}
    (hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, W)) 𝓘(ℝ, V) ∞ G) {p : S}
    (hp : (𝓡∂ 2).IsInteriorPoint p) (w : W)
    (hinj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (fun q => G (q, w)) p)) :
    ∃ R : V × W → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ R ∧
      ∀ᶠ z in 𝓝 (p, w), R (G z, z.2) = extChartAt (𝓡∂ 2) p z.1 := by
  set c := extChartAt (𝓡∂ 2) p with hc
  have hu₀ : c p ∈ interior c.target := ModelWithCorners.isInteriorPoint_iff.1 hp
  set h₀ : EuclideanSpace ℝ (Fin 2) × W → V × W := fun z => (G (c.symm z.1, z.2), z.2) with hh₀
  have hh : ∀ z ∈ interior c.target ×ˢ (univ : Set W), ContDiffAt ℝ ∞ h₀ z := fun z hz =>
    (contDiffAt_comp_extChartAt_symm hG p hz.1 z.2).prodMk contDiffAt_snd
  obtain ⟨h, hh', U, hU, hxU, -, hhU⟩ := exists_contDiff_eventuallyEq_of_contDiffAt
    (isOpen_interior.prod isOpen_univ) (mk_mem_prod hu₀ (mem_univ w)) hh
  have hev : h =ᶠ[𝓝 (c p, w)] h₀ := eventually_of_mem (hU.mem_nhds hxU) hhU
  have hinj' : Injective (fderiv ℝ h (c p, w)) := by
    rw [hev.fderiv_eq]
    set g : EuclideanSpace ℝ (Fin 2) × W → V := fun z => G (c.symm z.1, z.2) with hg
    have hgd : HasFDerivAt g (fderiv ℝ g (c p, w)) (c p, w) :=
      ((contDiffAt_comp_extChartAt_symm hG p hu₀ w).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt h₀ ((fderiv ℝ g (c p, w)).prod (ContinuousLinearMap.snd ℝ _ _))
        (c p, w) := hgd.prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    obtain ⟨a, b⟩ := z
    obtain rfl : b = 0 := h2
    refine Prod.ext ((injective_iff_map_eq_zero _).1 hinj a ?_) rfl
    have hs : HasFDerivAt (fun u => g (u, w))
        ((fderiv ℝ g (c p, w)).comp (ContinuousLinearMap.inl ℝ _ W)) (c p) :=
      HasFDerivAt.comp (f := fun u => ((u, w) : EuclideanSpace ℝ (Fin 2) × W)) (g := g) (c p) hgd
        (hasFDerivAt_prodMk_left (c p) w)
    have hr : range (𝓡∂ 2) ∈ 𝓝 (c p) :=
      mem_of_superset (mem_interior_iff_mem_nhds.1 hu₀) (extChartAt_target_subset_range p)
    have hmd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) (fun q => G (q, w)) p :=
      ((hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) p
    have e : mfderiv (𝓡∂ 2) 𝓘(ℝ, V) (fun q => G (q, w)) p =
        fderiv ℝ (fun u => g (u, w)) (c p) := by
      rw [hmd.mfderiv, fderivWithin_of_mem_nhds hr]
      rfl
    rw [e, hs.fderiv]
    exact h1
  obtain ⟨r₀, hr₀⟩ := (fderiv ℝ h (c p, w)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj')
  set r : V × W →L[ℝ] EuclideanSpace ℝ (Fin 2) × W := LinearMap.toContinuousLinearMap r₀
  obtain ⟨τ, hτ, hτq, -⟩ := exists_smooth_localInverse (q := fun z => r (h z))
    (r.contDiff.comp hh') (x := (c p, w)) fun v => by
      rw [show (fun z => r (h z)) = r ∘ h from rfl,
        fderiv_comp _ r.differentiableAt (hh'.differentiable (by simp) _), r.fderiv]
      exact LinearMap.congr_fun hr₀ v
  refine ⟨fun y => (τ (r y)).1, contDiff_fst.comp (hτ.comp r.contDiff), ?_⟩
  have hcc : ContinuousAt (fun z : S × W => (c z.1, z.2)) (p, w) :=
    (ContinuousAt.comp (x := ((p, w) : S × W)) (continuousAt_extChartAt p)
      continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [hcc.eventually hτq, hcc.eventually hev,
    continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)] with z h1 h2 h3
  rw [h2] at h1
  have e : h₀ (c z.1, z.2) = (G z, z.2) := by
    simp only [hh₀, hc, (extChartAt (𝓡∂ 2) p).left_inv h3]
  rw [e] at h1
  rw [h1]

end StableMappingClass.Classifying
