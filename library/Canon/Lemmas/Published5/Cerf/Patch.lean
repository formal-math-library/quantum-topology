/-
Copies of three-space in the zero level of a function on a four-manifold.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.Published5.Cerf.SolidTori

/-!
# Patches of a level

A patch of the zero level of a function on a four-manifold is an embedding of three-space in it.
Near a regular point there are arbitrarily small patches.  A patch carries solid tori in three-space
to solid tori in the level.

## Main definitions

* `Published5.Cerf.IsPatch h φ`: the map `φ` is a patch of the zero level of `h`.
* `Published5.Cerf.IsSolidTori T`: the maps `T i` parametrise disjoint solid tori in three-space.

## Main results

* `Published5.Cerf.IsPatch.isTubeFamily`: solid tori in three-space give solid tori in the level.
* `Published5.Cerf.exists_isPatch`: existence of small patches.
-/

open Manifold Metric Set Module
open scoped Manifold ContDiff Topology

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The map `φ` embeds three-space, written as `ℂ × ℝ`, in the zero level of the function `h` on the
four-manifold `M`. -/
def IsPatch (h : M → ℝ) (φ : ℂ × ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ φ ∧ Function.Injective φ ∧
    (∀ q, Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) φ q)) ∧ ∀ q, h (φ q) = 0

/-- The maps `T i` parametrise disjoint solid tori in three-space, as in `IsTubeFamily`. -/
def IsSolidTori {n : ℕ} (T : Fin n → ℝ × ℂ → ℂ × ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i (t : ℝ) (w : ℂ), T i (t + 2 * Real.pi, w) = T i (t, w)) ∧
    (∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Function.Injective (fderiv ℝ (T i) (t, w))) ∧
    ∀ i j (s t : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

namespace IsPatch

variable {h : M → ℝ} {φ : ℂ × ℝ → M}

/-- A smooth map into three-space gives a smooth map into the level. -/
theorem contMDiff_comp (hφ : IsPatch h φ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ × ℝ} (hg : ContDiff ℝ ∞ g) : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ fun p => φ (g p) :=
  hφ.1.comp hg.contMDiff

/-- An immersion into three-space gives an immersion into the level. -/
theorem mfderiv_comp_injective (hφ : IsPatch h φ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℂ × ℝ} {p : E} (hg : DifferentiableAt ℝ g p)
    (hinj : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => φ (g p)) p) :=
  Cerf.mfderiv_comp_injective (hφ.1.mdifferentiableAt (by simp)) (hφ.2.2.1 (g p)) hg hinj

/-- The plane in a patch is immersed. -/
theorem mfderiv_plane_injective (hφ : IsPatch h φ) (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) (fun z => φ (z, 0)) z) := by
  have h : HasFDerivAt (fun z : ℂ => (z, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
    hasFDerivAt_prodMk_left z 0
  refine hφ.mfderiv_comp_injective h.differentiableAt ?_
  rw [h.fderiv]
  exact fun a b hab => congrArg Prod.fst hab

/-- A patch carries solid tori in three-space to solid tori in the level. -/
theorem isTubeFamily (hφ : IsPatch h φ) {n : ℕ} {T : Fin n → ℝ × ℂ → ℂ × ℝ} (hT : IsSolidTori T) :
    IsTubeFamily h fun i p => φ (T i p) := by
  refine ⟨fun i => ?_, fun i t w => congrArg φ (hT.2.1 i t w), fun i p => hφ.2.2.2 _,
    fun i t w hw => ?_, fun i j s t w w' hw hw' h' => hT.2.2.2 i j s t w w' hw hw' (hφ.2.1 h')⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hφ.contMDiff_comp (hT.1 i)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hφ.mfderiv_comp_injective ((hT.1 i).differentiable (by simp) _) (hT.2.2.1 i t w hw)

end IsPatch

/-- Near a regular point of the zero level there are arbitrarily small patches. -/
theorem exists_isPatch [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    {x : M} (hx : h x = 0) (hs : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x)) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ φ, IsPatch h φ ∧ φ 0 = x ∧ range φ ⊆ U := by
  obtain ⟨P, e, hpe, -, -, hev, he, he'⟩ := exists_submersionChart hh hs
  have hsnd : ∀ y ∈ e.source, (e y).2 = h y := fun y hy => congrArg Prod.snd (hev y hy)
  have hem : e.symm.MDifferentiable 𝓘(ℝ, _ × ℝ) (𝓡 4) :=
    ⟨he'.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩
  -- a small ball in the level
  have hV : (e.target ∩ e.symm ⁻¹' U) ∈ 𝓝 ((e x).1, (0 : ℝ)) := by
    rw [← hx, ← hsnd x hpe]
    exact Filter.inter_mem (e.open_target.mem_nhds (e.map_source hpe))
      ((e.symm.continuousAt (e.map_source hpe)).preimage_mem_nhds (by rwa [e.left_inv hpe]))
  obtain ⟨V, hVo, hV'⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨W, hW, hVW⟩ := hV'
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hVo
  have hmem : ∀ v, (OpenPartialHomeomorph.univBall (e x).1 r v, (0 : ℝ)) ∈
      e.target ∩ e.symm ⁻¹' U := fun v =>
    hVW ⟨hrV (ThinTube.univBall_mem_ball hr v), mem_of_mem_nhds hW⟩
  have L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)) - finrank ℝ ℝ)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hg : ContDiff ℝ ∞ fun q => (OpenPartialHomeomorph.univBall (e x).1 r (L q), (0 : ℝ)) :=
    (OpenPartialHomeomorph.contDiff_univBall.comp L.contDiff).prodMk contDiff_const
  refine ⟨fun q => e.symm (OpenPartialHomeomorph.univBall (e x).1 r (L q), 0),
    ⟨?_, ?_, fun q => ?_, fun q => ?_⟩, ?_, ?_⟩
  · exact he'.comp_contMDiff hg.contMDiff fun q => (hmem _).1
  · intro q q' hq
    have h1 := e.symm.injOn (hmem _).1 (hmem _).1 hq
    exact L.injective (ThinTube.injective_univBall (congrArg Prod.fst h1))
  · have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4)
        (fun q => e.symm (OpenPartialHomeomorph.univBall (e x).1 r (L q), 0)) q = _ :=
      mfderiv_comp q (hem.mdifferentiableAt (hmem _).1)
        (hg.differentiable (by simp) q).mdifferentiableAt
    rw [h1]
    refine (hem.mfderiv_injective (hmem _).1).comp ?_
    rw [mfderiv_eq_fderiv]
    have h2 : HasFDerivAt (fun q => (OpenPartialHomeomorph.univBall (e x).1 r (L q), (0 : ℝ)))
        (((fderiv ℝ (OpenPartialHomeomorph.univBall (e x).1 r) (L q)).comp
          (L : (ℂ × ℝ) →L[ℝ] _)).prod 0) q :=
      (((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
        (L q)).hasFDerivAt.comp q L.hasFDerivAt).prodMk (hasFDerivAt_const _ _)
    rw [h2.fderiv]
    intro a b hab
    exact L.injective (ThinTube.injective_fderiv_univBall hr _ (congrArg Prod.fst hab))
  · rw [← hsnd _ (e.map_target (hmem _).1), e.right_inv (hmem _).1]
  · show e.symm (OpenPartialHomeomorph.univBall (e x).1 r (L 0), 0) = x
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, ← hx, ← hsnd x hpe]
    exact e.left_inv hpe
  · rintro _ ⟨q, rfl⟩
    exact (hmem _).2

/-- In a level that is not empty there is a patch. -/
theorem AttachingLink.exists_patch [T2Space M] [IsManifold (𝓡 4) ∞ M] (L : AttachingLink M)
    {x : M} (hx : L.cut x = 0) : ∃ φ, IsPatch L.cut φ := by
  obtain ⟨φ, hφ, -⟩ :=
    exists_isPatch L.contMDiff_cut hx (L.isRegularValue_cut x hx).2 Filter.univ_mem
  exact ⟨φ, hφ⟩

end Published5.Cerf
