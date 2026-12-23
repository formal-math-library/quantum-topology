import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Chart embeddings of a normed space and their products with the line

Every point of a manifold without boundary is in the range of a `C¹` open embedding, with `C¹`
inverse, of any normed space isomorphic to the model. The product of such maps with the identity
of the line is again one, and its differential is the identity along the line.

## Main results

* `MicrolocalSheaf.exists_chartEmbedding`.
* `MicrolocalSheaf.mfderiv_prodMap_id_apply`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every point lies in the range of a `C¹` open embedding of a normed space isomorphic to the
model that has a `C¹` inverse. -/
theorem exists_chartEmbedding [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 N]
    (L : V ≃L[ℝ] E) (x₀ : N) :
    ∃ (g : C(V, N)) (r : N → V), IsOpenEmbedding g ∧ ContMDiff 𝓘(ℝ, V) I 1 g ∧
      ContMDiffOn I 𝓘(ℝ, V) 1 r (range g) ∧ (∀ v, r (g v) = v) ∧ x₀ ∈ range g := by
  let e := extChartAt I x₀
  obtain ⟨b, rb, -, -, hb, hbt, hbs, hrb, hrbb, hb0, -, -⟩ :=
    exists_radial_embedding (e x₀) ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
  let f : V → N := fun v => e.symm (b (L v))
  have hfs : ContMDiff 𝓘(ℝ, V) I 1 f :=
    (contMDiffOn_extChartAt_symm x₀).comp_contMDiff
      (hbs.contMDiff.comp L.toContinuousLinearMap.contMDiff) fun v => hbt (mem_range_self _)
  have hrf : ∀ v, L.symm (rb (e (f v))) = v := fun v => by
    simp [f, e.right_inv (hbt (mem_range_self _)), hrbb]
  have hopen : IsOpenMap f := fun W hW => by
    have hS : b '' (L '' W) ⊆ e.target := (image_subset_range _ _).trans hbt
    rw [show f '' W = e.symm '' (b '' (L '' W)) by simp only [f, image_image],
      e.symm_image_eq_source_inter_preimage hS]
    exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      (hb.isOpenMap _ (L.toHomeomorph.isOpenMap _ hW))
  refine ⟨⟨f, hfs.continuous⟩, fun y => L.symm (rb (e y)),
    IsOpenEmbedding.of_continuous_injective_isOpenMap hfs.continuous
      (fun v v' h => by rw [← hrf v, ← hrf v']; exact congrArg _ (congrArg rb (congrArg e h)))
      hopen, hfs, ?_, hrf, ?_⟩
  · refine L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (hrb.contMDiffOn.comp ((contMDiffOn_extChartAt (x := x₀)).mono ?_) ?_)
    · rintro _ ⟨v, rfl⟩
      rw [← extChartAt_source I]
      exact e.map_target (hbt (mem_range_self _))
    · rintro _ ⟨v, rfl⟩
      exact ⟨L v, (e.right_inv (hbt (mem_range_self _))).symm⟩
  · obtain ⟨s, -, hs⟩ := hb0 0
    exact ⟨0, by simp [f, hs, e]⟩

/-- The product of a `C¹` map from a normed space with the identity of the line is `C¹`. -/
theorem contMDiff_prodMap_id {g : V → N} (hg : ContMDiff 𝓘(ℝ, V) I 1 g) :
    ContMDiff 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) 1 (Prod.map g (id : ℝ → ℝ)) :=
  (hg.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

/-- The product of a `C¹` map to a normed space with the identity of the line is `C¹`. -/
theorem contMDiffOn_prodMap_id {r : N → V} {s : Set N} (hr : ContMDiffOn I 𝓘(ℝ, V) 1 r s) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × ℝ) 1 (Prod.map r (id : ℝ → ℝ)) (Prod.fst ⁻¹' s) :=
  (hr.comp contMDiff_fst.contMDiffOn fun _ h => h).prodMk_space contMDiff_snd.contMDiffOn

/-- The differential of the product with the identity of the line. -/
theorem mfderiv_prodMap_id_apply {r : N → V} {p : N × ℝ} (hr : MDifferentiableAt I 𝓘(ℝ, V) r p.1)
    (v : E × ℝ) :
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × ℝ) (Prod.map r (id : ℝ → ℝ)) p : E × ℝ →L[ℝ] V × ℝ) v =
      ((mfderiv I 𝓘(ℝ, V) r p.1 : E →L[ℝ] V) v.1, v.2) := by
  have h₁ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) (fun q : N × ℝ => r q.1) p :=
    hr.comp p mdifferentiableAt_fst
  have h₂ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : N × ℝ => q.2) p :=
    mdifferentiableAt_snd
  have h := h₁.hasMFDerivAt.prodMk h₂.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at *
  erw [h.mfderiv]
  refine Prod.ext ?_ ?_
  · show (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) (fun q : N × ℝ => r q.1) p : E × ℝ →L[ℝ] V) v = _
    erw [mfderiv_comp p hr mdifferentiableAt_fst, mfderiv_fst]
    rfl
  · show (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : N × ℝ => q.2) p : E × ℝ →L[ℝ] ℝ) v = _
    erw [mfderiv_snd]
    rfl

/-- The differential of the product of a map from a normed space with the identity of the line. -/
theorem mfderiv_prodMap_id_apply' {g : V → N} {p : V × ℝ} (hg : MDifferentiableAt 𝓘(ℝ, V) I g p.1)
    (v : V × ℝ) :
    (mfderiv 𝓘(ℝ, V × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g (id : ℝ → ℝ)) p : V × ℝ →L[ℝ] E × ℝ) v =
      ((mfderiv 𝓘(ℝ, V) I g p.1 : V →L[ℝ] E) v.1, v.2) := by
  have hf : MDifferentiableAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ, V) (Prod.fst : V × ℝ → V) p :=
    differentiableAt_fst.mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ, V × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : V × ℝ → ℝ) p :=
    differentiableAt_snd.mdifferentiableAt
  erw [mfderiv_prodMk (hg.comp p hf) hs]
  refine Prod.ext ?_ ?_
  · show (mfderiv 𝓘(ℝ, V × ℝ) I (g ∘ Prod.fst) p : V × ℝ →L[ℝ] E) v = _
    erw [mfderiv_comp p hg hf, mfderiv_eq_fderiv, fderiv_fst]
    rfl
  · show (mfderiv 𝓘(ℝ, V × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : V × ℝ → ℝ) p : V × ℝ →L[ℝ] ℝ) v = _
    erw [mfderiv_eq_fderiv, fderiv_snd]
    rfl

end MicrolocalSheaf
