import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.Lemmas.MicrolocalSheaf.Manifold.ChartEmbedding
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheafMicroSupport
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves

/-!
# Locally constant sheaves have no nonzero covectors

Where a sheaf on a manifold is locally constant, its micro-support lies in the zero section.

## Main result

* `MicrolocalSheaf.eq_zero_of_mem_microSupport`
-/

universe w u

open CategoryTheory TopologicalSpace DerivedCategory TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A sheaf that is locally constant along an open set `W` has no nonzero covectors over `W`. -/
theorem eq_zero_of_mem_microSupport {W : Set M} (hW : IsOpen W)
    {F : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M)}
    (hF : IsLocallyConstantOn (X := TopCat.of M) W F) {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ microSupport 𝓘(ℝ, E) ((singleFunctor _ 0).obj F)) (hqW : q.proj ∈ W) : q.2 = 0 := by
  -- the sheaf is constant near the point, on the open set `O`
  obtain ⟨U, hU, hc⟩ := hF ⟨q.proj, hqW⟩
  obtain ⟨A, ⟨e⟩⟩ := hc.mem_essImage
  let O : Opens M := ⟨Subtype.val '' (U : Set W), hW.isOpenMap_subtype_val _ U.2⟩
  have : IsManifold 𝓘(ℝ, E) 1 O := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  -- a chart with values in `O`
  obtain ⟨g, r, hg, hgs, hr, hrg, x, hx⟩ := exists_chartEmbedding (I := 𝓘(ℝ, E)) (N := O)
    (ContinuousLinearEquiv.uniqueProd ℝ E PUnit.{u + 1}) ⟨q.proj, ⟨_, hU, rfl⟩⟩
  have hgU (v) : ∃ h : (g v : M) ∈ W, (⟨g v, h⟩ : W) ∈ U := by
    obtain ⟨w, hw, h⟩ := (g v).2
    exact ⟨h ▸ w.2, by simpa [← h] using hw⟩
  let f' : TopCat.of (PUnit.{u + 1} × E) ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun v ↦ ⟨⟨g v, (hgU v).1⟩, (hgU v).2⟩, by fun_prop⟩
  let f : TopCat.of (PUnit.{u + 1} × E) ⟶ TopCat.of M :=
    f' ≫ U.inclusion' ≫ subspaceInclusion (X := TopCat.of M) W
  have hf : IsSmoothOpenEmbedding 𝓘(ℝ, PUnit.{u + 1} × E) 𝓘(ℝ, E) f :=
    (IsSmoothOpenEmbedding.subtypeVal (I := 𝓘(ℝ, E)) O).comp ⟨hg, hgs, fun _ ↦ ⟨r, hr, hrg⟩⟩
  let i : (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).obj F ≅
      constantSheafObj k (TopCat.of (PUnit.{u + 1} × E)) A :=
    (pullbackCompIso k f' (U.inclusion' ≫ subspaceInclusion (X := TopCat.of M) W)).symm.app F ≪≫
      (TopCat.Sheaf.pullback (ModuleCat.{u} k) f').mapIso
        ((pullbackCompIso k U.inclusion' (subspaceInclusion (X := TopCat.of M) W)).symm.app F ≪≫
          (U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).app _ ≪≫ e.symm) ≪≫
      (pullbackConstantIso k f').app A
  have h := (microSupport_congr (I := 𝓘(ℝ, PUnit.{u + 1} × E))
    (((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedCategorySingleFunctor 0).app F ≪≫
      (singleFunctor _ 0).mapIso i)).trans_subset (microSupport_constant_subset_of_subsingleton k A)
  have h1 : (q.2 : E →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, PUnit.{u + 1} × E) 𝓘(ℝ, E) f x : PUnit.{u + 1} × E →L[ℝ] E) = 0 :=
    h (a := ⟨x, _⟩) ((hf.microSupport_derivedPullback _).symm.subset
      ⟨q, hq, congrArg Subtype.val hx.symm, rfl⟩)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ := hf.surjective_mfderiv x v
  exact DFunLike.congr_fun h1 w

end MicrolocalSheaf
