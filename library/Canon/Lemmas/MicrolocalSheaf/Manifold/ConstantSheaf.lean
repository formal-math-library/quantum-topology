import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentChart
import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.Lemmas.MicrolocalSheaf.Manifold.MicroSupport
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# The constant sheaf and charts

The inverse image of a constant sheaf is constant. So the micro-support of the constant sheaf of
a manifold lies in the zero section as soon as this holds for the model space, lifted to the
universe of the manifold.

## Main results

* `MicrolocalSheaf.derivedInverseImageConstantIso`.
* `MicrolocalSheaf.microSupport_constant_subset_of_model`.
-/

universe w w' u v

open CategoryTheory Limits TopologicalSpace Opposite Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Ring k]

/-- The constant sheaf with fibre `A`. -/
abbrev constantSheafObj (X : TopCat.{u}) (A : ModuleCat.{u} k) :
    TopCat.Sheaf (ModuleCat.{u} k) X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj A

variable {X Y : TopCat.{u}}

/-- The inverse image of a constant sheaf is the constant sheaf. -/
def pullbackConstantIso (f : X ⟶ Y) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k) ⋙
        TopCat.Sheaf.pullback (ModuleCat.{u} k) f ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) :=
  Adjunction.leftAdjointUniq
    (((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{u} k)
      (T := ⊤) isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f)).ofNatIsoRight
        (Iso.refl _ : TopCat.Sheaf.pushforward (ModuleCat.{u} k) f ⋙
          (sheafSections (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).obj (op ⊤) ≅
          (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (op ⊤)))
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{u} k) (T := ⊤) isTerminalTop)

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The derived inverse image of a constant sheaf is the constant sheaf. -/
def derivedInverseImageConstantIso (f : X ⟶ Y) (A : ModuleCat.{u} k) :
    (derivedInverseImage k f).obj
        ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k Y A)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k X A) :=
  (((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedCategorySingleFunctor 0).app _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((pullbackConstantIso k f).app A)

section Manifold

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- The micro-support of a constant sheaf lies in the zero section if this holds on a finite
dimensional normed space of the same universe isomorphic to the model. -/
theorem microSupport_constant_subset_of_model {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (L : V ≃L[ℝ] E)
    [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of V))] (A : ModuleCat.{u} k)
    (h : microSupport 𝓘(ℝ, V) ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of V) A)) ⊆ {p | p.2 = 0}) :
    microSupport 𝓘(ℝ, E) ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of M) A)) ⊆ {p | p.2 = 0} := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro q hq
  obtain ⟨e, he, hqe⟩ := exists_isChartOntoModel (E := E) q.proj
  let g : V → M := fun v => e.symm (L v)
  let r : M → V := fun x => L.symm (e x)
  have hg : Topology.IsOpenEmbedding g :=
    (e.symm.isOpenEmbedding (by simp [he.target_eq])).comp L.toHomeomorph.isOpenEmbedding
  have hgs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) 1 g :=
    (he.contMDiff_symm.comp L.toContinuousLinearMap.contMDiff).of_le (by simp)
  have hrange : range g ⊆ e.source := by
    rintro _ ⟨v, rfl⟩
    exact he.symm_mem_source _
  have hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) 1 r (range g) :=
    ((L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn he.smooth).of_le (by simp)).mono
      hrange
  have hrg : ∀ v, r (g v) = v := fun v => by
    simp [r, g, e.right_inv (he.mem_target _)]
  have hgr : ∀ᶠ x in 𝓝 q.proj, g (r x) = x := by
    filter_upwards [e.open_source.mem_nhds hqe] with x hx
    simp [r, g, e.left_inv hx]
  have hq0 : g (r q.proj) = q.proj := hgr.self_of_nhds
  have hmem : q.proj ∈ range g := ⟨_, hq0⟩
  have hback : covectorTransport 𝓘(ℝ, V) 𝓘(ℝ, E) g r
      (covectorTransport 𝓘(ℝ, E) 𝓘(ℝ, V) r g q) = q :=
    covectorTransport_covectorTransport
      ((hr.contMDiffAt (hg.isOpen_range.mem_nhds hmem)).mdifferentiableAt one_ne_zero)
      (hgs.mdifferentiable one_ne_zero _) hgr
  have h0 := h ((congrArg (covectorTransport 𝓘(ℝ, E) 𝓘(ℝ, V) r g q ∈ ·)
    (microSupport_congr (derivedInverseImageConstantIso k
      (TopCat.ofHom ⟨g, hg.continuous⟩ : TopCat.of V ⟶ TopCat.of M) A))).mp
    ((mem_microSupport_derivedInverseImage_iff hg hgs hr hrg _ _).2 (hback.symm ▸ hq)))
  show q.2 = 0
  rw [← hback]
  show ((covectorTransport 𝓘(ℝ, E) 𝓘(ℝ, V) r g q).2 : V →L[ℝ] ℝ).comp _ = 0
  rw [show ((covectorTransport 𝓘(ℝ, E) 𝓘(ℝ, V) r g q).2 : V →L[ℝ] ℝ) = 0 from h0]
  exact ContinuousLinearMap.zero_comp _

end Manifold

end MicrolocalSheaf
