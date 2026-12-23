import Canon.Lemmas.Port.Manifold.Glue
import Canon.Lemmas.Port.Topology.SingularHomology.MayerVietoris
import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# First cohomology classes on a glued manifold

Homomorphisms on the first homology of two collared manifolds that agree on the glued piece of
boundary come from one on the first homology of the glued manifold: the two pieces, each thickened
a little past the seam, retract to the pieces and meet in a band round the seam. This one is
unique when the points of the seam inject into the components of one of the pieces, and on each
thickened piece it is the homomorphism of the piece.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port.Manifold.CollarGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
  {W₁ : Type} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  (G : CollarGluing J Y W₁ W₂)

/-- Homotopic maps agree on singular homology. -/
theorem singularHomologyMap_eq_of_homotopic {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f g : C(X, Z)} (h : f.Homotopic g) (x : singularHomology 1 X) :
    singularHomologyMap 1 f x = singularHomologyMap 1 g x := by
  obtain ⟨H⟩ := h
  have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℤ ℤ) 1
  exact DFunLike.congr_fun
    (congrArg (fun m ↦ m.hom.toAddMonoidHom) e :
      singularHomologyMap 1 f = singularHomologyMap 1 g) x

/-! ### The band where the thickened pieces meet -/

/-! ### The thickened pieces -/

end Port.Manifold.CollarGluing

end
