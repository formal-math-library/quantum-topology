import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.ModuleWeakEquivalences

/-!
# Deformations invert quasi-isomorphisms

The deformations of a point of any prestack over `K` invert the maps of simplicial modules that
are quasi-isomorphisms on normalised chains.

## Main results

* `LanglandsSpectral.isLocalAlong_deformationsOver_of_quasiIso`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- **Deformations invert quasi-isomorphisms.** -/
theorem isLocalAlong_deformationsOver_of_quasiIso (hσ : Y.proj.app _ σ = pointVertex K)
    {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : QuasiIso ((normalisedChains K).map f)) :
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) (deformationsOver K Y σ) :=
  isLocalAlong_deformationsOver_edge hσ f (isInvertibleEdge_squareZero_of_quasiIso f hf)

end SatakeTheory.RankOne.LanglandsSpectral

end
