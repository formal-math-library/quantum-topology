/-
The complexes of conjugate paths on the diagrams of conjugate vertices.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel

/-!
# The complexes of conjugate paths

Conjugate diagrams have the same holomorphic discs for conjugate paths of almost complex structures,
be the paths generic or not.  So the relabelling `η` of generators is a chain map between their
complexes.  It follows that a map to the complex of such a path induces a map on homology at
conjugate vertices when it does so at the given vertices.

## Main results

* `Supplements.isEquivariantChainMap_conjugationIso_path`: `η` on the complexes of two paths.
* `Supplements.exists_inducesOnHomology_conjugate`: maps to the complex of a path.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

namespace Supplements

variable {X : BasedThreeManifold} {f : Flavour} {s s' : X.SpinClass}
  {n m : FloerVertex X f s} {n' m' : FloerVertex X f s'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface} {k : m.diagram.Surface ≃ₜ m'.diagram.Surface}
  (hs : SmoothEulerStructure.conj s = s') (hs' : SmoothEulerStructure.conj s' = s)
  {J : m.diagram.StructurePath} {J' : m'.diagram.StructurePath}
include hs hs'

/-- **The complexes of conjugate paths**: the relabelling `η` of the generators of conjugate
vertices is a chain map between the complexes of two conjugate paths on their diagrams. -/
theorem isEquivariantChainMap_conjugationIso_path (hm : m.IsConjugate m' k)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (m.diagram.genus + 1 - 1) → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (m'.diagram.genus + 1 - 1) → ℂ) J')
    (hJJ' : IntertwinesPaths k J fun r x => -J' (1 - r) x) :
    IsEquivariantChainMap m.chainU
      (levelDifferential (fun x y : m.diagram.spinGenerators s =>
        levelCount SymmetricProductSpace.mk (range ∘ m.diagram.lower) (range ∘ m.diagram.upper)
          m.diagram.basepoint J x.1.1 y.1.1) f.levels) m'.chainU
      (levelDifferential (fun x y : m'.diagram.spinGenerators s' =>
        levelCount SymmetricProductSpace.mk (range ∘ m'.diagram.lower) (range ∘ m'.diagram.upper)
          m'.diagram.basepoint J' x.1.1 y.1.1) f.levels) (m.conjugationIso m' k) :=
  ⟨(hm.isEquivariantChainMap_conjugationIso hs hs').1,
    (hm.levelMap_comp_conjugationIso hm hs hs' hs hs' fun _ _ _ _ hx hy i =>
      hm.1.levelCount_eq hJ hJ' hJJ' hx hy i).symm⟩

/-- **Maps to the complex of a path** at conjugate vertices: a map that corresponds under `η` to a
chain map to the complex of a path is a chain map to the complex of the conjugate path. -/
theorem exists_inducesOnHomology_conjugate (hn : n.IsConjugate n' h) (hm : m.IsConjugate m' k)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (m.diagram.genus + 1 - 1) → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin (m'.diagram.genus + 1 - 1) → ℂ) J')
    (hJJ' : IntertwinesPaths k J fun r x => -J' (1 - r) x)
    {σ : n.Chains →ₗ[ZMod 2] m.Chains} {σ' : n'.Chains →ₗ[ZMod 2] m'.Chains}
    (hc : σ' ∘ₗ n.conjugationIso n' h = m.conjugationIso m' k ∘ₗ σ)
    {g : n.floerGroup →ₗ[(ZMod 2)[X]] m.diagram.homology J f (m.diagram.spinGenerators s)}
    (hσ : InducesOnHomology σ g) :
    ∃ g' : n'.floerGroup →ₗ[(ZMod 2)[X]] m'.diagram.homology J' f (m'.diagram.spinGenerators s'),
      InducesOnHomology σ' g' := by
  have e := ((isEquivariantChainMap_conjugationIso_path hs hs' hm hJ hJ' hJJ').comp
    ⟨hσ.2.1, hσ.1⟩).comp (hn.symm.isEquivariantChainMap_conjugationIso hs' hs)
  have hid := hn.symm.conjugationIso_comp hs' hs
  rw [Homeomorph.symm_symm] at hid
  rw [show σ' = (m.conjugationIso m' k ∘ₗ σ) ∘ₗ n'.conjugationIso n h.symm by
    rw [← hc, LinearMap.comp_assoc, hid, LinearMap.comp_id]]
  exact exists_inducesOnHomology e.2 e.1

end Supplements
