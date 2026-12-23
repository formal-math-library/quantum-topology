/-
Heegaard diagrams with a generic complex structure, and their signed numbers of discs.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.HeegaardFloer.IntegralHomology
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Mathlib.Analysis.Complex.Hadamard

/-!
# Heegaard diagrams with a generic complex structure

## Main definitions

* `SeibergWitten.HeegaardPlug.IsGenericDiagram E`: the holomorphic discs of the diagram `E` are
  regular, those of index one are clean at the basepoint, and all are limits of such discs.
* `SeibergWitten.HeegaardPlug.discCount or s x y n`: the signed number of these discs.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- An admissible diagram of positive genus. The constant path at the complex structure of the
symmetric product is generic, the discs of index one are clean at the basepoint, and all discs are
limits of discs with this property. -/
structure IsGenericDiagram (E : AnalyticDiagram o) : Prop where
  genus_pos : 0 < E.genus
  isAdmissible : E.IsAdmissible
  mem_genericPaths : complexStructurePath E.SymProduct ∈ GenericPaths E
  isCleanAt {x y : E.SymProduct} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u)
    (h1 : HasMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) x y u 1)
    (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) :
    IsCleanAt E.basepoint (fun ζ => stripForm u (ζ.re, ζ.im)) ζ
  mem_closure {x y : E.SymProduct} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y u)
    (h : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u) :
    u ∈ closure {v | IsWhitneyDisk (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x y v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) v ∧
      ∀ ζ ∈ verticalStrip 0 1, IsCleanAt E.basepoint (fun ζ => stripForm v (ζ.re, ζ.im)) ζ}

/-- The signed number of the rigid holomorphic discs from `x` to `y` with multiplicity `n` at the
basepoint. -/
def discCount {E : AnalyticDiagram o} (or : E.Orientations) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (x y : E.spinGenerators s) (n : ℤ) : ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ E.lower)
    (range ∘ E.upper) E.basepoint (complexStructurePath E.SymProduct) x.1.1 y.1.1
    (fun φ O => CoherentOrientation.diskSign or (complexStructurePath E.SymProduct) φ O) n

end SeibergWitten.HeegaardPlug
