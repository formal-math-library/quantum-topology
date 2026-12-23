/-
The domains and indices of the classes of Whitney disks of a balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Sutured.Floer

/-!
# Domains of classes of a balanced diagram

A function is a class domain of index `μ` from `x` to `y` when it is the domain of a class of
Maslov index `μ` that is zero in the regions that reach the boundary.  These add under
juxtaposition and change sign under reversal, those from a generator to itself are periodic
domains, and the classes that the differential counts give those of index one.

## Main results

* `Sutured.BalancedDiagram.IsClassDomain`: the notion, with `trans` and `symm`.
* `Sutured.BalancedDiagram.IsClassDomain.isPeriodicDomain`
* `Sutured.BalancedDiagram.IsCounted.exists_isClassDomain`
-/

open Set HeegaardFloer
open Manifold3 (circleSet IsPeriodicDomain)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) [Nonempty D.Surface]

/-- The function `f` is the domain of a class from `x` to `y` of Maslov index `μ` and is zero in
the regions that reach the boundary. -/
def IsClassDomain (x y : D.Generator) (f : D.Surface → ℤ) (μ : ℤ) : Prop :=
  ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y,
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ ∀ p ∈ D.outerRegions, f p = 0

variable {D} {x y z : D.Generator} {f g : D.Surface → ℤ} {μ ν : ℤ}

/-- Class domains add under juxtaposition. -/
theorem IsClassDomain.trans (hf : D.IsClassDomain x y f μ) (hg : D.IsClassDomain y z g ν) :
    D.IsClassDomain x z (f + g) (μ + ν) := by
  obtain ⟨φ, hφ, hμ, hφ0⟩ := hf
  obtain ⟨ψ, hψ, hν, hψ0⟩ := hg
  exact ⟨FloerAnalysis.juxtapose φ ψ, FloerAnalysis.isDomain_juxtapose x.2 y.2 z.2 hφ hψ,
    (FloerAnalysis.isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
      x.2 y.2 z.2 hμ hν _).2 rfl, fun p hp => by simp [hφ0 p hp, hψ0 p hp]⟩

/-- The reversed class has the opposite domain and index. -/
theorem IsClassDomain.symm (hf : D.IsClassDomain x y f μ) : D.IsClassDomain y x (-f) (-μ) := by
  obtain ⟨φ, hφ, hμ, hφ0⟩ := hf
  obtain ⟨ψ, -, -, hψ, hν⟩ := FloerAnalysis.exists_inverse_class D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse x.2 y.2 φ
  exact ⟨ψ, hψ f hφ, hν μ hμ, fun p hp => by simp [hφ0 p hp]⟩

/-- The domain of a class from a generator to itself is periodic. -/
theorem IsClassDomain.isPeriodicDomain (hf : D.IsClassDomain x x f μ) :
    IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions f := by
  obtain ⟨φ, hφ, -, hφ0⟩ := hf
  exact hφ.isPeriodicDomain
    (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
    (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hφ0

/-- A counted class has a class domain of index one. -/
theorem IsCounted.exists_isClassDomain
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (hφ : D.IsCounted x y φ) :
    ∃ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      D.IsClassDomain x y f 1 := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  exact ⟨f, hf, φ, hf, (hφ.1 1).2 rfl, fun p hp =>
    ((hφ.2 p hp (f p)).1 ((hf p hp.1 (f p)).2 rfl))⟩

end Sutured.BalancedDiagram

end
