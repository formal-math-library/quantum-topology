import Canon.DerivedGeometry.CoordinateSystem
import Canon.MainEquivalence.ContractingChart
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Contracting charts with contracted isomorphisms

The points that two contracting charts have in common on their zero sections are the isomorphisms
between two families of points.  They are *contracted* if a path that does not move the two points
leads from the identity of their algebra to a map that factors through a smaller algebra.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.ContractingChart.CommonPoint`: the universal common point of
  the zero sections of two contracting charts, with such a path.
* `DerivedGeometry.ClassicalPrestack.IsSplitStep`: an open part is another one and the zero
  sections of a set of contracting charts, any two of which have such a common point, with a
  smaller algebra of bounded dimension.
-/

noncomputable section

universe u

open CategoryTheory Polynomial

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- The universal point over a reduced algebra that lies on the zero sections of two contracting
charts, with a path over both charts that contracts its algebra to another one. -/
structure ContractingChart.CommonPoint (c c' : X.ContractingChart) where
  /-- The point. -/
  point : X.obj
  isReduced : IsReduced (X.p.obj point)
  finiteType : Algebra.FiniteType k (X.p.obj point)
  /-- The point lies on the first chart. -/
  fst : c.point ⟶ point
  /-- The point lies on the second chart. -/
  snd : c'.point ⟶ point
  map_fst : c.zeroIdeal ≤ RingHom.ker (X.p.map fst).hom
  map_snd : c'.zeroIdeal ≤ RingHom.ker (X.p.map snd).hom
  existsUnique_hom {y : X.obj} (f : c.point ⟶ y) (g : c'.point ⟶ y) (hy : IsReduced (X.p.obj y))
    (hf : c.zeroIdeal ≤ RingHom.ker (X.p.map f).hom)
    (hg : c'.zeroIdeal ≤ RingHom.ker (X.p.map g).hom) :
    ∃! φ : point ⟶ y, fst ≫ φ = f ∧ snd ≫ φ = g
  /-- The path. -/
  path : X.p.obj point →ₐ[k] (X.p.obj point)[X]
  path_fst (a : X.p.obj c.point) : path ((X.p.map fst).hom a) = C ((X.p.map fst).hom a)
  path_snd (a : X.p.obj c'.point) : path ((X.p.map snd).hom a) = C ((X.p.map snd).hom a)
  eval_one_path (a : X.p.obj point) : (path a).eval 1 = a
  /-- The smaller algebra. -/
  core : Type u
  [commRing : CommRing core]
  [algebra : Algebra k core]
  [core_finiteType : Algebra.FiniteType k core]
  /-- The map to the smaller algebra. -/
  proj : X.p.obj point →ₐ[k] core
  /-- The map from the smaller algebra. -/
  incl : core →ₐ[k] X.p.obj point
  eval_zero_path (a : X.p.obj point) : (path a).eval 0 = incl (proj a)

/-- An open part `U'` is the union of an open part `U` and of the zero sections of a set of
contracting charts in `U'` that lie in `U` elsewhere and have coordinates on their bases, and the
common points of any two of them contract to an algebra of dimension at most `r`. -/
structure IsSplitStep (r : ℕ) (U U' : ObjectProperty X.obj) : Prop where
  le : U ≤ U'
  exists_charts : ∃ 𝒞 : Set X.ContractingChart,
    (∀ c ∈ 𝒞, U' c.point ∧
      (∀ (y : X.obj) (f : c.point ⟶ y), U y ↔ c.zeroIdeal.map (X.p.map f).hom = ⊤) ∧
      let _ := c.commRing
      let _ := c.algebra
      ∃ d, Nonempty (CoordinateSystem k c.base (Fin d))) ∧
    (∀ x : X.obj, Function.Bijective (algebraMap k (X.p.obj x)) → U' x → ¬ U x →
      ∃ c ∈ 𝒞, Nonempty (c.point ⟶ x)) ∧
    ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∃ p : c.CommonPoint c',
      let _ := p.commRing
      ringKrullDim p.core ≤ r

/-- Such a step is a contracting step. -/
theorem IsSplitStep.isContractingStep {r : ℕ} {U U' : ObjectProperty X.obj}
    (h : X.IsSplitStep r U U') : X.IsContractingStep U U' where
  le := h.le
  exists_chart x hx h' hU :=
    have ⟨_, h₁, h₂, _⟩ := h.exists_charts
    have ⟨c, hc, f⟩ := h₂ x hx h' hU
    ⟨c, (h₁ c hc).1, f, (h₁ c hc).2.1⟩

end DerivedGeometry.ClassicalPrestack

end
