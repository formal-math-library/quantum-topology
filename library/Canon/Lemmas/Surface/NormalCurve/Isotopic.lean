/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ClosedDomain.NormalMonomials
import Canon.Lemmas.Skein.CurveClassIsotopy
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurveClass

/-!
# Isotopic normal curves have the same edge numbers

A subset in normal position with respect to a smooth ideal triangulation of a surface without
boundary meets every edge in the least number of points possible within its isotopy class. Here it
is shown that two isotopic subsets in normal position have the same edge numbers. The edge numbers
are the exponents of the greatest monomial of the quantum trace of the class of the subset in the
skein algebra, and the class does not change under an isotopy.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.eq_of_smoothIsotopic`: isotopic subsets in normal
  position have the same edge numbers.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_eq_of_loopHomotopic`: two freely homotopic simple
  closed curves in normal position meet every edge in the same number of points.
-/

open scoped Manifold ContDiff
open Set

universe u v t

namespace Surface.IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E}

/-- **Isotopic subsets in normal position have the same edge numbers.** -/
theorem IsNormalCurve.eq_of_smoothIsotopic {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {C D : Set S} {k l : E → ℤ} (hC : lam.IsNormalCurve C k)
    (hD : lam.IsNormalCurve D l) (hCD : SmoothIsotopic C D) : k = l := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  obtain ⟨T, -, hT⟩ := Skein.exists_linearMap_isUnit_repr_curveClass (R := ℤ) 1 o lam h
  obtain ⟨hk, hk'⟩ := hT C k hC
  obtain ⟨hl, hl'⟩ := hT D l hD
  obtain ⟨n, γ, hγ, rfl, -⟩ := hC
  rw [← Skein.curveClass_eq_of_smoothIsotopic o ℤ _ hγ.isSmoothSimpleClosedCurve
    hγ.pairwise_disjoint_range hCD] at hl hl'
  exact le_antisymm (hl' k hk.ne_zero) (hk' l hl.ne_zero)

/-- **Homotopic curves in normal position have the same edge numbers.** Two simple closed curves in
normal position, one of which is freely homotopic to the other run forwards or backwards, meet every
edge in the same number of points. -/
theorem IsNormalSystem.ncard_eq_of_loopHomotopic {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ γ' : ℝ → S} (hγ : lam.IsNormalSystem fun _ : Fin 1 => γ)
    (hγ' : lam.IsNormalSystem fun _ : Fin 1 => γ') {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hH : LoopHomotopic γ fun s => γ' (ε * s)) (e : E) :
    (range γ ∩ lam.edgeSet e).ncard = (range γ' ∩ lam.edgeSet e).ncard := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  have hm : IsSmoothMulticurve (⋃ _ : Fin 1, range γ) :=
    ⟨1, fun _ => range γ, fun i => ⟨hγ.isSmoothSimpleClosedCurve i,
      hγ.not_boundsSmoothDisk_range h i⟩, hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨hs, hU⟩ := hγ'.toIsCurveSystem.comp_equiv_mul (Equiv.refl _) fun _ => hε
  have hiso := (hγ.toIsCurveSystem.smoothIsotopic_of_homotopic o hs hm fun _ => hH).2
  rw [hU] at hiso
  have hk : lam.IsNormalCurve (⋃ _ : Fin 1, range γ)
      fun e => (((⋃ _ : Fin 1, range γ) ∩ lam.edgeSet e).ncard : ℤ) := ⟨1, _, hγ, rfl, fun _ => rfl⟩
  have hk' : lam.IsNormalCurve (⋃ _ : Fin 1, range γ')
      fun e => (((⋃ _ : Fin 1, range γ') ∩ lam.edgeSet e).ncard : ℤ) :=
    ⟨1, _, hγ', rfl, fun _ => rfl⟩
  have := congrFun (hk.eq_of_smoothIsotopic h hk' hiso) e
  simpa only [iUnion_const, Nat.cast_inj] using this

end Surface.IdealTriangulation
