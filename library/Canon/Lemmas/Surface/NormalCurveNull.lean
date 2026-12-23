/-
A component of a smooth multicurve is not freely homotopic to a constant curve.
-/
import Canon.Lemmas.Surface.NormalCurveCircle
import Canon.Lemmas.Surface.NormalCurveDisc

/-!
# The components of a smooth multicurve are not null-homotopic

A smooth multicurve of a surface has no component bounding a smooth disc
(`Surface.IsSmoothMulticurve`).  This file proves the homotopical form of this condition: no
closed curve of a curve system which sweeps out a smooth multicurve is freely homotopic to a
constant curve.

The proof goes through the skein algebra of the surface at `A = -1` over `ℤ`, where the class of
a curve system depends only on the free homotopy classes of its curves
(`Surface.IsCurveSystem.curveClass_eq_of_loopHomotopic`).  A null-homotopic curve is freely
homotopic to a coordinate circle around one of its points
(`Surface.exists_isCurveSystem_loopHomotopic_const`), whose class is `-(A² + A⁻²) = -2` times
the unit, the class of the empty multicurve.  If the curve is a smooth multicurve, this is a
linear relation between one or two vectors of the multicurve basis
(`Skein.exists_basis_curveClass_smoothMulticurveClass`), which is absurd.

## Main statements

* `Surface.IsCurveSystem.isSmoothMulticurve_range`: each curve of a curve system which sweeps
  out a smooth multicurve is a smooth multicurve.
* `Surface.IsCurveSystem.not_nullHomotopic`: such a curve is not freely homotopic to a constant
  curve.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- Each curve of a curve system which sweeps out a smooth multicurve sweeps out a smooth
multicurve: it is a connected component of the union, so it does not bound a smooth disc. -/
theorem IsCurveSystem.isSmoothMulticurve_range {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (hC : IsSmoothMulticurve (⋃ i, range (γ i))) (i : Fin n) :
    IsSmoothMulticurve (range (γ i)) := by
  have hcomp : connectedComponentIn (⋃ j, range (γ j)) (γ i 0) = range (γ i) :=
    connectedComponentIn_iUnion_eq hγ.isSmoothSimpleClosedCurve hγ.pairwise_disjoint_range
      (mem_range_self 0)
  have h := hC.connectedComponentIn (mem_iUnion.2 ⟨i, mem_range_self 0⟩)
  rw [hcomp] at h
  exact h.1.isSmoothMulticurve h.2

/-- **A component of a smooth multicurve is not null-homotopic.**  A closed curve of a curve
system which sweeps out a smooth multicurve of an oriented surface is not freely homotopic to a
constant curve. -/
theorem IsCurveSystem.not_nullHomotopic (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (hC : IsSmoothMulticurve (⋃ i, range (γ i))) (i : Fin n) (x : S) :
    ¬ LoopHomotopic (γ i) fun _ => x := by
  intro hH
  -- the curve alone is a curve system
  have hγ₁ : IsCurveSystem fun _ : Fin 1 => γ i :=
    ⟨fun _ => hγ.contMDiff i, fun _ => hγ.periodic i, fun _ => hγ.mfderiv_ne_zero i,
      fun j k t t' h => ⟨Subsingleton.elim j k, (hγ.eq_imp i i t t' h).2⟩,
      fun _ => hγ.isInteriorPoint i⟩
  have h₁ : IsSmoothMulticurve (range (γ i)) := hγ.isSmoothMulticurve_range hC i
  -- it has the class of a coordinate circle around one of its points
  obtain ⟨δ, hδ, hδH, hδc⟩ :=
    exists_isCurveSystem_loopHomotopic_const o ℤ (-1) (hγ.isInteriorPoint i 0)
  have key := hγ₁.curveClass_eq_of_loopHomotopic o ℤ hδ fun _ =>
    (hH.const_apply 0).trans hδH.symm
  rw [iUnion_const, iUnion_const, hδc] at key
  -- read in the multicurve basis
  obtain ⟨b, hb⟩ := Skein.exists_basis_curveClass_smoothMulticurveClass o ℤ (-1)
  have e₁ := hb _ (range (γ i)) ⟨h₁, rfl⟩
  have e₀ := hb _ (∅ : Set S) ⟨isSmoothMulticurve_empty, rfl⟩
  have hone : Skein.curveClass o ℤ (-1) (∅ : Set S) = 1 := by
    rw [Skein.curveClass_of_forall_isInteriorPoint o ℤ (-1) (C := (∅ : Set S))
      (fun _ h => h.elim), Set.empty_prod, Skein.FramedLink.ofSet_empty]
    rfl
  rw [← e₁, ← hone, ← e₀] at key
  classical
  have h2 := congrArg (fun v => b.repr v (SmoothMulticurveClass.mk (range (γ i)) h₁)) key
  simp only [Module.Basis.repr_self, map_neg, map_smul, Finsupp.single_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, if_true] at h2
  split_ifs at h2 <;> simp at h2

end Surface
