/-
The first Chern class on the oppositely oriented three-manifold.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.SeibergWitten.DegreeConj
import Canon.MonopoleFloer.SuturedHomology

/-!
# The first Chern class for the opposite orientation

A spin-c structure of an oriented three-manifold, read on the manifold with the opposite
orientation, is the class of the negated field.  It has the same first Chern class: the values on
the oriented surfaces do not change.

## Main results

* `MonopoleFloer.hasChernValue_opposite_iff`: the value on the surface for the two orientations.
-/

open Set Manifold Module
open scoped Manifold ContDiff

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [TopologicalSpace.MetrizableSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {k : ℤ}

/-- The value on the surface with the opposite orientation of the manifold, from the value. -/
theorem HasChernValue.opposite (h : HasChernValue o s θ k) :
    HasChernValue (-o) (SmoothEulerStructure.conj s) (fun y => (starRingEnd ℂ) (θ y)) k := by
  obtain ⟨e, he, u, hu, ho, rfl, hs, hθ, h1, hk⟩ := h
  have hb (x) : ⇑((he.toBasisAt (mem_univ x)).unitsSMul fun _ => -1) = fun i => -e i x := by
    ext1 i
    simp [Basis.unitsSMul_apply]
  have he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -e i x) univ :=
    { linearIndependent := fun {x} _ => hb x ▸ Basis.linearIndependent _
      generating := fun {x} _ => hb x ▸ (Basis.span_eq _).ge
      contMDiffOn := fun i => (he.contMDiffOn i).neg_section }
  have hb' (x) : he'.toBasisAt (mem_univ x) = (he.toBasisAt (mem_univ x)).unitsSMul fun _ => -1 :=
    DFunLike.coe_injective (by rw [hb]; ext1 i; simp)
  have hc (i x) (v : TangentSpace (𝓡 3) x) : he'.coeff i x (-v) = he.coeff i x v := by
    simp [IsLocalFrameOn.coeff, hb']
  have hd : SeibergWitten.direction he' (fun x => -u x) = SeibergWitten.direction he u := by
    ext x i
    simp only [SeibergWitten.direction, hc]
  have hf : SeibergWitten.IsHalfChernClass.halfChernForm he' (fun x => -u x) =
      SeibergWitten.IsHalfChernClass.halfChernForm he u := by
    unfold SeibergWitten.IsHalfChernClass.halfChernForm SeibergWitten.detChernForm
    rw [hd]
  refine ⟨_, he', fun x => -u x, hu.neg, fun x => ?_,
    (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm, hs.neg_section,
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hθ, by simp [h1], ?_⟩
  · rw [hb', Basis.orientation_reindex, Basis.orientation_unitsSMul]
    show _ = -o.toFun x
    rw [← ho, Basis.orientation_reindex]
    simp [pow_succ, Module.Ray.neg_units_smul]
  · rw [hk, SeibergWitten.degree_conj _ _ hθ]
    simp only [SeibergWitten.IsTuraevClass.degree, hf, integral_orientation_neg, neg_neg]

/-- **The first Chern class for the opposite orientation.**  Reverse the orientation of a closed
three-manifold and negate the field of a spin-c structure: the value of the first Chern class on an
oriented surface stays the same.  The surface dual to `θ` is dual to the conjugate map on the
reversed manifold. -/
theorem hasChernValue_opposite_iff :
    HasChernValue (-o) (SmoothEulerStructure.conj s) (fun y => (starRingEnd ℂ) (θ y)) k ↔
      HasChernValue o s θ k :=
  ⟨fun h => by
    have h' : HasChernValue o (SmoothEulerStructure.conj (SmoothEulerStructure.conj s)) θ k := by
      simpa [Manifold.Orientation.neg_neg] using h.opposite
    exact SmoothEulerStructure.conj_conj_of_boundaryless s ▸ h', .opposite⟩

end MonopoleFloer
