/-
The triple of dual tubes of manifolds with the opposite orientations.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.DualFilling

/-!
# Dual tubes of reversed manifolds

Let `Z` be given by a dual tube of a tube in `Y`, and `R` by a dual tube of the new one.  With the
opposite orientations these manifolds are such a triple again, in the order `Y`, `R`, `Z`, as the
exact triangle of surgeries needs it.  The new tubes are the given ones turned once and reflected in
the discs.

## Main results

* `RefinedNotions.ClosedTwist.exists_reversedDuals`: the triple.
-/

open Set FloerAnalysis Knot.Tube FloerAnalysis.TurnedTwoHandleTriple
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- The reflection `(t, u + iθ) ↦ (t, u + i (t - θ))` of the polar coordinates. -/
private def polarMirror (q : ℝ × ℂ) : ℝ × ℂ := (q.1, ⟨q.2.re, q.1 - q.2.im⟩)

/-- It turns the twist of the dual tubes into its inverse. -/
private theorem dualTurn_symm_polarMirror (q : ℝ × ℂ) :
    dualTurn.symm (polarMirror q) = polarMirror (dualTurn q) := by
  rw [dualTurn_symm_apply]
  simp only [dualTurn_apply, polarMirror]
  ext <;> simp
  ring

section Tubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The tube turned once and reflected in the discs. -/
private def mirrorTurn (S : Knot.Tube L) : Knot.Tube L := (S.twist fun _ => 1).conj

/-- This tube in polar coordinates. -/
private theorem mirrorTurn_dualPolarMap (S : Knot.Tube L) (q : ℝ × ℂ) :
    mirrorTurn S 0 (dualPolarMap q) = S 0 (dualPolarMap (polarMirror q)) := by
  rw [mirrorTurn, dualPolarMap, conj_apply, twist_apply, ← Complex.exp_conj, ← Complex.exp_add]
  refine congrArg (S 0) (Prod.ext rfl (congrArg Complex.exp (Complex.ext ?_ ?_))) <;>
    simp [polarMirror, sub_eq_add_neg]

/-- It has the same solid torus. -/
private theorem closedTube_mirrorTurn (S : Knot.Tube L) :
    (mirrorTurn S).closedTube = S.closedTube := by
  refine Eq.trans ?_ (S.closedTube_twist fun _ => 1)
  ext y
  rw [mem_closedTube_iff_one, mem_closedTube_iff_one]
  constructor <;> rintro ⟨⟨t, w⟩, hw, rfl⟩ <;> refine ⟨(t, starRingEnd ℂ w), ?_, ?_⟩
  · rwa [RCLike.norm_conj]
  · rfl
  · rwa [RCLike.norm_conj]
  · rw [mirrorTurn, conj_apply, Complex.conj_conj]

/-- It preserves the opposite orientation. -/
private theorem preservesOrientation_mirrorTurn [IsManifold (𝓡 3) ∞ M] {S : Knot.Tube L}
    {o : Manifold.Orientation (𝓡 3) M} (hS : S.PreservesOrientation o) :
    (mirrorTurn S).PreservesOrientation (-o) := fun i =>
  conj_preserves_neg (twist_preserves (fun _ => 1) (hS i))

end Tubes

/-- **The triple** of the manifolds with the opposite orientations. -/
theorem exists_reversedDuals {Y Z R : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
    {S : Knot.Tube C} (hS : S.PreservesOrientation Y.orientation) (E : DualTube Y Z S)
    (D : DualTube Z R E.tube) :
    ∃ (C' : Knot.Link (𝓡 3) (reversed Y).carrier 1) (T : Knot.Tube C')
      (D₀ : DualTube (reversed Y) (reversed R) T) (D₁ : DualTube (reversed R) (reversed Z) D₀.tube),
      T.PreservesOrientation (reversed Y).orientation ∧ (∀ t, C' 0 t = C 0 t) ∧
        T.closedTube = S.closedTube ∧ (∀ y, D₀.toBase y = E.toBase (D.toBase y)) ∧
        ∀ z, D.toBase (D₁.toBase z) = z := by
  let D₀ : DualTube (reversed Y) (reversed R) (mirrorTurn S) :=
    { knot := D.knot
      tube := mirrorTurn D.tube
      preservesOrientation := preservesOrientation_mirrorTurn D.preservesOrientation
      toBase := D.toBase.trans E.toBase
      toBase_dualPolarMap := fun q => by
        rw [mirrorTurn_dualPolarMap, mirrorTurn_dualPolarMap, Equiv.trans_apply,
          D.toBase_dualPolarMap, E.toBase_dualPolarMap, ← dualTurn_symm_apply,
          dualTurn_symm_polarMirror]
      toBase_mem_core_iff := fun y => (E.toBase_mem_core_iff _).trans (D.toBase_mem_core_iff y)
      contMDiffAt_toBase := fun y hy => by
        have hy' : D.toBase y ∉ range (E.knot 0) := fun h => hy ((D.toBase_mem_core_iff y).1 h)
        exact (E.contMDiffAt_toBase _ hy').comp y (D.contMDiffAt_toBase y hy)
      preservesAt_toBase := fun y hy => by
        have hy' : D.toBase y ∉ range (E.knot 0) := fun h => hy ((D.toBase_mem_core_iff y).1 h)
        exact Manifold.Orientation.preservesAt_neg_neg_iff.2
          ((E.preservesAt_toBase _ hy').comp (D.preservesAt_toBase y hy)
            ((E.contMDiffAt_toBase _ hy').mdifferentiableAt (by simp))
            ((D.contMDiffAt_toBase y hy).mdifferentiableAt (by simp)))
      toBase_basepoint := (congrArg E.toBase D.toBase_basepoint).trans E.toBase_basepoint }
  let D₁ : DualTube (reversed R) (reversed Z) D₀.tube :=
    { knot := E.knot
      tube := mirrorTurn E.tube
      preservesOrientation := preservesOrientation_mirrorTurn E.preservesOrientation
      toBase := D.toBase.symm
      toBase_dualPolarMap := fun q => by
        rw [mirrorTurn_dualPolarMap, D.toBase_symm_dualPolarMap, dualTurn_symm_polarMirror]
        exact (mirrorTurn_dualPolarMap D.tube _).symm
      toBase_mem_core_iff := fun y => by
        have h := D.toBase_mem_core_iff (D.toBase.symm y)
        rw [D.toBase.apply_symm_apply] at h
        exact h.symm
      contMDiffAt_toBase := fun y hy =>
        (FurtherProofs.ContactClass.toBase_symm_at D hy).1
      preservesAt_toBase := fun y hy => Manifold.Orientation.preservesAt_neg_neg_iff.2
        (FurtherProofs.ContactClass.toBase_symm_at D hy).2
      toBase_basepoint := D.toBase.symm_apply_eq.2 D.toBase_basepoint.symm }
  exact ⟨C, mirrorTurn S, D₀, D₁, preservesOrientation_mirrorTurn hS, fun _ => rfl,
    closedTube_mirrorTurn S, fun _ => rfl, D.toBase.apply_symm_apply⟩

end RefinedNotions.ClosedTwist
