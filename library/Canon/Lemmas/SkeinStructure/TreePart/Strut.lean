/-
The coefficient of the strut in the Kontsevich integral among open diagrams.
-/
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.OneLoop.GroupLike

/-!
# The coefficient of the strut

The symmetrization of the strut is the circle with one chord, and the final framed integral of a
knot with framing number `w` has `w / 2` times this chord as its term of degree one.  So the
series of open diagrams that symmetrizes to the integral begins with `w / 2` times the strut in
degree one.

## Main results

* `SkeinStructure.component_one_eq_smul_strut`: the coefficient of the strut is half the framing.
-/

open scoped Manifold
open Jacobi

noncomputable section

namespace SkeinStructure

/-- A series of open diagrams that symmetrizes to the final framed integral of a knot with framing
number `w` has `w / 2` times the strut as its term of degree one, the strut being any diagram
with two legs and no trivalent vertex. -/
theorem component_one_eq_smul_strut
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : Fin 1 → ℤ)
    {Y : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)}
    (hY : completedSymmetrization ℂ Y =
      ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K w))
    (D : TangleDiagram Unit) (hV : Fintype.card D.V = 0) (hL : Fintype.card D.L = 2) :
    GradedCompletion.component _ 1 Y =
      ((w 0 : ℂ) / 2) • (TangleSpace.of ℂ (fun _ => SiteKind.asterisk) D : OpenSpace ℂ) := by
  rw [TangleSpace.of_iso (k := ℂ) (κ := fun _ : Unit => SiteKind.asterisk)
    (SmallDiagram.iso_strut_of_card (fun _ => SiteKind.asterisk) D hV hL)]
  apply (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
  have h := congrArg (GradedCompletion.component _ 1) hY
  rw [completedSymmetrization, GradedCompletion.component_mapL, component_ofCompletedChordSpace,
    Kontsevich.finalFramedIntegral_apply_one, map_smul, ofChordSpace_of_theta] at h
  rw [map_smul, h]
  exact congrArg _ (symmetrizationAt_of_strut ℂ).symm

end SkeinStructure

end
