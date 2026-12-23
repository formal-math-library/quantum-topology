/-
The intersection form of three bordisms glued in a row.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueDiffeo
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueForms
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.Classes

/-!
# The form of three pieces

For bordisms `X`, `Y`, `V` with empty outer ends and first seam an integral homology sphere, the
form of the closed gluing pairs classes of `X` and `Y` as the sum of the form of `X` and of that
of `Y` capped by `V`.

## Main results

* `SimplyConnectedFour.triple_forms`
-/

open Set Function
open BordismB (glue glueInl glueInr)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {L N : BordismB.ClosedOrientedManifold 3}

/-- **The form of three pieces.**  The classes of the first two of three pieces pair in the closed
gluing by the orthogonal sum of the forms of the first piece and of the other two. -/
theorem triple_forms (X : BordismB (BordismB.ClosedOrientedManifold.empty 3) L)
    (Y : BordismB L N) (V : BordismB N (BordismB.ClosedOrientedManifold.empty 3))
    [ConnectedSpace L.carrier] [ConnectedSpace X.carrier]
    [SimplyConnectedSpace (glue (glue X Y) V).carrier]
    (hL : Manifold3.IsIntegralHomologySphere (𝓡 3) L.carrier)
    {Q : LinearMap.BilinForm ℤ (H₂ (glue (glue X Y) V).carrier)}
    (hQ : Manifold.IsHomologyIntersectionForm (glue (glue X Y) V).orientation Q) :
    ∃ (P : LinearMap.BilinForm ℤ (H₂ X.carrier))
      (R : LinearMap.BilinForm ℤ (H₂ (glue Y V).carrier)),
      Manifold.IsHomologyIntersectionForm X.orientation P ∧
      (∀ P', Manifold.IsHomologyIntersectionForm X.orientation P' → P' = P) ∧
      Manifold.IsHomologyIntersectionForm (glue Y V).orientation R ∧
      (∀ R', Manifold.IsHomologyIntersectionForm (glue Y V).orientation R' → R' = R) ∧
      ∀ x y x' y',
        Q (push₂ (inlMap (glue X Y) V) (push₂ (inlMap X Y) x + push₂ (inrMap X Y) y))
          (push₂ (inlMap (glue X Y) V) (push₂ (inlMap X Y) x' + push₂ (inrMap X Y) y')) =
        P x x' + R (push₂ (inlMap Y V) y) (push₂ (inlMap Y V) y') := by
  obtain ⟨F, hF, hX, hY⟩ := exists_diffeomorph_assoc X Y V
  have : SimplyConnectedSpace (glue X (glue Y V)).carrier :=
    F.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : ConnectedSpace (glue Y V).carrier :=
    connectedSpace_right_of_isGluing (BordismB.isGluing_glue X (glue Y V))
  obtain ⟨Q', hQ', -⟩ := existsUnique_form (glue X (glue Y V)).orientation
  obtain ⟨P, R, hP, hPu, hR, hRu, hPQ, hRQ, hPR⟩ := glue_forms X (glue Y V) hL hQ'
  have hsym : ∀ a b, Q' a b = Q' b a := fun a b => form_symm hQ' a b
  refine ⟨P, R, hP, hPu, hR, hRu, fun x y x' y' => ?_⟩
  have e : ∀ x y, push₂ (⟨F, F.continuous⟩ : C(_, _))
      (push₂ (inlMap (glue X Y) V) (push₂ (inlMap X Y) x + push₂ (inrMap X Y) y)) =
      push₂ (inlMap X (glue Y V)) x + push₂ (inrMap X (glue Y V)) (push₂ (inlMap Y V) y) := by
    intro x y
    rw [map_add, map_add, push₂_comp (inlMap (glue X Y) V), push₂_comp (inlMap (glue X Y) V),
      push₂_comp, push₂_comp, push₂_comp]
    exact congrArg₂ _ (LinearMap.congr_fun (push₂_congr hX) x)
      (congrArg (fun f => push₂ f y) (ContinuousMap.ext hY))
  refine (hQ.apply_map_diffeomorph hQ' F hF _ _).symm.trans ?_
  show Q' (push₂ (⟨F, F.continuous⟩ : C(_, _)) _) (push₂ (⟨F, F.continuous⟩ : C(_, _)) _) = _
  rw [e, e]
  simp only [map_add, LinearMap.add_apply, hPQ, hRQ, hPR, hsym (push₂ (inrMap X (glue Y V)) _)
    (push₂ (inlMap X (glue Y V)) _)]
  ring

end SimplyConnectedFour

end
