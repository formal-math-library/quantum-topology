import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation

/-!
# Every homology sphere is presented by a closed braid

By Alexander's theorem a diagonal `±1` surgery presentation of a homology sphere is the closure of
a braid with one framing number at each position.

## Main results

* `Canon.BraidGroup.exists_isClosureClass`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.BraidGroup

/-- Every class of homology spheres is presented by a braid with numbers, the numbers all `±1`. -/
theorem exists_isClosureClass (c : HomologySphereClass) :
    ∃ (m : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ),
      (∀ p, IsUnit (φ p)) ∧ IsClosureClass β φ c := by
  obtain ⟨M, rfl⟩ : ∃ M : OrientedHomologySphere, M.toClass = c := Quot.exists_rep c
  obtain ⟨F, g, hg, hdiag, hF⟩ := M.exists_diagonal_integralSurgery
  obtain ⟨m, β, f, hf⟩ := exists_isLabelledClosure F
  refine ⟨m, β, fun p => F.framingNumber (f p), fun p => ?_,
    F.toLink, F.framing, F.isFraming, F.framing, F.isFraming, f, M, hf, fun _ => rfl,
    ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, hF⟩, rfl⟩
  have h := congrFun (congrFun hdiag (f p)) (f p)
  rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, Matrix.diagonal_apply_eq] at h
  show IsUnit (F.framingNumber (f p))
  exact h ▸ hg (f p)

end Canon.BraidGroup
