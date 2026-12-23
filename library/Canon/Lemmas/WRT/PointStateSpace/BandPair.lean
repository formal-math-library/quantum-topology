/-
The value of the bands of a tube.
-/
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Skein.TubeBand
import Canon.WRT.Pair

/-!
# The value of the bands of a tube

The value of the bands of a tube of a link in the 3-sphere is `η` times the bracket of a diagram of
the link.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function Polynomial

noncomputable section

namespace WRT

namespace TorusCores

/-- The bands of a tube of a link drawn by a diagram, with no surgery: the value of the pair is
`η` times the bracket of the diagram, with the twists that the tube has. -/
theorem isPairValue_band (p : ℕ) (A : ℂˣ) {m : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + m)} (T : Knot.Tube K)
    (D : Diagram.PD) (o : D.Orientation) (e : D.Component → Fin (0 + m))
    (he : ∀ fr : Fin (0 + m) → ℤ, IsFramedDiagramVia D o (fun a => fr (e a)) e ⟨K, fr⟩) :
    IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      (T.band (Fin.natAddEmb 0 (m := m)))
      (eta p A * LinkPoly.multiBracketAt A D fun a =>
        C (((twistFactor A 1 ^ ((T.corePair (e a)).sphereLinkingNumber 0 1 - D.linking o a a) :
          ℂˣ) : ℂ)) * X) := by
  obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
    (attachingMaps fun i : Fin 0 => T (Fin.castAdd m i))
  let f : D.Component → ℤ := fun a => (T.corePair (e a)).sphereLinkingNumber 0 1
  refine ⟨D, o, f, fun _ => false, ⟨0, m, ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩,
    T, e, id, fun i => rfl, he _, fun a => ⟨fun hc => Bool.noConfusion hc,
      fun hi => hi.choose.elim0⟩,
    ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩,
    (Set.image_id _).symm⟩, ?_⟩
  have hE : IsEmpty {a : D.Component // (fun _ => false) a = true} :=
    ⟨fun a => Bool.noConfusion a.2⟩
  have hsig : (((framedLinkingMatrix D o f).submatrix
      (Subtype.val : {a : D.Component // (fun _ => false) a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia]
  rw [pairDiagramValue, hsig, Fintype.card_eq_zero, add_zero, pow_one, neg_zero, zpow_zero,
    mul_one]
  simp [f]

end TorusCores

end WRT

end
