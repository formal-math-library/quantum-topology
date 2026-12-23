import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence

/-!
# Adjoint pairs of paths

An adjunction between two paths of a presented graded linear 2-category consists of a unit and a
counit of opposite degrees satisfying both zigzag identities.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  (S : TwoPresentation.{w} k L X Γ)

namespace TwoPresentation

/-- The path `F`, seen as a 1-arrow from `mu` to `lam`, is left adjoint up to a shift to the path
`G` from `lam` to `mu`: there are a unit `1 → G F` of some degree and a counit `F G → 1` of the
opposite degree for which the two zigzags are identities.


-/
def IsAdjointPair (lam mu : X) (F G : List L) : Prop :=
  lam + S.quiver.pathWeight G = mu ∧ mu + S.quiver.pathWeight F = lam ∧
    ∃ (a : Γ) (η ε : S.quiver.DiagramAlgebra k),
      η ∈ S.quiver.homogeneousDiagrams k mu [] (G ++ F) a ∧
      ε ∈ S.quiver.homogeneousDiagrams k lam (F ++ G) [] (-a) ∧
      S.Congr lam G G (S.quiver.whisker k [] G η * S.quiver.whisker k G [] ε) 1 ∧
      S.Congr mu F F (S.quiver.whisker k F [] η * S.quiver.whisker k [] F ε) 1

variable {S}

/-- A dual pair around every object gives an adjoint pair at each object. -/
lemma IsDualPair.isAdjointPair {P N : List L} {u c : S.quiver.DiagramAlgebra k}
    (h : S.IsDualPair P N u c) (lam : X) :
    S.IsAdjointPair lam (lam + S.quiver.pathWeight N) P N := by
  obtain ⟨m, hu, hc⟩ := h.degree_add lam
  refine ⟨rfl, ?_, m, u, c, hu, hc, h.zigzag_right lam, h.zigzag_left _⟩
  rw [add_assoc, add_comm (S.quiver.pathWeight N), h.weight_add, add_zero]

end TwoPresentation

end Canon
