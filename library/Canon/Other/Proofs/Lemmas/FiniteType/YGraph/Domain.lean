import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph

/-!
# The standard handlebody of a Y-graph is open

The domain of a Y-graph is space without three lines, which are closed.
-/

open Set Topology

namespace Canon

theorem isOpen_yGraphDomain : IsOpen yGraphDomain := by
  simp only [yGraphDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => (((isClosed_eq (PiLp.continuous_apply 2 _ j)
    continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ _) continuous_const)).isOpen_compl :
      IsOpen {p : EuclideanSpace ℝ (Fin 3) | p j = 7 / 3 ∧ p (j + 2) = 0}ᶜ)

end Canon
