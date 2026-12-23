import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LinkingParity
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Signs of a link in two parts separated by a sphere

The linking matrix of a framed link in two parts on the two sides of a sphere is block diagonal,
so the numbers of its positive and of its negative eigenvalues are sums.

## Main results

* `Canon.SpatialFramedLink.sigma_join_of_ball`
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- Parts on the two sides of a sphere add their numbers of signs. -/
theorem sigma_join_of_ball (hap : A.IsApart B) {R : ℝ} (hA : ∀ i t, R < ‖A.curve i t‖)
    (hB : ∀ j t, ‖B.curve j t‖ ≤ R) :
    (A.join B hap).sigmaPos = A.sigmaPos + B.sigmaPos ∧
      (A.join B hap).sigmaNeg = A.sigmaNeg + B.sigmaNeg := by
  let g : Fin A.numComponents ⊕ Fin B.numComponents ≃ Fin (A.join B hap).numComponents :=
    finSumFinEquiv
  have hzero : ∀ a b, (A.join B hap).linkingMatrix (g (.inl a)) (g (.inr b)) = 0 := fun a b => by
    refine (dif_neg (g.injective.ne Sum.inl_ne_inr)).trans
      (linkingNumber_eq_zero_of_ball _ (R := R) ?_ fun t => ?_)
    · show ∀ t, R < ‖(A.join B hap).curve (Fin.castAdd _ a) t‖
      rw [join_curve_left]; exact hA a
    · show ‖(A.join B hap).curve (Fin.natAdd _ b) t‖ ≤ R
      rw [join_curve_right]; exact hB b t
  have hblocks : (A.join B hap).linkingMatrix.submatrix g g =
      fromBlocks A.linkingMatrix 0 0 B.linkingMatrix := by
    ext (a | b) (a' | b')
    · exact linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff]) (join_curve_left hap a)
        (join_curve_left hap a') (join_framing_left hap a)
    · exact hzero a b'
    · rw [submatrix_apply, (A.join B hap).isSymm_linkingMatrix.apply]
      exact hzero a' b
    · exact linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff]) (join_curve_right hap b)
        (join_curve_right hap b') (join_framing_right hap b)
  have h := IntegralForm.equivalent_realForm_reindex g.symm (A.join B hap).linkingMatrix
  rw [reindex_apply, g.symm_symm, hblocks] at h
  obtain ⟨hp, hm⟩ := IntegralForm.sigPos_fromBlocks A.linkingMatrix B.linkingMatrix
  rw [sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, sigmaPos, sigmaNeg, h.sigPos_eq, h.sigNeg_eq,
    hp, hm]
  exact ⟨rfl, rfl⟩

end Canon.SpatialFramedLink

end
