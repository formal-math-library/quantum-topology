import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Knot.Linking.SeparatedLoops
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking

/-!
# The linking matrix of two framed links on the two sides of a plane

The linking matrix of the union is block diagonal, so the signature is the sum of the signatures.

## Main results

* `Canon.SpatialFramedLink.linkingMatrix_join`
* `Canon.SpatialFramedLink.signature_join`
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

variable {A B : SpatialFramedLink}

/-- A translate has the same linking matrix. -/
theorem linkingMatrix_moved (F : SpatialFramedLink) (c : EuclideanSpace ℝ (Fin 3)) :
    (F.moved one_ne_zero c).linkingMatrix = F.linkingMatrix :=
  Matrix.ext (F.isIsotopicVia_moved c).linkingMatrix_eq

/-- The numbering of the components of two links that are apart, joined. -/
abbrev joinEquiv (h : A.IsApart B) :
    Fin A.numComponents ⊕ Fin B.numComponents ≃ Fin (A.join B h).numComponents :=
  finSumFinEquiv

/-- The linking matrix of two framed links on the two sides of a plane is block diagonal. -/
theorem linkingMatrix_join (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0)
    (hB : ∀ j t, 0 < B.curve j t 0) :
    (A.join B h).linkingMatrix.submatrix (joinEquiv h) (joinEquiv h) =
      fromBlocks A.linkingMatrix 0 0 B.linkingMatrix := by
  set g := joinEquiv h
  have hl : ∀ a, (A.join B h).curve (g (.inl a)) = A.curve a := fun a => join_curve_left h a
  have hr : ∀ b, (A.join B h).curve (g (.inr b)) = B.curve b := fun b => join_curve_right h b
  have hzero : ∀ a b, (A.join B h).linkingMatrix (g (.inl a)) (g (.inr b)) = 0 := fun a b => by
    refine (dif_neg (g.injective.ne Sum.inl_ne_inr)).trans (linkingNumber_eq_of_eq_intCast _ ?_)
    refine Eq.trans ?_ Int.cast_zero.symm
    rw [hl, hr]
    exact gaussLinkingIntegral_eq_zero_of_le
      ⟨(A.smooth a).of_le (by simp), (B.smooth b).of_le (by simp), A.periodic a, B.periodic b,
        h a b⟩ (hA a) fun t => (hB b t).le
  ext (a | b) (a' | b')
  · exact linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff]) (hl a) (hl a')
      (join_framing_left h a)
  · exact hzero a b'
  · exact ((A.join B h).isSymm_linkingMatrix.apply _ _).trans (hzero a' b)
  · exact linkingMatrix_eq_of_curves (by simp [g.injective.eq_iff]) (hr b) (hr b')
      (join_framing_right h b)

/-- The signature of two framed links on the two sides of a plane is the sum. -/
theorem signature_join (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0)
    (hB : ∀ j t, 0 < B.curve j t 0) :
    IntegralForm.signature (A.join B h).linkingMatrix =
      IntegralForm.signature A.linkingMatrix + IntegralForm.signature B.linkingMatrix := by
  rw [← IntegralForm.signature_submatrix_equiv (joinEquiv h), linkingMatrix_join h hA hB]
  obtain ⟨hp, hn⟩ := IntegralForm.sigPos_fromBlocks A.linkingMatrix B.linkingMatrix
  simp only [IntegralForm.signature, hp, hn]
  push_cast
  ring

/-- The determinant of two framed links on the two sides of a plane is the product. -/
theorem det_linkingMatrix_join (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0)
    (hB : ∀ j t, 0 < B.curve j t 0) :
    (A.join B h).linkingMatrix.det = A.linkingMatrix.det * B.linkingMatrix.det := by
  rw [← det_submatrix_equiv_self (joinEquiv h), linkingMatrix_join h hA hB,
    det_fromBlocks_zero₂₁]

end Canon.SpatialFramedLink

end
