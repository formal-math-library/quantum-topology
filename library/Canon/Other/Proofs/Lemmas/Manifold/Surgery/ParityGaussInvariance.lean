import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.LinearAlgebra.PresentationTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryLinkingForm

/-!
# The parity Gauss sum is an invariant of the presented manifold

The normalised sum of `i ^ (v A v)` over the vectors modulo two, `A` the linking matrix of a framed
link, depends only on the first Betti number and on the linking form of the presented manifold. So
any two presentations of a manifold give one number, without the calculus of Kirby moves.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.normalised_sum_parityWeight_eq`
-/

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L L' : SpatialFramedLink}

/-- A manifold that a framed link presents is connected. -/
theorem IsPresentedBy.connectedSpace (h : M.IsPresentedBy L) : ConnectedSpace M.carrier := by
  obtain ⟨N, ⟨L', -, τ, ψ, σ, -, g⟩, e, -⟩ := h
  have := g.connectedSpace
  exact e.surjective.connectedSpace e.continuous

/-- Two presentations of a manifold have the same normalised sum of `i ^ (v A v)`. -/
theorem IsPresentedBy.normalised_sum_parityWeight_eq (h : M.IsPresentedBy L)
    (h' : M.IsPresentedBy L') :
    ((Real.sqrt 2 : ℂ) ^ L.numComponents)⁻¹ *
        cexp (-(Real.pi * I / 4 * IntegralForm.signature L.linkingMatrix)) *
        ∑ v : Fin L.numComponents → Fin 2, parityWeight L.linkingMatrix (parityVec v) =
      ((Real.sqrt 2 : ℂ) ^ L'.numComponents)⁻¹ *
        cexp (-(Real.pi * I / 4 * IntegralForm.signature L'.linkingMatrix)) *
        ∑ v : Fin L'.numComponents → Fin 2, parityWeight L'.linkingMatrix (parityVec v) := by
  classical
  have := h.connectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
  obtain ⟨φ, hφ, hker, ⟨lk, hlk⟩, hval⟩ := h.exists_linkingForm x₀
  obtain ⟨φ', hφ', hker', -, hval'⟩ := h'.exists_linkingForm x₀
  obtain ⟨r, k, B, hB, hB0, hc⟩ := exists_congruent_fromBlocks_zero L.isSymm_linkingMatrix
  obtain ⟨r', k', B', hB', hB0', hc'⟩ := exists_congruent_fromBlocks_zero L'.isSymm_linkingMatrix
  obtain ⟨hk, e, he⟩ := exists_torsion_equiv_matrixCokernel hφ hker hB0 hc
  obtain ⟨hk', e', he'⟩ := exists_torsion_equiv_matrixCokernel hφ' hker' hB0' hc'
  have := finite_matrixCokernel hB0
  have := finite_matrixCokernel hB0'
  have : Fintype (MatrixCokernel B) := Fintype.ofFinite _
  have : Fintype (MatrixCokernel B') := Fintype.ofFinite _
  have hdet : B.det.natAbs = B'.det.natAbs := by
    rw [← natCard_matrixCokernel hB0, ← natCard_matrixCokernel hB0']
    exact Nat.card_congr (e.trans e'.symm).toEquiv
  have hweight : ∀ a, linkingWeight hB' hB0' ((e.trans e'.symm) a) = linkingWeight hB hB0 a := by
    intro a
    induction a using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨y', hy'⟩ := Submodule.Quotient.mk_surjective _
      ((e.trans e'.symm) (Submodule.Quotient.mk y))
    rw [← hy', linkingWeight_mk, linkingWeight_mk]
    have het : e' (Submodule.Quotient.mk y') = e (Submodule.Quotient.mk y) := by
      rw [hy', AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    obtain ⟨x, w, c, hc0, hx, hw, hp⟩ := he y
    obtain ⟨x', w', c', hc0', hx', hw', hp'⟩ := he' y'
    rw [het] at hx'
    have h₁ := hval lk hlk _ _ x x w c hx hx hc0 hw
    rw [hval' lk hlk _ _ x' x' w' c' hx' hx' hc0' hw'] at h₁
    simp only [neg_div, hp, hp', AddCircle.coe_neg, neg_inj] at h₁
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h₁
    obtain ⟨m, hm⟩ := h₁
    rw [zsmul_one] at hm
    rw [show 2 * dualPairing B' y' y' = 2 * dualPairing B y y + 2 * ((m : ℤ) : ℚ) by
      rw [hm]; ring, AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]
  have h₁ := normalised_sum_parityWeight L.isSymm_linkingMatrix hB hB0 hc
  have h₂ := normalised_sum_parityWeight L'.isSymm_linkingMatrix hB' hB0' hc'
  rw [Fintype.card_fin] at h₁ h₂
  rw [h₁, h₂, hdet, show k = k' from hk.symm.trans hk']
  congr 2
  exact Fintype.sum_equiv (e.trans e'.symm).toEquiv _ _ fun a => (hweight a).symm

end Canon.ClosedOrientedManifold

end
