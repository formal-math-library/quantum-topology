import Canon.Lemmas.MainEquivalence.AffineQuotient.ConjugateMatrices

/-!
# An equivariant projection to the Lie algebra

Let `G` be a group with a normalized integral and a matrix representation. The average of a
projection to the Lie algebra of `G` in the space of matrices commutes with conjugation by the
points of `G`.

## Main definitions

* `MainEquivalence.GroupNeighbourhood.IsEquivariant hv P`: `P` commutes with conjugation.

## Main results

* `MainEquivalence.GroupNeighbourhood.exists_isEquivariant`: the equivariant projection.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct
open scoped Kronecker Matrix

namespace MainEquivalence.GroupNeighbourhood

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {v : Fin n → Fin n → H}
  (hv : FDComod.IsComatrix (k := k) v)

/-- `P` commutes with conjugation by the points of the group. -/
def IsEquivariant (P : Matrix (Fin n × Fin n) (Fin n × Fin n) k) : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T] (g : Points k H T),
    conjMatrix hv T g * P.map (algebraMap k T) = P.map (algebraMap k T) * conjMatrix hv T g

/-- The value of a projection at the conjugate by a point. -/
theorem map_conj (Q : Matrix (Fin n × Fin n) (Fin n × Fin n) k) {T T' : Type*} [CommRing T]
    [Algebra k T] [CommRing T'] [Algebra k T'] (f : T →ₐ[k] T') (g : Points k H T) :
    conjMatrix hv T' (pointsMap k H f g) * Q.map (algebraMap k T') *
        conjMatrix hv T' (pointsMap k H f g)⁻¹ =
      (conjMatrix hv T g * Q.map (algebraMap k T) * conjMatrix hv T g⁻¹).map f := by
  have h : Q.map (algebraMap k T') = (Q.map (algebraMap k T)).map f :=
    Matrix.ext fun p q => (f.commutes _).symm
  rw [Matrix.map_mul, Matrix.map_mul, ← map_inv, conjMatrix_pointsMap, conjMatrix_pointsMap, h]

/-- **An equivariant projection to the tangent space** of a linearly reductive group. -/
theorem exists_isEquivariant {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    ∃ P, IsTangentProjection hv P ∧ IsEquivariant hv P := by
  obtain ⟨Q, hQ⟩ := exists_isTangentProjection hv
  let γ := universalPoint k H
  let E := conjMatrix hv H γ * Q.map (algebraMap k H) * conjMatrix hv H γ⁻¹
  let P : Matrix (Fin n × Fin n) (Fin n × Fin n) k := E.map μ
  have hμa (a : k) (x : H) : μ (algebraMap k H a * x) = a * μ x := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have h₁ : Q * P = P := by
    have h : Q.map (algebraMap k H) * E = E := by
      rw [← mul_assoc, ← mul_assoc, hQ.mul_conjMatrix_mul]
    ext p q
    have h' := congrArg μ (congrFun₂ h p q)
    simpa [Matrix.mul_apply, hμa, P] using h'
  have h₂ : P * Q = Q := by
    have h : E * Q.map (algebraMap k H) = Q.map (algebraMap k H) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Q.map _), hQ.mul_conjMatrix_mul, ← mul_assoc,
        ← map_mul, mul_inv_cancel, map_one, one_mul]
    ext p q
    have h' := congrArg μ (congrFun₂ h p q)
    have h'' := hμa (Q p q) 1
    rw [mul_one, hμ.map_one, mul_one] at h''
    simpa [Matrix.mul_apply, h'', mul_comm _ (algebraMap k H _), hμa, mul_comm (μ _), P] using h'
  have h₃ : conjMatrix hv H γ * P.map (algebraMap k H) * conjMatrix hv H γ⁻¹ =
      P.map (algebraMap k H) := by
    let i₁ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
    let i₂ : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
    let m : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ μ.lTensor H
    have hm (X Y Z : Matrix (Fin n × Fin n) (Fin n × Fin n) H) (p q) :
        m ((X.map i₁ * Y.map i₂ * Z.map i₁) p q) =
          (X * (Y.map μ).map (algebraMap k H) * Z) p q := by
      have h (a e b : H) : m (i₁ a * i₂ e * i₁ b) = a * algebraMap k H (μ e) * b := by
        simp [m, i₁, i₂, Algebra.smul_def]
        ring
      simp [Matrix.mul_apply, Finset.sum_mul, h]
    have hγ : pointsMap k H (Bialgebra.comulAlgHom k H) γ =
        pointsMap k H i₁ γ * pointsMap k H i₂ γ := by
      refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
      refine Eq.trans ?_ (AlgHom.convMul_apply _ _ _).symm
      exact (DFunLike.congr_fun Algebra.TensorProduct.lift_includeLeft_includeRight _).symm
    have h := map_conj hv Q (Bialgebra.comulAlgHom k H) γ
    have h' := map_conj hv Q i₂ γ
    rw [hγ, mul_inv_rev, map_mul, map_mul, mul_assoc (conjMatrix hv _ (pointsMap k H i₁ γ)),
      mul_assoc, ← mul_assoc (conjMatrix hv _ (pointsMap k H i₂ γ) * _), h', ← mul_assoc,
      ← map_inv (pointsMap k H i₁), conjMatrix_pointsMap, conjMatrix_pointsMap] at h
    ext p q
    exact (hm _ _ _ p q).symm.trans ((congrArg m (congrFun₂ h p q)).trans
      ((hμ.contract _).trans (Algebra.algebraMap_eq_smul_one _).symm))
  refine ⟨P, fun {B _ _ I} hI => ⟨fun c hc => ?_, fun z hz => ?_⟩, fun {T _ _} g => ?_⟩
  · have h := (hQ hI).1 c hc
    rw [← h, Matrix.mulVec_mulVec, ← Matrix.map_mul, h₂]
  · obtain ⟨c, hc, hc'⟩ := (hQ hI).2 (P.map (algebraMap k B) *ᵥ z) fun p =>
      sum_mem fun q _ => I.mul_mem_left _ (hz q)
    refine ⟨c, hc, hc'.trans ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h₁]
  · have h : conjMatrix hv H γ * P.map (algebraMap k H) =
        P.map (algebraMap k H) * conjMatrix hv H γ := by
      have h := congrArg (· * conjMatrix hv H γ) h₃
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h
    have hP : P.map (algebraMap k T) = (P.map (algebraMap k H)).map g.val.ofConv :=
      Matrix.ext fun p q => (g.val.ofConv.commutes _).symm
    have hg : g = pointsMap k H g.val.ofConv γ := Units.ext rfl
    rw [hg, conjMatrix_pointsMap, hP]
    exact (Matrix.map_mul ..).symm.trans ((congrArg (fun X : Matrix _ _ H => X.map g.val.ofConv)
      h).trans (Matrix.map_mul ..))

end MainEquivalence.GroupNeighbourhood

end
