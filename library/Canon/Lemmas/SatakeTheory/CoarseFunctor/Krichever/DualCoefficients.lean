import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Hopf.Integral

/-!
# Coefficients of dual representations

The coefficients of the dual of a representation, in a dual basis, are the antipodes of those of
the representation.

## Main results

* `SatakeTheory.CoarseFunctor.exists_dualCoefficients`: the coefficients.
* `SatakeTheory.CoarseFunctor.adjoin_coeffSpan_of_exactPairing`: they generate the functions on the
  group if those of the representation do.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {V W : FDComod.{u, u} k H}
  {d : ℕ} (b : Module.Basis (Fin d) k V)

/-- **The coefficients of a dual** representation in a dual basis. -/
theorem exists_dualCoefficients (h : ExactPairing V W) : ∃ b' : Module.Basis (Fin d) k W, ∀ j,
    W.coact (b' j) = ∑ i, b' i ⊗ₜ[k] antipode k (V.coeff b j i) := by
  have hc := FDComod.isComatrix_coeff V b
  have hc' := hc.transpose_antipode
  let p : ExactPairing (FDComod.ofMatrix _ hc) (FDComod.ofMatrix _ hc') :=
    FDComod.exactPairingOfMatrix _ _ hc hc' hc.sum_mul_antipode hc.sum_antipode_mul
  let e : W ≅ FDComod.ofMatrix _ hc' :=
    rightDualIso h (exactPairingCongrLeft (FDComod.isoOfMatrix V b))
  refine ⟨(Pi.basisFun k (Fin d)).map (FDComod.linearEquivOfIso e).symm, fun j => ?_⟩
  have hj := FDComod.Hom.comm_apply e.inv (Pi.single j (1 : k))
  rw [FDComod.ofMatrix_coact_single] at hj
  simp only [map_sum, LinearMap.rTensor_tmul] at hj
  simp only [Module.Basis.map_apply, Pi.basisFun_apply]
  exact hj

/-- The coefficients of a dual representation generate if those of the representation do. -/
theorem adjoin_coeffSpan_of_exactPairing (h : ExactPairing V W)
    (hV : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => V.coeff b p.1 p.2) = ⊤) :
    Algebra.adjoin k (FDComod.coeffSpan W : Set H) = ⊤ := by
  obtain ⟨b', hb'⟩ := exists_dualCoefficients b h
  rw [FDComod.coeffSpan_eq_span_of_basis W b' _ hb', Algebra.adjoin_span]
  have hS : Function.Surjective (antipodeAlgHom k H) := fun x =>
    ⟨antipode k x, Hopf.isInvolutory_of_comm x⟩
  have h' := congrArg (Subalgebra.map (antipodeAlgHom k H)) hV
  rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).2 hS] at h'
  refine top_le_iff.1 (h'.ge.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨p.swap, rfl⟩

end SatakeTheory.CoarseFunctor

end
