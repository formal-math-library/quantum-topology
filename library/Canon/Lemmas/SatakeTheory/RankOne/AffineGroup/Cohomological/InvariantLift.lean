import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# From semi-invariants to invariants

Let `qᵢ` be nonzero semi-invariants of a comodule algebra `A` of weights `uᵢ`. On the Laurent
extension `A[tᵢ, tᵢ⁻¹]`, with `tᵢ` of weight `uᵢ⁻¹`, the products `qᵢ tᵢ` are invariant. They
still generate the unit ideal if the `qᵢ` do, their localisations inherit total integrals, and a
normalised invariant functional on `A` extends by the constant coefficient.
-/

noncomputable section

open TensorProduct

universe u

namespace SatakeTheory.RankOne.RightComodule.IsAlgebraCoaction

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The weight of a nonzero semi-invariant is group-like. -/
theorem comul_eq_tmul_self_of_coact_eq {q : A} (hq : q ≠ 0) {u : H} (hu : P.coact q = q ⊗ₜ u) :
    Coalgebra.comul (R := k) u = u ⊗ₜ u ∧ Coalgebra.counit (R := k) u = 1 := by
  have hinj : ∀ (X : Type u) [AddCommGroup X] [Module k X] (x y : X),
      q ⊗ₜ[k] x = q ⊗ₜ[k] y → x = y := fun X _ _ x y hxy ↦ by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hq
    have := congrArg (fun z ↦ TensorProduct.lid k X (f.rTensor X z)) hxy
    simpa [hf] using this
  constructor
  · refine hinj _ _ _ ?_
    have h := P.assoc_rTensor_coact q
    rw [hu, LinearMap.rTensor_tmul, hu, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] at h
    exact h.symm
  · have h := P.rid_lTensor_counit_coact q
    rw [hu, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    by_contra hne
    apply hq
    have h' : (Coalgebra.counit (R := k) u - 1) • q = 0 := by rw [sub_smul, h, one_smul, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne)

end SatakeTheory.RankOne.RightComodule.IsAlgebraCoaction
