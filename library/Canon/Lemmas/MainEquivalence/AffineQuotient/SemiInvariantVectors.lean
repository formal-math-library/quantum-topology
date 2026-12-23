import Canon.Lemmas.MainEquivalence.Doubled.PolynomialMaps
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Semi-invariant polynomials as vectors of tensor powers

A reductive group acts linearly on an affine space with a point `v`.  The values of a homogeneous
polynomial on the orbit of `v` are coefficients of a power of the linear functions.  If the
polynomial is semi-invariant, this is a map of representations from a character.

See more: Kraft and Procesi, *Classical invariant theory, a primer*, Section 4.

## Main results

* `MainEquivalence.exists_hom_tensorPow_of_isHomogeneous`: semi-invariant polynomials as maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.DerivedFoundations BraidRep FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P}

/-- The factor of a semi-invariant function is a character. -/
theorem isGroupLikeElem_of_semiInvariant {R : Type u} [CommRing R] [Algebra k R]
    {c : AffineCoaction k H R} {v : R →ₐ[k] k} {r : R} (hr : v r = 1) {χ : H}
    (hχ : c.coact r = χ ⊗ₜ r) : IsGroupLikeElem k χ := by
  have h₁ := AlgHom.congr_fun c.counit_coact r
  have h₂ := AlgHom.congr_fun c.comul_coact r
  simp only [AlgHom.comp_apply, hχ] at h₁ h₂
  replace h₁ := congrArg v h₁
  replace h₂ := congrArg (TensorProduct.rid k (H ⊗[k] H) ∘ LinearMap.lTensor _ v.toLinearMap) h₂
  exact ⟨by simpa [hr] using h₁, by simpa [hr, hχ] using h₂⟩

variable {I : Type} [Fintype I] {c : AffineCoaction k H (MvPolynomial I k)}
  {v : MvPolynomial I k →ₐ[k] k} {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {ξ : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} (hξ : ∀ p, (Hom.toLinearMap ξ (b p) : k) = v (.X p))
  {r : MvPolynomial I k} {n : ℕ} (hr : r.IsHomogeneous n)

include hb hc hξ hr

/-- **Homogeneous polynomials** on the orbit are coefficients of powers. -/
theorem antipode_orbitMap_mem_formCoeff :
    antipode k (orbitMap c v r) ∈ formCoeff (functionPower _ ξ n) := by
  classical
  have h (s : I →₀ ℕ) (x : k) : ∃ i, (MvPolynomial.monomial s x).IsHomogeneous i ∧
      antipode k (orbitMap c v (.monomial s x)) ∈ formCoeff (functionPower _ ξ i) := by
    refine MvPolynomial.induction_on_monomial
      (motive := fun q => ∃ i, q.IsHomogeneous i ∧
        antipode k (orbitMap c v q) ∈ formCoeff (functionPower _ ξ i))
      (fun x => ⟨0, MvPolynomial.isHomogeneous_C _ _, ?_⟩) (fun q p ⟨i, hq, hi⟩ =>
        ⟨i + 1, hq.mul (MvPolynomial.isHomogeneous_X k p), ?_⟩) s x
    · rw [MvPolynomial.C_eq_smul_one, map_smul, map_smul, map_one, antipode_one]
      exact Submodule.smul_mem _ _ one_mem_formCoeff
    · have h : formCoeff (functionPower _ ξ (i + 1)) =
          formCoeff (functionMul _ ξ (functionPower _ ξ i)) :=
        congrArg (formCoeff (N := J ⊗ tensorPow J i)) (functionPower_eq_functionMul i)
      rw [map_mul, antipode_mul_distrib, mul_comm, h]
      exact mul_mem_formCoeff ⟨b p, (antipode_orbitMap_X hb hc hξ p).symm⟩ hi
  rw [r.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨i, hi, h⟩ := h s (r.coeff s)
  rw [MvPolynomial.mem_support_iff] at hs
  rwa [← hr hs, hi (d := s) (by rwa [MvPolynomial.coeff_monomial, if_pos rfl])]

/-- **Semi-invariant polynomials as vectors**: a map of characters into products of linear functions
whose value is the polynomial `r`. -/
theorem exists_hom_tensorPow_of_isHomogeneous (hH : ∀ M : FDComod.{u, u} k H, IsActSemisimple M)
    (hr₁ : v r = 1) {χ χ₁ χ₂ : H} (hχ : c.coact r = χ ⊗ₜ r) (h : χ₁ * χ = χ₂)
    {L₁ L₂ : FDComod.{u, u} k H} (h₁ : ∀ y : L₁, L₁.coact y = y ⊗ₜ χ₁)
    (h₂ : ∀ y : L₂, L₂.coact y = y ⊗ₜ χ₂) (ρ₁ : (corestrict π.toCoalgHom).obj L₁ ⟶ 𝟙_ _)
    (ρ₂ : (corestrict π.toCoalgHom).obj L₂ ⟶ 𝟙_ _) [IsIso ρ₂] :
    ∃ q : L₁ ⟶ L₂ ⊗ tensorPow J n, (corestrict π.toCoalgHom).map q ≫
      functionMul _ ρ₂ (functionPower (corestrict π.toCoalgHom) ξ n) = ρ₁ := by
  have hr₂ : orbitMap c v r = χ := by
    change Algebra.TensorProduct.productMap _ _ (c.coact r) = _
    rw [hχ, Algebra.TensorProduct.productMap_apply_tmul]
    simp [hr₁]
  have hρ (L : FDComod.{u, u} k H) (x : H) (hx : ∀ y : L, L.coact y = y ⊗ₜ x)
      (ρ : (corestrict π.toCoalgHom).obj L ⟶ 𝟙_ _) (y : L) :
      coeffMap L (restrictedForm ρ) y = restrictedForm ρ y • x := by
    rw [coeffMap_apply, hx, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  have hχ₂ : χ₂ ∈ formCoeff ρ₂ :=
    ⟨Hom.toLinearMap (inv ρ₂) (1 : k), (hρ L₂ χ₂ h₂ ρ₂ _).trans ((congrArg (· • χ₂)
      (congrArg (fun f => Hom.toLinearMap f (1 : k)) (IsIso.inv_hom_id ρ₂))).trans (one_smul k _))⟩
  have hχ₁ : χ₂ * antipode k χ = χ₁ := by
    rw [← h, mul_assoc, (isGroupLikeElem_of_semiInvariant hr₁ hχ).mul_antipode_cancel, mul_one]
  obtain ⟨q, hq⟩ := exists_hom_of_coeffMap (hH (L₂ ⊗ tensorPow J n))
    (m := restrictedForm (functionMul _ ρ₂ (functionPower (corestrict π.toCoalgHom) ξ n)))
    (e := restrictedForm ρ₁) fun y => by
      rw [hρ L₁ χ₁ h₁ ρ₁ y, ← hχ₁, ← hr₂]
      exact Submodule.smul_mem _ _
        (mul_mem_formCoeff hχ₂ (antipode_orbitMap_mem_formCoeff hb hc hξ hr))
  exact ⟨q, hom_ext (LinearMap.ext hq)⟩

end MainEquivalence

end
