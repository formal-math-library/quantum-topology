import Canon.Lemmas.MainEquivalence.Groups.LinearFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.DualCoefficients

/-!
# Pairings of vectors with their dual

The vectors of the general linear group have only scalar endomorphisms.  So a pairing with their
dual that is not zero is the evaluation up to an automorphism.

## Main results

* `MainEquivalence.IsGeneralLinear.exists_dualBasis`: the dual basis.
* `MainEquivalence.IsGeneralLinear.exists_eq_smul`: endomorphisms of the vectors.
* `MainEquivalence.IsGeneralLinear.exists_whiskerRight_comp_eq`: pairings with the dual.
-/

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations

namespace MainEquivalence.IsGeneralLinear

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C] {n : ℕ} {u : Fin n → Fin n → C}
  {W W' : FDComod.{u, u} k C} (b : Module.Basis (Fin n) k W)
  (hb : ∀ i j, coeff W b i j = antipode k (u j i))

include hb

/-- **The dual basis.** -/
theorem exists_dualBasis (h : ExactPairing W W') :
    ∃ b' : Module.Basis (Fin n) k W', ∀ i j, coeff W' b' i j = u i j := by
  obtain ⟨b', h'⟩ := exists_dualCoefficients b h
  refine ⟨b', fun i j => ?_⟩
  rw [coeff, h', map_sum]
  simp [coordTensor_basis_tmul, hb, Hopf.antipode_antipode_of_comm]

variable (hu : IsGeneralLinear (k := k) u)

include hu

/-- **Endomorphisms of the vectors** are scalars. -/
theorem exists_eq_smul (s : W ⟶ W) : ∃ a : k, s = a • 𝟙 W := by
  have := (nonempty_hasRightDual W).some
  obtain ⟨b', hb'⟩ := exists_dualBasis b hb (HasRightDual.exact (X := W))
  obtain ⟨w, hw, h⟩ := hu.exists_hom_functionComodule_of_basis b b' hb hb'
  let t : externalTensor W Wᘁ ⟶ externalTensor W Wᘁ :=
    (corestrict (includeLeftBialgHom k C C).toCoalgHom).map s ▷ corestrictObj _ Wᘁ
  obtain ⟨a, ha⟩ := h (⟨t.1, t.2⟩ ≫ w)
  refine ⟨a, hom_ext (b.ext fun i => b.ext_elem fun l => ?_)⟩
  have key (x : W) : (w.1 (x ⊗ₜ b' i)).coeff (Finsupp.single (l, i) 1) = b.repr x l := by
    let f : W →ₗ[k] k := MvPolynomial.lcoeff k (Finsupp.single (l, i) 1) ∘ₗ w.1 ∘ₗ
      (TensorProduct.mk k W _).flip (b' i)
    refine LinearMap.congr_fun (b.ext (f₁ := f) (f₂ := b.coord l) fun m => ?_) x
    refine (congrArg (MvPolynomial.coeff _) (hw m i)).trans ?_
    simp [MvPolynomial.coeff_X, Finsupp.single_apply, Finsupp.single_left_inj]
  have h₁ : w.1 (Hom.toLinearMap s (b i) ⊗ₜ b' i) = a • w.1 (b i ⊗ₜ b' i) :=
    congrArg (fun f => f.1 (b i ⊗ₜ b' i)) ha
  refine (key _).symm.trans ((congrArg (MvPolynomial.coeff _) h₁).trans
    ((MvPolynomial.coeff_smul _ _ _).trans ((congrArg (a • ·) (key _)).trans ?_)))
  exact DFunLike.congr_fun (map_smul b.repr a (b i)).symm l

/-- **Pairings of the vectors with their dual** that are not zero are evaluations. -/
theorem exists_whiskerRight_comp_eq [ExactPairing W' W] {φ : W ⊗ W' ⟶ 𝟙_ _} (hφ : n ≠ 0 → φ ≠ 0) :
    ∃ s : W ≅ W, s.hom ▷ W' ≫ ε_ W' W = φ := by
  let s : W ⟶ W := tensorRightHomEquiv W W' W (𝟙_ _) φ ≫ (λ_ W).hom
  have hs : s ▷ W' ≫ ε_ W' W = φ := by
    refine Eq.trans ?_ ((tensorRightHomEquiv W W' W (𝟙_ _)).symm_apply_apply φ)
    simp [s, tensorRightHomEquiv, ← unitors_equal]
  obtain ⟨a, ha⟩ := exists_eq_smul b hb hu s
  suffices IsIso s from ⟨asIso s, hs⟩
  obtain rfl | hn := eq_or_ne n 0
  · have : Subsingleton W := b.equivFun.subsingleton
    exact ⟨0, hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _),
      hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _)⟩
  · have h₀ : a ≠ 0 := by
      rintro rfl
      refine hφ hn ?_
      rw [← hs, ha, zero_smul]
      simp
    rw [ha]
    exact ⟨a⁻¹ • 𝟙 W, by simp [smul_smul, h₀], by simp [smul_smul, h₀]⟩

end MainEquivalence.IsGeneralLinear
