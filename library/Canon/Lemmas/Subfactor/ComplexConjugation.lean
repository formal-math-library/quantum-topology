import Canon.Subfactor.ComplexConjugation
import Canon.Subfactor.Conjugacy
import Canon.Lemmas.Subfactor.ComplexConjugate

/-!
# Complex conjugate inclusions and the conjugate Hilbert space

* `Subfactor.isComplexConjugateVia_complexConjugateEquiv`: the algebras on the conjugate Hilbert
  space are a complex conjugate;
* `Subfactor.areConjugate_complexConjugate_of_via`: every complex conjugate is conjugate to them.
-/

namespace Subfactor

/-- The operators of `M`, seen on the conjugate Hilbert space, give a complex conjugate. -/
theorem isComplexConjugateVia_complexConjugateEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} (hNM : N ≤ M) :
    IsComplexConjugateVia N M N.complexConjugate M.complexConjugate M.complexConjugateEquiv :=
  ⟨hNM, VonNeumannAlgebra.complexConjugate_le hNM,
    fun x => Subtype.ext (ContinuousLinearMap.conjugateSpaceEquiv_star x.1).symm,
    fun c x => Subtype.ext (ContinuousLinearMap.conjugateSpaceEquiv_smul c x.1),
    fun _ => VonNeumannAlgebra.conjugateSpaceEquiv_mem_complexConjugate⟩

/-- A complex conjugate inclusion is conjugate to the one on the conjugate Hilbert space. -/
theorem areConjugate_complexConjugate_of_via {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra}
    (h : IsComplexConjugateVia N M P Q θ) :
    AreConjugate N.complexConjugate M.complexConjugate P Q := by
  obtain ⟨hNM, -, hstar, hsmul, hmem⟩ := h
  obtain ⟨-, -, hstar', hsmul', hmem'⟩ := isComplexConjugateVia_complexConjugateEquiv hNM
  let φ : M.toStarSubalgebra ≃+* M.complexConjugate.toStarSubalgebra := M.complexConjugateEquiv
  have hs : ∀ y, φ.symm (star y) = star (φ.symm y) := fun y =>
    φ.injective ((φ.apply_symm_apply _).trans ((congrArg star (φ.apply_symm_apply y)).symm.trans
      (hstar' _).symm))
  have hc : ∀ (c : ℂ) y, φ.symm (c • y) = starRingEnd ℂ c • φ.symm y := fun c y =>
    φ.injective (((φ.apply_symm_apply _).trans (by rw [Complex.conj_conj, φ.apply_symm_apply])).trans
      (hsmul' _ _).symm)
  let ψ : M.complexConjugate.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra :=
    { φ.symm.trans θ with
      map_star' := fun y => show θ (φ.symm (star y)) = star (θ (φ.symm y)) by rw [hs, hstar]
      map_smul' := fun c y => show θ (φ.symm (c • y)) = c • θ (φ.symm y) by
        rw [hc, hsmul, Complex.conj_conj] }
  refine ⟨ψ, fun y => (hmem (φ.symm y)).trans ?_⟩
  rw [← hmem' (φ.symm y)]
  exact Iff.of_eq (congrArg (fun z => z.1 ∈ N.complexConjugate) (φ.apply_symm_apply y))

end Subfactor
