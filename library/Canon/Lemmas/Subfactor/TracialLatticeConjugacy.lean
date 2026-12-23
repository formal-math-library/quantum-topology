import Canon.Subfactor.Conjugacy
import Canon.Lemmas.Subfactor.ComplexConjugateTower
import Canon.Lemmas.Subfactor.JonesTowerConjugate
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso

/-!
# Tracial lattices of conjugate inclusions

Tracial λ-lattices realised, with algebras, Jones projections and trace, on Jones towers of
conjugate inclusions are isomorphic. So a subfactor conjugate to its complex conjugate has a
lattice isomorphic to the conjugate lattice.

* `Subfactor.AreConjugate.isomorphic_of_realisations`: conjugate inclusions.
* `Subfactor.AreConjugate.isomorphic_conjugate`: the complex conjugate.
-/

namespace Subfactor

universe u u' v v'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {L : LambdaLattice 𝔄}

/-- Tracial lattices realised on Jones towers of conjugate inclusions are isomorphic. -/
theorem AreConjugate.isomorphic_of_realisations {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q : VonNeumannAlgebra K}
    {B' : Type u'} [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    {𝔅 : Type v'} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
    {T' : ℕ → StarSubalgebra ℂ B'} {e' : ℕ → B'} {tr' : B' →ₗ[ℂ] ℂ} {L' : LambdaLattice 𝔅}
    (hc : AreConjugate N M P Q) (hJ : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x))
    (hJ' : IsJonesTower P Q T' e' tr')
    (φ' : 𝔅 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T' 0) (T' j) : StarSubalgebra ℂ B'))
    (hφ' : ∀ i j x, x ∈ L'.alg i j ↔ (φ' x : B') ∈ relativeCommutant (T' i) (T' j))
    (hφe' : ∀ j, (φ' (L'.e j) : B') = e' j) (hφtr' : ∀ x, L'.tr x = tr' (φ' x)) :
    L.Isomorphic L' := by
  obtain ⟨θ, hθ⟩ := hc
  obtain ⟨hP, hQ, hPQ, hidx, -⟩ := id hJ'
  obtain ⟨Ψ, hΨ, hΨe, hΨtr, -, -⟩ :=
    (hJ.of_starAlgEquiv hP hQ hPQ hidx θ hθ).exists_starAlgEquiv_iSup_relativeCommutant hJ'
  refine ⟨(φ.trans Ψ).trans φ'.symm, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · rw [hφ, hφ', StarAlgEquiv.trans_apply, StarAlgEquiv.apply_symm_apply,
      StarAlgEquiv.trans_apply]
    exact (hΨ i j (φ x)).symm
  · rw [StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_eq, StarAlgEquiv.trans_apply]
    exact Subtype.ext ((hΨe j _ (hφe j)).trans (hφe' j).symm)
  · rw [hφtr', StarAlgEquiv.trans_apply, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.trans_apply,
      hΨtr, hφtr]

/-- A tracial lattice realised on a Jones tower of a subfactor conjugate to its complex conjugate
is isomorphic to its conjugate. -/
theorem AreConjugate.isomorphic_conjugate
    (hc : AreConjugate N M N.complexConjugate M.complexConjugate) (hJ : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ L.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (L.e j) : B) = e j) (hφtr : ∀ x, L.tr x = tr (φ x)) :
    L.Isomorphic L.conjugate := by
  obtain ⟨φ', hφ', hφe', hφtr'⟩ := exists_realisation_conjugate φ hφ hφe hφtr
  exact hc.isomorphic_of_realisations hJ φ hφ hφe hφtr hJ.complexConjugate φ' hφ' hφe' hφtr'

end Subfactor
