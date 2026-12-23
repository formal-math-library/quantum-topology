import Canon.Lemmas.MainEquivalence.Doubled.PairFactors
import Canon.Lemmas.MainEquivalence.Doubled.PairIsogeny
import Canon.Lemmas.MainEquivalence.Doubled.PairOrbit
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearPinning

/-!
# Pairs of matrices and doubled groups

The dual group of a doubled group of type `A` is the group of pairs of invertible matrices up to
scalars.  So it is the image of the group of pairs of an invertible matrix and a matrix with
determinant one, and it acts on matrices.

## Main results

* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_pairHom`: the group of pairs.
-/

noncomputable section

open HopfAlgebra SatakeTheory.Parabolic
open HopfAlgebra.SpecialLinearFunctions (entry)
open scoped TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ₂ : Type u} [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P' : Pinning k H' Λ₂}
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {m : Module.Dual ℤ Λ₂ →+ ℤ}

/-- **The dual group of a doubled group of type `A`** is the image of the group of pairs `(a, b)` of
matrices, `a` invertible and `b` with determinant one, by `Ψ`.  The second factor maps onto the dual
group of `G` by `ψ`, and the diagonal consists of the pairs `(b, b)`. -/
theorem DoubledGroup.IsBlockLevi.exists_pairHom (hGd : IsReductive k Hd)
    {hGd₂ : IsReductive k Hd₂} {hm : Pd₂.IsDominant m}
    {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
    {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂} (hM : M.IsBlockLevi Pd₂ m β β') :
    let L := Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m
    let S := SpecialLinearFunctions k (n + 1)
    ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (u : Fin (n + 1) → Fin (n + 1) → C)
      (Ψ : L →ₐc[k] C ⊗[k] S) (ψ : Hd →ₐc[k] S) (ρ : C →ₐc[k] S)
      (w : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) → L),
      IsGeneralLinear (k := k) u ∧ Function.Injective Ψ ∧ Function.Injective ψ ∧
      (∀ i j, ρ (u i j) = entry k (n + 1) i j) ∧
      (∀ a, Ψ (M.snd a) = 1 ⊗ₜ ψ a) ∧
      (∀ x, ψ (M.diagonal x) =
        Algebra.TensorProduct.productMap (ρ : C →ₐ[k] S) (AlgHom.id k S) (Ψ x)) ∧
      (∀ q p, Ψ (w q p) = u q.1 p.1 ⊗ₜ antipode k (entry k (n + 1) p.2 q.2)) ∧
      ∀ q p, (leviPinning hGd₂ Pd₂ hm).torus (w q p) = if q = p then AddMonoidAlgebra.single
        (pairWeight β' p) 1 else 0 := by
  intro L S
  obtain ⟨hSr, _, -⟩ := exists_isTypeA_specialLinear (k := k) (m := n)
  obtain ⟨Y, _, _, _, PS, c, hSA, hSc, hSt, hSv, hSd⟩ := exists_pinning_specialLinear (k := k) n
  obtain ⟨C, _, _, _, _, u, X, _, _, _, PC, e, hu, hC, hCA, hCt, hCv, hCd⟩ :=
    exists_pinning_isGeneralLinear (k := k) n
  obtain ⟨Q, Ψ, f, hQ, hΨ, hf₁, hf₂, hf⟩ := exists_isIsogeny_pairs hGd₂ hM.isTypeA'
    hM.closure_range' hm hM.apply_eq_zero_iff hC hSr e hCA hCd hSA hSc hSd
  obtain ⟨ψ, ρ, hψ, hρ, hsnd, hdiag⟩ := hM.exists_factorHoms hGd hC hu hSA hSc hCt hSt hCv hSv hQ
    hΨ hf₁ hf₂
  have hL := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  obtain ⟨hCS, _⟩ := isReductive_tensorProduct hC hSr
  obtain ⟨J, b, hb⟩ := exists_pairComodule hu (Ψ := BialgHom.id k (C ⊗[k] S)) (ρ := ρ)
    Function.injective_id (w := fun q p => u q.1 p.1 ⊗ₜ antipode k (ρ (u p.2 q.2))) fun q p => rfl
  obtain ⟨w, hw, ht⟩ := hΨ.exists_coefficients hCS hL b hb (ν := pairWeight β') fun q p => by
    rw [hQ.torus_tmul, hρ, Hopf.bialgHom_antipode, hCt, hSt, hf]
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨p₁, p₂⟩ := p
    rcases eq_or_ne q₁ p₁ with rfl | h₁
    · rcases eq_or_ne q₂ p₂ with rfl | h₂
      · simp
      · simp [h₂, h₂.symm]
    · simp [h₁]
  exact ⟨C, _, _, u, Ψ, ψ, ρ, w, hu, hΨ.injective_hom hCS hL, hψ, hρ, hsnd, hdiag,
    fun q p => by rw [hw, hρ], ht⟩

end MainEquivalence

end
