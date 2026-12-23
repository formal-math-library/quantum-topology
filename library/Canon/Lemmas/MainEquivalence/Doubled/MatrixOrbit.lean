import Canon.Lemmas.MainEquivalence.AffineQuotient.SemiInvariantVectors
import Canon.Lemmas.MainEquivalence.Doubled.MatrixWeights
import Canon.Lemmas.MainEquivalence.Doubled.OrbitRepresentations
import Canon.Lemmas.MainEquivalence.Doubled.OrbitWithLine
import Canon.Lemmas.MainEquivalence.Doubled.PairedMatrices

/-!
# The open orbit of the dual group of a doubled group

The dual group of a doubled group of type `A` acts on matrices.  The invertible matrices are an open
orbit, and the stabiliser of the unit matrix is the diagonal.

## Main results

* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_isOpenOrbit`
-/

noncomputable section

open CategoryTheory MonoidalCategory FDComod HopfAlgebra
open SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open scoped TensorProduct

universe u

namespace MainEquivalence

/-- Functions of matrices that do not change under conjugation are multiples of the trace. -/
theorem exists_eq_trace {k S : Type u} [Field k] [CommRing S] [HopfAlgebra k S] {n : ℕ}
    {x : Fin n → Fin n → S} (hx : IsComatrix (k := k) x)
    (hx' : LinearIndependent k fun p : Fin n × Fin n => x p.1 p.2) {ξ : Fin n × Fin n → k}
    (hξ : ∀ p, ∑ q, ξ q • (x q.1 p.1 * antipode k (x p.2 q.2)) = algebraMap k S (ξ p)) :
    ∃ a, ∀ p, ξ p = if p.1 = p.2 then a else 0 := by
  have h₁ (i r) : ∑ j, ξ (j, r) • x j i = ∑ j, ξ (i, j) • x r j := by
    have h (q : Fin n × Fin n) : ∑ j, x r j * ξ q • (x q.1 i * antipode k (x j q.2)) =
        if r = q.2 then ξ q • x q.1 i else 0 := by
      have e (j) : x r j * ξ q • (x q.1 i * antipode k (x j q.2)) =
          ξ q • x q.1 i * (x r j * antipode k (x j q.2)) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_left_comm]
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hx.sum_mul_antipode]
      split_ifs <;> simp
    have h' := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => congrArg (x r j * ·) (hξ (i, j))
    simp only [Finset.mul_sum] at h'
    rw [Finset.sum_comm, Finset.sum_congr rfl fun q _ => h q, Fintype.sum_prod_type] at h'
    simpa [Algebra.smul_def, mul_comm] using h'
  have h₂ (i r j l) : (if l = i then ξ (j, r) else 0) = if j = r then ξ (i, l) else 0 := by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hx' (fun p =>
      (if p.2 = i then ξ (p.1, r) else 0) - if p.1 = r then ξ (i, p.2) else 0) ?_ (j, l))
    simp [sub_smul, ite_smul, Fintype.sum_prod_type, h₁]
  cases n with
  | zero => exact ⟨0, fun p => p.1.elim0⟩
  | succ n =>
    refine ⟨ξ (0, 0), fun p => ?_⟩
    obtain ⟨i, j⟩ := p
    rcases eq_or_ne i j with rfl | h
    · simpa using h₂ 0 i i 0
    · simpa [h] using h₂ i j i i

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ₂ : Type u} [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P' : Pinning k H' Λ₂}
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {m : Module.Dual ℤ Λ₂ →+ ℤ}

/-- **The orbit of the dual group of a doubled group** of type `A`: it acts on matrices, the
invertible ones are an open orbit, and the stabiliser of the unit matrix is the diagonal.  The
linear functions are an irreducible representation `J`, and the trace is the only one that the
diagonal fixes, up to scalars. -/
theorem DoubledGroup.IsBlockLevi.exists_isOpenOrbit (hGd : IsReductive k Hd)
    (hGd₂ : IsReductive k Hd₂) (hm : Pd₂.IsDominant m)
    {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
    {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂} (hM : M.IsBlockLevi Pd₂ m β β') :
    let L := Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m
    let δ := (Matrix.mvPolynomialX (Fin (n + 1)) (Fin (n + 1)) k).det
    ∃ (J : FDComod.{u, u} k L) (b : Module.Basis (Fin (n + 1) × Fin (n + 1)) k J)
      (w : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) × Fin (n + 1) → L)
      (c : AffineCoaction k L (MvPolynomial (Fin (n + 1) × Fin (n + 1)) k)) (χ : L),
      (∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p) ∧
      (∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q) ∧
      IsGroupLikeElem k χ ∧ c.coact δ = χ ⊗ₜ δ ∧
      IsOpenOrbit c (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) M.diagonal
        (Ideal.span {δ}) ∧
      Simple J ∧ (leviPinning hGd₂ Pd₂ hm).toBorelTorus.IsHighestWeight J (∑ i, β' i) ∧
      ∀ ξ : (corestrict M.diagonal.toCoalgHom).obj J ⟶ 𝟙_ _,
        ∃ a : k, ∀ p, Hom.toLinearMap ξ (b p) = if p.1 = p.2 then a else 0 := by
  intro L δ
  obtain ⟨C, _, _, u, Ψ, ψ, ρ, w, hu, hΨ, hψ, hρ, hs, hπ, hw, ht⟩ := hM.exists_pairHom hGd
  have hw' (q p) : Ψ (w q p) = u q.1 p.1 ⊗ₜ antipode k (ρ (u p.2 q.2)) := by rw [hw, hρ]
  obtain ⟨J, b, hb⟩ := exists_pairComodule hu hΨ hw'
  obtain ⟨c, hc⟩ := exists_linearCoaction hb
  obtain ⟨χ, hχ⟩ := exists_coact_det hu hΨ hw' hc
  obtain ⟨hJ, hJ'⟩ := hM.simple_and_isHighestWeight hGd₂ hm b hb
    (linearIndependent_of_pairs hw' hρ (linearIndependent_pairEntries hu)) ht
  refine ⟨J, b, w, c, χ, hb, hc, isGroupLikeElem_of_semiInvariant (aeval_det_mvPolynomialX k _) hχ,
    hχ, isOpenOrbit_of_pairHom hu hΨ hw' hc hψ hs hπ, hJ, hJ', fun ξ => ?_⟩
  refine exists_eq_trace (hu.isComatrix.map (i := ρ)) ?_ fun p => ?_
  · simp only [hρ]
    exact linearIndependent_of_det_eq_one (v := SpecialLinearFunctions.entry k (n + 1)) fun N hN =>
      ⟨(SpecialLinearFunctions.lift N hN).toLinearMap, SpecialLinearFunctions.lift_entry N hN⟩
  · have h := congrArg ψ (map_coeffMap_restrictedForm ξ (b p))
    rw [coeffMap_apply, hb] at h
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, hπ, hw',
      Algebra.TensorProduct.productMap_apply_tmul] at h
    exact h.trans (AlgHomClass.commutes ψ _)

end MainEquivalence

end
