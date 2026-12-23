import Canon.Lemmas.MainEquivalence.Doubled.Proofs.BlockExchange
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.BlockStacks
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.TransferredValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ValueTransfer
import Canon.Lemmas.MainEquivalence.Doubled.SpecialLinear

/-!
# Special linear groups have doubled groups with the swap

The doubled group `M` of `SL_n` is a Levi subgroup of a larger group of type `A`.  Conjugation in
the dual of the larger group exchanges the two maps from the dual of `M` to the dual of `SL_n`, so
its values do not distinguish them.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasSwap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd)

include hG hGd hdual

/-- Special linear groups have doubled groups with the swap. -/
theorem exists_hasSwap (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {n : ℕ} {a : Fin (n + 1) → Λ} (ha : IsTypeA P a)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) :
    ∃ (H' Λ' Hd' Z : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (_ : ConnectedSpace (PrimeSpectrum H')) (_ : AddCommGroup Λ') (_ : Module.Free ℤ Λ')
      (_ : Module.Finite ℤ Λ') (_ : CommRing Hd') (_ : HopfAlgebra k Hd')
      (_ : Algebra.FiniteType k Hd') (_ : ConnectedSpace (PrimeSpectrum Hd')) (_ : AddCommGroup Z)
      (_ : Module.Free ℤ Z) (_ : Module.Finite ℤ Z) (P' : Pinning k H' Λ')
      (Pd' : Pinning k Hd' (Module.Dual ℤ Λ')) (M : DoubledGroup Z P Pd P' Pd')
      (D' : LanglandsDatum X P' Pd'), HopfAlgebra.IsReductive k H' ∧ HopfAlgebra.IsReductive k Hd' ∧
        P'.IsDual Pd' ∧ D'.θ = D.θ ∧ M.HasSwap D D' f := by
  obtain ⟨H₂, Λ₂, Hd₂, Z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, P₂, Pd₂, hG₂, hGd₂, l, hl, m,
    hm, M, β, β', hdual₂, hdual', hlr, hM⟩ := exists_isBlockLevi hG hGd hdual ha hP
  obtain ⟨D₂, BM, ηM, S, hD₂, hηM, hW⟩ := exists_blockExchange hGd hG₂ hGd₂ hdual₂ hl hm hM
    D.isLocallyFreeOfRank D.nonempty_iso
  obtain ⟨E, hE, hE', hT⟩ := exists_valueTransfer hGd hG₂ hGd₂ hdual₂ hl hm hdual' hM hlr D₂
    hηM
  cases hE'
  obtain ⟨𝒮, h𝒮, hT⟩ := hT S
  have hGd' := isReductive_levi hGd₂ Pd₂.toBorelTorus m
  refine ⟨_, Λ₂, _, Z, _, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _, _,
    inferInstance, inferInstance, _, inferInstance, inferInstance, _, _, M, E,
    isReductive_levi hG₂ _ _, hGd', hdual', hE.trans hD₂, ?_⟩
  exact hasSwap_of_comesFrom hGd hGd' D E S.isClassifyingStack S.isInduced_fst S.isInduced_snd
    S.isInduced_diagonal fun hA _ hN _ => comesFrom_of_transfer hGd' hGd₂ (h𝒮 hA hN) hT hW

end SatakeTheory.MainEquivalence

end
