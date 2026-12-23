import Canon.Lemmas.MainEquivalence.Parabolic.RegularCocharacter
import Canon.Lemmas.MainEquivalence.ParabolicComodules.LocalCells
import Canon.Lemmas.MainEquivalence.ParabolicComodules.RegularWeights
import Canon.Lemmas.MainEquivalence.Push.DominantContraction

/-!
# Matrices that tell which modifications come from the Borel subgroup

Let `ν` be a cocharacter of a maximal torus `T` of a connected reductive group that contracts the
Borel subgroup `B`.  There are finitely many matrices of representations that tell, for a regular
element `s` of a ring, which points away from `s` are locally products of an integral point of `B`,
the value of `ν` at `s`, and an integral point.

## Main results

* `MainEquivalence.exists_cellMatrices`
-/

universe u

open CategoryTheory HopfAlgebra

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {c : Contraction P.borelGroup} {ν : Λ →+ ℤ}
  (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
    P.torusRestriction))

include hH hcν

/-- **Matrices that detect the cell of a contracting cocharacter**: with suitable powers of `s` they
are integral and have unimodular first rows if and only if the point is locally a product of an
integral point of the Borel subgroup, the value of the cocharacter at `s`, and an integral point. -/
theorem exists_cellMatrices : ∃ (m : ℕ) (d : Fin m → ℕ)
    (C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H) (n : Fin m → ℕ),
    (∀ i, FDComod.IsComatrix (k := k) (C i)) ∧ (∀ i q, q ≠ 0 → C i 0 q ∈ P.borel) ∧
    ∀ {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] [Algebra R R']
      [IsScalarTower k R R'] (s : R) [IsLocalization.Away s R'] (δ : H →ₐ[k] R'),
      s ∈ nonZeroDivisors R →
      (((∀ i p q, algebraMap R R' s ^ n i * δ (C i p q) ∈ (algebraMap R R').range) ∧
        ∀ i, Ideal.span {r | ∃ q, algebraMap R R' r = algebraMap R R' s ^ n i * δ (C i 0 q)} = ⊤) ↔
      ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∃ (b : H ⧸ P.borel →ₐ[k] Localization.Away f)
        (h : H →ₐ[k] Localization.Away f), ∀ {T : Type u} [CommRing T] [Algebra k T]
          (u : R' →ₐ[k] T) (v : Localization.Away f →ₐ[k] T) (φ : AddMonoidAlgebra k ℤ →ₐ[k] T),
          (∀ r, u (algebraMap R R' r) = v (algebraMap R _ r)) →
          φ (.single 1 1) = u (algebraMap R R' s) →
            WithConv.toConv (u.comp δ) =
              WithConv.toConv ((v.comp b).comp
                (Bialgebra.Quotient.mkBialgHom (R := k) P.borel : H →ₐ[k] _)) *
              WithConv.toConv (φ.comp ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torus :
                H →ₐ[k] _)) * WithConv.toConv (v.comp h)) := by
  obtain ⟨B, l, hB, hdom, hl, h₀, hI, hker⟩ := exists_regular_oppositeBorel hH P
  have hν : B.IsDominant (-ν) := (hdom _).2 (by rw [neg_neg]; exact Contraction.isDominant hH hcν)
  obtain ⟨m, μ, hμ, hμ'⟩ := exists_regularWeights hH B hl h₀ hν
  choose d C hC hw using fun i => exists_isCellMatrix hH B hl h₀ (hμ i).1
  choose n hn using fun i => Int.eq_ofNat_of_zero_le (hμ i).2
  have hn' (i) : ν (μ i) = -n i := by rw [← hn i]; exact (neg_neg _).symm
  rw [hB] at hC hw
  have hw' (i p q) : P.torus (C i p q) ∈
      Submodule.span k ((AddMonoidAlgebra.single · 1) '' {x | -n i ≤ ν x}) := by
    refine Submodule.span_mono (Set.image_mono fun x (hx : -ν x ≤ -ν (μ i)) => ?_) (hw i _ hν p q)
    exact hn' i ▸ neg_le_neg_iff.1 hx
  refine ⟨m + 1, d, C, n, fun i => (hC i).isComatrix,
    fun i q hq => hI ▸ (hC i).mem_attractorIdeal hq,
    fun {R R' _ _ _ _ _ _} s _ δ hs => ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩⟩
  · exact exists_localFactors hC hn' hI hs hμ' P.torus_surjective hker h₁ h₂
  · exact rows_of_localFactors hC hn' hI hs hw' h

end MainEquivalence
