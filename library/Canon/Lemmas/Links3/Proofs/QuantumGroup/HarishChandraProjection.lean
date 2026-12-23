/-
The Cartan part of an element of the quantum group and the Harish-Chandra projection.
-/
import Canon.Lemmas.Links3.QuantumGroup.HarishChandra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanPart
import Canon.Published3.QuantumGroup.HarishChandraProjection

/-!
# The Cartan part is the Harish-Chandra projection

The proofs take from the coefficients of an element of the quantum group in a PBW basis those of the
monomials without root vectors, and read them as a power series in `h` whose coefficients are
polynomials in the Cartan generators.  This is the official Harish-Chandra projection of the
element.

## Main results

* `Published3.Links.HarishChandra.hasSum_cartanPart`
-/

noncomputable section

open PowerSeries QuantumGroup Canon.FormalQuantumGroup

namespace Published3.Links.HarishChandra

variable {I : Type*} [Fintype I] {k : Type*}

/-- The coefficients of the Cartan part. -/
theorem coeff_coeff_cartanPart [CommRing k] {w : List I} {c : PBWIndex w → k⟦X⟧}
    (hc : Hadic.IsZeroConvergent k c) (p : ℕ) (κ : I →₀ ℕ) :
    (coeff p (cartanPart c)).coeff κ = coeff p (c (0, κ, 0)) := by
  classical
  have hfin : {κ : I → ℕ | ∃ n < p + 1, coeff n (c (0, κ, 0)) ≠ 0}.Finite :=
    (finite_support_coeff_le hc (p + 1)).preimage
      (f := fun κ : I → ℕ => ((0, κ, 0) : PBWIndex w)) fun κ _ κ' _ h => congrArg (·.2.1) h
  have hs : (Function.support fun κ : I → ℕ =>
      coeff p (c (0, κ, 0)) • (cartanTerm κ : MvPolynomial I k)) ⊆
        ↑(insert ⇑κ hfin.toFinset : Finset (I → ℕ)) :=
    fun κ' h => Finset.mem_coe.2 (Finset.mem_insert_of_mem (hfin.mem_toFinset.2
      ⟨p, p.lt_succ_self, fun h0 => h ((congrArg (· • _) h0).trans (zero_smul _ _))⟩))
  have ht (κ' : I → ℕ) : (cartanTerm κ' : MvPolynomial I k) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ') 1 := by
    rw [MvPolynomial.monomial_eq]
    simp [cartanTerm, Finsupp.prod_fintype]
  rw [cartanPart, coeff_mk, finsum_eq_sum_of_support_subset _ hs, MvPolynomial.coeff_sum,
    Finset.sum_eq_single ⇑κ (fun κ' _ hne => ?_) fun h => absurd (Finset.mem_insert_self _ _) h]
  · simp [ht]
  · rw [ht, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_neg, smul_zero]
    rintro rfl
    exact hne rfl

/-- **The Harish-Chandra projection.**  Let `c` be the coefficients of an element `z` in the PBW
basis of a longest word.  The projection of `z` to the Cartan piece is the value of the Cartan part
of `c` at the Cartan generators: each monomial `Y^κ` becomes the product `H^κ`. -/
theorem hasSum_cartanPart [DecidableEq I] [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
    (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w)
    {c : PBWIndex w → k⟦X⟧} (hc : Hadic.IsZeroConvergent k c) {z : UhB k C t}
    (hz : Hadic.HasSum k (fun J => c J •
      UhB.pbwFamily k C t w (J.1, J.2.2, Finsupp.equivFunOnFinite.symm J.2.1)) z) :
    Hadic.HasSum k (fun κ : I →₀ ℕ => PowerSeries.mk (fun p => (coeff p (cartanPart c)).coeff κ) •
      UhB.cartanMonomial k C t κ) (QuantumGroup.harishChandraProjection k C t z : UhB k C t) := by
  have he := UhB.isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw
  have hp := existsUnique_projection hC ht
  let E : PBWIndex w ≃ (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ) :=
    (Equiv.refl _).prodCongr
      ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr Finsupp.equivFunOnFinite.symm))
  have hcoord : he.coord z = c ∘ E.symm := by
    refine he.coord_eq (hc.comp_injective k E.symm.injective) ?_
    convert hz.comp_equiv k E.symm using 1
    exact funext fun i => congrArg (fun J => c (E.symm i) • UhB.pbwFamily k C t w J)
      (E.apply_symm_apply i).symm
  have hsum := hasSum_projection hp.choose_spec.1 hC ht hw.1 he z
  rw [QuantumGroup.harishChandraProjection, dif_pos hp]
  convert hsum using 3 with κ
  rw [hcoord]
  exact PowerSeries.ext fun p => by rw [coeff_mk, coeff_coeff_cartanPart hc]; rfl

end Published3.Links.HarishChandra
