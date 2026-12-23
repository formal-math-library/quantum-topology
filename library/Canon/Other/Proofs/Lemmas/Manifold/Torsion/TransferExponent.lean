import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ConjugationExponent
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex

/-!
# The monomial of a torsion from two transfers

Let a family of complexes `C u` over the logarithms `u` of the variables be the monomial of
exponent `2k` times a family `E u`, both in the sense of torsions up to sign, and `E u` have the
torsion of `C (-u)`: the flags that end off the cores read by their last faces, and those that
start off them read by their first. If the torsion of `E` is, up to sign, a fixed monomial times
the Alexander–Conway function, then that of `C` is the monomial of exponent `k` times it.

## Main results

* `Canon.BasedChainComplex.exists_sign_torsion_eq_exp_mul_of_transfers`
-/

noncomputable section

open Complex

namespace Canon

namespace BasedChainComplex

/-- If `C u` is `E u` times the monomial of exponent `2k`, and `E u`, which has the torsion of
`C (-u)`, is a fixed monomial times the Alexander–Conway function, then `C u` has, up to sign, the
monomial of exponent `k` times that function. -/
theorem exists_sign_torsion_eq_exp_mul_of_transfers {L : Link}
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {C E : (Fin L.numComponents → ℂ) → BasedChainComplex ℂ} {v k : Fin L.numComponents → ℤ}
    (hE : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((E u).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (E u).IsAcyclic, ∃ ε : ℤˣ,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u)
    (hlast : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((C u).IsAcyclic ↔ (E u).IsAcyclic) ∧ ∃ ε : ℤˣ, ∀ (hC : (C u).IsAcyclic)
        (hE : (E u).IsAcyclic),
          hC.torsion = ((ε : ℤ) : ℂ) * exp (2 * ∑ i, (k i : ℂ) * u i) * hE.torsion)
    (hfirst : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∃ ε : ℤˣ, ∀ (hC : (C (-u)).IsAcyclic) (hE : (E u).IsAcyclic),
        hE.torsion = ((ε : ℤ) : ℂ) * hC.torsion)
    {u : Fin L.numComponents → ℂ} (hu : ∀ i, exp (2 * u i) ≠ 1) :
    ((C u).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (C u).IsAcyclic, ∃ ε : ℤˣ,
      h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  classical
  refine ⟨(hlast u hu).1.trans (hE u hu).1, fun h => ?_⟩
  obtain ⟨c, hc, hsymm⟩ := hf.exists_apply_neg
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  let rel u : ℂ := if h : (C u).IsAcyclic then h.torsion else 0
  have := hf.exists_sign_eq_exp_mul (rel := rel) (v := 2 * k + v) (k := k) (fun w hw => ?_)
    (fun w hw hfw => ?_) hu
  · simpa only [rel, dif_pos h] using this
  · obtain ⟨hiff, htor⟩ := hE w hw
    obtain ⟨hiff', ε, hε⟩ := hlast w hw
    by_cases hA : (C w).IsAcyclic
    · obtain ⟨ε', hε'⟩ := htor (hiff'.1 hA)
      refine ⟨ε * ε', ?_⟩
      have he : exp (∑ i, ((2 * k + v) i : ℂ) * w i) =
          exp (2 * ∑ i, (k i : ℂ) * w i) * exp (∑ i, (v i : ℂ) * w i) := by
        rw [← exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact congrArg exp (Finset.sum_congr rfl fun i _ => by simp; ring)
      simp only [rel, dif_pos hA, hε hA (hiff'.1 hA), hε', he, Units.val_mul, Int.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      simp only [rel, dif_neg hA]
      rw [not_ne_iff.1 (mt (fun h0 => hiff'.2 (hiff.2 h0)) hA), mul_zero]
  · have hw' : ∀ i, exp (2 * (-w) i) ≠ 1 := fun i => by simpa [exp_neg] using hw i
    have hEw := (hE w hw).1.2 hfw
    have hCw := (hlast w hw).1.2 hEw
    have hCw' : (C (-w)).IsAcyclic :=
      (hlast (-w) hw').1.2 ((hE (-w) hw').1.2 (by rw [hsymm]; exact mul_ne_zero hc0 hfw))
    obtain ⟨ε₁, h₁⟩ := (hlast w hw).2
    obtain ⟨ε₂, h₂⟩ := hfirst w hw
    refine ⟨ε₁ * ε₂, ?_⟩
    simp only [rel, dif_pos hCw, dif_pos hCw', h₁ hCw hEw, h₂ hCw' hEw, Units.val_mul,
      Int.cast_mul]
    ring

end BasedChainComplex

end Canon
