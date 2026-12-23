import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingUhBEquiv

/-!
# The quantum group over formal power series and the algebra of Drinfeld and Jimbo

For the Cartan matrix and the symmetrizers of a Cartan datum, the quantum group
`Canon.FormalQuantumGroup` over the formal power series with complex coefficients is the official
quantized enveloping algebra `QuantumGroup.quantizedEnveloping` of Drinfeld and Jimbo.
-/

noncomputable section

namespace Published3.Links.FormalEnveloping

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open QuantumGroup.quantizedEnveloping

variable {I : Type*} (C : CartanDatum I)

/-- The `h`-adic quantum groups at opposite parameters are the same algebra, generator by
generator. -/
theorem exists_equiv_neg {k : Type*} [Field k] [Algebra ℚ k] {t t' : k⟦X⟧} (h : t' = -t) :
    ∃ e : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t',
      (∀ i, e (UhB.H k C t i) = UhB.H k C t' i) ∧
      (∀ i, e (UhB.E k C t i) = UhB.E k C t' i) ∧
      ∀ i, e (UhB.F k C t i) = UhB.F k C t' i := by
  subst h
  exact ⟨AlgEquiv.ofBijective _ (UhB.negHom_bijective k C t), UhB.negHom_H k C t,
    UhB.negHom_E k C t, UhB.negHom_F k C t⟩

/-- **The quantized enveloping algebra.** Over the complex numbers the quantum group of the proofs
is the algebra `U_h(𝔤)` of Drinfeld and Jimbo for the span of the simple coroots: `H i` is the
`i`-th coroot, `E i` is `X_i⁺ e^{-h H_i / 4}` and `F i` is `X_i⁻ e^{h H_i / 4}` up to an invertible
scalar. -/
theorem exists_envelopingEquiv [Fintype I] [DecidableEq I] (d : I → ℂˣ)
    (hd : ∀ i, (d i : ℂ) = C.d i) :
    ∃ e : Canon.FormalQuantumGroup C.toOther.a d ≃ₐ[ℂ⟦X⟧]
        (quantizedEnveloping (corootForm C) (rootVector C) C.cartan
          (corootForm_isSymm C) (cartan_mul_corootForm C)).1,
      (∀ i, e (H C.toOther.a d i) = djH C i) ∧
      (∀ i, e (E C.toOther.a d i) = djE C i) ∧
      ∀ i, e (F C.toOther.a d i) = djF C i := by
  obtain ⟨e, hH, hE, hF⟩ := exists_equiv_neg C (t := halfParameter ℂ) (t' := uhT) (by
    rw [halfParameter, ← map_neg, map_div₀, map_one, map_ofNat])
  refine ⟨((FormalQuantumGroup.equiv C d hd).trans e).trans
    (quantizedEnveloping.uhEquiv C).symm, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (congrArg (fun x => fromUh C (e x)) (FormalQuantumGroup.equiv_H hd i)).trans
      ((congrArg (fromUh C) (hH i)).trans (fromUh_H C i))
  · exact (congrArg (fun x => fromUh C (e x)) (FormalQuantumGroup.equiv_E hd i)).trans
      ((congrArg (fromUh C) (hE i)).trans (fromUh_E C i))
  · exact (congrArg (fun x => fromUh C (e x)) (FormalQuantumGroup.equiv_F hd i)).trans
      ((congrArg (fromUh C) (hF i)).trans (fromUh_F C i))

end Published3.Links.FormalEnveloping
