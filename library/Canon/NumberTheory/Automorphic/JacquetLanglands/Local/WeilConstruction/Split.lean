import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilConstruction

noncomputable section

open ComplementaryLemmas MeasureTheory Matrix

namespace WeilRep

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

section Operators

/-- The extension to `GL(2, F)` of the Weil representation `r` of `SL(2, F)` on `S(F ⊕ F)`
(Proposition 1.6(i)): `r(g) = ρ(diag(a, 1)) r(diag(a, 1)⁻¹ g)` with `a = det g`, where
`ρ(diag(a, 1))Φ(x₁, x₂) = Φ(x₁a, x₂)` is right translation by `(a, 1) ∈ K^×`. It enters `r_Ω`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 9).
Catalogue: nt-def-r-for-k-f-f. -/
def splitWeil (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (g : GL (Fin 2) F) : Module.End ℂ (schwartzBruhat (F × F)) :=
  rightTranslation (MulEquiv.prodUnits.symm (GeneralLinearGroup.det g, 1)) ∘ₗ r (slPart g)

/-- `r_Ω(g) = |det g|_F^{1/2} ω₁(det g) r(g)` on `S(F ⊕ F)` for `Ω = (ω₁, ω₂)` and
`g ∈ GL(2, F)`, `r` the extension `splitWeil` of the Weil representation.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 9).
Catalogue: nt-def-r-for-k-f-f. -/
def splitTwistedWeil [LocallyCompactSpace F]
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F))) (ω₁ : Fˣ →* ℂˣ)
    (g : GL (Fin 2) F) : Module.End ℂ (schwartzBruhat (F × F)) :=
  (((NNReal.sqrt (distribHaarChar F (GeneralLinearGroup.det g)) : ℝ) : ℂ) *
    ((ω₁ (GeneralLinearGroup.det g) : ℂˣ) : ℂ)) • splitWeil r g

end Operators

section Integrals

variable [MeasurableSpace Fˣ]

/-- The pairing `θ(Ω, Φ) = ∫_{F^×} Ω((t, t⁻¹)) Φ((t, t⁻¹)) d^×t` over the norm-one elements
`(t, t⁻¹)` of `K^×`, with `Ω((t, t⁻¹)) = ω₁(t) ω₂(t⁻¹)` and `d^×t` a measure on `F^×`.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 9).
Catalogue: nt-def-the-pairing-for-k-f-f. -/
def splitPairing (dt : Measure Fˣ) (ω₁ ω₂ : Fˣ →* ℂˣ) (Φ : schwartzBruhat (F × F)) : ℂ :=
  ∫ t, ((ω₁ t : ℂˣ) : ℂ) * ((ω₂ t⁻¹ : ℂˣ) : ℂ) * (Φ : F × F → ℂ) ((t : F), ((t⁻¹ : Fˣ) : F)) ∂dt

variable [LocallyCompactSpace F]

/-- `W_Φ(g) = θ(Ω, r_Ω(g)Φ)`, a function on `GL(2, F)`, for `Φ ∈ S(F ⊕ F)`.
See more: jacquet-langlands-gl2, equations (1.6.1)-(1.6.2).
Catalogue: nt-def-w-and-for-k-f-f. -/
def splitWhittaker (dt : Measure Fˣ)
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (ω₁ ω₂ : Fˣ →* ℂˣ) (Φ : schwartzBruhat (F × F)) (g : GL (Fin 2) F) : ℂ :=
  splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ g Φ)

/-- `φ_Φ(a) = W_Φ(diag(a, 1))`, a function on `F^×`, for `Φ ∈ S(F ⊕ F)`.
See more: jacquet-langlands-gl2, equations (1.6.1)-(1.6.2).
Catalogue: nt-def-w-and-for-k-f-f. -/
def splitKirillovFunction (dt : Measure Fˣ)
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (ω₁ ω₂ : Fˣ →* ℂˣ) (Φ : schwartzBruhat (F × F)) (a : Fˣ) : ℂ :=
  splitWhittaker dt r ω₁ ω₂ Φ
    (GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, 1]
      (by simp only [det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Units.ne_zero,
        not_false_eq_true]))

end Integrals

/-- The local zeta integral `Z(Ω, Φ) = Z(ω₁, ω₂, Φ) = ∫∫ Φ(x₁, x₂) ω₁(x₁) ω₂(x₂) d^×x₁ d^×x₂`
over `F^× × F^× = K^×`, against the product `d^×x₁ d^×x₂` of a measure on `F^×` with itself.
See more: jacquet-langlands-gl2, §1, unnumbered (p. 10).
Catalogue: nt-def-local-zeta-integral-2. -/
def splitLocalZeta [MeasurableSpace Fˣ] (dx : Measure Fˣ) (ω₁ ω₂ : Fˣ →* ℂˣ)
    (Φ : schwartzBruhat (F × F)) : ℂ :=
  ∫ x, (Φ : F × F → ℂ) ((x.1 : F), (x.2 : F)) * ((ω₁ x.1 : ℂˣ) : ℂ) * ((ω₂ x.2 : ℂˣ) : ℂ)
    ∂dx.prod dx

end WeilRep
