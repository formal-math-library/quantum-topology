import Canon.Models.IntTwoFour
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

namespace IntInvThree

open CategoryTheory AlgebraicGeometry IntTwoFour

/-- The affine scheme `Spec ℤ[1/3]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev Z₃ : Scheme.{0} := Spec (CommRingCat.of (Localization.Away (3 : ℤ)))

/-- The open immersion `Spec ℤ[1/3] → Spec ℤ`, the spectrum of `ℤ → ℤ[1/3]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev π₃ : Z₃ ⟶ Z₀ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (3 : ℤ))))

/-- `Spec ℤ[1/3]` as an affine open of itself.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
noncomputable abbrev U₃ : Z₃.affineOpens := ⟨⊤, isAffineOpen_top Z₃⟩

/-- The pullback along `π₃` of the ideal sheaf of `V(4)` is generated, on the global sections of
`Spec ℤ[1/3]`, by `4`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem comap_𝓔₀_ideal : (𝓔₀.comap π₃).ideal U₃ = Ideal.span {(4 : Γ(Z₃, U₃))} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, 𝓔₀_ideal]
  have e := Ideal.comap_symm (I := Ideal.span {(4 : Γ(Z₀, π₃ ''ᵁ (U₃ : Z₃.Opens)))})
    (π₃.appIso U₃).commRingCatIsoToRingEquiv
  rw [Ideal.map_span, Set.image_singleton, map_ofNat] at e
  exact e

/-- `4` is a non-zero-divisor on the global sections of `Spec ℤ[1/3]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
-/
theorem four_mem_nonZeroDivisors : (4 : Γ(Z₃, U₃)) ∈ nonZeroDivisors Γ(Z₃, U₃) := by
  have hle : Submonoid.powers (3 : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num)
  have : IsDomain (Localization.Away (3 : ℤ)) := IsLocalization.isDomain_localization hle
  have h4 : (4 : Localization.Away (3 : ℤ)) ≠ 0 := by
    intro h
    have h' : algebraMap ℤ (Localization.Away (3 : ℤ)) 4 = algebraMap ℤ _ 0 := by
      rw [map_ofNat, map_zero]
      exact h
    have := IsLocalization.injective (Localization.Away (3 : ℤ)) hle h'
    norm_num at this
  let σ := (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (3 : ℤ)))).commRingCatIsoToRingEquiv
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  apply σ.injective
  have h := congrArg σ ha
  rw [map_mul, map_ofNat, map_zero] at h
  rw [map_zero]
  exact (mul_eq_zero.mp h).resolve_right h4

end IntInvThree
