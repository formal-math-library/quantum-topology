import Mathlib.AlgebraicGeometry.Properties
import Canon.Models.IntPolyTwoX

namespace PuncturedPlane

open CategoryTheory Polynomial AlgebraicGeometry IntPolyTwoX

/-- The ring `ℤ[X][Y]`, the outer variable being `Y`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev R₂ : Type := Polynomial ℤ[X]

/-- The punctured plane `D(X) ∪ D(Y)` in `Spec ℤ[X][Y]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable def U₂ : (Spec (CommRingCat.of R₂)).Opens :=
  PrimeSpectrum.basicOpen (C X : R₂) ⊔ PrimeSpectrum.basicOpen (X : R₂)

/-- The generic point `(0)` of `Spec ℤ[X][Y]` lies in the punctured plane.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem bot_mem_U₂ : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R₂) ∈ U₂ := by
  unfold U₂
  left
  change (C X : R₂) ∉ (⊥ : Ideal R₂)
  rw [Ideal.mem_bot, C_eq_zero]
  exact X_ne_zero

/-- The punctured plane is not empty.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
instance nonempty_U₂ : Nonempty U₂ := ⟨⟨_, bot_mem_U₂⟩⟩

/-- The punctured plane is an integral scheme, an open subscheme of `Spec ℤ[X][Y]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
instance isIntegral_U₂ : IsIntegral U₂.toScheme := isIntegral_of_isOpenImmersion U₂.ι

/-- The map `ℤ[X] → Γ(U₂, O)`, `X ↦ 2X` (through `ℤ[X] → ℤ[X][Y]` and the restriction to `U₂`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable def φ₂ : CommRingCat.of ℤ[X] ⟶ Γ(U₂.toScheme, ⊤) :=
  CommRingCat.ofHom (φ₀ : ℤ[X] →+* ℤ[X]) ≫ CommRingCat.ofHom (C : ℤ[X] →+* R₂) ≫
    (Scheme.ΓSpecIso (CommRingCat.of R₂)).inv ≫ U₂.ι.appTop

end PuncturedPlane
