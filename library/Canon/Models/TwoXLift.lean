import Canon.Models.DilatationModels

namespace TwoXLift

open CategoryTheory Polynomial AlgebraicGeometry IntPolyTwoX IdealSheafModels

/-- The map `X ↦ 2X` on the global sections of `Spec ℤ[X]`, through `Γ(Spec ℤ[X], ⊤) ≅ ℤ[X]`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev φ₁ : Γ(Z₁, ⊤) →+* Γ(Z₁, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom.comp
    ((φ₀ : ℤ[X] →+* ℤ[X]).comp (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom)

/-- On global sections, the ideal sheaf `𝓘₁` is `(2, X)`, carried along `ℤ[X] ≅ Γ(Spec ℤ[X], ⊤)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem 𝓘₁_ideal_top : 𝓘₁.ideal U₁ = I₁ := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have e : Z₁.presheaf.map (homOfLE (le_top : (⊤ : Z₁.Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (⊤ : Z₁.Opens) ≤ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id]
    exact Z₁.presheaf.map_id _
  rw [e]
  exact Ideal.map_id _

/-- `φ₁` fixes `2`, a non-zero-divisor.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem hφ₁ : φ₁ 2 ∈ nonZeroDivisors Γ(Z₁, ⊤) := by
  rw [map_ofNat]
  exact DilatationModels.two_mem_nonZeroDivisors_top

/-- `φ₁(2, X) = (2, 2X) ⊆ (2)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem map_φ₁_le : (𝓘₁.ideal U₁).map φ₁ ≤ Ideal.span {φ₁ 2} := by
  rw [𝓘₁_ideal_top, Ideal.map_map]
  have hc : φ₁.comp (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom =
      (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom.comp (φ₀ : ℤ[X] →+* ℤ[X]) := by
    refine RingHom.ext fun p => ?_
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom ((φ₀ : ℤ[X] →+* ℤ[X])
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv.hom p))) = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
    rfl
  rw [hc, ← Ideal.map_map]
  refine (Ideal.map_mono map_φ₀_le).trans ?_
  rw [Ideal.map_span, Set.image_singleton, φ₀_two, map_ofNat, map_ofNat]

/-- The map `Spec ℤ[X] → Spec ℤ[X]` given by `X ↦ 2X`, through `Spec Γ(Spec ℤ[X], ⊤)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
noncomputable abbrev g₁ : Z₁ ⟶ Z₁ :=
  Z₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (R := Γ(Z₁, ⊤)) (S := Γ(Z₁, ⊤)) φ₁) ≫ U₁.2.fromSpec

/-- On a non-empty open subscheme of `Spec ℤ[X]` (an open immersion `k`), the map of global
sections `k.appTop` is injective: `Spec ℤ[X]` is integral.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem appTop_injective_of_isOpenImmersion {T : Scheme.{0}} (k : T ⟶ Z₁) [IsOpenImmersion k]
    [hT : Nonempty T] : Function.Injective k.appTop := by
  have h := Scheme.Hom.appLE_appIso_inv k (U := ⊤) (V := k ⁻¹ᵁ ⊤) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  have hne : Nonempty (k ''ᵁ (k ⁻¹ᵁ ⊤)) := by
    obtain ⟨t⟩ := hT
    exact ⟨⟨k t, t, trivial, rfl⟩⟩
  have h' : Function.Injective (k.app ⊤ ≫ (k.appIso (k ⁻¹ᵁ ⊤)).inv) := by
    rw [h]
    exact map_injective_of_isIntegral (X := Z₁) _
  intro a b hab
  apply h'
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply]
  exact congrArg _ hab

/-- On every open subscheme of `Spec ℤ[X]`, `2` is a non-zero-divisor of the global sections.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
-/
theorem two_mem_nonZeroDivisors_of_isOpenImmersion {T : Scheme.{0}} (k : T ⟶ Z₁)
    [IsOpenImmersion k] : (2 : Γ(T, ⊤)) ∈ nonZeroDivisors Γ(T, ⊤) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [mem_nonZeroDivisors_iff_right]
    exact fun x _ => Subsingleton.elim x 0
  · have := isIntegral_of_isOpenImmersion k
    refine mem_nonZeroDivisors_of_ne_zero fun h2 => ?_
    have h2' : k.appTop (2 : Γ(Z₁, ⊤)) = k.appTop 0 := by
      rw [map_ofNat, map_zero]
      exact h2
    exact nonZeroDivisors.ne_zero DilatationModels.two_mem_nonZeroDivisors_top
      (appTop_injective_of_isOpenImmersion k h2')

end TwoXLift
