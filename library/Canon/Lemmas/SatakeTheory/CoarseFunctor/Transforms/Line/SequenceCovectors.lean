import Canon.Lemmas.CategoryTheory.ImageActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.LineCovectors

/-!
# Covectors of modules between a cokernel and a kernel of the derivation along a line

Let a module over the operators of the base be an extension of a part of the kernel of the
derivation along the projective line by a quotient of its cokernel.  Then its characteristic
covectors are constant characteristic covectors on the product with the line.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_isCharacteristic_of_sequence`
-/

universe u

open CategoryTheory Limits Polynomial TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] [IsNoetherianRing A] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  {M₁ M₁' M₂ M₂' : ModuleCat.{u} (differentialOperators k R[X])}
  {ρ₁ : c.baseModule.obj M₁ ⟶ c.baseModule.obj M₁'}
  {ρ₂ : c.baseModule.obj M₂ ⟶ c.baseModule.obj M₂'} {μ₁ : A →ₐ[k] End M₁} {μ₁' : A →ₐ[k] End M₁'}
  {μ₂ : A →ₐ[k] End M₂} {μ₂' : A →ₐ[k] End M₂'}

/-- **Covectors of the middle term** of the sequence of a direct image. -/
theorem exists_isCharacteristic_of_sequence (hρ₁ : c.IsLocalized ρ₁)
    (hμ₁ : ∀ a, c.baseModule.map (μ₁ a) ≫ ρ₁ = ρ₁ ≫ c.baseModule.map (μ₁' a))
    (hρ₂ : c.IsLocalized ρ₂)
    (hμ₂ : ∀ a, c.baseModule.map (μ₂ a) ≫ ρ₂ = ρ₂ ≫ c.baseModule.map (μ₂' a))
    {H : ModuleCat.{u} (differentialOperators k R)} {w : c.baseModule.obj M₁ ⟶ H}
    {u : H ⟶ c.baseModule.obj M₂} (h₁ : Function.Exact (c.lineDerivation.app M₁) w)
    (h₂ : Function.Exact w u) (h₃ : Function.Exact u (c.lineDerivation.app M₂))
    {α : A →ₐ[k] End H} (hw : ∀ a, w ≫ α a = c.baseModule.map (μ₁ a) ≫ w)
    (hu : ∀ a, α a ≫ u = u ≫ c.baseModule.map (μ₂ a)) {K : Type u} [Field K]
    {q : A ⊗[k] R →+* K} {η : Fin n → K} (h : c.IsCharacteristic α q η) :
    ∃ (L : Type u) (_ : Field L) (τ : K →+* L) (q' : A ⊗[k] R[X] →+* L),
      q'.comp (lineInclusion k R A) = τ.comp q ∧
        ((c.line.IsCharacteristic μ₁ q' (Fin.snoc (τ ∘ η) 0) ∨
          c.line.IsCharacteristic μ₁' q' (Fin.snoc (τ ∘ η) 0)) ∨
        (c.line.IsCharacteristic μ₂ q' (Fin.snoc (τ ∘ η) 0) ∨
          c.line.IsCharacteristic μ₂' q' (Fin.snoc (τ ∘ η) 0))) := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_imageAction (α := c.baseAction μ₁) (β := α) fun a => (hw a).symm
  obtain ⟨δ, hδ, hδ'⟩ := exists_imageAction (α := α) (β := c.baseAction μ₂) hu
  have e₁ (x) : image.ι w (factorThruImage w x) = w x :=
    ConcreteCategory.congr_hom (image.fac w) x
  have e₂ (x) : image.ι u (factorThruImage u x) = u x :=
    ConcreteCategory.congr_hom (image.fac u) x
  have i₁ : Function.Surjective (factorThruImage w) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have i₂ : Function.Injective (image.ι u) := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hS : Function.Exact (image.ι w) (factorThruImage u) := fun x => by
    refine Iff.trans ⟨fun hx => ?_, fun hx => i₂ ?_⟩ ((h₂ x).trans ⟨?_, ?_⟩)
    · exact (e₂ x).symm.trans ((congrArg (image.ι u) hx).trans (map_zero (image.ι u).hom))
    · exact (e₂ x).trans (hx.trans (map_zero (image.ι u).hom).symm)
    · exact fun ⟨y, hy⟩ => ⟨factorThruImage w y, (e₁ y).trans hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := i₁ y
      exact ⟨z, (e₁ z).symm.trans hy⟩
  let S : ShortComplex (ModuleCat.{u} (differentialOperators k R)) :=
    .mk (image.ι w) (factorThruImage u) (ModuleCat.hom_ext (LinearMap.ext hS.apply_apply_eq_zero))
  have d₁ : c.lineDerivation.app M₁ ≫ factorThruImage w = 0 := zero_of_comp_mono (image.ι w)
    (ModuleCat.hom_ext (LinearMap.ext fun x => (e₁ _).trans (h₁.apply_apply_eq_zero x)))
  have d₂ : image.ι u ≫ c.lineDerivation.app M₂ = 0 := zero_of_epi_comp (factorThruImage u)
    (ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (c.lineDerivation.app M₂) (e₂ x)).trans (h₃.apply_apply_eq_zero x)))
  obtain h | h := c.isCharacteristic_of_exact (S := S)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hS) (α₁ := γ) (α₂ := α)
      (α₃ := δ) hγ' hδ h
  · obtain ⟨L, i, τ, q', h4, h5⟩ :=
      hρ₁.exists_isCharacteristic_of_surjective hμ₁ i₁ d₁ (fun a => (hγ a).symm) h
    exact ⟨L, i, τ, q', h4, .inl h5⟩
  · obtain ⟨L, i, τ, q', h4, h5⟩ := hρ₂.exists_isCharacteristic_of_injective hμ₂ i₂ d₂ hδ' h
    exact ⟨L, i, τ, q', h4, .inr h5⟩

end DerivedGeometry.CoordinateSystem
