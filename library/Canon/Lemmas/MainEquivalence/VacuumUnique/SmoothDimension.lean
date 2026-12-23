import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique

/-!
# The dimension of a smooth stack is unique

## Main results

* `CategoryTheory.Functor.IsSmoothOfDimension.unique`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

variable {B : Scheme.{u}} {𝒳 : Type*} [Category 𝒳] {p : 𝒳 ⥤ Over B}

/-- A map to the target of an open immersion factors if it does so on the points. -/
theorem exists_factor_isOpenImmersion [p.IsFiberedInGroupoids] {a x x' : 𝒳} (φ : a ⟶ x)
    (j : x' ⟶ x) [IsOpenImmersion (p.map j).left]
    (h : Set.range (p.map φ).left ⊆ Set.range (p.map j).left) : Nonempty (a ⟶ x') := by
  let g : p.obj a ⟶ p.obj x' := Over.homMk (IsOpenImmersion.lift (p.map j).left (p.map φ).left h)
    ((congrArg (_ ≫ ·) (Over.w (p.map j)).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (IsOpenImmersion.lift_fac _ _ h)).trans (Over.w (p.map φ)))))
  have hg : p.map φ = g ≫ p.map j := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ h).symm
  have : p.IsStronglyCartesian (p.map j) j := inferInstance
  exact ⟨IsStronglyCartesian.map p (p.map j) j hg φ⟩

/-- **The dimension of a smooth stack is unique**, unless the stack is empty. -/
theorem IsSmoothOfDimension.unique [p.IsFiberedInGroupoids] {d d' : ℤ} (h : p.IsSmoothOfDimension d)
    (h' : p.IsSmoothOfDimension d') {t : 𝒳} [Nonempty (p.obj t).left] : d = d' := by
  obtain ⟨x, hx, H⟩ := h
  obtain ⟨y, hy, H'⟩ := h'
  obtain ⟨c, φ₁, ψ₁, -, hψ₁⟩ := hx t
  obtain ⟨c₂, φ₂, ψ₂, -, hψ₂⟩ := hy c
  obtain ⟨v₁, -⟩ := hψ₁.2.surj (Classical.arbitrary (p.obj t).left)
  obtain ⟨v, -⟩ := hψ₂.2.surj v₁
  obtain ⟨x', j, r, n, hj, hu, hr, hn, hd⟩ := H ((p.map (ψ₂ ≫ φ₁)).left v)
  obtain ⟨y', j', r', n', hj', hu', hr', hn', hd'⟩ := H' ((p.map φ₂).left v)
  -- a nonempty scheme over both
  let W : (p.obj c₂).left.Opens := (p.map (ψ₂ ≫ φ₁)).left ⁻¹ᵁ (p.map j).left.opensRange ⊓
    (p.map φ₂).left ⁻¹ᵁ (p.map j').left.opensRange
  have key (R : Over B) (f : R ⟶ p.obj c₂) (hR : Nonempty R.left) (hf : Set.range f.left ⊆ W) :
      ∃ (b : 𝒳) (β : b ⟶ c₂), Nonempty (p.obj b).left ∧ Set.range (p.map β).left ⊆ W := by
    obtain ⟨b, β, hβ⟩ := IsFiberedInGroupoids.exists_lift (p := p) f
    obtain rfl := IsHomLift.domain_eq p f β
    obtain rfl := IsHomLift.eq_of_isHomLift p f β
    exact ⟨b, β, hR, hf⟩
  obtain ⟨b, β, hb, hβ⟩ := key (Over.mk (W.ι ≫ (p.obj c₂).hom)) (Over.homMk W.ι rfl)
    ⟨(⟨v, hu, hu'⟩ : W)⟩ (Scheme.Opens.range_ι W).le
  obtain ⟨q⟩ := exists_factor_isOpenImmersion (p := p) (β ≫ ψ₂ ≫ φ₁) j (by
    rintro _ ⟨z, rfl⟩
    rw [p.map_comp]
    exact (hβ ⟨z, rfl⟩).1)
  obtain ⟨q'⟩ := exists_factor_isOpenImmersion (p := p) (β ≫ φ₂) j' (by
    rintro _ ⟨z, rfl⟩
    rw [p.map_comp]
    exact (hβ ⟨z, rfl⟩).2)
  -- the product of the two
  obtain ⟨z, φ, ψ, ⟨hl⟩, hψ⟩ := hr y'
  obtain ⟨z', φ', ψ', ⟨hl'⟩, hψ'⟩ := hr' x'
  let e : z ⟶ z' := (BinaryFan.IsLimit.lift' hl' ψ φ).1
  have he : e ≫ ψ' = φ := (BinaryFan.IsLimit.lift' hl' ψ φ).2.2
  have he' : e ≫ φ' = ψ := (BinaryFan.IsLimit.lift' hl' ψ φ).2.1
  let e' : z' ⟶ z := (BinaryFan.IsLimit.lift' hl ψ' φ').1
  have h₁ : e' ≫ φ = ψ' := (BinaryFan.IsLimit.lift' hl ψ' φ').2.1
  have h₂ : e' ≫ ψ = φ' := (BinaryFan.IsLimit.lift' hl ψ' φ').2.2
  have : IsIso e := ⟨e', BinaryFan.IsLimit.hom_ext hl
      (show (e ≫ e') ≫ φ = 𝟙 z ≫ φ by rw [Category.assoc, h₁, he, Category.id_comp])
      (show (e ≫ e') ≫ ψ = 𝟙 z ≫ ψ by rw [Category.assoc, h₂, he', Category.id_comp]),
    BinaryFan.IsLimit.hom_ext hl'
      (show (e' ≫ e) ≫ φ' = 𝟙 z' ≫ φ' by rw [Category.assoc, he', h₂, Category.id_comp])
      (show (e' ≫ e) ≫ ψ' = 𝟙 z' ≫ ψ' by rw [Category.assoc, he, h₁, Category.id_comp])⟩
  have : IsIso (p.map e).left := inferInstanceAs (IsIso ((Over.forget B).map (p.map e)))
  have : Nonempty (p.obj z).left :=
    hb.map (p.map (BinaryFan.IsLimit.lift' hl q q').1).left
  have hφ : SmoothOfRelativeDimension r' (p.map φ).left := by
    have h : SmoothOfRelativeDimension (0 + r') ((p.map e).left ≫ (p.map ψ').left) :=
      inferInstance
    rw [← Over.comp_left, ← p.map_comp, he, zero_add] at h
    exact h
  have e₁ : SmoothOfRelativeDimension (r' + n) (p.obj z).hom := by
    rw [← Over.w (p.map φ)]
    infer_instance
  have e₂ : SmoothOfRelativeDimension (r + n') (p.obj z).hom := by
    have : SmoothOfRelativeDimension r (p.map ψ).left := hψ
    rw [← Over.w (p.map ψ)]
    infer_instance
  have := SmoothOfRelativeDimension.unique _ e₁ e₂
  omega

end CategoryTheory.Functor

end
