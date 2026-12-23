import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra

/-!
# Algebras on a direct sum `𝟙 ⊕ X`

Let `A` be an algebra that is the direct sum of the unit object and an object `X` with `X ⊗ X ≅ 𝟙`.

## Main results

* `isSeparableAlgebra`: if `A` is commutative and `2` is invertible, then `A` is separable.
* `two_ne_zero_of_isSeparableAlgebra`: if `A` is connected and separable, then `2` is invertible.
* `exists_isBosonSum`: if `A` is connected and the product of `X` with itself is not zero, it is an
  isomorphism `X ⊗ X ≅ 𝟙` followed by the unit of `A`.
-/

open CategoryTheory MonoidalCategory MonObj Limits TensorCat

universe w v u

namespace Published3.Links.BosonCondensation

section Commutative

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [IsCommMonObj A]

/-- A cocommutative map `s` to the tensor square of a commutative algebra is a map of left modules
if it is one of right modules. -/
theorem whiskerLeft_mul_of_whiskerRight_mul {s : A ⟶ A ⊗ A} (hs : s ≫ (β_ A A).hom = s)
    (h : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s := by
  have h1 : A ◁ s ≫ A ◁ (β_ A A).hom = A ◁ s := by rw [← MonoidalCategory.whiskerLeft_comp, hs]
  have h2 : A ◁ (β_ A A).hom ≫ A ◁ μ[A] = A ◁ μ[A] := by
    rw [← MonoidalCategory.whiskerLeft_comp, IsCommMonObj.mul_comm]
  rw [← cancel_mono (β_ A A).hom, Category.assoc, Category.assoc, Category.assoc, hs,
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, ← IsCommMonObj.mul_comm A, Category.assoc, ← h,
    ← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h2, IsCommMonObj.mul_comm]

variable [Preadditive C] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}

/-- The algebra `𝟙 ⊕ X` is cocommutative. -/
theorem comul_braiding (h : IsBosonSum A r p q ε) :
    IsBosonSum.comul A r p q ε ≫ (β_ A A).hom = IsBosonSum.comul A r p q ε := by
  have : Mono η[A] := (SplitMono.mk p h.one_comp_p).mono
  have hβ : ε.inv ≫ (β_ X X).hom = ε.inv := by
    rw [← cancel_mono ε.hom, ← cancel_mono η[A], Category.assoc, Category.assoc, Category.assoc,
      ← h.mul, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  simp only [IsBosonSum.comul, Preadditive.add_comp, Category.assoc,
    BraidedCategory.braiding_naturality, reassoc_of% hβ, braiding_tensorUnit_left,
    braiding_tensorUnit_right, Iso.inv_hom_id_assoc, unitors_inv_equal]
  abel

omit [BraidedCategory C] [IsCommMonObj A] in
/-- The algebra `𝟙 ⊕ X` is the coproduct of its summands. -/
theorem nonempty_isColimit (h : IsBosonSum A r p q ε) :
    Nonempty (IsColimit (BinaryCofan.mk η[A] r)) :=
  let b : BinaryBicone (𝟙_ C) X :=
    { pt := A, fst := p, snd := q, inl := η[A], inr := r, inl_fst := h.one_comp_p,
      inl_snd := h.one_comp_q, inr_fst := h.r_comp_p, inr_snd := h.r_comp_q }
  ⟨(isBinaryBilimitOfTotal b h.total).isColimit⟩

omit [BraidedCategory C] [IsCommMonObj A] in
/-- An algebra that is the coproduct of the unit object and of `X`, whose square is the unit. -/
theorem exists_isBosonSum_of_isColimit (h : IsColimit (BinaryCofan.mk η[A] r))
    (hr : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]) : ∃ p q, IsBosonSum A r p q ε :=
  let b := BinaryBicone.ofColimitCocone h
  ⟨b.fst, b.snd, b.inl_fst, b.inr_snd, b.inl_snd, b.inr_fst,
    IsBilimit.binary_total (binaryBiconeIsBilimitOfColimitCoconeOfIsColimit h), hr⟩

/-- The algebra `𝟙 ⊕ X` is separable if `2` is invertible. -/
theorem isSeparableAlgebra [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
    [MonoidalLinear k C] (h2 : (2 : k) ≠ 0) (h : IsBosonSum A r p q ε) : IsSeparableAlgebra A := by
  have h' : ((2⁻¹ : k) • IsBosonSum.comul A r p q ε) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      μ[A] ≫ ((2⁻¹ : k) • IsBosonSum.comul A r p q ε) := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h.frobenius]
  refine ⟨(2⁻¹ : k) • IsBosonSum.comul A r p q ε, ?_,
    whiskerLeft_mul_of_whiskerRight_mul (by rw [Linear.smul_comp, comul_braiding h]) h', h'⟩
  rw [Linear.smul_comp, h.comul_comp_mul, ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

end Commutative

section Converse

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}

omit [Preadditive C] in
/-- The product of the first two of three morphisms to an algebra, after a morphism `n` into the
tensor product of the sources of the last two. -/
theorem tensorHom_comp_associator_inv_comp_whiskerRight_mul {X₀ X₁ X₂ Y Z₀ : C}
    (n : X₀ ⟶ X₁ ⊗ X₂) (x₁ : X₁ ⟶ A) (x₂ : X₂ ⟶ A) (y : Y ⟶ A) (m : Y ⊗ X₁ ⟶ Z₀) (z : Z₀ ⟶ A)
    (hm : (y ⊗ₘ x₁) ≫ μ[A] = m ≫ z) :
    (y ⊗ₘ (n ≫ (x₁ ⊗ₘ x₂))) ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      Y ◁ n ≫ (α_ Y X₁ X₂).inv ≫ m ▷ X₂ ≫ (z ⊗ₘ x₂) := by
  have h1 : y ⊗ₘ (n ≫ (x₁ ⊗ₘ x₂)) = Y ◁ n ≫ (y ⊗ₘ (x₁ ⊗ₘ x₂)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : ((y ⊗ₘ x₁) ⊗ₘ x₂) ≫ μ[A] ▷ A = m ▷ X₂ ≫ (z ⊗ₘ x₂) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hm, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1, Category.assoc, associator_inv_naturality_assoc, h2]

/-- If the algebra `𝟙 ⊕ X` is connected and separable, then `2` is invertible. -/
theorem two_ne_zero_of_isSeparableAlgebra [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : IsBosonSum A r p q ε) (h1 : 𝟙 (𝟙_ C) ≠ 0) (hA : ∀ f : 𝟙_ C ⟶ A, ∃ c : k, f = c • η[A])
    (hs : IsSeparableAlgebra A) : (2 : k) ≠ 0 := by
  obtain ⟨s, hsm, hl, hr⟩ := hs
  have hU (f : 𝟙_ C ⟶ 𝟙_ C) : ∃ c : k, f = c • 𝟙 _ := by
    obtain ⟨c, hc⟩ := hA (f ≫ η[A])
    refine ⟨c, ?_⟩
    rw [← Category.comp_id f, ← h.one_comp_p, ← Category.assoc, hc, Linear.smul_comp, h.one_comp_p]
  have hX (f : 𝟙_ C ⟶ X) : f = 0 := by
    obtain ⟨c, hc⟩ := hA (f ≫ r)
    rw [← Category.comp_id f, ← h.r_comp_q, ← Category.assoc, hc, Linear.smul_comp, h.one_comp_q,
      smul_zero]
  obtain ⟨x, hx⟩ := hU (η[A] ≫ s ≫ (p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom)
  obtain ⟨y, hy⟩ := hU (η[A] ≫ s ≫ (q ⊗ₘ q) ≫ ε.hom)
  have hx' : η[A] ≫ s ≫ (p ⊗ₘ p) = x • (λ_ (𝟙_ C)).inv := by
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, Category.assoc, Category.assoc, hx, Linear.smul_comp,
      Iso.inv_hom_id]
  have hy' : η[A] ≫ s ≫ (q ⊗ₘ q) = y • ε.inv := by
    rw [← cancel_mono ε.hom, Category.assoc, Category.assoc, hy, Linear.smul_comp, Iso.inv_hom_id]
  have h01 : η[A] ≫ s ≫ (p ⊗ₘ q) = 0 := by
    rw [← cancel_mono (λ_ X).hom, zero_comp]
    exact hX _
  have h10 : η[A] ≫ s ≫ (q ⊗ₘ p) = 0 := by
    rw [← cancel_mono (ρ_ X).hom, zero_comp]
    exact hX _
  have he : η[A] ≫ s = (x • (λ_ (𝟙_ C)).inv) ≫ (η[A] ⊗ₘ η[A]) + (y • ε.inv) ≫ (r ⊗ₘ r) := by
    have := congrArg (fun f => η[A] ≫ s ≫ f) h.tensor_total
    simp only [Preadditive.comp_add, reassoc_of% hx', reassoc_of% hy', reassoc_of% h01,
      reassoc_of% h10, zero_comp, add_zero, Category.comp_id] at this
    exact this.symm
  -- the component of `r ≫ s` in `X ⊗ 𝟙`, from the two module structures
  have h2 : r ≫ s ≫ (q ⊗ₘ p) = x • (ρ_ X).inv := by
    rw [← cancel_epi (ρ_ X).hom, Linear.comp_smul, Iso.hom_inv_id,
      ← reassoc_of% IsBosonSum.tensorHom_one_comp_mul r, ← reassoc_of% hl, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, he, MonoidalPreadditive.tensor_add,
      Preadditive.add_comp,
      reassoc_of% tensorHom_comp_associator_inv_comp_whiskerRight_mul (x • (λ_ (𝟙_ C)).inv) η[A]
        η[A] r _ _ (IsBosonSum.tensorHom_one_comp_mul r),
      reassoc_of% tensorHom_comp_associator_inv_comp_whiskerRight_mul (y • ε.inv) r r r _ _ h.mul]
    simp only [tensorHom_comp_tensorHom, h.r_comp_q, h.one_comp_p, h.one_comp_q,
      h.r_comp_p, id_tensorHom_id, MonoidalPreadditive.zero_tensor, comp_zero, add_zero,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Category.comp_id]
    congr 1
    monoidal
  have h3 : r ≫ s ≫ (q ⊗ₘ p) = y • (ρ_ X).inv := by
    rw [← cancel_epi (λ_ X).hom, Linear.comp_smul,
      ← reassoc_of% IsBosonSum.one_tensorHom_comp_mul r, ← reassoc_of% hr, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, he, MonoidalPreadditive.add_tensor,
      Preadditive.add_comp,
      reassoc_of% IsBosonSum.tensorHom_comp_associator_comp_whiskerLeft_mul
        (x • (λ_ (𝟙_ C)).inv) η[A] η[A] r _ _ (IsBosonSum.one_tensorHom_comp_mul r),
      reassoc_of% IsBosonSum.tensorHom_comp_associator_comp_whiskerLeft_mul (y • ε.inv) r r r _ _
        h.mul]
    simp only [tensorHom_comp_tensorHom, h.r_comp_q, h.one_comp_p, h.one_comp_q,
      h.r_comp_p, id_tensorHom_id, MonoidalPreadditive.zero_tensor, comp_zero, zero_add,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Category.comp_id]
    rw [← cancel_mono (ρ_ X).hom, Linear.smul_comp, Linear.smul_comp, Category.assoc,
      Category.assoc, ← h.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hxy : x = y := by
    by_contra hne
    have h4 : (x - y) • (ρ_ X).inv = 0 := by rw [sub_smul, ← h2, h3, sub_self]
    have h5 : 𝟙 X = 0 := by
      rw [← (ρ_ X).inv_hom_id, (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne), zero_comp]
    exact h1 (by rw [← ε.inv_hom_id, ← Category.id_comp ε.hom, ← id_tensorHom_id, h5,
      MonoidalPreadditive.zero_tensor, zero_comp, comp_zero])
  have h4 : x + y = 1 := by
    have h5 : η[A] ≫ s ≫ μ[A] ≫ p = (x + y) • 𝟙 _ := by
      rw [reassoc_of% he, Preadditive.add_comp, Category.assoc, Category.assoc,
        reassoc_of% IsBosonSum.one_tensorHom_one_comp_mul A, reassoc_of% h.mul, h.one_comp_p,
        Category.comp_id, Category.comp_id, Linear.smul_comp, Linear.smul_comp, Iso.inv_hom_id,
        Iso.inv_hom_id, add_smul]
    rw [reassoc_of% hsm, h.one_comp_p] at h5
    have h6 : (x + y - 1) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul, ← h5, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_right h1)
  rintro h5
  rw [hxy, ← two_mul, h5, zero_mul] at h4
  exact zero_ne_one h4

end Converse

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] [HasBinaryBiproducts C] {A : C} [MonObj A]

/-- The connected algebras on a direct sum `𝟙 ⊕ X` in which the product of `X` with itself is not
zero. -/
theorem exists_isBosonSum {X : C} (e : A ≅ 𝟙_ C ⊞ X) (ε : X ⊗ X ≅ 𝟙_ C) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hA : ∀ f : 𝟙_ C ⟶ A, ∃ c : k, f = c • η[A])
    (hr : ((biprod.inr ≫ e.inv) ⊗ₘ (biprod.inr ≫ e.inv)) ≫ μ[A] ≠ 0) :
    ∃ p q ε, IsBosonSum A (biprod.inr ≫ e.inv : X ⟶ A) p q ε := by
  obtain ⟨c, hc⟩ := hA (biprod.inl ≫ e.inv)
  obtain ⟨d, hd⟩ := hA (ε.inv ≫ ((biprod.inr ≫ e.inv) ⊗ₘ (biprod.inr ≫ e.inv)) ≫ μ[A])
  have hc0 : c ≠ 0 := fun h0 => h1 (by
    have h := congrArg (· ≫ e.hom ≫ biprod.fst) hc
    simpa [h0] using h)
  have hd0 : d ≠ 0 := fun h0 => hr (by
    rw [h0, zero_smul, Iso.inv_comp_eq, comp_zero] at hd
    exact hd)
  have hη : η[A] = c⁻¹ • biprod.inl ≫ e.inv := by
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c • e.hom ≫ biprod.fst, e.hom ≫ biprod.snd,
    ⟨d • ε.hom, d⁻¹ • ε.inv, by simp [smul_smul, hd0], by simp [smul_smul, hd0]⟩, ?_⟩
  constructor
  · simp [hη, smul_smul, hc0]
  · simp
  · simp [hη]
  · simp
  · have h : e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv = 𝟙 A := by
      rw [biprod.total, Category.id_comp, e.hom_inv_id]
    rw [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc] at h
    simpa [hη, smul_smul, hc0, -Preadditive.comp_add] using h
  · rw [Linear.smul_comp, ← Linear.comp_smul, ← hd, Iso.hom_inv_id_assoc]

end Published3.Links.BosonCondensation
