import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Boson
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Unitary
import Canon.Other.Proofs.Lemmas.Category.Unitary.Comap
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive

/-!
# Adjoint data for the algebra of a boson

In a unitary braided fusion category the adjoints of the structure maps of `𝟙 ⊞ z` are positive
multiples of their opposites. Scaling the boson by a positive number makes the coefficients of the
adjoint of the multiplication those of a comultiplication, so the algebra has adjoint data.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits ComplexConjugate

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

namespace MonoidalUnitaryStructure

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] in
/-- The dagger of a real multiple. -/
theorem dagger_ofReal_smul (U : MonoidalUnitaryStructure C) {X Y : C} (r : ℝ) (f : X ⟶ Y) :
    U.dagger ((r : ℂ) • f) = (r : ℂ) • U.dagger f := by
  rw [U.dagger_smul, Complex.conj_ofReal]

/-- A non-zero morphism out of a simple object composes with its adjoint to a positive number. -/
theorem exists_pos_comp_dagger (U : MonoidalUnitaryStructure C) (hU : U.IsPositiveDefinite)
    {S X : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f ≫ U.dagger f = (r : ℂ) • 𝟙 S := by
  refine ⟨(U.homInner f f).re, U.re_homInner_pos hU hf, ?_⟩
  rw [Complex.conj_eq_iff_re.1 (U.homInner_conj f f)]
  exact U.homInner_smul_id f f

end MonoidalUnitaryStructure

namespace BosonData

variable [BraidedCategory C] (b : BosonData C)

open CentralAlgebra

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  [MonoidalPreadditive C] [Abelian C] in
/-- The zigzag of the square of a boson and its inverse is the left unitor. -/
theorem mulIso_inv_assoc :
    b.mulIso.inv ▷ b.obj ≫ (α_ b.obj b.obj b.obj).hom ≫ b.obj ◁ b.mulIso.hom ≫ (ρ_ b.obj).hom =
      (λ_ b.obj).hom := by
  rw [← b.mulIso_assoc, inv_hom_whiskerRight_assoc]

/-- The algebra of a boson other than the unit has adjoint data in a unitary fusion category with
positive definite forms. -/
theorem nonempty_adjointData (U : UnitaryStructure C)
    (hU : U.toMonoidalUnitaryStructure.IsPositiveDefinite) (hne : ¬ Nonempty (b.obj ≅ 𝟙_ C)) :
    Nonempty (AdjointData U.toMonoidalUnitaryStructure (centralOf b.algebra)) := by
  have := b.simple_obj
  have := simple_unit ℂ (C := C)
  have : Simple (b.obj ⊗ b.obj) := Simple.of_iso b.mulIso
  have hz : ∀ t : b.obj ⟶ 𝟙_ C, t = 0 := fun t => by
    by_contra ht
    have := isIso_of_hom_simple ht
    exact hne ⟨asIso t⟩
  have hz' : ∀ t : 𝟙_ C ⟶ b.obj, t = 0 := fun t => by
    by_contra ht
    have := isIso_of_hom_simple ht
    exact hne ⟨(asIso t).symm⟩
  obtain ⟨c₁, h₁, e₁⟩ := U.exists_pos_comp_dagger hU (f := b.inl) fun h =>
    id_nonzero (𝟙_ C) (by rw [← b.inl_fst, h, zero_comp])
  obtain ⟨c₂, h₂, e₂⟩ := U.exists_pos_comp_dagger hU (f := b.inr) fun h =>
    id_nonzero b.obj (by rw [← b.inr_snd, h, zero_comp])
  obtain ⟨c₃, h₃, e₃⟩ := U.exists_pos_comp_dagger hU (f := b.mulIso.hom) fun h =>
    id_nonzero (𝟙_ C) (by rw [← b.mulIso.inv_hom_id, h, comp_zero])
  have hinl : U.dagger b.inl = (c₁ : ℂ) • b.fst := by
    rw [← Category.id_comp (U.dagger b.inl), ← b.total, Preadditive.add_comp, Category.assoc,
      Category.assoc, e₁, hz (b.inr ≫ _), comp_zero, add_zero, Linear.comp_smul, Category.comp_id]
  have hinr : U.dagger b.inr = (c₂ : ℂ) • b.snd := by
    rw [← Category.id_comp (U.dagger b.inr), ← b.total, Preadditive.add_comp, Category.assoc,
      Category.assoc, e₂, hz' (b.inl ≫ _), comp_zero, zero_add, Linear.comp_smul, Category.comp_id]
  have hm : U.dagger b.mulIso.hom = (c₃ : ℂ) • b.mulIso.inv := by
    rw [← b.mulIso.inv_hom_id_assoc (U.dagger b.mulIso.hom), e₃, Linear.comp_smul,
      Category.comp_id]
  have hc₁ : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₁.ne'
  have hc₂ : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₂.ne'
  have hfst : U.dagger b.fst = ((c₁⁻¹ : ℝ) : ℂ) • b.inl := by
    rw [← U.dagger_dagger b.inl, hinl, U.dagger_ofReal_smul, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hc₁, one_smul]
  have hsnd : U.dagger b.snd = ((c₂⁻¹ : ℝ) : ℂ) • b.inr := by
    rw [← U.dagger_dagger b.inr, hinr, U.dagger_ofReal_smul, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hc₂, one_smul]
  obtain ⟨d, hd, hdd⟩ : ∃ d : ℝ, 0 < d ∧ (d * d) ^ 2 * c₂ ^ 2 = c₁ ^ 2 * c₃ :=
    ⟨√(c₁ * √c₃ / c₂), by positivity, by
      rw [Real.mul_self_sqrt (by positivity), div_pow, div_mul_cancel₀ _ (by positivity), mul_pow,
        Real.sq_sqrt h₃.le]⟩
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  let s : b.algebra ≅ b.algebra :=
    { hom := b.fst ≫ b.inl + (d : ℂ) • (b.snd ≫ b.inr)
      inv := b.fst ≫ b.inl + ((d⁻¹ : ℝ) : ℂ) • (b.snd ≫ b.inr)
      hom_inv_id := b.hom_ext (by simp [-Complex.coe_smul])
        (by simp [smul_smul, hd', -Complex.coe_smul])
      inv_hom_id := b.hom_ext (by simp [-Complex.coe_smul])
        (by simp [smul_smul, hd', -Complex.coe_smul]) }
  have hsh : U.dagger s.hom = s.hom := by
    simp [s, U.dagger_add, U.dagger_comp, U.dagger_ofReal_smul, hfst, hsnd, hinl, hinr, smul_smul,
      hc₁, hc₂, -Complex.coe_smul]
  have hsi : U.dagger s.inv = s.inv := by
    calc U.dagger s.inv = U.dagger s.inv ≫ U.dagger s.hom ≫ s.inv := by
          rw [hsh, s.hom_inv_id, Category.comp_id]
      _ = s.inv := by
          rw [← Category.assoc, ← U.dagger_comp, s.hom_inv_id, MonoidalUnitaryStructure.dagger_one,
            Category.id_comp]
  refine ⟨{
    dagger_halfBraiding :=
        fun X => U.toMonoidalUnitaryStructure.dagger_eq_symm (U.dagger_braiding X _)
    scale := s
    scale_halfBraiding := fun X => BraidedCategory.braiding_inv_naturality_left s.hom X
    pairing := (c₁ : ℂ) • ((b.fst ⊗ₘ b.fst) ≫ (λ_ (𝟙_ C)).hom) +
      ((c₁ / (d * d) : ℝ) : ℂ) • ((b.snd ⊗ₘ b.snd) ≫ b.mulIso.hom)
    mul_eq := ?_ }⟩
  change b.mul = ((s.hom ≫ U.dagger s.hom) ≫ U.dagger b.mul ≫
    (U.dagger s.inv ≫ s.inv) ▷ b.algebra) ▷ b.algebra ≫ _
  rw [hsh, hsi]
  -- the comultiplication, with its coefficients
  have hT : (s.hom ≫ s.hom) ≫ U.dagger b.mul ≫ (s.inv ≫ s.inv) ▷ b.algebra =
      ((c₁⁻¹ : ℝ) : ℂ) • (b.fst ≫ (λ_ (𝟙_ C)).inv ≫ (b.inl ⊗ₘ b.inl) +
        b.snd ≫ (ρ_ b.obj).inv ≫ (b.inr ⊗ₘ b.inl)) +
      (((d * d) / c₁ : ℝ) : ℂ) • (b.fst ≫ b.mulIso.inv ≫ (b.inr ⊗ₘ b.inr) +
        b.snd ≫ (λ_ b.obj).inv ≫ (b.inl ⊗ₘ b.inr)) := by
    have hsq : ∀ e : ℝ, (b.fst ≫ b.inl + (e : ℂ) • (b.snd ≫ b.inr)) ≫
        (b.fst ≫ b.inl + (e : ℂ) • (b.snd ≫ b.inr)) =
          b.fst ≫ b.inl + ((e : ℂ) * e) • (b.snd ≫ b.inr) :=
      fun e => b.hom_ext (by simp [-Complex.coe_smul]) (by simp [smul_smul, -Complex.coe_smul])
    have hdC : (c₃ : ℂ) * (c₁ : ℂ) ^ 2 = (d : ℂ) ^ 4 * (c₂ : ℂ) ^ 2 := by
      exact_mod_cast (by linear_combination -hdd : c₃ * c₁ ^ 2 = d ^ 4 * c₂ ^ 2)
    have hst : ∀ {X Y X' Y' : C} (a : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y'),
        (a • f) ⊗ₘ g = a • (f ⊗ₘ g) ∧ f ⊗ₘ (a • g) = a • (f ⊗ₘ g) :=
      fun a f g => ⟨by simp [tensorHom_def], by simp [tensorHom_def]⟩
    simp only [s, hsq]
    simp only [mul, U.dagger_add, U.dagger_comp, U.dagger_tensorHom, U.dagger_leftUnitor,
      U.dagger_rightUnitor, hfst, hsnd, hinl, hinr, hm, (hst _ _ _).1, (hst _ _ _).2,
      MonoidalLinear.smul_whiskerRight,
      MonoidalPreadditive.add_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Preadditive.add_comp, Preadditive.comp_add, smul_add, smul_smul, Category.assoc,
      tensorHom_comp_whiskerRight, inl_fst_assoc, inl_snd_assoc, inr_fst_assoc, inr_snd_assoc,
      zero_comp, comp_zero, MonoidalPreadditive.zero_tensor, smul_zero, add_zero, zero_add]
    push_cast
    match_scalars <;> (field_simp; try linear_combination hdC)
  rw [hT]
  -- each summand
  have key : ∀ {X Y W : C} (P : W ⟶ X ⊗ Y) (i : X ⟶ b.algebra) (j : Y ⟶ b.algebra)
      (w : b.algebra ⊗ b.algebra ⟶ 𝟙_ C), (P ≫ (i ⊗ₘ j)) ▷ b.algebra ≫
        (α_ b.algebra b.algebra b.algebra).hom ≫ b.algebra ◁ w ≫ (ρ_ b.algebra).hom =
      P ▷ b.algebra ≫ (α_ X Y b.algebra).hom ≫ X ◁ (j ▷ b.algebra ≫ w) ≫ (ρ_ X).hom ≫ i := by
    intro X Y W P i j w
    rw [← rightUnitor_naturality, tensorHom_def']
    simp only [comp_whiskerRight, whisker_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whisker_exchange_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc]
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.add_comp, Linear.smul_comp]
  rw [← Category.assoc b.fst (λ_ _).inv, ← Category.assoc b.snd (ρ_ _).inv,
    ← Category.assoc b.fst b.mulIso.inv, ← Category.assoc b.snd (λ_ _).inv, key, key, key, key]
  simp only [Preadditive.comp_add, Linear.comp_smul, whiskerRight_comp_tensorHom_assoc, inl_fst,
    inl_snd, inr_fst, inr_snd, MonoidalPreadditive.zero_tensor, zero_comp, smul_zero, add_zero,
    zero_add, id_tensorHom, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp,
    Linear.smul_comp, Category.assoc, smul_smul, smul_add]
  have t₁ : (b.fst ≫ (λ_ (𝟙_ C)).inv) ▷ b.algebra ≫ (α_ _ _ _).hom ≫
      𝟙_ C ◁ (𝟙_ C ◁ b.fst) ≫ 𝟙_ C ◁ (λ_ _).hom ≫ (ρ_ (𝟙_ C)).hom =
        (b.fst ⊗ₘ b.fst) ≫ (λ_ _).hom := by
    rw [tensorHom_def]; monoidal
  have t₂ : (b.snd ≫ (ρ_ b.obj).inv) ▷ b.algebra ≫ (α_ _ _ _).hom ≫
      b.obj ◁ (𝟙_ C ◁ b.fst) ≫ b.obj ◁ (λ_ _).hom ≫ (ρ_ b.obj).hom =
        (b.snd ⊗ₘ b.fst) ≫ (ρ_ _).hom := by
    rw [tensorHom_def]; monoidal
  have t₃ : (b.fst ≫ b.mulIso.inv) ▷ b.algebra ≫ (α_ _ _ _).hom ≫
      b.obj ◁ (b.obj ◁ b.snd) ≫ b.obj ◁ b.mulIso.hom ≫ (ρ_ b.obj).hom =
        (b.fst ⊗ₘ b.snd) ≫ (λ_ _).hom := by
    rw [← associator_naturality_right_assoc, comp_whiskerRight, Category.assoc,
      ← whisker_exchange_assoc, ← b.mulIso_inv_assoc, tensorHom_def, Category.assoc]
  have t₄ : (b.snd ≫ (λ_ b.obj).inv) ▷ b.algebra ≫ (α_ _ _ _).hom ≫
      𝟙_ C ◁ (b.obj ◁ b.snd) ≫ 𝟙_ C ◁ b.mulIso.hom ≫ (ρ_ (𝟙_ C)).hom =
        (b.snd ⊗ₘ b.snd) ≫ b.mulIso.hom := by
    rw [tensorHom_def, ← unitors_equal]; monoidal
  simp only [reassoc_of% t₁, reassoc_of% t₂, reassoc_of% t₃, reassoc_of% t₄, mul,
    Preadditive.add_comp, Category.assoc]
  push_cast
  match_scalars <;> field_simp

end BosonData

end Canon

end
