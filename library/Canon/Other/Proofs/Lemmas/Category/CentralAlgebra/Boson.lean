import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Completion
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Separable
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible

/-!
# The algebra of a boson is separable and connected

In a ribbon fusion category with positive dimensions a boson other than the unit has dimension one
and trivial twist, so the algebra `𝟙 ⊞ z` has trivial twist, is connected and is separable. It is
transparent when the boson is.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits MonObj

namespace Canon.BosonData

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  (b : BosonData C)

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- A boson is invertible. -/
theorem isInvertibleObject : IsInvertibleObject b.obj :=
  ⟨b.obj, ⟨b.mulIso⟩, ⟨b.mulIso⟩⟩

omit [Linear ℂ C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- The algebra centralizes what centralizes the boson. -/
theorem centralizes_algebra {X : C} (h : Centralizes X b.obj) : Centralizes X b.algebra := by
  have h1 := Centralizes.whiskerLeft_comp_monodromy X b.inl
  have h2 := Centralizes.whiskerLeft_comp_monodromy X b.inr
  rw [reassoc_of% (show (β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom = 𝟙 _ from
    Centralizes.unit_right X)] at h1
  rw [reassoc_of% (show (β_ X b.obj).hom ≫ (β_ b.obj X).hom = 𝟙 _ from h)] at h2
  unfold Centralizes
  rw [← Category.id_comp (_ ≫ _), ← whiskerLeft_id, ← b.total,
    MonoidalPreadditive.whiskerLeft_add, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Preadditive.add_comp, Category.assoc, Category.assoc,
    h1, h2]

variable [IsFusionCategory ℂ C]

/-- A boson is simple. -/
theorem simple_obj : Simple b.obj := by
  have := simple_unit ℂ (C := C)
  have := b.isInvertibleObject.simple_tensor_right (𝟙_ C)
  exact Simple.of_iso (λ_ b.obj).symm

variable [RibbonCategory C]

/-- With positive dimensions a boson has dimension one. -/
theorem qdim_obj (hpos : HasPositiveDimensions C) : qdim ℂ b.obj = 1 := by
  have := b.simple_obj
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  exact hpos.qdim_eq_one_of_sq b.obj (by rw [sq, ← qdim_tensor, qdim_congr b.mulIso,
    qdim_tensorUnit])

/-- With positive dimensions a boson has trivial twist. -/
theorem twist_obj (hpos : HasPositiveDimensions C) :
    (RibbonCategory.twist b.obj).hom = 𝟙 b.obj := by
  have := b.simple_obj
  have h := endScalar_catTrace_braiding (k := ℂ) b.obj
  rw [b.braiding_self, ← one_smul ℂ (𝟙 (b.obj ⊗ b.obj)), catTrace_eq_smul_qdim,
    qdim_congr b.mulIso, qdim_tensorUnit, b.qdim_obj hpos, _root_.mul_one, _root_.mul_one] at h
  have h' := endScalar_smul_id (k := ℂ) (RibbonCategory.twist b.obj).hom
  rw [show endScalar ℂ (RibbonCategory.twist b.obj).hom = 1 from h.symm, one_smul] at h'
  exact h'.symm

/-- With positive dimensions the algebra of a boson has trivial twist. -/
theorem twist_algebra (hpos : HasPositiveDimensions C) :
    (RibbonCategory.twist b.algebra).hom = 𝟙 b.algebra := by
  apply b.hom_ext
  · rw [← RibbonCategory.twist_naturality, RibbonCategory.twist_tensorUnit]
    simp
  · rw [← RibbonCategory.twist_naturality, b.twist_obj hpos]
    simp

variable (hne : ¬ Nonempty (b.obj ≅ 𝟙_ C))

include hne in
omit [RibbonCategory C] in
/-- The algebra of a boson other than the unit is connected. -/
theorem finrank_hom_algebra : Module.finrank ℂ (𝟙_ C ⟶ b.algebra) = 1 := by
  have := b.simple_obj
  have := simple_unit ℂ (C := C)
  have h0 : ∀ g : 𝟙_ C ⟶ b.obj, g = 0 := fun g => by
    by_contra hg
    have := isIso_of_hom_simple hg
    exact hne ⟨(asIso g).symm⟩
  let L : (𝟙_ C ⟶ b.algebra) ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) :=
    { toFun := fun g => g ≫ b.fst
      invFun := fun g => g ≫ b.inl
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => Linear.smul_comp _ _ _ _ _ _
      left_inv := fun g => b.hom_ext (by simp) (by simp [h0 (g ≫ b.snd)])
      right_inv := fun g => by simp }
  rw [L.finrank_eq]
  exact IsFusionCategory.finrank_end_unit

include hne in
/-- The algebra of a boson other than the unit is separable. -/
theorem isSeparable (hpos : HasPositiveDimensions C) :
    CentralAlgebra.IsSeparable (CentralAlgebra.centralOf b.algebra) := by
  have hone : η[b.algebra] ≠ 0 := fun h => by
    have := simple_unit ℂ (C := C)
    exact id_nonzero (𝟙_ C)
        (by rw [← b.inl_fst, ← show η[b.algebra] = b.inl from rfl, h, zero_comp])
  refine (isSeparableAlgebraObject_of_nondegenerate hpos (b.finrank_hom_algebra hne) hone b.fst
    b.inl_fst (fun P x hx => ?_) (b.twist_algebra hpos)).1
  rw [b.mul_def, b.mul_fst, Preadditive.comp_add, whiskerRight_comp_tensorHom_assoc,
    whiskerRight_comp_tensorHom_assoc] at hx
  refine b.hom_ext ?_ ?_
  · have h := congrArg (fun q => (ρ_ P).inv ≫ P ◁ b.inl ≫ q) hx
    simp only [Preadditive.comp_add, whiskerLeft_comp_tensorHom_assoc, inl_fst, inl_snd,
      MonoidalPreadditive.tensor_zero, zero_comp, comp_zero, add_zero, tensorHom_id] at h
    rw [unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc] at h
    rw [zero_comp]
    exact h
  · have h := congrArg (fun q => P ◁ b.inr ≫ q) hx
    simp [Preadditive.comp_add, whiskerLeft_comp_tensorHom_assoc] at h
    rw [zero_comp]
    have h' : (x ≫ b.snd) ▷ b.obj = 0 := by
      have := congrArg (· ≫ b.mulIso.inv) h
      simpa [tensorHom_def] using this
    refine b.isInvertibleObject.whiskerLeft_injective ?_
    rw [MonoidalPreadditive.whiskerLeft_zero, ← cancel_mono (β_ b.obj b.obj).hom,
      BraidedCategory.braiding_naturality_right, h', zero_comp, comp_zero]

end Canon.BosonData
