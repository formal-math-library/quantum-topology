import Canon.ModularExtension.SpinModular
import Canon.Lemmas.ModularExtension.SpinModular

/-!
# Tests for spin modular categories

In a spin modular category the fermion is simple of dimension `1`, its braiding with itself is
`-𝟙`, the twist acts on it by `-𝟙`, it is not the unit object and it is not transparent: some
simple object braids with it by `-1`.  The category is modular, its twist is determined, and
the notion is the one written with the twist as a morphism: a unitary modular category with
its positive ribbon structure and an object `f` with `f ⊗ f ≅ 𝟙` on which the twist is `-𝟙`.

Examples: the image of the odd line of super vector spaces under a braided functor into a
unitary modular category, as in every modular extension of super vector spaces; the toric
code with its line of degree `(1, 1)`; the three fermion category with each of its three
lines.  Non-examples: the toric code with one of its bosons; super vector spaces with the odd
line, a fermion in a category that is not modular; the line of degree `(1, 2)` for the
bicharacter `i^(a b')` on `ℤ/4 × ℤ/4`, invertible of twist `-1` and of order `4`; the toric
code with a ribbon structure that is not positive, for which a boson has twist `-1`.
-/

namespace TensorCat.SpinModularSanity

open CategoryTheory MonoidalCategory VecG groupCohomology

universe v u

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  {θ : 𝟭 B ≅ 𝟭 B} {f : B}

/-- Property. The fermion of a spin modular category is a simple object of dimension `1`, its
braiding with itself is `-𝟙`, the twist acts on it by `-𝟙`, and it is not isomorphic to the
unit object. -/
theorem fermion_values (h : IsSpinModular B θ f) :
    Simple f ∧ ribbonScalarDim ℂ θ f = 1 ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧
      θ.hom.app f = -𝟙 f ∧ ¬ Nonempty (f ≅ 𝟙_ B) := by
  obtain ⟨-, hpre, hpos, hf, ⟨e⟩⟩ := h
  exact ⟨simple_of_tensor_self_iso_unit e,
    ribbonScalarDim_eq_one_of_tensor_self_iso_unit hpre hpos e, hf.braiding_self hpre hpos e,
    hf.twist_app, hf.not_nonempty_iso_unit hpre.2.1⟩

/-- Property. The fermion of a spin modular category is not transparent: some simple object
braids with it by `-1`, so the fermion is not in the Müger centre. -/
theorem exists_simple_doubleBraiding (h : IsSpinModular B θ f) :
    (∃ X : B, Simple X ∧ (β_ f X).hom ≫ (β_ X f).hom = -𝟙 (f ⊗ X)) ∧ ¬ mugerCenter B f := by
  obtain ⟨hB, hpre, -, hf, ⟨e⟩⟩ := h
  obtain ⟨X, hX, hfX⟩ := hf.exists_simple_doubleBraiding hpre.2.1 e hB.hasTrivialMugerCenter
  refine ⟨⟨X, hX, hfX⟩, fun hm => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have hc : (β_ f X).hom ≫ (β_ X f).hom = 𝟙 (f ⊗ X) := (mugerCenter_iff B).1 hm X
  have h1 : 𝟙 (f ⊗ X) = -𝟙 (f ⊗ X) := hc.symm.trans hfX
  have h2 : (2 : ℂ) • 𝟙 (f ⊗ X) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  have h3 : 𝟙 (f ⊗ X) = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h4 : 𝟙 ((f ⊗ f) ⊗ X) = 0 := by
    rw [← cancel_epi (α_ f f X).inv, ← cancel_mono (α_ f f X).hom, Category.comp_id,
      Iso.inv_hom_id, Limits.comp_zero, Limits.zero_comp, ← whiskerLeft_id, h3,
      MonoidalPreadditive.whiskerLeft_zero]
  apply id_nonzero X
  have h5 : 𝟙 X = (λ_ X).inv ≫ e.inv ▷ X ≫ 𝟙 ((f ⊗ f) ⊗ X) ≫ e.hom ▷ X ≫ (λ_ X).hom := by
    rw [Category.id_comp, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  rw [h5, h4, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]

/-- Property. A spin modular category is modular for its twist: the S-matrix is
non-degenerate. -/
theorem isModular (h : IsSpinModular B θ f) : IsModular ℂ θ :=
  isModular_of_hasTrivialMugerCenter_of_pos h.2.1 h.2.2.1 h.1.hasTrivialMugerCenter

/-- Property. The unit object is never the fermion of a spin modular category. -/
theorem not_isSpinModular_tensorUnit : ¬ IsSpinModular B θ (𝟙_ B) :=
  fun h => (fermion_values h).2.2.2.2 ⟨Iso.refl _⟩

/-- Property. The twist is no choice: a unitary modular category has at most one twist for
which it is spin modular, whatever the fermions. -/
theorem eq_of_isSpinModular {θ' : 𝟭 B ≅ 𝟭 B} {f' : B} (h : IsSpinModular B θ f)
    (h' : IsSpinModular B θ' f') : θ = θ' :=
  IsPositiveTwist.eq_of_isPremodular h.2.1 h'.2.1
    ((isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).2 ⟨h.2.1, h.2.2.1⟩)
    ((isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ').2 ⟨h'.2.1, h'.2.2.1⟩)

/-- Property. The notion with the twist as a morphism: a unitary modular category with its
positive ribbon structure and an object `f` with `f ⊗ f ≅ 𝟙` on which the twist is `-𝟙`; such
an object is invertible. -/
theorem isSpinModular_iff :
    IsSpinModular B θ f ↔ IsUnitaryModular B ∧ IsPositiveTwist (RingHom.id ℂ) θ ∧
      Nonempty (f ⊗ f ≅ 𝟙_ B) ∧ θ.hom.app f = -𝟙 f := by
  rw [isPositiveTwist_iff_forall_simple]
  constructor
  · rintro ⟨hB, hpre, hpos, hf, he⟩
    exact ⟨hB, ⟨hpre, hpos⟩, he, hf.twist_app⟩
  · rintro ⟨hB, ⟨hpre, hpos⟩, ⟨e⟩, ht⟩
    exact ⟨hB, hpre, hpos, isFermion_of_twist_app e ht, ⟨e⟩⟩

/-- Property. The fermion may be replaced by an isomorphic object. -/
theorem isSpinModular_of_iso {g : B} (h : IsSpinModular B θ f) (i : f ≅ g) :
    IsSpinModular B θ g := by
  rw [isSpinModular_iff] at h ⊢
  obtain ⟨hB, hp, ⟨e⟩, ht⟩ := h
  refine ⟨hB, hp, ⟨(i.symm ⊗ᵢ i.symm) ≪≫ e⟩, ?_⟩
  have h1 := θ.hom.naturality i.hom
  simp only [Functor.id_obj, Functor.id_map] at h1
  rw [← cancel_epi i.hom, h1, ht, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    Category.comp_id]

/-- Example. The image of the odd line of super vector spaces under an additive braided
functor into a unitary modular category, with its ribbon structure of positive dimensions, is
the fermion of a spin modular category. -/
theorem isSpinModular_map_fermion [IsUnitaryModular B] (ι : SVec.1 ⥤ B) [ι.Braided] [ι.Additive]
    (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : B, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) :
    IsSpinModular B θ (ι.obj SVec.fermion) :=
  ⟨inferInstance, hpre, hpos, isFermion_map_fermion ι hpre hpos,
    nonempty_map_fermion_tensor_iso_unit ι⟩

end General

section Extension

/-- Example. Every modular extension of super vector spaces is a spin modular category, with
the image of the odd line as its fermion, for its ribbon structure of positive dimensions. -/
theorem isSpinModular_modularExtension (E : ModularExtension SVec.1)
    [RightRigidCategory E.carrier] {θ : 𝟭 E.carrier ≅ 𝟭 E.carrier} (hpre : IsPremodular ℂ θ)
    (hpos : ∀ X : E.carrier, Simple X → ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ θ X = (r : ℂ)) :
    IsSpinModular E.carrier θ (E.ι.obj SVec.fermion) :=
  isSpinModular_map_fermion E.ι hpre hpos

end Extension

section Models

/-- Example. The toric code, with the twist of positive dimensions and its line of degree
`(1, 1)`, is a spin modular category. -/
theorem isSpinModular_toric :
    IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      (VecG.twist (toricCocycle ℂ))
      (single ℂ _ (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))) :=
  ⟨inferInstance, isPremodular_twist _, exists_pos_eq_ribbonScalarDim_twist _,
    isFermion_toric_single,
    (nonempty_single_tensor_self_iso_unit_iff _ _).2 (mul_self_zmod_two_prod _)⟩

/-- Example. The other lines of the toric code are not fermions: with the unit object or one
of the two bosons, of degrees `(1, 0)` and `(0, 1)`, the toric code is not a spin modular
category, whatever the ribbon structure. -/
theorem not_isSpinModular_toric {p : Multiplicative (ZMod 2 × ZMod 2)} (hp : p.toAdd ≠ (1, 1))
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅ 𝟭 _) :
    ¬ IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) θ
      (single ℂ _ p) := by
  intro h
  have hθ := eq_of_isSpinModular h isSpinModular_toric
  subst hθ
  exact not_isFermion_toric_single hp h.2.2.2.1

/-- Example. The three fermion category, with the twist of positive dimensions, is a spin
modular category with each of its three lines other than the unit object: one unitary modular
category, three fermions. -/
theorem isSpinModular_threeFermion {p : Multiplicative (ZMod 2 × ZMod 2)} (hp : p ≠ 1) :
    IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))
      (VecG.twist (threeFermionCocycle ℂ)) (single ℂ _ p) :=
  ⟨inferInstance, isPremodular_twist _, exists_pos_eq_ribbonScalarDim_twist _,
    isFermion_threeFermion_single hp,
    (nonempty_single_tensor_self_iso_unit_iff _ _).2 (mul_self_zmod_two_prod _)⟩

/-- Example. The odd line `f` of super vector spaces, in their pointed model with the twist of
positive dimensions, is a fermion: `f ⊗ f ≅ 𝟙`, the twist of `f` is `-1`, the braiding of `f`
with itself is `-𝟙` and the dimension of `f` is `1`.  Super vector spaces are not modular, so
they are not a spin modular category with `f`, whatever the ribbon structure. -/
theorem isFermion_sVec :
    IsFermion (VecG.twist (sVecCocycle ℂ))
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2))) ∧
      Nonempty (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2)) ⊗
        single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2)) ≅ 𝟙_ _) ∧
      (β_ (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2)))
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2)))).hom = -𝟙 _ ∧
      ribbonScalarDim ℂ (VecG.twist (sVecCocycle ℂ))
        (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2))) = 1 ∧
      ∀ θ, ¬ IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) θ
        (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) := by
  have he : Nonempty (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
      (Multiplicative.ofAdd (1 : ZMod 2)) ⊗
        single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
          (Multiplicative.ofAdd (1 : ZMod 2)) ≅ 𝟙_ _) :=
    (nonempty_single_tensor_self_iso_unit_iff _ _).2 (by decide)
  obtain ⟨e⟩ := he
  exact ⟨isFermion_sVec_single, ⟨e⟩,
    isFermion_sVec_single.braiding_self (isPremodular_twist _)
      (exists_pos_eq_ribbonScalarDim_twist _) e,
    ribbonScalarDim_twist_single _ _,
    fun θ h => not_hasTrivialMugerCenter_sVec ℂ h.1.hasTrivialMugerCenter⟩

/-- Example. Super vector spaces with their odd line are not a spin modular category, whatever
the ribbon structure: they are not modular. -/
theorem not_isSpinModular_sVec
    (θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ≅ 𝟭 _) :
    ¬ IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) θ
      (single ℂ _ (Multiplicative.ofAdd (1 : ZMod 2))) :=
  isFermion_sVec.2.2.2.2 θ

/-- Example. An invertible object of twist `-1` need not be a fermion: for the bicharacter
`i^(a b')` on `ℤ/4 × ℤ/4`, a unitary modular category, the line of degree `(1, 2)` is
invertible of twist `-1` for the twist of positive dimensions, but its tensor square is the
line of degree `(2, 0)`, and with it the category is not a spin modular category, whatever the
ribbon structure. -/
theorem not_isSpinModular_quarter :
    IsFermion (VecG.twist quarterCocycle)
        (single ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)
          (Multiplicative.ofAdd ((1, 2) : ZMod 4 × ZMod 4))) ∧
      ∀ θ, ¬ IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle quarterCocycle)) θ
        (single ℂ _ (Multiplicative.ofAdd ((1, 2) : ZMod 4 × ZMod 4))) :=
  ⟨isFermion_quarter_single,
    fun _ h => not_nonempty_quarter_single_tensor_self_iso_unit h.2.2.2.2⟩

/-- Example. The twist of a spin modular category is the one of positive dimensions: for the
ribbon structure of the toric code multiplied by the character `(a, b) ↦ (-1)^a` the boson of
degree `(1, 0)` has twist `-1` and tensor square the unit object, but its dimension is `-1`,
and with this ribbon structure the toric code and the boson are not a spin modular
category. -/
theorem not_isSpinModular_toric_charAut :
    IsPremodular ℂ (VecG.twist (toricCocycle ℂ) ≪≫ charAut _ toricSign) ∧
      IsFermion (VecG.twist (toricCocycle ℂ) ≪≫ charAut _ toricSign)
        (single ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
          (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) ∧
      ¬ IsSpinModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
        (VecG.twist (toricCocycle ℂ) ≪≫ charAut _ toricSign)
        (single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) := by
  refine ⟨isPremodular_toric_charAut, isFermion_toric_charAut_single, fun h => ?_⟩
  obtain ⟨r, hr, hr'⟩ := h.2.2.1
    (single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) inferInstance
  rw [ribbonScalarDim_toric_charAut_single] at hr'
  have h1 : r = -1 := by
    have := congrArg Complex.re hr'
    simpa using this.symm
  linarith

end Models

end TensorCat.SpinModularSanity
