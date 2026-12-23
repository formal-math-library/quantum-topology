import Canon.TensorCat.CStarPositive
import Canon.TensorCat.UnitaryModule
import Canon.Lemmas.TensorCat.UnitaryRestrict
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two laws of a C*-module category that follow from the others

* `TensorCat.eq_zero_of_dagger_comp_self_of_isCStarPositive`: a C*-positive dagger on a locally
  finite semisimple category is proper.
* `TensorCat.dagger_actionUnitIso_of_dagger_actionAssocIso`: an action that commutes with the
  daggers and has a unitary associativity constraint has a unitary unit constraint, when the left
  unitor of the acting category is unitary.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DaggerCategory

section Proper

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]

/-- Out of a simple object a C*-positive dagger gives a positive semidefinite form, so a
morphism of square zero is orthogonal to all morphisms. -/
theorem comp_eq_zero_of_comp_dagger_self_eq_zero [IsLocallyFinite ℂ M] (hM : IsCStarPositive M)
    {S X : M} [Simple S] {v : S ⟶ X} (hv : v ≫ dagger v = 0) (w : X ⟶ S) : v ≫ w = 0 := by
  have : HasKernels M := IsLocallyFinite.hasKernels ℂ M
  have : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ (v ≫ w)
  obtain ⟨b, hb⟩ := endomorphism_simple_eq_smul_id ℂ (dagger w ≫ w)
  have key : ∀ t : ℝ, 0 ≤ -2 * t * Complex.normSq a + t ^ 2 * Complex.normSq a * b.re := by
    intro t
    set c : ℂ := -(t : ℂ) * a
    obtain ⟨g, hg⟩ := hM (v + c • dagger w)
    obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id ℂ g
    have hwv : dagger w ≫ dagger v = starRingEnd ℂ a • 𝟙 S := by
      rw [← dagger_comp, ← ha, dagger_smul, dagger_id]
    rw [← hd, map_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      dagger_smul, dagger_dagger, Linear.comp_smul, Linear.smul_comp, Linear.smul_comp,
      Linear.comp_smul, hv, ← ha, hwv, ← hb, zero_add, dagger_smul, dagger_id,
      Linear.smul_comp, Linear.comp_smul, Category.comp_id] at hg
    simp only [smul_smul, ← add_smul] at hg
    have h := congrArg Complex.re (smul_left_injective ℂ (id_nonzero S) hg)
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, c, map_mul, map_neg]
      at h
    rw [Complex.normSq_apply]
    nlinarith [h, mul_self_nonneg d.re, mul_self_nonneg d.im]
  have ha0 : Complex.normSq a = 0 := by
    rcases le_or_gt b.re 0 with hb0 | hb0
    · nlinarith [key 1, Complex.normSq_nonneg a]
    · have h := key b.re⁻¹
      rw [pow_two] at h
      field_simp at h
      nlinarith [h, Complex.normSq_nonneg a, hb0]
  rw [← ha, Complex.normSq_eq_zero.1 ha0, zero_smul]

/-- A C*-positive dagger on a locally finite semisimple category is proper: `f† ∘ f` vanishes
only for `f = 0`. -/
theorem eq_zero_of_dagger_comp_self_of_isCStarPositive [IsLocallyFinite ℂ M] [IsSemisimple M]
    (hM : IsCStarPositive M) {X Y : M} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0 := by
  have : HasKernels M := IsLocallyFinite.hasKernels ℂ M
  have key : ∀ {S : M} [Simple S] {Z : M} (v : S ⟶ Z), v ≫ dagger v = 0 → v = 0 := by
    intro S _ Z v hv
    obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (C := M) Z
    rw [← cancel_mono e.hom, zero_comp]
    refine hb.isLimit.hom_ext fun j => ?_
    refine Eq.trans ?_ zero_comp.symm
    change (v ≫ e.hom) ≫ b.π j.as = 0
    rw [Category.assoc]
    by_contra hne
    have : Simple (T j.as) := hT j.as
    have := isIso_of_hom_simple hne
    have h0 := comp_eq_zero_of_comp_dagger_self_eq_zero hM hv
      ((e.hom ≫ b.π j.as) ≫ inv (v ≫ e.hom ≫ b.π j.as))
    rw [← Category.assoc, IsIso.hom_inv_id] at h0
    exact id_nonzero S h0
  have hu : dagger f = 0 := by
    obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject (C := M) Y
    rw [← cancel_epi e.inv, comp_zero]
    refine hb.isColimit.hom_ext fun j => ?_
    refine Eq.trans ?_ comp_zero.symm
    change b.ι j.as ≫ e.inv ≫ dagger f = 0
    have : Simple (T j.as) := hT j.as
    refine (Category.assoc _ _ _).symm.trans (key _ ?_)
    rw [dagger_comp, dagger_dagger, Category.assoc, reassoc_of% h, zero_comp, comp_zero]
  rw [← dagger_dagger f, hu, map_zero]

end Proper

section Unit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [DaggerCategory M] [MonoidalLeftAction C M]

/-- If an action commutes with the daggers, its associativity constraint is unitary and the left
unitor of the acting category is unitary, then the unit constraint of the action is unitary. -/
theorem dagger_actionUnitIso_of_dagger_actionAssocIso
    (hl : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv)
    (hd : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (ha : ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) (m : M) :
    dagger (λₗ[C] m).hom = (λₗ[C] m).inv := by
  have h1 : dagger (λₗ[C] (𝟙_ C ⊙ₗ m)).hom ≫ (λₗ[C] (𝟙_ C ⊙ₗ m)).hom = 𝟙 _ := by
    have e : (λₗ[C] (𝟙_ C ⊙ₗ m)).hom =
        (αₗ (𝟙_ C) (𝟙_ C) m).inv ≫ (λ_ (𝟙_ C)).hom ⊵ₗ m := by
      rw [leftUnitor_actionHom, Iso.inv_hom_id_assoc]
    have ea : dagger (αₗ (𝟙_ C) (𝟙_ C) m).inv = (αₗ (𝟙_ C) (𝟙_ C) m).hom := by
      rw [← ha, dagger_dagger]
    have ew : dagger ((λ_ (𝟙_ C)).hom ⊵ₗ m) = (λ_ (𝟙_ C)).inv ⊵ₗ m := by
      rw [← actionHom_id, hd, hl, dagger_id, actionHom_id]
    rw [e, dagger_comp, ea, ew, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_actionHomLeft]
  have h2 : ∀ {n n' : M} (g : n ⟶ n'),
      g ≫ dagger (λₗ[C] n').hom ≫ (λₗ[C] n').hom =
        (dagger (λₗ[C] n).hom ≫ (λₗ[C] n).hom) ≫ g := by
    intro n n' g
    have e := congrArg dagger (actionUnitIso_hom_naturality (C := C) (dagger g))
    rw [dagger_comp, dagger_comp, dagger_dagger, ← id_actionHom, hd, dagger_id, dagger_dagger,
      id_actionHom] at e
    rw [← Category.assoc, e, Category.assoc, ← actionUnitIso_hom_naturality, Category.assoc]
  have h3 := h2 (λₗ[C] m).hom
  rw [h1, Category.id_comp] at h3
  have h4 : dagger (λₗ[C] m).hom ≫ (λₗ[C] m).hom = 𝟙 m := by
    rw [← cancel_epi (λₗ[C] m).hom, h3, Category.comp_id]
  rw [← cancel_mono (λₗ[C] m).hom, h4, Iso.inv_hom_id]

end Unit

end TensorCat
