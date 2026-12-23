import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Series of extensions

Let `T` be an exact functor. A map `α` from `A` to `T A` and a map `ι` from `T X` to `X` give the
operator `f ↦ α ≫ T f ≫ ι` on the maps from `A` to `X`, and an operator on the extensions. If the
difference of the identity and this operator is surjective on maps, then also on extensions.

## Main result

* `WebsterWilliamson.smul_ext_eq_zero`: scalars that kill the extensions.
-/

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology

universe w v u

namespace WebsterWilliamson

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]

theorem mapExactFunctor_id {X Y : C} {n : ℕ} (x : Ext X Y n) : x.mapExactFunctor (𝟭 C) = x := by
  induction x using ext_induction with
  | zero f => exact Ext.mapExactFunctor_mk₀ (𝟭 C) f
  | succ hS x hx =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact congrArg (Ext.comp · hS.extClass _) hx

variable {T : C ⥤ C} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {A : C}
  {α : A ⟶ T.obj A} (h : ∀ {X : C} (ι : T.obj X ⟶ X) (f : A ⟶ X), ∃ g, g - α ≫ T.map g ≫ ι = f)
  {X : C}

include h

theorem exists_sub_mapExactFunctor_eq (ι : T.obj X ⟶ X) {n : ℕ} (x : Ext A X n) :
    ∃ y : Ext A X n, y - (Ext.mk₀ α).comp
      ((y.mapExactFunctor T).comp (Ext.mk₀ ι) (add_zero n)) (zero_add n) = x := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨g, hg⟩ := h ι f
    refine ⟨Ext.mk₀ g, ?_⟩
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, ← hg]
    exact (map_sub (Ext.addEquiv₀ (X := A) (Y := X)).symm g (α ≫ T.map g ≫ ι)).symm
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι X) (cokernel.π _) (cokernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hT := hS.map_of_exact T
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under X))
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    have : Mono (S.map T).f := hT.mono_f
    have : Epi (S.map T).g := hT.epi_g
    let ι' : (S.map T).X₁ ⟶ S.X₁ := ι
    let κ : (S.map T).X₂ ⟶ S.X₂ := Injective.factorThru (ι' ≫ S.f) (S.map T).f
    have hκ : (S.map T).f ≫ κ = ι' ≫ S.f := Injective.comp_factorThru _ _
    have h₀ : (S.map T).f ≫ κ ≫ S.g = 0 := by rw [reassoc_of% hκ, S.zero, comp_zero]
    let φ : S.map T ⟶ S := ⟨ι', κ, hT.exact.desc _ h₀, hκ.symm, (hT.exact.g_desc _ h₀).symm⟩
    obtain ⟨z, rfl⟩ := ih φ.τ₃ y
    refine ⟨z.comp hS.extClass rfl, Eq.trans (congrArg (_ - ·) ?_)
      (map_sub (hS.extClass.postcomp A rfl) _ _).symm⟩
    have hz : ((z.comp hS.extClass rfl).mapExactFunctor T).comp (Ext.mk₀ ι) (add_zero _) =
        ((z.mapExactFunctor T).comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hS.extClass rfl := by
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      exact (Ext.comp_assoc_of_third_deg_zero ..).trans ((congrArg (Ext.comp _ · _)
        (hT.extClass_naturality hS φ)).trans (Ext.comp_assoc_of_second_deg_zero ..).symm)
    rw [hz]
    exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

/-- Let `τ` be a transformation from the identity to `T` such that on `A` it is the product of `α`
and a scalar `r`. If the product of the identity of `X` and `r` factors through `τ`, then `r` kills
the extensions of `A` by `X`. -/
theorem smul_ext_eq_zero {R : Type*} [CommRing R] [Linear R C] (τ : 𝟭 C ⟶ T) {r : R}
    (hα : τ.app A = r • α) {ι : T.obj X ⟶ X} (hι : τ.app X ≫ ι = r • 𝟙 X) {n : ℕ} (x : Ext A X n) :
    r • x = 0 := by
  obtain ⟨y, rfl⟩ := exists_sub_mapExactFunctor_eq h ι x
  have hy := mapExactFunctor_comp_mk₀_app τ y
  rw [mapExactFunctor_id, hα, Ext.mk₀_smul, Ext.smul_comp] at hy
  rw [smul_sub, sub_eq_zero, Ext.smul_eq_comp_mk₀, ← hι, ← Ext.mk₀_comp_mk₀]
  simpa using congrArg (Ext.comp · (Ext.mk₀ ι) (add_zero n)) hy

end WebsterWilliamson
