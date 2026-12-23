import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.FiniteAlgebraModules
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Finite
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Finiteness.Small

/-!
# Balanced pairs as modules over the endomorphisms of one of them

When the categories involved are finite, the endomorphisms of a pair of projective objects form a
finite-dimensional algebra, and morphisms out of that pair give a linear functor from balanced
pairs to its finitely generated modules, under which the pair itself becomes a projective
generator.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped ModuleCat

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [IsFiniteCategory k C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  [IsLocallyFinite k M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

namespace BalancedPair

variable (x : BalancedPair k C M N) [Projective x.fst]

omit [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] in
/-- Morphisms out of a pair with projective first half form a finite-dimensional space. -/
instance finite_hom_of_finite (y : BalancedPair k C M N) : Module.Finite k (x ⟶ y) := by
  obtain ⟨G, -, hG⟩ := exists_projective_generator k C
  exact finite_hom G hG

instance (y : BalancedPair k C M N) : Small.{w} (x ⟶ y) := Module.Finite.small.{w} k _

instance : Module.Finite k (End x) := inferInstanceAs (Module.Finite k (x ⟶ x))

instance : Module.Finite k (End x)ᵐᵒᵖ :=
  Module.Finite.equiv (MulOpposite.opLinearEquiv k : End x ≃ₗ[k] _)

instance : Small.{w} (End x)ᵐᵒᵖ := Module.Finite.small.{w} k _

/-- The endomorphisms of a pair, composed in diagrammatic order, as an algebra in the universe of
the field. -/
abbrev EndAlgebra : Type w := Shrink.{w} (End x)ᵐᵒᵖ

instance : Module.Finite k (EndAlgebra x) :=
  Module.Finite.equiv (Shrink.linearEquiv k (End x)ᵐᵒᵖ).symm

instance : IsNoetherianRing (EndAlgebra x) := FiniteAlgebraModules.isNoetherianRing k _

/-- Morphisms out of `x`, moved to the universe of the field. -/
def HomModule (y : BalancedPair k C M N) : Type w := Shrink.{w} (x ⟶ y)

namespace HomModule

variable {x} {y z : BalancedPair k C M N}

noncomputable instance : AddCommGroup (HomModule x y) :=
  inferInstanceAs (AddCommGroup (Shrink.{w} (x ⟶ y)))

noncomputable instance : Module k (HomModule x y) :=
  inferInstanceAs (Module k (Shrink.{w} (x ⟶ y)))

/-- An element of the module as a morphism. -/
noncomputable def toHom : HomModule x y ≃ₗ[k] (x ⟶ y) := Shrink.linearEquiv k (x ⟶ y)

/-- An element of the algebra as an endomorphism. -/
noncomputable def toEnd (a : EndAlgebra x) : x ⟶ x := ((Shrink.algEquiv k (End x)ᵐᵒᵖ) a).unop

noncomputable instance : SMul (EndAlgebra x) (HomModule x y) where
  smul a h := toHom.symm (toEnd a ≫ toHom h)

theorem toHom_smul (a : EndAlgebra x) (h : HomModule x y) : toHom (a • h) = toEnd a ≫ toHom h :=
  toHom.apply_symm_apply _

theorem toEnd_one : toEnd (1 : EndAlgebra x) = 𝟙 x := by
  rw [toEnd, map_one]
  rfl

theorem toEnd_mul (a b : EndAlgebra x) : toEnd (a * b) = toEnd a ≫ toEnd b := by
  rw [toEnd, map_mul]
  rfl

theorem toEnd_add (a b : EndAlgebra x) : toEnd (a + b) = toEnd a + toEnd b := by
  rw [toEnd, map_add]
  rfl

theorem toEnd_smul (r : k) (a : EndAlgebra x) : toEnd (r • a) = r • toEnd a := by
  rw [toEnd, map_smul]
  rfl

theorem toEnd_zero : toEnd (0 : EndAlgebra x) = 0 := by
  rw [toEnd, map_zero]
  rfl

noncomputable instance : Module (EndAlgebra x) (HomModule x y) where
  one_smul h := toHom.injective (by rw [toHom_smul, toEnd_one, Category.id_comp])
  mul_smul a b h := toHom.injective (by
    rw [toHom_smul, toHom_smul, toHom_smul, toEnd_mul, Category.assoc])
  smul_zero a := toHom.injective (by rw [toHom_smul, map_zero, comp_zero])
  smul_add a h h' := toHom.injective (by
    rw [toHom_smul, map_add, map_add, toHom_smul, toHom_smul, Preadditive.comp_add])
  add_smul a b h := toHom.injective (by
    rw [toHom_smul, toEnd_add, Preadditive.add_comp, map_add, toHom_smul, toHom_smul])
  zero_smul h := toHom.injective (by rw [toHom_smul, toEnd_zero, zero_comp, map_zero])

instance : IsScalarTower k (EndAlgebra x) (HomModule x y) :=
  ⟨fun r a h ↦ toHom.injective (by
    rw [toHom_smul, map_smul, toHom_smul, toEnd_smul, Linear.smul_comp])⟩

instance : Module.Finite (EndAlgebra x) (HomModule x y) :=
  have : Module.Finite k (HomModule x y) := Module.Finite.equiv (toHom (x := x) (y := y)).symm
  Module.Finite.of_restrictScalars_finite k _ _

/-- Composition with a morphism of pairs, as a linear map over the algebra. -/
noncomputable def map (f : y ⟶ z) : HomModule x y →ₗ[EndAlgebra x] HomModule x z where
  toFun h := toHom.symm (toHom h ≫ f)
  map_add' h h' := toHom.injective (by simp [Preadditive.add_comp])
  map_smul' a h := toHom.injective (by simp [toHom_smul])

theorem toHom_map (f : y ⟶ z) (h : HomModule x y) : toHom (map f h) = toHom h ≫ f :=
  toHom.apply_symm_apply _

end HomModule

open HomModule

/-- Morphisms out of `x`, as a functor to finitely generated modules over its endomorphisms. -/
noncomputable def toModules : BalancedPair k C M N ⥤ FGModuleCat.{w} (EndAlgebra x) where
  obj y := FGModuleCat.of _ (HomModule x y)
  map f := FGModuleCat.ofHom (HomModule.map f)
  map_id y := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun h ↦
    toHom.injective ((toHom_map (𝟙 y) h).trans (Category.comp_id _))))
  map_comp f g := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun h ↦
    toHom.injective ((toHom_map (f ≫ g) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) (toHom_map f h).symm).trans (toHom_map g (map f h)).symm)))))

instance : (toModules x).Additive where
  map_add {y z f g} := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun h ↦
    toHom.injective ((toHom_map (f + g) h).trans (by
      rw [Preadditive.comp_add, ← toHom_map f h, ← toHom_map g h, ← map_add]
      rfl))))

instance : (toModules x).Linear k where
  map_smul {y z} f r := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun h ↦
    toHom.injective ((toHom_map (r • f) h).trans (by
      rw [Linear.comp_smul, ← toHom_map f h, ← map_smul, ← algebraMap_smul (EndAlgebra x) r]
      rfl))))

/-- The pair itself, as a module over its endomorphisms. -/
noncomputable abbrev generator : FGModuleCat.{w} (EndAlgebra x) := (toModules x).obj x

/-- The element of the generator given by the identity. -/
noncomputable def generatorOne : (generator x).obj := (toHom (x := x) (y := x)).symm (𝟙 x)

/-- An endomorphism as an element of the algebra. -/
noncomputable def ofEnd (f : x ⟶ x) : EndAlgebra x :=
  (Shrink.algEquiv k (End x)ᵐᵒᵖ).symm (MulOpposite.op f)

theorem toEnd_ofEnd (f : x ⟶ x) : toEnd (ofEnd x f) = f := by
  rw [toEnd, ofEnd, AlgEquiv.apply_symm_apply]
  rfl

/-- A vector of a module gives a morphism from the generator to it. -/
noncomputable def homOfVector {Z : FGModuleCat.{w} (EndAlgebra x)} (z : Z.obj) :
    generator x ⟶ Z :=
  FGModuleCat.ofHom (V := HomModule x x)
    { toFun := fun h ↦ ofEnd x (toHom h) • z
      map_add' := fun h h' ↦ by
        rw [← add_smul]
        congr 1
        rw [ofEnd, map_add, MulOpposite.op_add, map_add]
        rfl
      map_smul' := fun a h ↦ by
        rw [RingHom.id_apply, smul_smul]
        congr 1
        refine (Shrink.algEquiv k (End x)ᵐᵒᵖ).injective (MulOpposite.unop_injective ?_)
        change toEnd (ofEnd x (toHom (a • h))) = toEnd (a * ofEnd x (toHom h))
        rw [toEnd_ofEnd, toEnd_mul, toEnd_ofEnd, toHom_smul] }

theorem homOfVector_one {Z : FGModuleCat.{w} (EndAlgebra x)} (z : Z.obj) :
    (homOfVector x z).hom.hom (generatorOne x) = z := by
  change ofEnd x (toHom (toHom.symm (𝟙 x))) • z = z
  rw [LinearEquiv.apply_symm_apply]
  convert one_smul (EndAlgebra x) z
  exact (Shrink.algEquiv k (End x)ᵐᵒᵖ).injective
    ((AlgEquiv.apply_symm_apply _ _).trans (map_one (Shrink.algEquiv k (End x)ᵐᵒᵖ)).symm)

/-- Morphisms out of the generator agree if they agree at the identity. -/
theorem generator_hom_ext {Z : FGModuleCat.{w} (EndAlgebra x)} {f g : generator x ⟶ Z}
    (h : f.hom.hom (generatorOne x) = g.hom.hom (generatorOne x)) : f = g := by
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
  have ha : a = ofEnd x (toHom (a : HomModule x x)) • generatorOne x :=
    (toHom (x := x) (y := x)).injective (by
      change _ = toHom (ofEnd x _ • (toHom.symm (𝟙 x) : HomModule x x))
      rw [toHom_smul, toEnd_ofEnd, LinearEquiv.apply_symm_apply, Category.comp_id])
  rw [ha, map_smul, map_smul, h]

/-- The generator is projective. -/
instance projective_generator : Projective (generator x) where
  factors {E Z} g e _ := by
    have := (forget₂ (FGModuleCat.{w} (EndAlgebra x)) (ModuleCat.{w} (EndAlgebra x))).map_epi e
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 this (g.hom.hom (generatorOne x))
    exact ⟨homOfVector x y, generator_hom_ext x
      ((congrArg e.hom.hom (homOfVector_one x y)).trans hy)⟩

/-- Finitely many morphisms from the generator reach each module jointly epimorphically. -/
theorem generator_jointly_epi (Z : FGModuleCat.{w} (EndAlgebra x)) :
    ∃ (n : ℕ) (s : Fin n → (generator x ⟶ Z)), ∀ {Z' : FGModuleCat.{w} (EndAlgebra x)}
      (f g : Z ⟶ Z'), (∀ i, s i ≫ f = s i ≫ g) → f = g := by
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := EndAlgebra x) (M := Z.obj)
  refine ⟨n, fun i ↦ homOfVector x (z i), fun {Z'} f g h ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_on_range hz fun i ↦ ?_))
  have h' := congrArg (fun q : generator x ⟶ Z' ↦ q.hom.hom (generatorOne x)) (h i)
  exact (congrArg f.hom.hom (homOfVector_one x (z i))).symm.trans
    (h'.trans (congrArg g.hom.hom (homOfVector_one x (z i))))

/-- A sequence of pairs gives an exact sequence of modules when it is exact on morphisms out of
`x`. -/
theorem toModules_exact {y₁ y₂ y₃ : BalancedPair k C M N} (f : y₁ ⟶ y₂) (g : y₂ ⟶ y₃)
    (w : (toModules x).map f ≫ (toModules x).map g = 0)
    (h : ∀ e : x ⟶ y₂, e ≫ g = 0 → ∃ e', e' ≫ f = e) :
    (ShortComplex.mk _ _ w).Exact := by
  let Φ := forget₂ (FGModuleCat.{w} (EndAlgebra x)) (ModuleCat.{w} (EndAlgebra x))
  refine ((ShortComplex.mk _ _ w).exact_map_iff_of_faithful Φ).1 ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro (e : HomModule x y₂) (he : HomModule.map g e = 0)
  obtain ⟨e', he'⟩ := h (toHom e) (by rw [← toHom_map g e, he, map_zero])
  exact ⟨(toHom.symm e' : HomModule x y₁), toHom.injective (by
    change toHom (HomModule.map f (toHom.symm e')) = _
    rw [toHom_map, LinearEquiv.apply_symm_apply, he'])⟩

/-- A morphism of pairs gives an epimorphism of modules when composition with it is surjective on
morphisms out of `x`. -/
theorem toModules_epi {y z : BalancedPair k C M N} (g : y ⟶ z)
    (h : ∀ a : x ⟶ z, ∃ b, b ≫ g = a) : Epi ((toModules x).map g) := by
  let Φ := forget₂ (FGModuleCat.{w} (EndAlgebra x)) (ModuleCat.{w} (EndAlgebra x))
  refine Φ.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 fun (a : HomModule x z) ↦ ?_)
  obtain ⟨b, hb⟩ := h (toHom a)
  exact ⟨(toHom.symm b : HomModule x y), toHom.injective (by
    change toHom (HomModule.map g (toHom.symm b)) = _
    rw [toHom_map, LinearEquiv.apply_symm_apply, hb])⟩

end BalancedPair

end Canon
