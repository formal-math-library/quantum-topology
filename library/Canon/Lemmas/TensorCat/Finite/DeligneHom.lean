/-
Every Deligne tensor product of finite linear abelian categories is a finite linear abelian
category, is exact in each variable and satisfies the Hom formula.
-/
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.FiniteModules.TensorHom

/-!
# Properties of the Deligne tensor product of finite linear abelian categories

Let `M` and `N` be finite linear abelian categories over a field `k` and let
`T : M × N → P` exhibit `P` as their Deligne tensor product. Since the Deligne tensor
product is unique and `M`, `N` are categories of modules over finite-dimensional algebras
`A`, `B`, the functor `T` is, up to equivalences, the tensor product of modules
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗ B)`
(`IsDeligneTensorProduct.exists_equivalence_fgModuleCat`). Hence:

* `IsDeligneTensorProduct.isFiniteAbelian`: `P` is a finite linear abelian category;
* `IsDeligneTensorProduct.preservesFiniteLimits_obj`,
  `IsDeligneTensorProduct.preservesFiniteLimits_flip_obj`: `T` is exact in each variable;
* `IsDeligneTensorProduct.exists_linearEquiv_hom`: the Hom formula
  `Hom (m, m') ⊗ Hom (n, n') ≃ Hom (T (m, n), T (m', n'))`, `f ⊗ g ↦ T (f, g)`.

These are parts (1) and (4) of Theorem 2.2.17 of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*, for the Deligne tensor product over the ground field.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v

namespace TensorCat

namespace FiniteModules

section Exact

open ModuleCat

variable (k : Type w) [Field k] {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

/-- The tensor product of modules over two finite-dimensional algebras preserves finite
limits in the second variable. -/
theorem preservesFiniteLimits_tensorFunctor_obj (X : FGModuleCat.{v} A) :
    PreservesFiniteLimits ((tensorFunctor k (A := A) (B := B)).obj X) := by
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  obtain ⟨hadd, -, hcolim⟩ := (isRightExactBilinear_tensorFunctor k (A := A) (B := B)).1 X
  have hmono : ((tensorFunctor k (A := A) (B := B)).obj X).PreservesMonomorphisms :=
    ⟨fun {Y Y'} g hg => mono_of_injective _
      (Module.Flat.lTensor_preserves_injective_linearMap (M := X)
        (g.hom.hom.restrictScalars k) (injective_of_mono g))⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms ⟨inferInstance, rfl⟩
    ⟨inferInstance, rfl⟩ _

/-- The tensor product of modules over two finite-dimensional algebras preserves finite
limits in the first variable. -/
theorem preservesFiniteLimits_tensorFunctor_flip_obj (Y : FGModuleCat.{v} B) :
    PreservesFiniteLimits ((tensorFunctor k (A := A) (B := B)).flip.obj Y) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  obtain ⟨hadd, -, hcolim⟩ := (isRightExactBilinear_tensorFunctor k (A := A) (B := B)).2 Y
  have hmono : ((tensorFunctor k (A := A) (B := B)).flip.obj Y).PreservesMonomorphisms :=
    ⟨fun {X X'} f hf => mono_of_injective _
      (Module.Flat.rTensor_preserves_injective_linearMap (M := Y)
        (f.hom.hom.restrictScalars k) (injective_of_mono f))⟩
  exact preservesFiniteLimits_of_preservesMonomorphisms ⟨inferInstance, rfl⟩
    ⟨inferInstance, rfl⟩ _

end Exact

end FiniteModules

section Transfer

variable {k : Type w} [Field k] {M N M' N' P : Type*} [Category M] [Category N] [Category M']
  [Category N'] [Category P] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [Preadditive M'] [Linear k M'] [Preadditive N'] [Linear k N'] [Preadditive P] [Linear k P]

/-- The Hom formula passes along fully faithful linear functors in the two variables: if
the map `Hom (x, x') ⊗ Hom (y, y') → Hom (F (x, y), F (x', y'))` of a functor of two
variables `F` is a linear equivalence at the images of `m`, `m'` under `E₁` and of `n`, `n'`
under `E₂`, then so is the one of `(m, n) ↦ F (E₁ m, E₂ n)` at `m`, `m'`, `n`, `n'`. -/
theorem exists_linearEquiv_hom_of_precomp (F : M' ⥤ N' ⥤ P) (E₁ : M ⥤ M') [E₁.Full]
    [E₁.Faithful] [E₁.Additive] [E₁.Linear k] (E₂ : N ⥤ N') [E₂.Full] [E₂.Faithful]
    [E₂.Additive] [E₂.Linear k] {m m' : M} {n n' : N}
    (e : (E₁.obj m ⟶ E₁.obj m') ⊗[k] (E₂.obj n ⟶ E₂.obj n') ≃ₗ[k]
      ((F.obj (E₁.obj m)).obj (E₂.obj n) ⟶ (F.obj (E₁.obj m')).obj (E₂.obj n')))
    (he : ∀ (f : E₁.obj m ⟶ E₁.obj m') (g : E₂.obj n ⟶ E₂.obj n'),
      e (f ⊗ₜ[k] g) = (F.map f).app (E₂.obj n) ≫ (F.obj (E₁.obj m')).map g) :
    ∃ e' : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k]
        (((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m).obj n ⟶
          ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'),
        e' (f ⊗ₜ[k] g) =
          ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).map f).app n ≫
            ((E₁ ⋙ F ⋙ (Functor.whiskeringLeft N N' P).obj E₂).obj m').map g := by
  let e₁ : (m ⟶ m') ≃ₗ[k] (E₁.obj m ⟶ E₁.obj m') :=
    LinearEquiv.ofBijective (E₁.mapLinearMap k)
      ⟨fun _ _ h => E₁.map_injective h, E₁.map_surjective⟩
  let e₂ : (n ⟶ n') ≃ₗ[k] (E₂.obj n ⟶ E₂.obj n') :=
    LinearEquiv.ofBijective (E₂.mapLinearMap k)
      ⟨fun _ _ h => E₂.map_injective h, E₂.map_surjective⟩
  refine ⟨TensorProduct.congr e₁ e₂ ≪≫ₗ e, fun f g => ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  exact he (E₁.map f) (E₂.map g)

end Transfer

section Properties

open ModuleCat

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

namespace IsDeligneTensorProduct

/-- Every Deligne tensor product of finite linear abelian categories is the tensor product
of modules: if `T : M × N → P` is universal, there are finite-dimensional algebras `A`, `B`
and right exact linear equivalences of `M`, `N` and `P` with the categories of finitely
generated modules over `A`, `B` and `A ⊗ B` that carry `T` to the tensor product of
modules. -/
theorem exists_equivalence_fgModuleCat {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    ∃ (A B : Type v) (_ : Ring A) (_ : Ring B) (_ : Algebra k A) (_ : Algebra k B)
      (_ : Module.Finite k A) (_ : Module.Finite k B) (e₁ : M ≌ FGModuleCat.{v} A)
      (e₂ : N ≌ FGModuleCat.{v} B) (e : FGModuleCat.{v} (A ⊗[k] B) ≌ P),
      IsRightExactLinear k e₁.functor ∧ IsRightExactLinear k e₂.functor ∧
        IsRightExactLinear k e.functor ∧
        Nonempty ((e₁.functor ⋙ FiniteModules.tensorFunctor k ⋙
          (Functor.whiskeringLeft N (FGModuleCat.{v} B) _).obj e₂.functor) ⋙
            (Functor.whiskeringRight N _ P).obj e.functor ≅ T) := by
  obtain ⟨A, _, _, _, e₁, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k M
  obtain ⟨B, _, _, _, e₂, _, _⟩ := IsFiniteAbelian.exists_equivalence_fgModuleCat k N
  have : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  have h₁ := isRightExactLinear_of_equivalence k e₁
  have h₂ := isRightExactLinear_of_equivalence k e₂
  obtain ⟨e, he, ⟨θ⟩⟩ :=
    ((FiniteModules.isDeligneTensorProduct_tensorFunctor k A B).precomp_of_isEquivalence
      e₁.functor h₁ e₂.functor h₂).exists_equivalence h
  exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e₁, e₂, e, h₁, h₂, he, ⟨θ⟩⟩

/-- The Deligne tensor product of two finite linear abelian categories is a finite linear
abelian category. -/
theorem isFiniteAbelian {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    IsFiniteAbelian k P := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, ⟨_, _, -⟩, -⟩ :=
    h.exists_equivalence_fgModuleCat
  have : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  have := FiniteModules.isFiniteAbelian k (A ⊗[k] B)
  exact IsFiniteAbelian.of_equivalence k e

/-- The universal functor of a Deligne tensor product of finite linear abelian categories
is exact in the second variable: it preserves finite limits there, besides finite
colimits. -/
theorem preservesFiniteLimits_obj {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) (m : M) :
    PreservesFiniteLimits (T.obj m) := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := h.exists_equivalence_fgModuleCat
  have := FiniteModules.preservesFiniteLimits_tensorFunctor_obj k (B := B) (e₁.functor.obj m)
  have : PreservesFiniteLimits e₂.functor := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteLimits e.functor := ⟨fun _ _ _ => inferInstance⟩
  have := comp_preservesFiniteLimits e₂.functor
    ((FiniteModules.tensorFunctor k).obj (e₁.functor.obj m))
  have : PreservesFiniteLimits (((e₁.functor ⋙ FiniteModules.tensorFunctor k ⋙
      (Functor.whiskeringLeft N (FGModuleCat.{v} B) _).obj e₂.functor) ⋙
        (Functor.whiskeringRight N _ P).obj e.functor).obj m) :=
    comp_preservesFiniteLimits
      (e₂.functor ⋙ (FiniteModules.tensorFunctor k).obj (e₁.functor.obj m)) e.functor
  exact preservesFiniteLimits_of_natIso (θ.app m)

/-- The universal functor of a Deligne tensor product of finite linear abelian categories
is exact in the first variable: it preserves finite limits there, besides finite
colimits. -/
theorem preservesFiniteLimits_flip_obj {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (n : N) : PreservesFiniteLimits (T.flip.obj n) := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := h.exists_equivalence_fgModuleCat
  have := FiniteModules.preservesFiniteLimits_tensorFunctor_flip_obj k (A := A)
    (e₂.functor.obj n)
  have : PreservesFiniteLimits e₁.functor := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteLimits e.functor := ⟨fun _ _ _ => inferInstance⟩
  have := comp_preservesFiniteLimits e₁.functor
    ((FiniteModules.tensorFunctor k).flip.obj (e₂.functor.obj n))
  have : PreservesFiniteLimits (((flipFunctor M N P).obj
      ((e₁.functor ⋙ FiniteModules.tensorFunctor k ⋙
        (Functor.whiskeringLeft N (FGModuleCat.{v} B) _).obj e₂.functor) ⋙
          (Functor.whiskeringRight N _ P).obj e.functor)).obj n) :=
    comp_preservesFiniteLimits
      (e₁.functor ⋙ (FiniteModules.tensorFunctor k).flip.obj (e₂.functor.obj n)) e.functor
  exact preservesFiniteLimits_of_natIso (((flipFunctor M N P).mapIso θ).app n)

/-- The Hom formula for the Deligne tensor product of finite linear abelian categories: for
a universal functor `T : M × N → P` there is a linear equivalence
`Hom (m, m') ⊗ Hom (n, n') ≃ Hom (T (m, n), T (m', n'))` that takes `f ⊗ g` to the value of
`T` at the pair `(f, g)`. -/
theorem exists_linearEquiv_hom {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) (m m' : M)
    (n n' : N) :
    ∃ e : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k] ((T.obj m).obj n ⟶ (T.obj m').obj n'),
      ∀ (f : m ⟶ m') (g : n ⟶ n'), e (f ⊗ₜ[k] g) = (T.map f).app n ≫ (T.obj m').map g := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, ⟨_, _, -⟩, ⟨_, _, -⟩, ⟨_, _, -⟩, ⟨θ⟩⟩ :=
    h.exists_equivalence_fgModuleCat
  obtain ⟨ε₀, hε₀⟩ := FiniteModules.exists_linearEquiv_hom_tensorFunctor k
    (e₁.functor.obj m) (e₁.functor.obj m') (e₂.functor.obj n) (e₂.functor.obj n')
  obtain ⟨ε₁, hε₁⟩ := exists_linearEquiv_hom_of_precomp (FiniteModules.tensorFunctor k)
    e₁.functor e₂.functor ε₀ hε₀
  exact exists_linearEquiv_hom_of_iso _ e.functor T θ ε₁ hε₁

end IsDeligneTensorProduct

end Properties

end TensorCat
