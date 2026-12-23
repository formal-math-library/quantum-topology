/-
Restriction of scalars between finitely generated modules over finite-dimensional algebras.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Restriction of scalars for finitely generated modules

For a homomorphism `φ : S → T` of finite-dimensional algebras over a field, restriction of
scalars is a right exact linear functor from finitely generated modules over `T` to those over
`S` (`TensorCat.FiniteModules.restrictFunctor`).
-/

open CategoryTheory CategoryTheory.Limits

universe w

namespace TensorCat.FiniteModules

section Restrict

open ModuleCat

variable (k : Type w) [Field k] {S T : Type w} [Ring S] [Ring T] [Algebra k S] [Algebra k T]
variable [Module.Finite k S] [Module.Finite k T]

omit [Module.Finite k S] in
/-- A finitely generated module over a finite-dimensional algebra `T` stays finitely
generated when its scalars are restricted along a homomorphism of finite-dimensional
algebras `S → T`. -/
theorem finite_restrictScalars (φ : S →ₐ[k] T) (Z : FGModuleCat.{w} T) :
    Module.Finite S ((ModuleCat.restrictScalars φ.toRingHom).obj Z.obj) := by
  have : Module.Finite k Z := finite_of_fgModuleCat k T Z
  let f : Z →ₗ[k] (ModuleCat.restrictScalars φ.toRingHom).obj Z.obj :=
    { toFun := fun z => z
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => by
        change algebraMap k T c • z = φ (algebraMap k S c) • z
        rw [φ.commutes] }
  have : Module.Finite k ((ModuleCat.restrictScalars φ.toRingHom).obj Z.obj) :=
    Module.Finite.of_surjective f fun z => ⟨z, rfl⟩
  exact Module.Finite.of_restrictScalars_finite k S _

/-- Restriction of scalars along a homomorphism `S → T` of finite-dimensional algebras, as a
functor between the categories of finitely generated modules. -/
noncomputable def restrictFunctor (φ : S →ₐ[k] T) : FGModuleCat.{w} T ⥤ FGModuleCat.{w} S :=
  (ModuleCat.isFG S).lift ((ModuleCat.isFG T).ι ⋙ ModuleCat.restrictScalars φ.toRingHom)
    fun Z => finite_restrictScalars k φ Z

omit [Module.Finite k S] in
/-- Restriction of scalars does not change the underlying maps. -/
theorem restrictFunctor_map_apply (φ : S →ₐ[k] T) {Z Z' : FGModuleCat.{w} T} (f : Z ⟶ Z')
    (z : Z) : ((restrictFunctor k φ).map f).hom.hom z = f.hom.hom z := rfl

/-- Restriction of scalars is additive, linear and right exact. -/
theorem isRightExactLinear_restrictFunctor (φ : S →ₐ[k] T) :
    IsRightExactLinear k (restrictFunctor k φ) := by
  have hS : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  have hT : IsNoetherianRing T := IsNoetherianRing.of_finite k T
  have hadd : (restrictFunctor k φ).Additive := ⟨fun {Z Z' f f'} => rfl⟩
  refine ⟨hadd, ⟨fun {Z Z'} f c => ?_⟩, ?_⟩
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change algebraMap k T c • f.hom.hom z = φ (algebraMap k S c) • f.hom.hom z
    rw [φ.commutes]
  · exact preservesFiniteColimits_of_exact _ fun {Z Z' Z''} r p hex hs => ⟨hex, hs⟩

/-- Restricting scalars along `φ : S → T` and then along a homomorphism `ψ : T → S` with
`φ (ψ t) = t` gives back the module: the identity map, as an isomorphism of functors. -/
noncomputable def restrictFunctorCompIso (φ : S →ₐ[k] T) (ψ : T →ₐ[k] S)
    (h : ∀ t, φ (ψ t) = t) : restrictFunctor k φ ⋙ restrictFunctor k ψ ≅ 𝟭 (FGModuleCat.{w} T) :=
  NatIso.ofComponents (fun Z => (ModuleCat.isFG T).isoMk (LinearEquiv.toModuleIso
    (show (restrictFunctor k ψ).obj ((restrictFunctor k φ).obj Z) ≃ₗ[T] Z from
      { toFun := fun z => z
        invFun := fun z => z
        map_add' := fun _ _ => rfl
        map_smul' := fun t z => by
          have hz : ∀ z' : Z, φ (ψ t) • z' = t • z' := fun z' => by rw [h]
          exact hz z
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))) (fun f => rfl)

end Restrict

end TensorCat.FiniteModules
