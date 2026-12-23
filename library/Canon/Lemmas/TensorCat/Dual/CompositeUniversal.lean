/-
The model of the relative Deligne tensor product has the universal property.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Canon.TensorCat.RelativeDeligne

/-!
# The universal property of the model of the relative Deligne tensor product

Let a rigid linear abelian monoidal category `B` act on linear abelian categories `M` from
the right and `N` from the left, and let `q` be a projective separator of `N` with a choice
`ih` of internal Homs out of it. If the action on `M` is right exact in each variable, the
balanced functor `(m, n) ↦ m ⊙ᵣ Hom(q, n)` into the modules in `M` over the algebra
`Hom(q, q)` is a relative Deligne tensor product of `M` and `N` over `B`
(`TensorCat.CompositeModel.isRelativeDeligneProduct_balancedFunctor`): this is the
description `M ⊠_B N ≃ Mod_S(M)` of Douglas, Schommer-Pries and Snyder, *Dualizable tensor
categories*, Theorem 3.2.17 (Etingof, Nikshych and Ostrik in the semisimple case).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace CompositeModel

section Universal

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  [Linear k B]
  {M : Type (max u v)} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)

attribute [local instance] monObj MonadAlgebra.linear

variable [Functor.Additive (monad M ih : M ⥤ M)] [Functor.Linear k (monad M ih : M ⥤ M)]
  [PreservesFiniteColimits (monad M ih : M ⥤ M)]
  {L : Type (max u v)} [Category.{v} L] [Abelian L] [Linear k L]

omit [Abelian B] [RigidCategory B] [Linear k B] in
/-- The extension of a balanced functor to the algebras is right exact linear. -/
theorem isRightExactLinear_extension (F : BalancedFunctor k B M N L) :
    IsRightExactLinear k (extension ih F) := by
  have hforget : IsRightExactLinear k (monad M ih).forget :=
    ⟨inferInstance, MonadAlgebra.forget_linear k _, MonadAlgebra.preservesFiniteColimits_forget _⟩
  have hT : IsRightExactLinear k (monad M ih : M ⥤ M) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hF := F.isRightExactBilinear.2 q
  exact isRightExactLinear_of_cokernel
    ⟨MonadAlgebra.abelian (monad M ih), MonadAlgebra.abelian_toPreadditive _⟩ ⟨inferInstance, rfl⟩
    (diffTrans ih F) (extensionπ ih F)
    (fun j => (nonempty_isColimit_cokernel_π_app (diffTrans ih F) j).choose)
    (fun j => (nonempty_isColimit_cokernel_π_app (diffTrans ih F) j).choose_spec)
    (hforget.comp (hT.comp hF)) (hforget.comp hF)

variable [Projective q]
  (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
  (hΨ : IsRightExactLinear k (ihom ih))

include hM hΨ in
/-- The model balanced functor `(m, n) ↦ m ⊙ᵣ Hom(q, n)` exhibits the modules in `M` over the
algebra of internal endomorphisms of a projective separator `q` of `N` as the relative
Deligne tensor product of `M` and `N` over the rigid category `B`. -/
theorem isRelativeDeligneProduct_balancedFunctor (hq : IsSeparator q) :
    IsRelativeDeligneProduct k (balancedFunctor ih hM hΨ) where
  abelian := ⟨MonadAlgebra.abelian (monad M ih), MonadAlgebra.abelian_toPreadditive _⟩
  isEquivalence L _ _ _ :=
    { faithful := ⟨fun {G G'} θ θ' h => by
        have := G.property.2.2
        apply ObjectProperty.hom_ext
        refine natTrans_ext ih fun m n => ?_
        exact congrArg (fun t : (balancedFunctor ih hM hΨ).postcomp G.obj G.property ⟶
          (balancedFunctor ih hM hΨ).postcomp G'.obj G'.property => (t.natTrans.app m).app n) h⟩
      full := ⟨fun {G G'} Θ => by
        have := G.property.2.2
        obtain ⟨θ, hθ⟩ := exists_natTrans ih G.obj G'.obj (fun m n => (Θ.natTrans.app m).app n)
          (fun {m m'} f n => congrArg (fun t => t.app n) (Θ.natTrans.naturality f))
          (fun m {n n'} g => (Θ.natTrans.app m).naturality g)
          (fun m c n => Θ.comm m c n)
        refine ⟨ObjectProperty.homMk θ, ?_⟩
        apply BalancedFunctor.Hom.ext
        ext m n
        exact hθ m n⟩
      essSurj := ⟨fun F => by
        have := hΨ.1
        choose ξ hξ using fun m n => exists_extensionIso ih F hq m n
        have hepi := epi_extensionProj ih F
        have h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
            (extension ih F).map (((functor ih).map f).app n) ≫ (ξ m' n).hom =
              (ξ m n).hom ≫ (F.functor.map f).app n := by
          intro m m' f n
          have := hepi m n
          rw [← cancel_epi (extensionProj ih F m n), extensionProj_naturality_left_assoc, hξ,
            quotientMap_naturality_left, reassoc_of% (hξ m n)]
        have h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
            (extension ih F).map (((functor ih).obj m).map g) ≫ (ξ m n').hom =
              (ξ m n).hom ≫ (F.functor.obj m).map g := by
          intro m n n' g
          have := hepi m n
          rw [← cancel_epi (extensionProj ih F m n), extensionProj_naturality_right_assoc, hξ,
            quotientMap_naturality_right, reassoc_of% (hξ m n)]
        have h₃ : ∀ (m : M) (b : B) (n : N),
            (extension ih F).map (balancingIso ih m b n).hom ≫ (ξ m (b ⊙ₗ n)).hom =
              (ξ (m ⊙ᵣ b) n).hom ≫ (F.balancing m b n).hom := by
          intro m b n
          have := hepi (m ⊙ᵣ b) n
          rw [← cancel_epi (extensionProj ih F (m ⊙ᵣ b) n), extensionProj_balancing_assoc, hξ,
            quotientMap_balancing, reassoc_of% (hξ (m ⊙ᵣ b) n)]
        let e : ((balancedFunctor ih hM hΨ).postcomp (extension ih F)
            (isRightExactLinear_extension ih F)).functor ≅ F.functor :=
          NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => ξ m n)
            (fun {n n'} g => h₂ m g)) (fun {m m'} f => by
              ext n
              exact h₁ f n)
        exact ⟨⟨extension ih F, isRightExactLinear_extension ih F⟩,
          ⟨BalancedFunctor.isoMk e (fun m c n => h₃ m c n)⟩⟩⟩ }

end Universal

end CompositeModel

end TensorCat
