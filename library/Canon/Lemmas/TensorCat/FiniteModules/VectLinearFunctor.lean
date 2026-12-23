/-
Over vector spaces, every right exact linear functor between bimodule categories is a
bimodule functor.
-/
import Canon.Lemmas.TensorCat.CommModules.ScalarFunctor
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced

/-!
# Linear functors between bimodule categories over vector spaces

Let the monoidal category `FGModuleCat k` of finite-dimensional vector spaces over a field
`k` act on `k`-linear categories `M` and `N` from the left and from the right, making them
bimodule categories, by actions that are right exact and linear in each variable. Then a
right exact linear functor `F : M ⥤ N` carries the structure of a bimodule functor
(`exists_bimoduleFunctor_of_isRightExactLinear`): this is the existence half of the
statement that a bimodule category over vector spaces is no more than a linear category,
and a bimodule functor no more than a linear functor.

An endomorphism of the one-dimensional space is a scalar `a`, and the endomorphism of an
object `m` of `M` that it induces through the unit isomorphism of an action is `a • 𝟙 m`
(`leftScalar_smul_id`, `rightScalar_smul_id`), because the action is linear in the vector
space. A linear functor commutes with these, so the construction of
`TensorCat.CommModules.bimoduleFunctorOfScalar` applies with both rings equal to `k`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.FiniteModules

open TensorCat.CommModules

section Left

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N]

/-- For a left action of finite-dimensional vector spaces that is linear in the vector
space, the endomorphism of an object `m` induced by the multiplication by a scalar `a` on
the one-dimensional space is `a • 𝟙 m`. -/
theorem leftScalar_smul_id
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (a : k) (m : M) :
    leftScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) m = a • 𝟙 m := by
  obtain ⟨-, hlin, -⟩ := hMl.2 m
  have h : (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) ⊵ₗ m = a • 𝟙 (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) := by
    have h' := ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m).map_smul
      a (𝟙 (𝟙_ (FGModuleCat.{w} k)))
    rw [CategoryTheory.Functor.map_id] at h'
    exact h'
  rw [leftScalar, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- A linear functor between categories on which finite-dimensional vector spaces act from
the left, linearly in the vector space, commutes with the scalars of the two actions. -/
theorem map_leftScalar_of_isRightExactLinear
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
    (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    {F : M ⥤ N} (hF : IsRightExactLinear k F)
    (e : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k)) (m : M) :
    F.map (leftScalar e m) = leftScalar e (F.obj m) := by
  obtain ⟨-, hlin, -⟩ := hF
  obtain ⟨a, rfl⟩ := exists_eq_smul_id_unit e
  change F.map (leftScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) m) =
    leftScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) (F.obj m)
  rw [leftScalar_smul_id hMl a m, leftScalar_smul_id hNl a (F.obj m), F.map_smul,
    CategoryTheory.Functor.map_id]

end Left

section Right

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction (FGModuleCat.{w} k) N]

/-- For a right action of finite-dimensional vector spaces that is linear in the vector
space, the endomorphism of an object `m` induced by the multiplication by a scalar `a` on
the one-dimensional space is `a • 𝟙 m`. -/
theorem rightScalar_smul_id
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (a : k) (m : M) :
    rightScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) m = a • 𝟙 m := by
  obtain ⟨-, hlin, -⟩ := hMr.2 m
  have h : m ⊴ᵣ (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) = a • 𝟙 (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) := by
    have h' := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m).map_smul
      a (𝟙 (𝟙_ (FGModuleCat.{w} k)))
    rw [CategoryTheory.Functor.map_id] at h'
    exact h'
  rw [rightScalar, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- A linear functor between categories on which finite-dimensional vector spaces act from
the right, linearly in the vector space, commutes with the scalars of the two actions. -/
theorem map_rightScalar_of_isRightExactLinear
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
    {F : M ⥤ N} (hF : IsRightExactLinear k F)
    (e : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k)) (m : M) :
    F.map (rightScalar e m) = rightScalar e (F.obj m) := by
  obtain ⟨-, hlin, -⟩ := hF
  obtain ⟨a, rfl⟩ := exists_eq_smul_id_unit e
  change F.map (rightScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) m) =
    rightScalar (a • 𝟙 (𝟙_ (FGModuleCat.{w} k))) (F.obj m)
  rw [rightScalar_smul_id hMr a m, rightScalar_smul_id hNr a (F.obj m), F.map_smul,
    CategoryTheory.Functor.map_id]

end Right

section Bimodule

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction (FGModuleCat.{w} k) M]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N] [MonoidalRightAction (FGModuleCat.{w} k) N]
  [BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N]
variable (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
  (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
  (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
  (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N))
  {F : M ⥤ N} (hF : IsRightExactLinear k F)

/-- Between bimodule categories over finite-dimensional vector spaces whose actions are
right exact and linear in each variable, a right exact linear functor is a bimodule
functor: its isomorphisms `V ⊙ₗ F m ≅ F (V ⊙ₗ m)` and `F m ⊙ᵣ V ≅ F (m ⊙ᵣ V)` are the
natural extensions in the vector space `V` of the unit isomorphisms at the one-dimensional
space. -/
noncomputable def vectLinearBimoduleFunctor :
    BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M N :=
  bimoduleFunctorOfScalar hMl hNl hMr hNr hF
    (map_leftScalar_of_isRightExactLinear hMl hNl hF)
    (map_rightScalar_of_isRightExactLinear hMr hNr hF)
    (isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory)
    (isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory)

/-- The bimodule functor made from a right exact linear functor has that functor as its
underlying functor. -/
@[simp]
theorem vectLinearBimoduleFunctor_toFunctor :
    (vectLinearBimoduleFunctor hMl hNl hMr hNr hF).toFunctor = F :=
  rfl

include hMl hNl hMr hNr in
/-- Between bimodule categories over finite-dimensional vector spaces whose actions are
right exact and linear in each variable, every right exact linear functor underlies a
bimodule functor. -/
theorem exists_bimoduleFunctor_of_isRightExactLinear (hF : IsRightExactLinear k F) :
    ∃ G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) M N, G.toFunctor = F :=
  ⟨vectLinearBimoduleFunctor hMl hNl hMr hNr hF, rfl⟩

end Bimodule

end TensorCat.FiniteModules
