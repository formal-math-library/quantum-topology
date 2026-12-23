/-
Composition of linear endofunctors seen on their profunctors.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The profunctor of a composite functor

For a linear functor `F : M ⥤ N` the space `Hom(b, F y)` is the coend over `n` of the products
`Hom(b, F n) ⊗ Hom(n, y)`, through `f ⊗ g ↦ f ≫ F g`.

* `TensorCat.BoundaryStrip.IsBalanced`: a family of bilinear maps on the spaces
  `Hom(b, F n) × Hom(n, y)` that agrees on the two ways of moving a morphism across.
* `TensorCat.BoundaryStrip.existsUnique_desc_comp_map`: such a family factors through the
  composition by exactly one linear map.
-/

universe w v v' u u' v₁

open CategoryTheory

noncomputable section

namespace TensorCat.BoundaryStrip

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u'} [Category.{v'} N] [Preadditive N] [Linear k N] (F : M ⥤ N) [F.Additive]
  [F.Linear k]

/-- A family of bilinear maps on `Hom(b, F n) × Hom(n, y)` is balanced when moving a morphism of
`M` from the second factor to the first does not change it. -/
def IsBalanced {b : N} {y : M} {V : Type v₁} [AddCommGroup V] [Module k V]
    (β : ∀ n : M, (b ⟶ F.obj n) →ₗ[k] (n ⟶ y) →ₗ[k] V) : Prop :=
  ∀ (n n' : M) (f : b ⟶ F.obj n) (u : n ⟶ n') (g : n' ⟶ y),
    β n' (f ≫ F.map u) g = β n f (u ≫ g)

variable (k) in
/-- The composition `f, g ↦ f ≫ F g`, bilinear. -/
def compMap (b : N) (y n : M) : (b ⟶ F.obj n) →ₗ[k] (n ⟶ y) →ₗ[k] (b ⟶ F.obj y) :=
  LinearMap.mk₂ k (fun f g => f ≫ F.map g) (fun _ _ _ => Preadditive.add_comp ..)
    (fun _ _ _ => Linear.smul_comp ..) (fun f g g' => by rw [F.map_add, Preadditive.comp_add])
    (fun r f g => by rw [F.map_smul, Linear.comp_smul])

/-- The composition is balanced. -/
theorem isBalanced_compMap (b : N) (y : M) : IsBalanced F (compMap k F b y) := fun n n' f u g => by
  simp [compMap]

omit [F.Additive] [F.Linear k] in
/-- **The co-Yoneda lemma.** A balanced family factors through the composition by exactly one
linear map. -/
theorem existsUnique_desc_comp_map {b : N} {y : M} {V : Type v₁} [AddCommGroup V] [Module k V]
    {β : ∀ n : M, (b ⟶ F.obj n) →ₗ[k] (n ⟶ y) →ₗ[k] V} (hβ : IsBalanced F β) :
    ∃! Φ : (b ⟶ F.obj y) →ₗ[k] V, ∀ n f g, Φ (f ≫ F.map g) = β n f g := by
  refine ⟨(β y).flip (𝟙 y), fun n f g => ?_, fun Φ hΦ => LinearMap.ext fun x => ?_⟩
  · change β y (f ≫ F.map g) (𝟙 y) = _
    rw [hβ, Category.comp_id]
  · have h := hΦ y x (𝟙 y)
    rwa [F.map_id, Category.comp_id] at h

end TensorCat.BoundaryStrip
