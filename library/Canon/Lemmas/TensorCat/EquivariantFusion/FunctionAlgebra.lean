/-
The algebra of functions on the group, in the equivariantization.
-/
import Canon.Lemmas.Bimod.LaxFunctor
import Canon.Lemmas.Bimod.PointAction
import Canon.Lemmas.TensorCat.EquivariantFusion.InducedFunctor
import Canon.TensorCat.SeparableAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The algebra of functions on the group

Let `T` be an action of a finite group `G` on a preadditive monoidal category `C` with finite
biproducts and an additive tensor product, by additive functors. The induced object of the unit
object is an algebra of the equivariantization, the image of the unit object under the lax
monoidal induction functor: the algebra of functions on `G`. In `C` it is the direct sum of
copies of the unit object indexed by `G`, spanned by orthogonal idempotent points that the
structure morphisms permute.

* `TensorCat.Equivariant.funAlg T`: the algebra.
* `TensorCat.Equivariant.indPoint_tensor_indPoint_comp_mul`: its points are orthogonal
  idempotents.
* `TensorCat.Equivariant.isSeparableAlgebra_funAlg`: it is separable.
* `TensorCat.Equivariant.finrank_unit_hom_funAlg`: it is connected, when the endomorphisms of
  the unit object of `C` are the scalars.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (F : C ⥤ C) [F.Monoidal]

/-- The unit comparison map of a monoidal functor and the unitor of the unit object. -/
theorem ε_comp_map_leftUnitor_inv_comp_δ :
    ε F ≫ F.map (λ_ (𝟙_ C)).inv ≫ δ F (𝟙_ C) (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ε F ⊗ₘ ε F) := by
  have h : F.map (λ_ (𝟙_ C)).inv ≫ δ F (𝟙_ C) (𝟙_ C) =
      (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) := by
    rw [Functor.OplaxMonoidal.left_unitality F (𝟙_ C), Category.assoc, Category.assoc,
      ← comp_whiskerRight, Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  rw [h, leftUnitor_inv_naturality_assoc, ← tensorHom_def']

end Functor

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] (T : GroupAction G C)
  [∀ g, (T.F g).Additive]

/-- The algebra of functions on the group, an algebra of the equivariantization: the induced
object of the unit object, the image of the unit object under the induction functor. -/
noncomputable abbrev funAlg : Mon (Equivariant T) :=
  Bimod.laxUnit (indFunctor T)

omit [∀ g, (T.F g).Additive] in
/-- The points of the algebra of functions are orthogonal idempotents. -/
theorem indPoint_tensor_indPoint_comp_mul [DecidableEq G] (g h : G) :
    (indPoint T g ⊗ₘ indPoint T h) ≫ indMulHom T (𝟙_ C) (𝟙_ C) ≫
        (biproduct.map fun x => (T.F x).map (λ_ (𝟙_ C)).hom) =
      if g = h then (λ_ (𝟙_ C)).hom ≫ indPoint T g else 0 := by
  rw [tensorHom_def', Category.assoc, indPoint_whiskerRight_comp, leftUnitor_naturality_assoc]
  unfold indPoint
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, Category.assoc, biproduct.ι_π_self_assoc]
  · rw [if_neg hgh, Category.assoc, biproduct.ι_π_ne_assoc _ (Ne.symm hgh), zero_comp,
      comp_zero, comp_zero]

/-- The diagonal of the algebra of functions: each point goes to its square. -/
noncomputable def funAlgDiagonal : (funAlg T).X ⟶ (funAlg T).X ⊗ (funAlg T).X :=
  (indFunctor T).map (λ_ (𝟙_ C)).inv ≫ indComul T (𝟙_ C) (𝟙_ C)

omit [MonoidalPreadditive C] in
/-- The diagonal map of the algebra of functions sends the point of `g` to the point of
`(g, g)`. -/
theorem indPoint_comp_funAlgDiagonal (g : G) :
    indPoint T g ≫ (funAlgDiagonal T).1 = (λ_ (𝟙_ C)).inv ≫ (indPoint T g ⊗ₘ indPoint T g) := by
  change indPoint T g ≫ (biproduct.map fun x => (T.F x).map (λ_ (𝟙_ C)).inv) ≫
    indComulHom T (𝟙_ C) (𝟙_ C) = _
  unfold indPoint
  rw [Category.assoc, biproduct.ι_map_assoc, ι_indComulHom,
    reassoc_of% ε_comp_map_leftUnitor_inv_comp_δ (T.F g), tensorHom_comp_tensorHom]

/-- The algebra of functions on the group is separable. -/
theorem isSeparableAlgebra_funAlg : IsSeparableAlgebra (funAlg T).X := by
  classical
  refine ⟨funAlgDiagonal T, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact Bimod.diagonal_comp_mul (sum_indCopoint_comp_indPoint T)
      (indPoint_tensor_indPoint_comp_mul T) (indPoint_comp_funAlgDiagonal T)
  · exact Bimod.whiskerLeft_diagonal_comp (sum_indCopoint_comp_indPoint T)
      (indPoint_tensor_indPoint_comp_mul T) (indPoint_comp_funAlgDiagonal T)
  · exact Bimod.diagonal_whiskerRight_comp (sum_indCopoint_comp_indPoint T)
      (indPoint_tensor_indPoint_comp_mul T) (indPoint_comp_funAlgDiagonal T)

section Connected

variable (k : Type w') [Field k] [Linear k C] [∀ g, (T.F g).Linear k]

omit [MonoidalPreadditive C] [∀ g, (T.F g).Additive] in
/-- A morphism from the unit object to the induced object of the unit object that commutes
with the structure morphisms has the same coordinate in every summand: it is a multiple of the
unit comparison map. -/
theorem exists_smul_indUnitHom_eq (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (w : 𝟙_ C ⟶ ⨁ indFamily T (𝟙_ C))
    (hw : ∀ x, (T.F x).map w ≫ indHom T (𝟙_ C) x = η (T.F x) ≫ w) :
    ∃ t : k, t • indUnitHom T = w := by
  choose t ht using fun g => hunit.2 (w ≫ indCopoint T g)
  have ht' : ∀ g, w ≫ indCopoint T g = t g • 𝟙 (𝟙_ C) := fun g => (ht g).symm
  have hinv : ∀ x g, t (x * g) = t g := by
    intro x g
    have h1 : η (T.F x) ≫ w ≫ indCopoint T (x * g) = t g • η (T.F x) := by
      rw [← reassoc_of% hw x, indHom_comp_indCopoint, ← Functor.map_comp_assoc, ht',
        Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp]
    have h2 : η (T.F x) ≫ w ≫ indCopoint T (x * g) = t (x * g) • η (T.F x) := by
      rw [ht', Linear.comp_smul, Category.comp_id]
    have h3 : t (x * g) • 𝟙 (𝟙_ C) = t g • 𝟙 (𝟙_ C) := by
      rw [← Functor.Monoidal.ε_η (T.F x), ← Linear.comp_smul, ← Linear.comp_smul, ← h2, h1]
    exact hunit.1 h3
  have ht1 : ∀ g, t g = t 1 := fun g => by
    have h := hinv g 1
    rwa [mul_one] at h
  refine ⟨t 1, ?_⟩
  calc t 1 • indUnitHom T = ∑ g, (t g • 𝟙 (𝟙_ C)) ≫ indPoint T g := by
        rw [← sum_indPoint, Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [ht1 g, Linear.smul_comp, Category.id_comp]
    _ = w ≫ ∑ g, indCopoint T g ≫ indPoint T g := by
        rw [Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [← ht', Category.assoc]
    _ = w := by rw [sum_indCopoint_comp_indPoint, Category.comp_id]

omit [MonoidalPreadditive C] in
/-- The algebra of functions on the group is connected, when the endomorphisms of the unit
object of `C` are the scalars. -/
theorem finrank_unit_hom_funAlg (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Module.finrank k (𝟙_ (Equivariant T) ⟶ (funAlg T).X) = 1 := by
  have hone : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := by
    intro h
    have h1 : algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 := by
      rw [map_one, map_zero]
      exact h
    exact one_ne_zero (hunit.1 h1)
  have hv : (MonObj.one : 𝟙_ (Equivariant T) ⟶ (funAlg T).X) ≠ 0 := by
    intro h0
    have h1 : indUnitHom T = 0 := congrArg Subtype.val h0
    have h2 := indUnitHom_π T 1
    rw [h1, zero_comp] at h2
    apply hone
    rw [← Functor.Monoidal.ε_η (T.F 1), ← h2, zero_comp]
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun w => ?_
  obtain ⟨t, ht⟩ := exists_smul_indUnitHom_eq T k hunit w.1 w.2
  exact ⟨t, Subtype.ext ht⟩

end Connected

end Equivariant

end TensorCat
