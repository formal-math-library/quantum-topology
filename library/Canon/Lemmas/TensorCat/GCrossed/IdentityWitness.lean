/-
The identity functor as an equivalence between two braided G-crossed structures.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.GCrossed
import Canon.TensorCat.Simples

/-!
# The identity functor as an equivalence of braided crossed categories

Let `S` and `S'` be two braided `G`-crossed structures on one fusion category, with the same
grading, and let `η_g : T_g ≅ T'_g` be monoidal isomorphisms between the functors of the two
actions, compatible with the isomorphisms `γ_{g,h}`.

* `TensorCat.BraidedGCrossed.braiding_comp_eq_of_decomposition`: if the `η_g` carry the crossed
  braidings `c_{X,-}` of the members `X` of a family of objects to the crossed braidings
  `c'_{X,-}`, they do so for every finite direct sum of members of the family that is
  homogeneous.
* `TensorCat.BraidedGCrossed.isEquivalent_of_iso`: if the `η_g` carry the crossed braidings of
  the chosen simple objects to each other, the identity functor is an equivalence between the
  two braided `G`-crossed categories.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

section Decomposition

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The crossed braiding of a finite direct sum of objects of degree `g` is the sum of the
crossed braidings of the summands, carried to the sum by the projections and the inclusions. -/
theorem braiding_eq_sum (S : BraidedGCrossed k G C) {ι : Type*} {A : ι → C} {X : C}
    (D : Decomposition A X) (g : G) (hX : S.grading.component g X)
    (hA : ∀ j, S.grading.component g (A (D.idx j))) (Y : C) :
    (S.braiding g X hX Y).hom =
      ∑ j, D.π j ▷ Y ≫ (S.braiding g (A (D.idx j)) (hA j) Y).hom ≫
        (S.action.F g).obj Y ◁ D.ι j := by
  have h1 : ∀ j, D.π j ▷ Y ≫ (S.braiding g (A (D.idx j)) (hA j) Y).hom ≫
      (S.action.F g).obj Y ◁ D.ι j = (D.π j ≫ D.ι j) ▷ Y ≫ (S.braiding g X hX Y).hom :=
    fun j => by
      rw [← S.braiding_naturality_left g (hA j) hX (D.ι j) Y, comp_whiskerRight,
        Category.assoc]
  simp_rw [h1]
  rw [← Preadditive.sum_comp]
  rw [← sum_whiskerRight, D.total, id_whiskerRight, Category.id_comp]

/-- Let `S` and `S'` be braided `G`-crossed structures with the same grading and let `η` be a
morphism from the functor by which `g` acts for `S` to the one for `S'`. If `η` carries the
crossed braidings of the members of a family `A` that have degree `g` to the crossed braidings
of `S'`, it does so for every object of degree `g` that is a finite direct sum of members of
the family. -/
theorem braiding_comp_eq_of_decomposition (S S' : BraidedGCrossed k G C)
    (hgr : S.grading = S'.grading) {ι : Type*} {A : ι → C} {X : C} (D : Decomposition A X)
    (g : G) (η : S.action.F g ⟶ S'.action.F g)
    (h : ∀ (i : ι) (hi : S.grading.component g (A i)) (Y : C),
      (S.braiding g (A i) hi Y).hom ≫ η.app Y ▷ A i =
        (S'.braiding g (A i) (hgr ▸ hi) Y).hom)
    (hX : S.grading.component g X) (Y : C) :
    (S.braiding g X hX Y).hom ≫ η.app Y ▷ X = (S'.braiding g X (hgr ▸ hX) Y).hom := by
  have hA : ∀ j, S.grading.component g (A (D.idx j)) := fun j =>
    S.grading.of_retract (D.ι j) (D.π j) (D.ι_π j) hX
  rw [braiding_eq_sum S D g hX hA Y,
    braiding_eq_sum S' D g (hgr ▸ hX) (fun j => hgr ▸ hA j) Y, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, whisker_exchange, ← h (D.idx j) (hA j) Y,
    Category.assoc]

end Decomposition

variable (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

/-- Two braided `G`-crossed structures on a fusion category with the same grading
are equivalent as soon as monoidal isomorphisms `η_g : T_g ≅ T'_g` between the functors of the
two actions are compatible with the isomorphisms `γ_{g,h}` and carry the crossed braidings
`c_{X,-}` of the chosen simple objects `X` to the crossed braidings `c'_{X,-}`. -/
theorem isEquivalent_of_iso {G : Type w'} [Group G]
    (S S' : BraidedGCrossed k G C) (hgr : S.grading = S'.grading)
    (η : ∀ g : G, S.action.F g ≅ S'.action.F g) (hη : ∀ g, NatTrans.IsMonoidal (η g).hom)
    (hγ : ∀ (g h : G) (X : C),
      (η g).hom.app ((S.action.F h).obj X) ≫ (S'.action.F g).map ((η h).hom.app X) ≫
          (S'.action.γ g h).hom.app X =
        (S.action.γ g h).hom.app X ≫ (η (g * h)).hom.app X)
    (hbr : ∀ (a : SimpleClass C) (g : G) (ha : S.grading.component g a.out) (Y : C),
      (S.braiding g a.out ha Y).hom ≫ (η g).hom.app Y ▷ a.out =
        (S'.braiding g a.out (hgr ▸ ha) Y).hom) :
    S.IsEquivalent S' := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  refine ⟨𝟭 C, inferInstance, fun g X hX => hgr ▸ hX,
    fun g => Functor.rightUnitor _ ≪≫ η g ≪≫ (Functor.leftUnitor _).symm,
    IsTensorFunctor.id k C, inferInstance, ?_, ?_, ?_⟩
  · intro g
    have := hη g
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · intro g h X
    have := hγ g h X
    simpa using this
  · intro g X hX Y
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    have key := braiding_comp_eq_of_decomposition S S' hgr D g (η g).hom
      (fun a ha Y => hbr a g ha Y) hX Y
    simpa using key

end BraidedGCrossed

end TensorCat
