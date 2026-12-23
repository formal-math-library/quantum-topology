/-
The functors of a group action on a monoidal category may be replaced by isomorphic ones.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Skeletal

/-!
# Group actions by autoequivalences that are not isomorphisms of categories

A group acts on a monoidal category by autoequivalences, which need not be bijective on objects.

* `Supplements.exists_groupAction_F_eq`: functors isomorphic to those of an action are the
  functors of another action.
* `Supplements.exists_groupAction_obj_eq_of_iso`: in particular every action is isomorphic to one
  whose functors take isomorphic objects to the same object.
* `Supplements.exists_groupAction_not_injective`: every group acts on the free monoidal category
  without generators by functors that are not injective on objects, the unit element included.
-/

namespace Supplements

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Functors isomorphic to those of a group action are the functors of another group action. -/
theorem exists_groupAction_F_eq (T : GroupAction G C) (F : G → C ⥤ C) (i : ∀ g, T.F g ≅ F g) :
    ∃ T' : GroupAction G C, T'.F = F := by
  let (g : G) : (F g).Monoidal := Functor.Monoidal.transport (i g)
  have hi (g : G) : NatTrans.IsMonoidal (i g).hom :=
    Functor.Monoidal.natTransIsMonoidal_of_transport (i g)
  refine ⟨⟨F, inferInstance, fun g => Functor.isEquivalence_of_iso (i g),
    fun g h => NatIso.hcomp (i h).symm (i g).symm ≪≫ T.γ g h ≪≫ i (g * h), fun g h => ?_,
    fun g h k X => ?_⟩, rfl⟩
  · rw [Iso.trans_hom, Iso.trans_hom, NatIso.hcomp_hom, Iso.symm_hom, Iso.symm_hom]
    infer_instance
  · have hγ (g h : G) (X : C) :
        (NatIso.hcomp (i h).symm (i g).symm ≪≫ T.γ g h ≪≫ i (g * h)).hom.app X =
          (i g).inv.app ((F h).obj X) ≫ (T.F g).map ((i h).inv.app X) ≫ (T.γ g h).hom.app X ≫
            (i (g * h)).hom.app X := by
      simp
    have he {g g' : G} (h : g = g') (X : C) : (i g).hom.app X ≫
        eqToHom (congrArg (fun m => (F m).obj X) h) =
          eqToHom (congrArg (fun m => (T.F m).obj X) h) ≫ (i g').hom.app X := by
      subst h
      simp
    have h1 := (T.γ g h).hom.naturality ((i k).inv.app X)
    have h2 := T.assoc g h k X
    simp only [Functor.comp_map] at h1
    rw [hγ, hγ, hγ, hγ]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [he (mul_assoc g h k).symm, (i g).inv.naturality_assoc, ← reassoc_of% h1, reassoc_of% h2]
    simp only [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl

/-- Every group action is isomorphic to one whose functors take isomorphic objects to the same
object. -/
theorem exists_groupAction_obj_eq_of_iso (T : GroupAction G C) :
    ∃ T' : GroupAction G C, (∀ g, Nonempty (T.F g ≅ T'.F g)) ∧
      ∀ (g : G) (X Y : C), Nonempty (X ≅ Y) → (T'.F g).obj X = (T'.F g).obj Y := by
  have i (g : G) : T.F g ≅ T.F g ⋙ toSkeletonFunctor C ⋙ fromSkeleton C :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (skeletonEquivalence C).counitIso.symm
  obtain ⟨T', hT'⟩ := exists_groupAction_F_eq T _ i
  refine ⟨T', fun g => ?_, fun g X Y ⟨e⟩ => ?_⟩
  · rw [hT']
    exact ⟨i g⟩
  · rw [hT']
    exact congrArg (fromSkeleton C).obj (Quotient.sound ⟨(T.F g).mapIso e⟩)

variable (G) in
/-- Every group acts on the free monoidal category without generators by functors that are not
injective on objects, although they are all isomorphic to the identity. -/
theorem exists_groupAction_not_injective :
    ∃ T : GroupAction G (FreeMonoidalCategory PEmpty.{1}), ∀ g,
      Nonempty (𝟭 _ ≅ T.F g) ∧ ¬ Function.Injective (T.F g).obj := by
  obtain ⟨T, hT, h⟩ := exists_groupAction_obj_eq_of_iso
    (⟨fun _ => 𝟭 _, fun _ => inferInstance, fun _ => inferInstance, fun _ _ => Functor.leftUnitor _,
      fun _ _ => inferInstance, fun _ _ _ _ => by simp⟩ :
        GroupAction G (FreeMonoidalCategory PEmpty.{1}))
  refine ⟨T, fun g => ⟨hT g, fun hg => ?_⟩⟩
  exact nomatch hg (h g (𝟙_ _ ⊗ 𝟙_ _) (𝟙_ _) ⟨λ_ _⟩)

end Supplements
