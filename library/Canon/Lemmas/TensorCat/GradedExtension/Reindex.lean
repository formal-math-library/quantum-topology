/-
Extensions graded through an isomorphism of groups.
-/
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradedExtension.Comparison

/-!
# Extensions graded through an isomorphism of groups

* `TensorCat.Grading.reindex`: a grading through an isomorphism of groups.
* `TensorCat.GradedExtension.reindex`: the same category, with the same bimodule structure, as an
  extension by the isomorphic group.
* `TensorCat.GradedExtension.Comparison.reindex`: comparisons are comparisons with it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w t t' v u

namespace Grading

variable {H : Type t} [Group H] {G : Type t'} [Group G] {A : Type u} [Category.{v} A]
  [Preadditive A] [MonoidalCategory A]

/-- A grading through an isomorphism of groups. -/
def reindex (γ : Grading H A) (e : H ≃* G) : Grading G A where
  component g := γ.component (e.symm g)
  tensor_mem {g h X Y} hX hY := by rw [map_mul]; exact γ.tensor_mem hX hY
  eq_zero_of_ne hgh := γ.eq_zero_of_ne fun h => hgh (e.symm.injective h)
  unit_mem := by rw [map_one]; exact γ.unit_mem
  exists_decomposition X := by
    obtain ⟨n, g, Y, b, hY, hb, hX⟩ := γ.exists_decomposition X
    exact ⟨n, fun i => e (g i), Y, b, fun i => by simpa using hY i, hb, hX⟩
  biproduct_mem g := γ.biproduct_mem (e.symm g)
  isClosedUnderIsomorphisms g := γ.isClosedUnderIsomorphisms (e.symm g)
  isClosedUnderKernels g := γ.isClosedUnderKernels (e.symm g)
  isClosedUnderCokernels g := γ.isClosedUnderCokernels (e.symm g)
  monoidalPreadditive := γ.monoidalPreadditive

theorem reindex_component_one (γ : Grading H A) (e : H ≃* G) :
    (γ.reindex e).component 1 = γ.component 1 :=
  congrArg γ.component (map_one e.symm)

end Grading

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {H : Type t} [Group H]
  {G : Type t'} [Group G] (E : GradedExtension C H) (e : H ≃* G)

/-- The identification of `C` with the reindexed trivial component. -/
def reindexι : C.carrier ⥤ ((E.grading.reindex e).component 1).FullSubcategory :=
  ObjectProperty.lift _ E.incl fun c => by
    rw [Grading.reindex_component_one]; exact (E.ι.obj c).property

/-- It is monoidal. -/
def reindexιCoreMonoidal : (E.reindexι e).CoreMonoidal where
  εIso := ObjectProperty.isoMk _
    ((E.grading.component 1).ι.mapIso (Functor.Monoidal.εIso E.ι))
  μIso c d := ObjectProperty.isoMk _
    ((E.grading.component 1).ι.mapIso (Functor.Monoidal.μIso E.ι c d))
  μIso_hom_natural_left f d := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) (Functor.LaxMonoidal.μ_natural_left E.ι f d))
  μIso_hom_natural_right c f := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) (Functor.LaxMonoidal.μ_natural_right E.ι c f))
  associativity c d l := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) (Functor.LaxMonoidal.associativity E.ι c d l))
  left_unitality c := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) (Functor.LaxMonoidal.left_unitality E.ι c))
  right_unitality c := ObjectProperty.hom_ext _
    (congrArg (fun t => t.hom) (Functor.LaxMonoidal.right_unitality E.ι c))

instance : (E.reindexι e).Monoidal :=
  (E.reindexιCoreMonoidal e).toMonoidal

instance : (E.reindexι e).IsEquivalence := by
  have := E.ι_isEquivalence
  have : E.incl.Full := Functor.Full.comp _ _
  have : E.incl.Faithful := Functor.Faithful.comp _ _
  have : (E.reindexι e ⋙ ((E.grading.reindex e).component 1).ι).Full := ‹E.incl.Full›
  have : (E.reindexι e ⋙ ((E.grading.reindex e).component 1).ι).Faithful := ‹E.incl.Faithful›
  have := Functor.Full.of_comp_faithful (E.reindexι e) ((E.grading.reindex e).component 1).ι
  have := Functor.Faithful.of_comp (E.reindexι e) ((E.grading.reindex e).component 1).ι
  refine { essSurj := ⟨fun X => ?_⟩ }
  have hX : E.grading.component 1 X.obj := by
    rw [← E.grading.reindex_component_one e]; exact X.property
  exact ⟨E.ι.objPreimage ⟨X.obj, hX⟩, ⟨ObjectProperty.isoMk _
    ((E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨X.obj, hX⟩))⟩⟩

theorem isTensorFunctor_reindexι : IsTensorFunctor k (E.reindexι e) := by
  obtain ⟨hadd, hlin, -⟩ := E.ι_isTensorFunctor
  exact ⟨⟨fun {_ _ f f'} => ObjectProperty.hom_ext _ (E.incl.map_add (f := f) (g := f'))⟩,
    ⟨fun f r => ObjectProperty.hom_ext _ (E.incl.map_smul r f)⟩,
    inferInstance, inferInstance, inferInstance⟩

/-- An extension as an extension by an isomorphic group. -/
def reindex : GradedExtension C G where
  total := E.total
  isFusion := E.isFusion
  grading := E.grading.reindex e
  isFaithful g := E.isFaithful (e.symm g)
  ι := E.reindexι e
  ιMonoidal := (inferInstance : (E.reindexι e).Monoidal)
  ι_isTensorFunctor := E.isTensorFunctor_reindexι e
  ι_isEquivalence := (inferInstance : (E.reindexι e).IsEquivalence)

variable {E e} {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
  {a : M ⟶ E.toBimod} {b : N ⟶ E.toBimod} {q : Q ⟶ E.toBimod}

/-- A comparison is a comparison with the reindexed extension. -/
def Comparison.reindex (K : Comparison c a b q) (e : H ≃* G) :
    Comparison (E := E.reindex e) c a b q where
  iso u v := K.iso u v
  naturality_left f v := K.naturality_left f v
  naturality_right u _ _ f := K.naturality_right u f
  balancing u β v := K.balancing u β v
  left d u v := K.left d u v
  right u v d := K.right u v d

end GradedExtension

end TensorCat

end
