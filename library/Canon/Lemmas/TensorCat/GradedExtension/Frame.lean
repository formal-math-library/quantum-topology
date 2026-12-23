/-
Frames of an extension and the graded functor between two extensions with frames.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.GradedFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Frames of graded extensions

A frame of an extension identifies given bimodule categories with the components and given
composites with the tensor product.  Two extensions with frames over the same composites are
related by a graded linear equivalence that carries one identification to the other.

* `TensorCat.GradedExtension.Frame E t`: the frames.
* `TensorCat.GradedExtension.Frame.functor`, `Frame.functorIso`: the functor and what it does on
  the framed categories.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

namespace GradedExtension

variable {M : G → FinBimodCat k C C}

/-- Identifications of bimodule categories with the components of an extension, with comparisons
of given composites with the tensor product. -/
structure Frame (E : GradedExtension C G)
    (t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)) where
  /-- The identification with the component. -/
  map (g : G) : M g ⟶ E.toBimod
  /-- It is full. -/
  full (g : G) : (intoTotal (map g)).Full
  /-- It is faithful. -/
  faithful (g : G) : (intoTotal (map g)).Faithful
  /-- Its image is the component. -/
  essImage (g : G) (x : E.total.carrier) :
    E.grading.component g x ↔ (intoTotal (map g)).essImage x
  /-- The comparison with the tensor product. -/
  cmp {g h m : G} (p : g * h = m) : Comparison (t p) (map g) (map h) (map m)

namespace Frame

variable {E E' : GradedExtension C G}
  {t : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}
  (K : E.Frame t) (K' : E'.Frame t)

instance (g : G) : (intoTotal (K.map g)).Full := K.full g

instance (g : G) : (intoTotal (K.map g)).Faithful := K.faithful g

instance (g : G) : (intoTotal (K.map g)).Additive := (K.map g).isRightExactLinear.1

instance (g : G) : (intoTotal (K.map g)).Linear k := by
  obtain ⟨-, h, -⟩ := (K.map g).isRightExactLinear
  exact h

theorem map_mem (g : G) (u : (M g).carrier) :
    E.grading.component g ((intoTotal (K.map g)).obj u) :=
  (K.essImage g _).2 (Functor.obj_mem_essImage _ u)

theorem exists_preimage {g : G} {x : E.total.carrier} (hx : E.grading.component g x) :
    ∃ u, Nonempty ((intoTotal (K.map g)).obj u ≅ x) :=
  (K.essImage g x).1 hx

/-- The identification with the component, as a functor to the component. -/
abbrev corestrict (g : G) : (M g).carrier ⥤ (E.grading.component g).FullSubcategory :=
  ObjectProperty.lift _ (intoTotal (K.map g)) (K.map_mem g)

instance (g : G) : (K.corestrict g).IsEquivalence := by
  have : (K.corestrict g ⋙ (E.grading.component g).ι).Full := K.full g
  have : (K.corestrict g ⋙ (E.grading.component g).ι).Faithful := K.faithful g
  have := Functor.Full.of_comp_faithful (K.corestrict g) (E.grading.component g).ι
  have := Functor.Faithful.of_comp (K.corestrict g) (E.grading.component g).ι
  refine { essSurj := ⟨fun X => ?_⟩ }
  obtain ⟨u, ⟨i⟩⟩ := K.exists_preimage X.property
  exact ⟨u, ⟨ObjectProperty.isoMk _ i⟩⟩

instance (g : G) : (K.corestrict g).Additive where
  map_add := ObjectProperty.hom_ext _ (intoTotal (K.map g)).map_add

instance (g : G) : (K.corestrict g).Linear k where
  map_smul f r := ObjectProperty.hom_ext _ ((intoTotal (K.map g)).map_smul r f)

/-- The functor on the component of degree `g`. -/
def transfer (g : G) : (E.grading.component g).FullSubcategory ⥤ E'.total.carrier :=
  (K.corestrict g).asEquivalence.inverse ⋙ intoTotal (K'.map g)

instance (g : G) : (K.transfer K' g).Additive := by
  unfold transfer
  have : (K.corestrict g).asEquivalence.functor.Additive :=
    inferInstanceAs (K.corestrict g).Additive
  infer_instance

instance (g : G) : (K.transfer K' g).Linear k := by
  unfold transfer
  have : (K.corestrict g).asEquivalence.functor.Additive :=
    inferInstanceAs (K.corestrict g).Additive
  have : (K.corestrict g).asEquivalence.functor.Linear k :=
    inferInstanceAs ((K.corestrict g).Linear k)
  infer_instance

instance (g : G) : (K.transfer K' g).Full := Functor.Full.comp _ _

instance (g : G) : (K.transfer K' g).Faithful := Functor.Faithful.comp _ _

theorem transfer_mem (g : G) (x : (E.grading.component g).FullSubcategory) :
    E'.grading.component g ((K.transfer K' g).obj x) :=
  K'.map_mem g _

theorem exists_transfer_iso (g : G) (y : E'.total.carrier) (hy : E'.grading.component g y) :
    ∃ x, Nonempty ((K.transfer K' g).obj x ≅ y) := by
  obtain ⟨u, ⟨i⟩⟩ := K'.exists_preimage hy
  exact ⟨(K.corestrict g).obj u,
    ⟨(intoTotal (K'.map g)).mapIso ((K.corestrict g).asEquivalence.unitIso.app u).symm ≪≫ i⟩⟩

instance isIdempotentComplete_total (E : GradedExtension C G) :
    IsIdempotentComplete E.total.carrier := by
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := E.total.carrier)
  infer_instance

instance hasFiniteBiproducts_total (E : GradedExtension C G) :
    HasFiniteBiproducts E.total.carrier := by
  obtain ⟨h, -⟩ := IsLocallyFinite.abelian (k := k) (C := E.total.carrier)
  have : HasFiniteProducts E.total.carrier := h.has_finite_products
  exact HasFiniteBiproducts.of_hasFiniteProducts

variable [Fintype G] [DecidableEq G]

/-- The graded functor that carries one frame to the other. -/
def functor : E.total.carrier ⥤ E'.total.carrier :=
  E.grading.extendFunctor (K.transfer K')

instance : (K.functor K').Additive := by
  unfold functor
  infer_instance

instance : (K.functor K').Linear k := by
  unfold functor
  infer_instance

instance isEquivalence_functor : (K.functor K').IsEquivalence := by
  exact Grading.isEquivalence_extendFunctor _ (K.transfer_mem K') (K.exists_transfer_iso K')

theorem functor_mem {g : G} {x : E.total.carrier} (hx : E.grading.component g x) :
    E'.grading.component g ((K.functor K').obj x) :=
  Grading.extendFunctor_obj_mem _ (K.transfer_mem K') hx

/-- The functor carries one identification to the other. -/
def functorIso (g : G) : intoTotal (K.map g) ⋙ K.functor K' ≅ intoTotal (K'.map g) :=
  show K.corestrict g ⋙ ((E.grading.component g).ι ⋙ E.grading.extendFunctor (K.transfer K')) ≅
      intoTotal (K'.map g) from
    Functor.isoWhiskerLeft _ (E.grading.extendFunctorOnComponent (K.transfer K') g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (K.corestrict g).asEquivalence.unitIso.symm _ ≪≫
          Functor.leftUnitor _

end Frame

end GradedExtension

end TensorCat

end
