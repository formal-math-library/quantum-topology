/-
Deligne tensor products of cells, in terms of bases for multilinear functors.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleCell
import Canon.Published3.TensorCat.DeligneFamily

/-!
# Bases for multilinear functors and Deligne tensor products

The proof has three properties of a functor `b` of tuples of cells with values in a linear abelian
category `K`: it is multilinear, transformations of right exact linear functors out of `K` are
determined and prescribed on its values, and every multilinear functor extends along it.  Together
they say that `b` makes `K` the Deligne tensor product of the categories of cells.

## Main results

* `Published3.Links.MultilinearBase.isRightExactMultilinear_iff`: the multilinear functors of the
  proof are the right exact multilinear ones.
* `Published3.Links.MultilinearBase.isTensorProduct_iff`: the three properties and the Deligne
  tensor product.
-/

noncomputable section

open CategoryTheory Limits ZeroObject

namespace Published3.Links.MultilinearBase

universe w

variable {k : Type w} [Field k] {m : ℕ} {I : Type} [Preorder I] {B : Fin m → Canon.Collage k I}
  {S : Fin m → Bool} {i j : I} {h : i ≤ j}

/-- The entry at the place `s` is the given cell. -/
def atPlaceEval (x : Canon.TupleCell B S i j h) (s : { s : Fin m // S s = true }) :
    DeligneFamily.atPlace x s ⋙ Pi.eval _ s ≅ 𝟭 _ :=
  eqToIso (by rw [DeligneFamily.atPlace, Functor.pi'_eval, dif_pos rfl]; rfl)

/-- The other entries are those of `x`. -/
def atPlaceEvalOfNe (x : Canon.TupleCell B S i j h) {s t : { s : Fin m // S s = true }}
    (hst : s ≠ t) : DeligneFamily.atPlace x s ⋙ Pi.eval _ t ≅ (Functor.const _).obj (x t) :=
  eqToIso (by rw [DeligneFamily.atPlace, Functor.pi'_eval, dif_neg hst])

variable {A : Type w} [Category.{w} A] [Abelian A] [Linear k A]

/-- **Multilinear functors.** The functors of tuples of cells that are multilinear in the proof are
the right exact multilinear ones. -/
theorem isRightExactMultilinear_iff {F : Canon.TupleCell B S i j h ⥤ A} :
    DeligneFamily.IsRightExactMultilinear k F ↔ Canon.TupleCell.IsMultilinear F := by
  refine ⟨fun hF s ι h₁ h₂ ↦ ?_, fun hF x s ↦ TensorCat.isRightExactLinear_iff_other.2
    (hF s _ ⟨atPlaceEval x s⟩ fun t ht ↦ ⟨x t, ⟨atPlaceEvalOfNe x ht.symm⟩⟩)⟩
  have e (t : { s : Fin m // S s = true }) :
      Nonempty (DeligneFamily.atPlace (ι.obj 0) s ⋙ Pi.eval _ t ≅ ι ⋙ Pi.eval _ t) := by
    by_cases hst : s = t
    · subst hst
      exact ⟨atPlaceEval _ s ≪≫ h₁.some.symm⟩
    · obtain ⟨c, ⟨a⟩⟩ := h₂ t (Ne.symm hst)
      exact ⟨atPlaceEvalOfNe _ hst ≪≫ (Functor.const _).mapIso (a.app 0) ≪≫ a.symm⟩
  exact (TensorCat.isRightExactLinear_iff_other.1 (hF (ι.obj 0) s)).of_iso
    (Functor.isoWhiskerRight (NatIso.pi' fun t ↦ (e t).some) F)

/-- **Deligne tensor products.** A functor of tuples of cells makes its target their Deligne tensor
product exactly when it is multilinear, transformations are determined and prescribed on its values
and multilinear functors extend along it. -/
theorem isTensorProduct_iff {K : Type w} [Category.{w} K] [Abelian K] [Linear k K]
    {b : Canon.TupleCell B S i j h ⥤ K} :
    DeligneFamily.IsTensorProduct k b ↔ Canon.TupleCell.IsMultilinear b ∧
      Canon.IsTransformationBase k b ∧ Canon.TupleCell.IsMultilinearBase b := by
  refine ⟨fun H ↦ ⟨isRightExactMultilinear_iff.1 H.isRightExactMultilinear,
    ⟨fun A _ _ _ G G' hG hG' ↦ ?_⟩, fun A _ _ _ F hF ↦ ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦
      ⟨isRightExactMultilinear_iff.2 h₁, ⟨inferInstance, rfl⟩, fun L _ _ _ ↦ ?_⟩⟩
  · have := H.isEquivalence A
    let Φ := DeligneFamily.compFunctor k A H.isRightExactMultilinear
    let X : ObjectProperty.FullSubcategory (C := K ⥤ A) (TensorCat.IsRightExactLinear k) :=
      ⟨G, TensorCat.isRightExactLinear_iff_other.2 hG⟩
    let Y : ObjectProperty.FullSubcategory (C := K ⥤ A) (TensorCat.IsRightExactLinear k) :=
      ⟨G', TensorCat.isRightExactLinear_iff_other.2 hG'⟩
    refine ⟨fun η θ e ↦ ?_, fun θ ↦ ?_⟩
    · have h1 : Φ.map (ObjectProperty.homMk η : X ⟶ Y) =
        Φ.map (ObjectProperty.homMk θ : X ⟶ Y) := ObjectProperty.hom_ext _ e
      exact congrArg (·.hom) (Φ.map_injective h1)
    · obtain ⟨f, hf⟩ := Φ.map_surjective (ObjectProperty.homMk θ : Φ.obj X ⟶ Φ.obj Y)
      exact ⟨f.hom, congrArg (·.hom) hf⟩
  · have := H.isEquivalence A
    let Φ := DeligneFamily.compFunctor k A H.isRightExactMultilinear
    let Z : ObjectProperty.FullSubcategory (C := Canon.TupleCell B S i j h ⥤ A)
      (DeligneFamily.IsRightExactMultilinear k) := ⟨F, isRightExactMultilinear_iff.2 hF⟩
    exact ⟨(Φ.objPreimage Z).obj,
      TensorCat.isRightExactLinear_iff_other.1 (Φ.objPreimage Z).property,
      ⟨(ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso Z)⟩⟩
  · refine ⟨⟨fun {X Y f g} e ↦ ?_⟩, ⟨fun {X Y} f ↦ ?_⟩, ⟨fun Z ↦ ?_⟩⟩
    · exact ObjectProperty.hom_ext _ ((h₂.bijective L X.obj Y.obj
        (TensorCat.isRightExactLinear_iff_other.1 X.property)
        (TensorCat.isRightExactLinear_iff_other.1 Y.property)).1 (congrArg (·.hom) e))
    · obtain ⟨η, hη⟩ := (h₂.bijective L X.obj Y.obj
        (TensorCat.isRightExactLinear_iff_other.1 X.property)
        (TensorCat.isRightExactLinear_iff_other.1 Y.property)).2 f.hom
      exact ⟨ObjectProperty.homMk η, ObjectProperty.hom_ext _ hη⟩
    · obtain ⟨G, hG, ⟨e⟩⟩ := h₃ L Z.obj (isRightExactMultilinear_iff.1 Z.property)
      exact ⟨⟨G, TensorCat.isRightExactLinear_iff_other.2 hG⟩,
        ⟨(ObjectProperty.fullyFaithfulι _).preimageIso e⟩⟩

end Published3.Links.MultilinearBase

end
